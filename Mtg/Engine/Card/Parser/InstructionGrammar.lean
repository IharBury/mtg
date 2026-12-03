import Mtg.Engine.Card.Ability
import Mtg.Engine.Card.Effect
import Mtg.Engine.Card.Trigger
import Mtg.Engine.Card.Parser.TextScan
import Mtg.Engine.Card.Parser.Lexer
import Mtg.Engine.Card.Parser.ExprGrammar
import Mtg.Engine.Card.Parser.TargetGrammar
import Mtg.Engine.Card.Parser.CostKeywordGrammar
import Mtg.Engine.Card.Parser.ManaGrammar
import Mtg.Engine.Card.Parser.TriggerGrammar
import Mtg.Engine.Card.Parser.DiscourseBind
import Mtg.Engine.Card.Parser.TokenEmblemGrammar
import Mtg.Engine.Card.Parser.RefObjGrammar
import Mtg.Engine.Card.Parser.InspectSearchGrammar
import Mtg.Engine.Card.Parser.ContinuousModGrammar
import Mtg.Engine.Card.Parser.AtomicInstr.ZoneMove
import Mtg.Engine.Card.Parser.AtomicInstr.PermanentCounter
import Mtg.Engine.Card.Parser.AtomicInstr.DamageLifePlayer
import Mtg.Engine.Card.Parser.AtomicInstr.ContinuousRule

/-!
# Stage-4b-iii Compositional `Instruction` & `Effect` Grammar (CR 608 / 603.12 / 700.2)

Thin verb-dispatched `Instruction` & `Effect` combinator layer sitting on top of
the four parallel `Parser.AtomicInstr.*` verb-dispatch modules (`ZoneMove`,
`PermanentCounter`, `DamageLifePlayer`, `ContinuousRule`):
- `parseAtomicInstr`: `O(1)` lead-verb dispatcher across the four `AtomicInstr/*`
  modules using a single `LowerSlice` per clause.
- `parseSingleClause`: intra-sentence combinators (`;`, `, where X is`, `For each`,
  `, then`, `unless`, `If <cond>,`, delayed triggers, `You may`, compound `and`/`,`).
- `parseCompositionalEffect`: multi-sentence & modal `Effect` pipeline taking
  structured `EffectParseOpts`, decomposed into focused sentence-combinator helpers.
-/

namespace Mtg.Engine.Parser

open Mtg.Engine
open Mtg.Engine.OracleNorm

/-! ### Atomic Instruction Dispatcher (O(1) Lead-Verb Routing) -/

/-- Parse one atomic one-shot instruction clause using `O(1)` lead-word dispatch
across the four parallel `AtomicInstr/*` modules, updating `DiscourseCtx`.
Returns `(Instruction × Bool_mayBind × DiscourseCtx)`. -/
partial def parseAtomicInstr (qp : QuotedAbilityParsers) (ctx : DiscourseCtx) (raw : String) :
    Option (Instruction × Bool × DiscourseCtx) := Id.run do
  let norm := cleanClause (replaceCardNameOutsideQuotes raw ctx.cardName "this permanent")
  if norm.isEmpty then return none
  let sl := LowerSlice.of norm

  -- 0. Standalone fixed idioms (`Std.HashMap`) and pre-verb spell rules
  if let some res := parseStandaloneIdiom? ctx norm sl then
    return some res
  if let some res := parseLeadingSpellRule? ctx norm sl then
    return some res

  let ws := splitWordsRaw norm
  if ws.isEmpty then return none
  let lead := lower ws[0]!
  let hooks : AtomicInstrHooks := {
    parseAtomic := parseAtomicInstr qp
    parseSingleClause := fun _ _ => none
    parseEffect := fun _ _ => none
  }

  -- 1. O(1) lead-verb dispatch
  let leadRes? : Option (Instruction × Bool × DiscourseCtx) :=
    match lead with
    | "manifest" | "destroy" | "exile" | "return"
    | "sacrifice" | "discard" | "mill" | "shuffle" =>
      parseZoneMoveLead? ctx norm sl lead
    | "put" =>
      (parsePutCounters? hooks ctx norm sl).orElse fun _ =>
        parsePutZoneMove? ctx norm sl
    | "move" =>
      (parseMoveCounters? ctx norm sl).orElse fun _ =>
        parseMoveZone? ctx norm sl
    | "create" | "distribute" | "remove" | "double"
    | "assimilate" | "tap" | "untap" | "attach"
    | "transform" | "turn" | "goad" | "harness" =>
      parsePermCounterLead? qp hooks ctx norm sl lead
    | "reselect" | "add" | "draw" | "scry" | "surveil"
    | "discover" | "proliferate" | "amass" | "empower"
    | "look" | "counter" | "copy" | "choose"
    | "gain" | "exchange" | "lose" | "take"
    | "prevent" | "deals" | "you" =>
      parseDamageLifePlayerLead? qp hooks ctx norm sl lead
    | "for" | "until" =>
      parseLeadingDurationRule? qp hooks ctx norm sl lead
    | _ => none
  if let some res := leadRes? then
    return some res

  -- 2. Standalone rule-modifying sentences & subject-verb fallthrough (exact precedence)
  if let some res := parseStandaloneRuleEffect? ctx norm sl then return some res
  if let some res := parseSubjectDamageFight? hooks ctx norm sl then return some res
  if let some res := parseSubjectZoneMove? hooks ctx norm sl then return some res
  if let some res := parseSubjectPlayerAction? qp ctx norm sl then return some res
  if let some res := parseSubjectRuleMod? ctx norm sl then return some res
  if let some res := parseSubjectPermOp? ctx norm sl then return some res
  if let some res := parseSubjectContinuousMod? qp ctx norm sl then return some res

  return none

/-! ### Intra-Sentence Combinator Parser -/

private def substTriggerPatSubj (subj : ObjectRef) (pat : TriggerPattern) : TriggerPattern :=
  ({ expr := { onObjectPred := fun | .sameAs .this => .sameAs subj | p => p } } : AstTransform).mapTriggerPattern pat

private def rebindPatVar (v : VarId) (p : ObjectPred) : ObjectPred :=
  ({ onObjectRef := fun | .stepVar _ => .stepVar v | r => r } : ExprTransform).mapObjectPred p

private def replaceTargetSlotWithAll (slotIdx : Nat) (instr : Instruction) : Instruction :=
  ({ expr := { onObjectExpr := fun | .target i => if i == slotIdx then .allTargets else .target i | o => o }
     onRecipientExpr := fun | .targetSlot i => if i == slotIdx then .allTargets else .targetSlot i | r => r
  } : AstTransform).mapInstruction instr

private def bindLoopPlayerInstr (v : VarId) (mayRestLow : String) (instr : Instruction) : Instruction :=
  ({ onInstrPost := fun
      | .moveZone pool (.battlefield .controller) verb mods =>
        if !mayRestLow.contains "under your control" then
          .moveZone pool (.battlefield (.player (.stepPlayers v))) verb mods
        else .moveZone pool (.battlefield .controller) verb mods
      | .player (.drawCards .you n) => .player (.drawCards (.stepPlayers v) n)
      | other => other
  } : AstTransform).mapInstruction instr

/-- Parse one single-sentence clause (handling `", where X is ..."`, leading `"Then "`,
`", then "`, `"unless <player> pays <cost>"`, `"For each ..., ..."`, `"You may ..."`,
`"If <cond>, ..."`, `"When you do, ..."`, single-sentence search, compound `"A and B"`,
and atomic instructions). -/
partial def parseSingleClause (qp : QuotedAbilityParsers) (ctx : DiscourseCtx) (raw : String) :
    Option (Instruction × Bool × DiscourseCtx) := Id.run do
  let s0 := cleanClause raw
  if s0.isEmpty then return none
  let sl0 := LowerSlice.of s0
  let s0Low := sl0.low

  -- Peel optional leading `"Then "`
  if let some rest := sl0.dropPrefixLow? "then " then
    return parseSingleClause qp ctx rest

  -- Scoped multi-step sequence joined by `"; "` (inside `ifCond` / `optional` / `Otherwise`)
  if s0.contains ';' && !sl0.startsWithLow "if " && !sl0.startsWithLow "for each " &&
      !sl0.startsWithLow "when you do, " && !sl0.startsWithLow "if you do, " &&
      !sl0.startsWithLow "until end of turn, when" && !sl0.startsWithLow "until end of turn, at " &&
      !sl0.startsWithLow "at the beginning of " then
    let semiParts := (s0.splitOn ";").map cleanClause |>.filter (!·.isEmpty)
    if semiParts.length >= 2 then
      let mut sSteps : Array (Option VarId × Instruction) := #[]
      let mut curCtx := ctx
      let mut ok := true
      for sp in semiParts do
        match parseSingleClause qp curCtx sp with
        | some (si, sb, cNext) =>
          let (sv?, cAlloc) := if sb then let (v, c) := cNext.allocVar; (some v, c) else (none, cNext)
          sSteps := sSteps.push (sv?, si)
          curCtx := cAlloc
        | none => ok := false; break
      if ok && !sSteps.isEmpty then
        return some (assembleBoundSteps sSteps, false, curCtx)

  -- Split `", and that player ..."` before `", where X is "` (`Palantír of Orthanc`)
  if let some (lhs, rhs) := sl0.splitFirstLow? ", and that player " then
    if let some (i1, b1, ctx1) := parseSingleClause qp ctx lhs then
      let (v1?, ctxMid) := if b1 then let (v, c) := ctx1.allocVar; (some v, c) else (none, ctx1)
      if let some (i2, b2, ctx2) := parseSingleClause qp ctxMid ("that player " ++ rhs) then
        return some (assembleBoundSteps #[(v1?, i1), (none, i2)], b2, ctx2)

  -- Peel trailing `", where X is <ValueExpr>"` (or American-quote `," where X is <ValueExpr>`)
  let whereXSplit? : Option (String × String) :=
    match sl0.splitLastLow? ", where x is " with
    | some pair => some pair
    | none =>
      let parts := s0.splitOn ",\" where X is "
      if parts.length == 2 then some (parts[0]! ++ "\"", parts[1]!)
      else
        let partsLow := s0.splitOn ",\" where x is "
        if partsLow.length == 2 then some (partsLow[0]! ++ "\"", partsLow[1]!)
        else none
  if let some (lhs, xStr0) := whereXSplit? then
    let xStr := cleanClause (replaceCardNameOutsideQuotes xStr0 ctx.cardName "this permanent")
    if let some (instr, bindable, ctx1) := parseSingleClause qp ctx lhs then
      let xLow := lower xStr
      let (xStrEff, ctxVal) : String × DiscourseCtx :=
        if xLow.contains "target player's" then
          let (idx, c2) := ctx1.pushTargetSlot { domain := .player .any }
          (xStr.replace "target player's" "that player's", { c2 with lastPlayer? := some (.target idx) })
        else if xLow.contains "target opponent's" then
          let (idx, c2) := ctx1.pushTargetSlot { domain := .player .opponent }
          (xStr.replace "target opponent's" "that player's", { c2 with lastPlayer? := some (.target idx) })
        else (xStr, ctx1)
      if let some xVal := parseValueWithCtx ctxVal xStrEff then
        let slots' := substSlotsX xVal ctxVal.slots
        return some (substInstrX xVal instr, bindable, { ctxVal with slots := slots', boundX? := some xVal })

  -- Keep `"Put <obj> on top of its owner's library, then shuffle"` atomic
  if sl0.startsWithLow "put " && sl0.endsWithLow "library, then shuffle" then
    if let some res := parseAtomicInstr qp ctx s0 then
      return some res

  -- Single-sentence search library / inspect library inside combinators
  if sl0.startsWithLow "search " || s0Low.contains " searches " then
    if let some (instr, _, ctx1) := parseSearchLibrarySeq? ctx #[s0] 0 then
      return some (instr, true, ctx1)
  if sl0.startsWithLow "reveal cards from the top of " || sl0.startsWithLow "look at the top " ||
      sl0.startsWithLow "reveal the top " then
    if let some (instr, _, ctx1) := parseInspectLibrarySeq? ctx #[s0] 0 then
      return some (instr, true, ctx1)

  -- Replacement-effect one-shot sentences
  if sl0.startsWithLow "if this spell would leave the stack, exile it instead" then
    return some (.installEffect (.applyReplacement .untilEndOfTurn .exileOnLeaveStack), false, ctx)
  if sl0.startsWithLow "if a spell cast this way would be put into a graveyard, exile it instead" then
    return some (.installEffect (.applyReplacement .untilEndOfTurn (.exileInsteadOfDying { zones := .stack, pred := .anyObject } none)), false, ctx)
  if let some ifRest := sl0.dropPrefixLow? "if " then
    if let some (subjStr, _) := (splitFirstUnquotedCI? ifRest " would die this turn, exile it instead").orElse
        (fun _ => splitFirstUnquotedCI? ifRest " would die, exile it instead") then
      let subjLow := lower subjStr
      let scope : ObjectFilter :=
        if subjLow == "that creature" || subjLow == "it" then
          { zones := .battlefield, pred := .sameAs (.target (ctx.lastTargetSlot?.getD 0)) }
        else match parseNounPhrase subjStr with
          | some np => np.filter
          | none => { zones := .battlefield, pred := .hasType .creature }
      return some (.installEffect (.applyReplacement .untilEndOfTurn (.exileInsteadOfDying scope none)), false, ctx)

  -- `"If you do, when you do, <reflexive>"` (`Thorin, Mountain-king`)
  if let some reflStr := sl0.dropPrefixLow? "if you do, when you do, " then
    let reflCtx : DiscourseCtx := {
      cardName := ctx.cardName
      isTrigger := true
      lastSubject? := none
      lastPlayer? := ctx.lastPlayer?
      lastActionVar? := none
      nextVarIdx := ctx.nextVarIdx
    }
    if let some (reflBody, _, reflCtx') := parseSingleClause qp reflCtx reflStr then
      let reflEff : Effect := { targets := reflCtx'.toTargetSpec, body := reflBody }
      let cond := Condition.stepSucceeded (ctx.lastActionVar?.getD ⟨0⟩)
      return some (.ifCond cond (mkReflexiveWhenYouDo reflEff) .noop, false, ctx)

  -- `"When you do, <reflexive>"` (CR 603.12)
  if let some reflStr := sl0.dropPrefixLow? "when you do, " then
    let reflCtx : DiscourseCtx := {
      cardName := ctx.cardName
      isTrigger := true
      lastSubject? := ctx.lastSubject?
      lastPlayer? := ctx.lastPlayer?
      lastActionVar? := ctx.lastActionVar?
      nextVarIdx := ctx.nextVarIdx
    }
    if let some (reflBody, _, reflCtx') := parseSingleClause qp reflCtx reflStr then
      let reflEff : Effect := { targets := reflCtx'.toTargetSpec, body := reflBody }
      return some (mkReflexiveWhenYouDo reflEff, false, ctx)

  -- `"For each <iter>, <body>"`
  if let some rest := sl0.dropPrefixLow? "for each " then
    if let some (iterStr0, bodyStr) := splitFirstUnquotedCI? rest ", " then
      let iterLow0 := lower iterStr0
      if iterLow0 == "of them" && (lower bodyStr).contains "reselect which player or permanent " then
        let subj := ctx.lastSubject?.getD .allTargets
        let isOpt := (lower bodyStr).startsWith "you may "
        return some (.permanent (.reselectAttackTarget subj isOpt), false, ctx)
      if iterLow0 == "opponent you attacked this turn" then
        if let some (.create (.tokens who cnt sp mods), bC, ctxC) := parseSingleClause qp ctx bodyStr then
          let mult := ValueExpr.playerMetric .opponentsAttackedThisTurn .you
          let total := if cnt == .const 1 then mult else .binary .mul cnt mult
          return some (.create (.tokens who total sp mods), bC, ctxC)
      if iterLow0.endsWith " this way" then
        if let some v := ctx.lastActionVar? then
          for sfx in #[" revealed this way", " discarded this way", " exiled this way", " destroyed this way"] do
            if let some predPart := dropSuffixCI? iterStr0 sfx then
              if let some np := parseNounPhrase predPart then
                let cleanedPred :=
                  match np.filter.pred with
                  | .isKind .card => .anyObject
                  | .all ps =>
                    let kept := ps.filter (· != .isKind .card)
                    match kept.toList with | [] => .anyObject | [p] => p | _ => .all kept
                  | other => other
                let mult : ValueExpr :=
                  if cleanedPred == .anyObject then .stepMetric .movedCount v
                  else .aggregate .count .one (.filter (.stepObjects v) cleanedPred)
                if let some (innerB, bB, ctxB) := parseSingleClause qp ctx bodyStr then
                  match innerB with
                  | .permanent (.modifyCounters (.put k c0) obj ch?) =>
                    let total := if c0 == .const 1 then mult else .binary .mul c0 mult
                    return some (.permanent (.modifyCounters (.put k total) obj ch?), bB, ctxB)
                  | .create (.tokens w c0 sp mods) =>
                    let total := if c0 == .const 1 then mult else .binary .mul c0 mult
                    return some (.create (.tokens w total sp mods), bB, ctxB)
                  | .player (.drawCards w c0) =>
                    let total := if c0 == .const 1 then mult else .binary .mul c0 mult
                    return some (.player (.drawCards w total), bB, ctxB)
                  | .life (.gain w c0) =>
                    let total := if c0 == .const 1 then mult else .binary .mul c0 mult
                    return some (.life (.gain w total), bB, ctxB)
                  | .life (.lose w c0) =>
                    let total := if c0 == .const 1 then mult else .binary .mul c0 mult
                    return some (.life (.lose w total), bB, ctxB)
                  | _ => pure ()
      let iterStr := ((dropPrefixCI? iterStr0 "a ").orElse fun _ => dropPrefixCI? iterStr0 "an ") |>.getD iterStr0
      if let some pfFilter := (parsePlayerFilter? iterStr0).orElse (fun _ => parsePlayerFilter? iterStr) then
        if pfFilter == .opponent || pfFilter == .any then
          let slotsBefore := ctx.slots.size
          let probeCtx := { ctx with lastPlayer? := some (.matching .anyPlayer .thatPlayer) }
          if let some (bodyT, bT, ctxT) := parseSingleClause qp probeCtx bodyStr then
            if ctxT.slots.size == slotsBefore + 1 then
              let slot := ctxT.slots[slotsBefore]!
              if slot.domain != slot.domain.substitutePlayerFilter .thatPlayer .you then
                let normDom :=
                  if pfFilter == .opponent then
                    slot.domain.substitutePlayerFilter .thatPlayer .opponent
                  else slot.domain
                let newSlot : TargetSlot := { slot with domain := normDom, forEach? := some pfFilter }
                let slots' := ctxT.slots.set! slotsBefore newSlot
                let lastSubj' := if ctxT.lastSubject? == some (.target slotsBefore) then some .allTargets else ctxT.lastSubject?
                return some (replaceTargetSlotWithAll slotsBefore bodyT, bT, { ctxT with slots := slots', lastSubject? := lastSubj' })
      let (v, ctx1) := ctx.allocLoopVar
      if let some (pf, iterCtx) :=
          (if iterLow0 == "of them" || iterLow0 == "each target" then
             let subj := ctx.lastSubject?.getD .allTargets
             some (ForEachSpec.eachObject subj, { ctx1 with lastSubject? := some (.stepObjects v) })
           else match parsePlayerFilter? iterStr0 |>.orElse (fun _ => parsePlayerFilter? iterStr) with
           | some pf => some (ForEachSpec.eachPlayer pf, { ctx1 with lastPlayer? := some (.stepPlayers v) })
           | none =>
             match parseObjWithCtx ctx1 iterStr0 with
             | some (oe, c2) =>
               let oeNorm :=
                 match oe with
                 | .allTargets =>
                   if c2.slots.size == 1 && iterLow0.contains "target " then
                     match c2.slots[0]!.count with
                     | .between _ _ => ObjectExpr.target 0
                     | _ => oe
                   else oe
                 | _ => oe
               some (ForEachSpec.eachObject oeNorm, { c2 with lastSubject? := some (.stepObjects v) })
             | none =>
               if iterLow0 == "target" then some (.eachTargetSlot, ctx1)
               else none) then
        if let some (body, _, ctx2) := parseSingleClause qp iterCtx bodyStr then
          let isOptPutFromHand :=
            match body with
            | .optional _ none (.moveZone (.inZones { zones := #[.hand], .. } _) (.battlefield _) .put _) .noop _ => true
            | _ => false
          if isOptPutFromHand then
            return some (.forEach pf v body, false, { ctx2 with lastActionVar? := ctx.lastActionVar? })
          return some (.forEach pf v body, true, ctx2)

  -- `", then "` sequential split
  if let some (lhs, rhs0) := sl0.splitFirstLow? ", then " then
    if let some (i1, b1, ctx1) := parseSingleClause qp ctx lhs then
      let (v1?, ctxMid0) := if b1 then let (v, c) := ctx1.allocVar; (some v, c) else (none, ctx1)
      let ctxMid :=
        match v1?, i1 with
        | some v, .installEffect (.applyContinuous _ _ (.gainControl .you)) =>
          { ctxMid0 with lastPlayer? := some (.stepPlayers v) }
        | _, _ => ctxMid0
      let rl := lower rhs0
      let rhs :=
        if rl.startsWith "searches " || rl.startsWith "discards " || rl.startsWith "draws " ||
            rl.startsWith "loses " || rl.startsWith "gains " || rl.startsWith "sacrifices " ||
            rl.startsWith "mills " || rl.startsWith "exiles " || rl.startsWith "shuffles " then
          "that player " ++ rhs0
        else rhs0
      if let some (i2Raw, b2, ctx2) := parseSingleClause qp ctxMid rhs then
        let i2 :=
          match ctx.isSpell, i1, v1?, i2Raw with
          | true, .create (.tokens ..), some v1, .permanent (.modifyCounters cm (.inZones zs (.all ps)) ch) =>
            if ps.any (· == .otherThan .this) then
              let ps' := ps.filter (· != .otherThan .this)
              .permanent (.modifyCounters cm (.diff (.inZones zs (.all ps')) (.stepObjects v1)) ch)
            else i2Raw
          | _, _, _, _ => i2Raw
        let combined := assembleBoundSteps #[(v1?, i1), (none, i2)]
        let ctxOut :=
          match v1?, combined with
          | some v, .bind u _ _ =>
            if u == v then ctx2
            else if ctx2.lastActionVar? == some v then { ctx2 with lastActionVar? := none } else ctx2
          | some v, _ =>
            if ctx2.lastActionVar? == some v then { ctx2 with lastActionVar? := none } else ctx2
          | none, _ => ctx2
        return some (combined, b2, ctxOut)

  -- `"<action> unless <player> pays <cost>"` / `"<action> unless <cond>"`
  if let some (actStr, unlessTail) := sl0.splitFirstLow? " unless " then
    if let some (payerStr, costStr) := splitFirstUnquotedCI? unlessTail " pays " then
      if let some (act, b1, ctx1) := parseSingleClause qp ctx actStr then
        if let some (payer, ctx2) := parsePlayerWithCtx ctx1 payerStr then
          let costNorm := replaceCardNameOutsideQuotes costStr ctx.cardName "this permanent"
          if let some cost := parseCostSpec costNorm then
            return some (.unlessPays payer cost act, b1, ctx2)
    if let some costStr := (dropPrefixCI? unlessTail "they ").orElse (fun _ => dropPrefixCI? unlessTail "that player ") then
      let costNorm := replaceCardNameOutsideQuotes costStr ctx.cardName "this permanent"
      if let some cost := parseCostSpec costNorm then
        let aLow := lower actStr
        if aLow.startsWith "each opponent " || aLow.startsWith "each player " then
          let pf : PlayerFilter := if aLow.startsWith "each opponent " then .opponent else .any
          let restAct := (dropPrefixCI? actStr "each opponent ").orElse (fun _ => dropPrefixCI? actStr "each player ") |>.getD actStr
          let (v, ctx1) := ctx.allocLoopVar
          if let some (act, b1, ctx2) := parseSingleClause qp { ctx1 with lastPlayer? := some (.stepPlayers v) } ("that player " ++ restAct) then
            return some (.forEach (.eachPlayer pf) v (.unlessPays (.stepPlayers v) cost act), b1, ctx2)
        else if let some (act, b1, ctx1) := parseSingleClause qp ctx actStr then
          let payer := ctx1.lastPlayer?.getD .opponents
          return some (.unlessPays payer cost act, b1, ctx1)
    if !((lower actStr).startsWith "discard " && (lower unlessTail).startsWith "you discard ") then
      if let some cond := parseInstrCondition? unlessTail ctx.cardName (some ctx) then
        if let some (act, b1, ctx1) := parseSingleClause qp ctx actStr then
          return some (.ifCond (.not cond) act .noop, b1, ctx1)

  -- `"If <cond>, <then>"`
  if let some ifRest := sl0.dropPrefixLow? "if " then
    for split? in #[splitFirstUnquotedCI? ifRest ", ", splitLastUnquotedCI? ifRest ", "] do
      if let some (condStr, thenStr) := split? then
        if let some cond := parseInstrCondition? condStr ctx.cardName (some ctx) then
          let condCtx :=
            match cond with
            | .cmp _ (.counterCount (some k) _) _ => { ctx with lastCounterKind? := some k }
            | _ => ctx
          if let some (tInstr, tb, ctx1) := parseSingleClause qp condCtx thenStr then
            let ctx2 :=
              match cond with
              | .castPred (.wasKicked _) | .castPred (.giftPromised _)
              | .castPred (.teamworkPaid _) | .castPred (.sneakPaid _)
              | .castPred (.beamMeUpPaid _) | .castPred (.impendingPaid _) =>
                if ctx1.slots.size > ctx.slots.size then
                  let slots' := Id.run do
                    let mut arr := ctx1.slots
                    for j in [ctx.slots.size : arr.size] do
                      if arr[j]!.onlyIf?.isNone then
                        arr := arr.set! j { arr[j]! with onlyIf? := some cond }
                    return arr
                  { ctx1 with slots := slots' }
                else ctx1
              | _ => ctx1
            let isOptMoveLastVar :=
              match ctx.lastActionVar?, tInstr with
              | some prevV, .optional _ none (.moveZone (.stepObjects v) _ _ _) .noop _ => v == prevV
              | _, _ => false
            if isOptMoveLastVar then
              return some (.ifCond cond tInstr .noop, false, { ctx2 with lastActionVar? := ctx.lastActionVar? })
            return some (.ifCond cond tInstr .noop, tb, ctx2)

  -- Delayed triggers
  if sl0.startsWithLow "when you next " || sl0.startsWithLow "until end of turn, when" ||
      sl0.startsWithLow "until end of turn, at " || sl0.startsWithLow "at the beginning of the next " ||
      sl0.startsWithLow "at the beginning of your next " ||
      sl0.startsWithLow "at the beginning of each " ||
      ((sl0.startsWithLow "whenever " || sl0.startsWithLow "when ") && (s0Low.contains " until " || s0Low.contains " this turn,")) then
    let (dur, trigStr0, oneShot) : DurationExpr × String × Bool :=
      if let some r := sl0.dropPrefixLow? "until end of turn, " then
        (.untilEndOfTurn, r, false)
      else if let some r := sl0.dropPrefixLow? "when you next " then
        (.untilEndOfTurn, "whenever you " ++ r.replace " this turn" "", true)
      else if s0Low.contains " until your next turn," then
        (.untilNextTurnOf .you, s0.replace " until your next turn" "", false)
      else if s0Low.contains " until end of turn," then
        (.untilEndOfTurn, s0.replace " until end of turn" "", false)
      else if s0Low.contains " this turn," then
        (.untilEndOfTurn, s0.replace " this turn," ",", false)
      else if s0Low.contains " for the rest of the game," then
        (.indefinite, s0.replace " for the rest of the game" "", false)
      else (.untilEndOfTurn, s0, true)
    let (trigStr, boundSubj?) : String × Option ObjectRef :=
      match ctx.lastSubject? with
      | some (.target i) =>
        let ref : ObjectRef := .target i
        let tSl := LowerSlice.of trigStr0
        if let some r := tSl.dropPrefixLow? "when it " then ("when this permanent " ++ r, some ref)
        else if let some r := tSl.dropPrefixLow? "whenever it " then ("whenever this permanent " ++ r, some ref)
        else if let some r := tSl.dropPrefixLow? "when that creature " then ("when this permanent " ++ r, some ref)
        else if let some r := tSl.dropPrefixLow? "whenever that creature " then ("whenever this permanent " ++ r, some ref)
        else if let some r := tSl.dropPrefixLow? "when that permanent " then ("when this permanent " ++ r, some ref)
        else if let some r := tSl.dropPrefixLow? "whenever that permanent " then ("whenever this permanent " ++ r, some ref)
        else (trigStr0, none)
      | _ => (trigStr0, none)
    let hdrs := parseTriggerClauses trigStr ctx.cardName
    if let some hdr := hdrs[0]? then
      let pat0 := match boundSubj? with | some subj => substTriggerPatSubj subj hdr.pattern | none => hdr.pattern
      let pat :=
        match ctx.lastActionVar? with
        | some v =>
          match pat0 with
          | .zoneChange pr f t vc ch => .zoneChange (rebindPatVar v pr) f t vc ch
          | other => other
        | none => pat0
      let subCtx : DiscourseCtx := { cardName := ctx.cardName, isTrigger := true, lastSubject? := ctx.lastSubject?, lastActionVar? := ctx.lastActionVar?, nextVarIdx := ctx.nextVarIdx }
      if let some (effBody, _, subCtx') := parseSingleClause qp subCtx hdr.effectText then
        let eff : Effect := { targets := subCtx'.toTargetSpec, body := effBody }
        return some (.installEffect (.createDelayedTrigger {
          pattern := pat
          grouping := hdr.grouping
          duration := dur
          oneShot
          interveningIf? := hdr.interveningIf?
          effect := eff
        }), false, ctx)

  -- `"You may <rest>"` / `"<player> may <rest>"`
  if let some mayRest := sl0.dropPrefixLow? "you may " then
    let ml := lower mayRest
    if !ml.startsWith "cast " && !ml.startsWith "play " && !ml.startsWith "choose new targets" &&
        !ml.startsWith "activate loyalty abilities" && !ml.startsWith "reselect " then
      if let some (inner, b, ctx1) := parseSingleClause qp ctx mayRest then
        match inner with
        | .permanent (.setTapped _ _ (some { count := .anyNumber, .. })) =>
          return some (inner, b, ctx1)
        | _ => return some (.optional .you none inner .noop, b, ctx1)
  if let some (whoStr, mayRest0) := sl0.splitFirstLow? " may " then
    if lower whoStr != "you" then
      if let some (who, ctx1) := parsePlayerWithCtx ctx whoStr then
        match who with
        | .matching rel pred =>
          let (v, ctx2) := ctx1.allocLoopVar
          let loopCtx : DiscourseCtx := { ctx2 with lastPlayer? := some (.stepPlayers v) }
          if let some (inner0, b, ctx3) := parseSingleClause qp loopCtx mayRest0 then
            let inner := bindLoopPlayerInstr v (lower mayRest0) inner0
            let isPutFromHand :=
              match inner with
              | .moveZone (.inZones { zones := #[.hand], .. } _) (.battlefield _) .put _ => true
              | _ => false
            if isPutFromHand then
              return some (.forEach (.eachPlayer { relation := rel, pred }) v (.optional (.stepPlayers v) none inner .noop), false, { ctx3 with lastActionVar? := ctx.lastActionVar? })
            return some (.forEach (.eachPlayer { relation := rel, pred }) v (.optional (.stepPlayers v) none inner .noop), b, ctx3)
        | _ =>
          let tryInner :=
            (parseSingleClause qp { ctx1 with lastPlayer? := some who } mayRest0).orElse fun _ =>
              match dropPrefixCI? mayRest0 (whoStr ++ " ") with
              | some r => parseSingleClause qp ctx1 r
              | none => none
          if let some (inner0, b, ctx2) := tryInner then
            let inner :=
              match inner0 with
              | .player (.searchLibrary spec) =>
                if spec.searcher == .you then
                  let zones' :=
                    if spec.zones.owner == .ofPlayer who then spec.zones
                    else { spec.zones with owner := .ofPlayer who }
                  let dest' :=
                    match spec.dest with
                    | .battlefield .controller => DestZoneSpec.battlefield (.player who)
                    | .hand .controller => DestZoneSpec.hand (.player who)
                    | d => d
                  .player (.searchLibrary { spec with searcher := who, zones := zones', dest := dest' })
                else inner0
              | other => other
            return some (.optional who none inner .noop, b, ctx2)

  -- Direct atomic parse
  if let some res := parseAtomicInstr qp ctx s0 then
    return some res

  -- Trailing conditional (`"<clause> if <cond>"`)
  if let some (bodyStr, condStr) := sl0.splitLastLow? " if " then
    if !(lower bodyStr).startsWith "if " then
      if let some cond := parseInstrCondition? condStr ctx.cardName (some ctx) then
        if let some (inner, b, ctx1) := parseSingleClause qp ctx bodyStr then
          return some (.ifCond cond inner .noop, b, ctx1)

  -- Compound `"<A>, <B>, and <C>"`
  if let some (headA, restBC) := sl0.splitFirstLow? ", " then
    if (lower restBC).contains ", and " then
      if let some (midB, tailC) := splitFirstUnquotedCI? restBC ", and " then
        if let some (i1, b1, ctx1) := parseAtomicInstr qp ctx headA then
          let addPlayerSubj (s : String) : String :=
            let ml := lower s
            if ml.startsWith "lose " || ml.startsWith "gain " || ml.startsWith "draw " then "you " ++ s
            else if ml.startsWith "discards " || ml.startsWith "loses " || ml.startsWith "gains " ||
                ml.startsWith "draws " || ml.startsWith "sacrifices " || ml.startsWith "mills " then
              match ctx1.lastPlayer? with
              | some _ => "that player " ++ s
              | none => s
            else s
          if let some (i2, b2, ctx2) := parseSingleClause qp ctx1 (addPlayerSubj midB) then
            if let some (i3, b3, ctx3) := parseSingleClause qp ctx2 (addPlayerSubj tailC) then
              return some (flattenInstrSeq #[i1, i2, i3], b1 || b2 || b3, ctx3)

  -- Compound `"<A> and <B>"`
  if let some (a, b) := sl0.splitFirstLow? " and " then
    if let some (i1, b1, ctx1) := parseAtomicInstr qp ctx a then
      let bCandidate :=
        let bl := lower b
        if bl.startsWith "lose " || bl.startsWith "gain " then "you " ++ b
        else if bl.startsWith "loses " || bl.startsWith "gains " || bl.startsWith "discards " || bl.startsWith "draws " then
          match ctx1.lastPlayer? with
          | some _ => "that player " ++ b
          | none => b
        else if bl.startsWith "can't " then
          (if ctx1.lastSubject?.isSome then "it " else "this permanent ") ++ b
        else b
      if let some (i2, b2, ctx2) := parseSingleClause qp ctx1 bCandidate then
        return some (flattenInstrSeq #[i1, i2], b1 || b2, ctx2)

  -- Compound `"<A>, <B>"`
  if let some (a, b) := sl0.splitFirstLow? ", " then
    let al := lower a
    if !al.startsWith "if " && !al.startsWith "when " && !al.startsWith "whenever " &&
        !al.startsWith "at " && !al.startsWith "for " && !al.startsWith "until " then
      if let some (i1, b1, ctx1) := parseAtomicInstr qp ctx a then
        if let some (i2, b2, ctx2) := parseAtomicInstr qp ctx1 b then
          return some (flattenInstrSeq #[i1, i2], b1 || b2, ctx2)

  return none

/-! ### Multi-Sentence & Modal Effect Pipeline Helpers -/

private def parseModalHeader? (header : String) : Option ModalSpec := Id.run do
  let sl := LowerSlice.ofClean header
  let hl := sl.low
  if hl.contains "teamwork" && hl.contains "choose both instead" then
    return some {
      minModes := .const 1
      maxModes := .const 1
      altCountIf? := some (.castPred (.teamworkPaid .this), .const 2, .const 2)
      modes := #[]
    }
  if let some (_, afterIf) := sl.splitFirstLow? "if you control " then
    if let some (subPart0, _) := (splitFirstUnquotedCI? afterIf ", you may choose two instead").orElse
        (fun _ => splitFirstUnquotedCI? afterIf ", you may choose both instead") then
      let subPart := (dropSuffixCI? subPart0 " as you cast this spell").getD subPart0
      let subWord := ((dropPrefixCI? subPart "an ").orElse fun _ => dropPrefixCI? subPart "a ") |>.getD subPart
      if let some sub := CardSubtype.ofOracle? subWord then
        return some {
          minModes := .const 1
          maxModes := .const 1
          altCountIf? := some (.playerPred .you (.controls { zones := .battlefield, pred := .hasSubtype (.literal sub) } (.const 1)), .const 1, .const 2)
          modes := #[]
        }
  if let some (_, afterIf) := sl.splitFirstLow? "if " then
    if let some (condStr0, _) := (splitFirstUnquotedCI? afterIf ", you may choose both instead").orElse
        (fun _ => splitFirstUnquotedCI? afterIf ", you may choose two instead") then
      let condStr := (dropSuffixCI? condStr0 " as you cast this spell").getD condStr0
      if let some cond := parseCondition condStr then
        return some {
          minModes := .const 1
          maxModes := .const 1
          altCountIf? := some (cond, .const 1, .const 2)
          modes := #[]
        }
    if let some (condStr, _) := splitFirstUnquotedCI? afterIf ", choose one or more instead" then
      if let some cond := parseCondition condStr then
        return some {
          minModes := .const 1
          maxModes := .const 1
          altCountIf? := some (cond, .const 1, .const 3)
          modes := #[]
        }
  if hl.contains "choose one that hasn't been chosen this turn" then
    return some { minModes := .const 1, maxModes := .const 1, unusedThisTurn := true, modes := #[] }
  if hl.contains "choose one that hasn't been chosen" then
    return some { minModes := .const 1, maxModes := .const 1, unusedEver := true, modes := #[] }
  if hl.contains "choose up to x" then
    return some { minModes := .const 0, maxModes := .chosenX, modes := #[] }
  if hl.contains "choose up to that many" then
    return some { minModes := .const 0, maxModes := .eventAmount, modes := #[] }
  if hl.contains "choose up to two" then
    return some { minModes := .const 0, maxModes := .const 2, modes := #[] }
  if hl.contains "choose one or both" then
    return some { minModes := .const 1, maxModes := .const 2, modes := #[] }
  if hl.contains "choose two" then
    return some { minModes := .const 2, maxModes := .const 2, modes := #[] }
  if hl.contains "choose one" then
    return some { minModes := .const 1, maxModes := .const 1, modes := #[] }
  return none

/-- Split a `"you may <body0>"` clause into `(mayBody, maxTimes, parsedCost?)`. -/
private def parseMayUpToCost (cardName mayBody0 : String) : String × Nat × Option CostSpec :=
  let (mayBody, maxTimes) : String × Nat :=
    match splitLastUnquotedCI? mayBody0 " up to " with
    | some (a, b) =>
      match dropSuffixCI? b " times" with
      | some nStr => match parseNatWord? nStr with | some n => (a, n) | none => (mayBody0, 1)
      | none => (mayBody0, 1)
    | none => (mayBody0, 1)
  let hasNamedSelf := !cardName.isEmpty && (lower mayBody).contains ("named " ++ lower cardName)
  let costFullNorm := if hasNamedSelf then mayBody else replaceCardNameOutsideQuotes mayBody cardName "this permanent"
  let costStrippedNorm :=
    let mb := (dropPrefixCI? mayBody "pay ").getD mayBody
    if hasNamedSelf then mb else replaceCardNameOutsideQuotes mb cardName "this permanent"
  let parsedCost? :=
    if lower costFullNorm == "exile this permanent" then none
    else (parseCostSpec costFullNorm).orElse (fun _ => parseCostSpec costStrippedNorm)
  (mayBody, maxTimes, parsedCost?)

/-- Parse modal bullet (`•`) effects, including target-only bullet lists and
leading reflexive-trigger prefixes (`"you may pay {1} up to three times. When you do, choose ..."`). -/
private def tryParseModalEffect? (qp : QuotedAbilityParsers) (cleaned : String) (opts : EffectParseOpts)
    (recParse : String → EffectParseOpts → Option Effect) : Option Effect := Id.run do
  let parts := cleaned.splitOn "•" |>.map (·.trimAscii.copy) |>.filter (!·.isEmpty)
  match parts with
  | hdr :: modeTexts =>
    if modeTexts.isEmpty then return none
    let parseModalCore (modalHdr : String) (mOpts : EffectParseOpts) : Option Effect := Id.run do
      let hdrLow := lower modalHdr
      if hdrLow.contains "return those cards from your graveyard to your hand" &&
          modeTexts.all (fun m => (lower (cleanClause m)).startsWith "target ") then
        let some baseSpec := parseModalHeader? modalHdr | return none
        let mut modes : Array Effect := #[]
        for mTxt in modeTexts do
          let some mEff := recParse s!"Return {cleanClause mTxt} from your graveyard to your hand" mOpts | return none
          modes := modes.push mEff
        if !modes.isEmpty then
          return some { targets := .none, body := .chooseModes { baseSpec with modes } }
      let some baseSpec := parseModalHeader? modalHdr | return none
      let mut modes : Array Effect := #[]
      for mTxt in modeTexts do
        let mBody := (extractLeadingLabel mTxt).snd
        let some mEff := recParse mBody mOpts | return none
        modes := modes.push mEff
      return some { targets := .none, body := .chooseModes { baseSpec with modes } }
    if let some (prefRaw, modalHdr) := splitFirstUnquotedCI? hdr ". when you do, " then
      let some modalEff := parseModalCore modalHdr { opts with isTrigger := true } | return none
      let pref := cleanClause prefRaw
      let prefSl := LowerSlice.of pref
      if let some mayBody0 := prefSl.dropPrefixLow? "you may " then
        let (mayBody, maxTimes, parsedCost?) := parseMayUpToCost opts.cardName mayBody0
        if let some cost0 := parsedCost? then
          return some { targets := .none, body := .optional .you (some cost0) (mkReflexiveWhenYouDo modalEff) .noop maxTimes }
        let baseCtx : DiscourseCtx := {
          cardName := opts.cardName
          isTrigger := opts.isTrigger
          isSelfTrigger := opts.isSelfTrigger
          isSpell := opts.isSpell
        }
        if let some (actInstr, b1, ctx1) := parseSingleClause qp baseCtx mayBody then
          let (v1?, _) := if b1 then let (v, c) := ctx1.allocVar; (some v, c) else (none, ctx1)
          let combined := assembleBoundSteps #[(v1?, actInstr), (none, mkReflexiveWhenYouDo modalEff)]
          return some { targets := ctx1.toTargetSpec, body := .optional .you none combined .noop maxTimes }
      if let some prefEff := recParse pref opts then
        return some { targets := prefEff.targets, body := assembleBoundSteps #[(none, prefEff.body), (none, mkReflexiveWhenYouDo modalEff)] }
    return parseModalCore hdr opts
  | _ => return none

/-- Threaded loop state for `parseCompositionalEffect`. -/
private structure EffectLoopState where
  ctx : DiscourseCtx
  steps : Array (Option VarId × Instruction)
  idx : Nat

private def condHasCastPredFold : ExprFold Bool := {
  shortCircuit := id
  onCondition := fun c acc => acc || match c with | .castPred _ => true | _ => false
}

def condHasCastPred (c : Condition) : Bool :=
  condHasCastPredFold.foldCondition false c

private def applyInsteadStep (cond : Condition) (altBody : Instruction) (altTargets : TargetSpec)
    (steps : Array (Option VarId × Instruction)) (ctx : DiscourseCtx) :
    Array (Option VarId × Instruction) × DiscourseCtx :=
  let ctx' :=
    if ctx.slots.size == 1 && altTargets.slots.size == 1 &&
        ctx.slots[0]!.domain != altTargets.slots[0]!.domain then
      { ctx with slots := ctx.slots.set! 0 { ctx.slots[0]! with altDomainIf? := some (cond, altTargets.slots[0]!.domain) } }
    else ctx
  if steps.size > 1 && !condHasCastPred cond then
    let (v?, lastInstr) := steps[steps.size - 1]!
    (steps.set! (steps.size - 1) (v?, .ifCond cond altBody lastInstr), ctx')
  else
    (#[(none, .ifCond cond altBody (assembleBoundSteps steps))], ctx')

private def keepTypesOnAnimTransform : AstTransform := {
  onContinuousModPost := fun
    | .modifyTypes tm => .modifyTypes { tm with mode := if tm.mode == .set then .add else tm.mode }
    | m => m
  onActivatedAbility? := some
  onTriggeredAbility? := some
  onDelayedTriggerSpec? := some
}

def keepTypesOnAnim (m : ContinuousModification) : ContinuousModification :=
  keepTypesOnAnimTransform.mapContinuousModification m

/-- Multi-sentence idioms, library inspect/search sequences, multi-sentence
reflexive/delayed triggers, and `instead choose` target alt-domains (Sections 2a0–2e). -/
private def tryParseMultiSentenceIdiom? (qp : QuotedAbilityParsers) (opts : EffectParseOpts)
    (recParse : String → EffectParseOpts → Option Effect)
    (sents : Array String) (sent : String) (sl : LowerSlice) (st : EffectLoopState) :
    Option EffectLoopState := Id.run do
  let ctx := st.ctx
  let steps := st.steps
  let idx := st.idx
  let sLow := sl.low
  let cardName := opts.cardName

  -- 2a0. Standalone `"Exile <this spell>."` on instants/sorceries
  if opts.isSpell then
    let selfExileNorm := lower (replaceCardNameOutsideQuotes sent cardName "this spell")
    if selfExileNorm == "exile this spell" || selfExileNorm == "exile this card" ||
        selfExileNorm == "until end of turn, if this spell would leave the stack, exile it instead" then
      return some { st with steps := steps.push (none, .installEffect (.applyReplacement .untilEndOfTurn .exileOnLeaveStack)), idx := idx + 1 }

  -- 2a. Multi-sentence `Add <mana>. Spend this mana only ... / Until end of turn, you don't lose this mana...`
  if sl.startsWithLow "add " && idx + 1 < sents.size then
    let n1Low := lower sents[idx + 1]!
    if n1Low.startsWith "spend this mana only" || n1Low.contains "don't lose this mana as steps and phases end" then
      if let some mp := parseManaProductionSpec #[sents[idx]!, sents[idx + 1]!] cardName then
        return some { st with steps := steps.push (none, .player (.addMana .you mp)), idx := idx + 2 }

  -- 2a1. Multi-sentence Parley
  if sLow == "each player reveals the top card of their library, then draws a card" then
    let (vRev, ctx1) := ctx.allocVar
    return some {
      ctx := { ctx1 with lastPlayer? := some .eachPlayer }
      steps := steps.push (some vRev, .player (.reveal .eachPlayer (.topOfLibrary .eachPlayer (.const 1))))
                    |>.push (none, .player (.drawCards .eachPlayer (.const 1)))
      idx := idx + 1
    }
  if sLow == "each player reveals the top card of each player's library" && idx + 1 < sents.size &&
      lower (cleanClause sents[idx + 1]!) == "each player draws a card" then
    let (vRev, ctx1) := ctx.allocVar
    return some {
      ctx := { ctx1 with lastPlayer? := some .eachPlayer }
      steps := steps.push (some vRev, .player (.reveal .eachPlayer (.topOfLibrary .eachPlayer (.const 1))))
                    |>.push (none, .player (.drawCards .eachPlayer (.const 1)))
      idx := idx + 2
    }

  -- 2a2. `"Surveil <N>, then you may reveal the top card of your library."`
  if sl.startsWithLow "surveil " && sLow.contains ", then you may reveal the top card of your library" then
    if let some (survPart, revPart) := sl.splitFirstLow? ", then " then
      if let some (survI, _, ctx1) := parseSingleClause qp ctx survPart then
        if let some (revI, _, ctx2) := parseSingleClause qp ctx1 revPart then
          let (vRev, ctx3) := ctx2.allocVar
          return some { ctx := ctx3, steps := steps.push (none, survI) |>.push (some vRev, revI), idx := idx + 1 }

  -- 2a3. 2-sentence shared keywords (`Concerted Effort`)
  if idx + 1 < sents.size && (lower (cleanClause sents[idx + 1]!)).startsWith "the same is true for " then
    if let some (toStr, gainRest) := sl.splitFirstLow? " gain " then
      if let some (kwDurPart, ifPart) := splitFirstUnquotedCI? gainRest " if " then
        if let some (fromStr, _) := splitFirstUnquotedCI? ifPart " has " then
          let (kw0Str, dur?) := peelTrailingDuration kwDurPart (some ctx)
          if let some kw0 := KeywordTag.ofOracle? kw0Str then
            let listRest0 := (dropPrefixCI? (cleanClause sents[idx + 1]!) "the same is true for ").getD ""
            let listNorm := listRest0.replace ", and " ", " |>.replace " and " ", "
            let kwParts := listNorm.splitOn "," |>.map (·.trimAscii.copy) |>.filter (!·.isEmpty)
            let extraKws := kwParts.filterMap KeywordTag.ofOracle? |>.toArray
            if extraKws.size == kwParts.length && !extraKws.isEmpty then
              match parseObjWithCtx ctx toStr, parseNounPhrase fromStr with
              | some (toObjs, ctx1), some fromNp =>
                return some { ctx := ctx1, steps := steps.push (none, .permanent (.shareKeywords fromNp.filter toObjs (#[kw0] ++ extraKws) (dur?.getD .untilEndOfTurn))), idx := idx + 2 }
              | _, _ => pure ()

  -- 2a4. `Promise of Loyalty` (original 2-sentence & canonical 3-sentence forms)
  if sl.startsWithLow "each player puts " && sl.endsWithLow " on a creature they control and sacrifices the rest" && idx + 1 < sents.size then
    let s1Low := lower (cleanClause sents[idx + 1]!)
    if s1Low.startsWith "each of those creatures can't attack you or planeswalkers you control for as long as it has " then
      let ctrStr := (sl.dropPrefixLow? "each player puts ").bind (fun r => (splitFirstUnquotedCI? r " on a creature they control").map Prod.fst) |>.getD ""
      if let some (k, amt) := parseCounterSpec? ctrStr then
        let (vPl, ctx1) := ctx.allocLoopVar
        let (vCh, ctx2) := ctx1.allocLoopVar
        let plPool := ObjectExpr.inZones .battlefield (.all #[.hasType .creature, .controlledBy (.ofExpr (.stepPlayers vPl))])
        let ch : MoveChoiceSpec := { chooser := .player (.stepPlayers vPl), count := .exact (.const 1) }
        let putI := Instruction.permanent (.modifyCounters (.put k amt) plPool (some ch))
        let sacI := Instruction.moveZone (.diff plPool (.stepObjects vCh)) .graveyard .sacrifice {}
        let ruleI := Instruction.installEffect (.applyContinuous (.whileHasCounter (.stepObjects vCh) k) (.stepObjects vCh)
          (.applyRule (.combat (.cantAttackPlayer .anyObject .you (some (.all #[.hasType .planeswalker, .controlledBy .you]))))))
        return some { ctx := ctx2, steps := steps.push (none, .forEach (.eachPlayer .any) vPl (.bind vCh putI (.seq #[sacI, ruleI]))), idx := idx + 2 }
  if (sl.startsWithLow "for each player, put " || sl.startsWithLow "for each a player, put ") &&
      (sl.endsWithLow " on that player chooses one among creature that player controls" ||
       sl.endsWithLow " on that player chooses a among creature that player controls") && idx + 2 < sents.size then
    let s1Low := lower (cleanClause sents[idx + 1]!)
    let s2Low := lower (cleanClause sents[idx + 2]!)
    if s1Low.startsWith "sacrifice creature that player controls other than " &&
        (s2Low.contains " can't attack you or planeswalkers you control for as long as " ||
         s2Low.contains " can't attack you or planeswalker you control for as long as ") then
      let ctrStr := ((sl.dropPrefixLow? "for each player, put ").orElse fun _ =>
          sl.dropPrefixLow? "for each a player, put ").bind
        (fun r => (splitFirstUnquotedCI? r " on that player chooses").map Prod.fst) |>.getD ""
      if let some (k, amt) := parseCounterSpec? ctrStr then
        let (vPl, ctx1) := ctx.allocLoopVar
        let (vCh, ctx2) := ctx1.allocLoopVar
        let plPool := ObjectExpr.inZones .battlefield (.all #[.hasType .creature, .controlledBy (.ofExpr (.stepPlayers vPl))])
        let ch : MoveChoiceSpec := { chooser := .player (.stepPlayers vPl), count := .exact (.const 1) }
        let putI := Instruction.permanent (.modifyCounters (.put k amt) plPool (some ch))
        let sacI := Instruction.moveZone (.diff plPool (.stepObjects vCh)) .graveyard .sacrifice {}
        let ruleI := Instruction.installEffect (.applyContinuous (.whileHasCounter (.stepObjects vCh) k) (.stepObjects vCh)
          (.applyRule (.combat (.cantAttackPlayer .anyObject .you (some (.all #[.hasType .planeswalker, .controlledBy .you]))))))
        return some { ctx := ctx2, steps := steps.push (none, .forEach (.eachPlayer .any) vPl (.bind vCh putI (.seq #[sacI, ruleI]))), idx := idx + 3 }

  -- 2a5. 4-sentence `Cmdr. Troi, Outgoing Empath`
  if (sLow.contains " may cast a spell from their hand without paying its mana cost" ||
      (sLow.contains " may cast up to 1 of card in " && sLow.contains " hand now without paying their mana costs")) &&
      idx + 3 < sents.size then
    let s1 := lower (cleanClause sents[idx + 1]!)
    let s2 := lower (cleanClause sents[idx + 2]!)
    let s3 := cleanClause sents[idx + 3]!
    if (s1 == "if they do, you copy that spell" || s1 == "if they do, copy that spell" || s1 == "if you do, copy those cards") &&
        s2 == "you may choose new targets for the copy" then
      let onNoStr? := (dropPrefixCI? s3 "if they don't, ").orElse (fun _ => dropPrefixCI? s3 "otherwise, ")
      if let some onNoStr := onNoStr? then
        if let some (playObj, gpp, ctx1) := parseGrantPlayPermClause? ctx sent then
          let (vCast, ctx2) := ctx1.allocVar
          if let some (onNoI, _, ctx3) := parseSingleClause qp ctx2 onNoStr then
            return some {
              ctx := ctx3
              steps := steps.push (some vCast, .stack (.mayCastOrPlay playObj gpp))
                            |>.push (none, .ifCond (.stepSucceeded vCast) (.stack (.copyStackObject (.stepObjects vCast) (.const 1) true)) onNoI)
              idx := idx + 4
            }

  -- 2a6. 2-sentence `T'Pring, Never Parted`
  if sLow == "you may have the chosen creatures fight each other" && ctx.slots.size >= 2 && idx + 1 < sents.size then
    let s1 := cleanClause sents[idx + 1]!
    if let some afterDie := dropPrefixCI? s1 "whenever a creature that fought this way dies this turn, " then
      if let some (dieBody, _, _) := parseSingleClause qp ctx afterDie then
        let (vFight, ctx1) := ctx.allocVar
        let dt : DelayedTriggerSpec := {
          pattern := .permanentDies (.all #[.hasType .creature, .sameAs (.stepVar vFight)])
          duration := .untilEndOfTurn
          oneShot := false
          effect := { targets := .none, body := dieBody }
        }
        return some {
          ctx := ctx1
          steps := steps.push (none, .optional .you none (.bind vFight (.damage (.fight (.target 0) (.target 1) false)) (.installEffect (.createDelayedTrigger dt))) .noop)
          idx := idx + 2
        }

  -- 2b. Multi-sentence `InspectLibrarySpec` (also allowing leading `"Then "`)
  let inspRes? :=
    (parseInspectLibrarySeq? ctx sents idx).orElse fun _ =>
      match sl.dropPrefixLow? "then " with
      | some rest => Id.run do
        let mut fakeSents : Array String := #[rest]
        for k in [idx + 1 : sents.size] do
          fakeSents := fakeSents.push sents[k]!
        return parseInspectLibrarySeq? ctx fakeSents 0
      | none => none
  if let some (instr, consumed, ctx1) := inspRes? then
    let (v, ctx2) := ctx1.allocVar
    let revPred? : Option ObjectPred :=
      match instr with
      | .player (.inspectLibrary { source := .revealUntil _ pred _ _, action := .none, .. }) => some pred
      | _ => none
    return some { ctx := { ctx2 with lastRevealUntilPred? := revPred? }, steps := steps.push (some v, instr), idx := idx + consumed }

  -- 2c. Multi-sentence `SearchLibrarySpec`
  if let some (searchHead, followTail) := sl.splitFirstLow? ", shuffle, then " then
    if let some (sInstr, _, ctx1) := parseSearchLibrarySeq? ctx #[searchHead ++ ", then shuffle"] 0 then
      let (v, ctx2) := ctx1.allocVar
      if let some (fInstr, fb, ctx3) := parseSingleClause qp ctx2 followTail then
        let (vf?, ctx4) := if fb then let (vf, c) := ctx3.allocVar; (some vf, c) else (none, ctx3)
        return some { ctx := ctx4, steps := steps.push (some v, sInstr) |>.push (vf?, fInstr), idx := idx + 1 }
  if let some (instr, consumed, ctx1) := parseSearchLibrarySeq? ctx sents idx then
    let (v, ctx2) := ctx1.allocVar
    return some { ctx := ctx2, steps := steps.push (some v, instr), idx := idx + consumed }
  if let some maySearch := sl.dropPrefixLow? "you may search " then
    let mut fakeSents : Array String := #["search " ++ maySearch]
    for k in [idx + 1 : sents.size] do
      fakeSents := fakeSents.push sents[k]!
    if let some (instr, consumed, ctx1) := parseSearchLibrarySeq? ctx fakeSents 0 then
      let (v, ctx2) := ctx1.allocVar
      return some { ctx := ctx2, steps := steps.push (some v, .optional .you none instr .noop), idx := idx + consumed }
  if let some (whoStr, maySearch) := sl.splitFirstLow? " may search " then
    if lower whoStr != "you" then
      if let some (who, ctx0) := parsePlayerWithCtx ctx whoStr then
        let mut fakeSents : Array String := #["search " ++ maySearch]
        for k in [idx + 1 : sents.size] do
          fakeSents := fakeSents.push sents[k]!
        if let some (instr0, consumed, ctx1) := parseSearchLibrarySeq? { ctx0 with lastPlayer? := some who } fakeSents 0 then
          let instr :=
            match instr0 with
            | .player (.searchLibrary spec) =>
              let zones' := if spec.zones.owner == .ofPlayer who then spec.zones else .libraryOf who
              let dest' := match spec.dest with | .battlefield .controller => .battlefield (.player who) | d => d
              .player (.searchLibrary { spec with searcher := who, zones := zones', dest := dest' })
            | other => other
          let (v, ctx2) := ctx1.allocVar
          return some { ctx := ctx2, steps := steps.push (some v, .optional who none instr .noop), idx := idx + consumed }

  -- 2c1. `", then reveal/exile cards ..."` / `", then look at ..."`
  if sLow.contains ", then reveal cards from the top of " ||
      sLow.contains ", then exile cards from the top of " ||
      sLow.contains ", then look at the top " then
    if let some (lhsS, rhsS) := sl.splitFirstLow? ", then " then
      if let some (i1, b1, ctx1) := parseSingleClause qp ctx lhsS then
        let (v1?, ctxMid) := if b1 then let (v, c) := ctx1.allocVar; (some v, c) else (none, ctx1)
        let mut fakeSents : Array String := #[rhsS]
        for k in [idx + 1 : sents.size] do
          fakeSents := fakeSents.push sents[k]!
        if let some (inspI, consumed, ctx2) := parseInspectLibrarySeq? ctxMid fakeSents 0 then
          let (v2, ctx3) := ctx2.allocVar
          let revPred? : Option ObjectPred :=
            match inspI with
            | .player (.inspectLibrary { source := .revealUntil _ pred _ _, action := .none, .. }) => some pred
            | _ => none
          return some { ctx := { ctx3 with lastRevealUntilPred? := revPred? }, steps := steps.push (v1?, i1) |>.push (some v2, inspI), idx := idx + consumed }

  -- 2c2. 3-sentence `Cloak and Dagger`
  if sLow == "choose target opponent and up to one target creature they control" && idx + 2 < sents.size then
    let s1 := lower (cleanClause sents[idx + 1]!)
    let s2 := lower (cleanClause sents[idx + 2]!)
    if s1 == "they reveal their hand" && s2.startsWith "you may exile a nonland card from their hand or the chosen creature until " then
      let (_, ctx1) := ctx.pushTargetSlot { domain := .player .opponent, count := .exact 1 }
      let (_, ctx2) := ctx1.pushTargetSlot {
        domain := .object .battlefield (.all #[
          .hasType .creature,
          .controlledBy { relation := .opponent, pred := .matchesExpr (.target 0) }
        ])
        count := .upTo 1
      }
      let nonlandPred : ObjectPred :=
        (parseNounPhrase "nonland card").map (·.filter.pred) |>.getD (.not (.hasType .land))
      let ch : MoveChoiceSpec := { chooser := .controller, count := .exact (.const 1) }
      let pool : ObjectExpr := .union #[.inZones (.handOf (.target 0)) nonlandPred, .target 1]
      return some {
        ctx := { ctx2 with lastPlayer? := some (.target 0) }
        steps := steps.push (none, .player (.reveal (.target 0) (.inZones (.handOf (.target 0)) .anyObject)))
                      |>.push (none, .optional .you none
                        (.moveZone pool .exile .exile { choice? := some ch, exileUntilSourceLeaves := true })
                        .noop)
        idx := idx + 3
      }

  -- 2c3. 2-sentence keyword-counter copying (`Super-Adaptoid`)
  if sLow.contains "has haste and " && idx + 1 < sents.size && (lower (cleanClause sents[idx + 1]!)).startsWith "do the same for " then
    let srcObj := ctx.lastSubject?.getD (.target (ctx.lastTargetSlot?.getD 0))
    return some { st with steps := steps.push (none, .permanent (.modifyCounters (.copyMissingKeywords srcObj) .this)), idx := idx + 2 }

  -- 2c4. 2-sentence `"Choose a counter on <obj>. Put another counter of that kind on it."`
  if let some objRaw := sl.dropPrefixLow? "choose a counter on " then
    if idx + 1 < sents.size && lower (cleanClause sents[idx + 1]!) == "put another counter of that kind on it" then
      if let some (obj, ctx1) := parseObjWithCtx ctx objRaw then
        return some { ctx := { ctx1 with lastSubject? := some obj }, steps := steps.push (none, .permanent (.modifyCounters .putAnotherOfChosen obj)), idx := idx + 2 }

  -- 2c5. 2-sentence `Salt Vampire`
  if let some chooseRaw := sl.dropPrefixLow? "you may choose " then
    if let some cardRaw := dropSuffixCI? chooseRaw " from it" then
      if idx + 1 < sents.size then
        if lower (cleanClause sents[idx + 1]!) == "if you do, that player exiles that card, then draws a card" then
          if let some who := ctx.lastPlayer? then
            let whatClean := ((dropPrefixCI? cardRaw "a ").orElse fun _ => dropPrefixCI? cardRaw "an ") |>.getD cardRaw
            let pred : ObjectPred :=
              if lower whatClean == "card" then .anyObject
              else (parseNounPhrase whatClean).map (·.filter.pred) |>.getD .anyObject
            let ch : MoveChoiceSpec := { chooser := .controller, count := .exact (.const 1) }
            let (vEx, ctx1) := ctx.allocVar
            let body := Instruction.bind vEx
              (.moveZone (.inZones (.handOf who) pred) .exile .exile { choice? := some ch })
              (.ifCond (.stepSucceeded vEx) (.player (.drawCards who (.const 1))) .noop)
            return some { ctx := ctx1, steps := steps.push (none, .optional .you none body .noop), idx := idx + 2 }

  -- 2c6. 4-sentence `Vulcan Mind-Meld`
  if sLow == "target opponent looks at the top card of your library, then exiles it face down" && idx + 3 < sents.size then
    let s1 := lower (cleanClause sents[idx + 1]!)
    let s2 := lower (cleanClause sents[idx + 2]!)
    let s3 := lower (cleanClause sents[idx + 3]!)
    if s1.startsWith "you look at the top " && s1.endsWith " of their library, then exile them face down" &&
        s2.startsWith "for each card exiled this way, the player who exiled it may play it for as long as it remains exiled" &&
        s3.startsWith "mana of any type can be spent" then
      let nStr0 := (dropPrefixCI? s1 "you look at the top ").getD "two"
      let nStr := (splitFirstUnquotedCI? nStr0 " cards").map Prod.fst |>.getD "two"
      let n : Nat := (parseNatWord? nStr).getD 2
      let (slotIdx, ctx1) := ctx.pushTargetSlot { domain := .player .opponent }
      let opp : PlayerExpr := .target slotIdx
      let gp1 : GrantPlayPermSpec := {
        duration := .whileInZone .this .exile, landsAllowed := true, anyManaColor := true, beneficiary? := some opp
      }
      let gp2 : GrantPlayPermSpec := {
        duration := .whileInZone .this .exile, landsAllowed := true, anyManaColor := true
      }
      let (v1, ctx2) := ctx1.allocVar
      let (v2, ctx3) := ctx2.allocVar
      return some {
        ctx := { ctx3 with lastPlayer? := some opp }
        steps := steps.push (some v1, .moveZone (.topOfLibrary .you (.const 1)) .exile .exile { enterFaceDown := true, grantPlayPerm? := some gp1 })
                      |>.push (some v2, .moveZone (.topOfLibrary opp (.const (Int.ofNat n))) .exile .exile { enterFaceDown := true, grantPlayPerm? := some gp2 })
        idx := idx + 4
      }

  -- 2c7. 3-sentence `Ensign Pavel Chekov`
  if let some exTail := sl.dropPrefixLow? "each opponent exiles the top x cards of their library, where x is " then
    if idx + 2 < sents.size then
      let s1 := cleanClause sents[idx + 1]!
      let s2 := lower (cleanClause sents[idx + 2]!)
      if let some choosePart := dropPrefixCI? s1 "for each opponent, choose " then
        if (lower choosePart).contains " exiled this way" &&
            s2.startsWith "you may play the chosen cards for as long as they remain exiled" then
          if let some valX := parseValueWithCtx ctx exTail then
            let predPart0 := (splitFirstUnquotedCI? choosePart " that player owns").map Prod.fst |>.getD choosePart
            let predClean := ((dropPrefixCI? predPart0 "a ").orElse fun _ => dropPrefixCI? predPart0 "an ") |>.getD predPart0
            let predCore := (dropSuffixCI? predClean " card").getD predClean
            let filtPred? : Option ObjectPred :=
              if lower predCore == "card" then none
              else (parseNounPhrase predCore).map (·.filter.pred)
            let (vLoop, ctx1) := ctx.allocLoopVar
            let gp : GrantPlayPermSpec := {
              duration := .whileInZone .this .exile
              landsAllowed := true
              maxCasts? := some 1
              filter? := filtPred?
            }
            return some {
              ctx := ctx1
              steps := steps.push (none, .forEach (.eachPlayer .opponent) vLoop
                (.moveZone (.topOfLibrary (.stepPlayers vLoop) valX) .exile .exile { grantPlayPerm? := some gp }))
              idx := idx + 3
            }

  -- 2d. 3-sentence `"<opponent> reveals ... You choose <card> ... <who> discards/exiles that card."`
  if (sl.endsWithLow " reveals their hand" || sLow.contains " reveals a number of cards from their hand equal to ") && idx + 2 < sents.size then
    let s1 := cleanClause sents[idx + 1]!
    let s2 := lower (cleanClause sents[idx + 2]!)
    let isDiscard := s2.contains "discards that card" || s2.contains "discard that card"
    let isExile := s2.contains "exile that card" || s2.contains "exiles that card"
    if (lower s1).startsWith "you choose " && (isDiscard || isExile) then
      if let some (whoStr, eqStr) := sl.splitFirstLow? " reveals a number of cards from their hand equal to " then
        if let some (who, ctx1) := parsePlayerWithCtx ctx whoStr then
          if let some cnt := parseValueWithCtx ctx1 eqStr then
            let (vRev, ctx2) := ctx1.allocVar
            let revealStep : Instruction :=
              .player (.reveal who (.inZones (.handOf who) .anyObject) (some (.exact cnt)))
            let (dest, verb) := if isExile then (DestZoneSpec.exile, ZoneVerb.exile) else (DestZoneSpec.graveyard, ZoneVerb.discard)
            let ch : MoveChoiceSpec := { chooser := .player .you, count := .exact (.const 1) }
            let moveStep : Instruction :=
              .moveZone (.stepObjects vRev) dest verb { choice? := some ch }
            return some { ctx := ctx2, steps := steps.push (none, .bind vRev revealStep moveStep), idx := idx + 3 }
      let whoStr := (sl.dropSuffixLow? " reveals their hand").getD ""
      if let some (who, ctx1) := parsePlayerWithCtx ctx whoStr then
        let whatRaw := ((dropPrefixCI? s1 "you choose ").bind fun r =>
          (dropSuffixCI? r " from it").orElse fun _ => some r) |>.getD "a card"
        let whatClean := ((dropPrefixCI? whatRaw "a ").orElse fun _ => dropPrefixCI? whatRaw "an ") |>.getD whatRaw
        let whatCore := (dropSuffixCI? whatClean " card").getD whatClean
        let pred : ObjectPred :=
          if whatCore.isEmpty || lower whatCore == "card" then .anyObject
          else (parseNounPhrase (whatCore ++ " card")).map (·.filter.pred) |>.getD .anyObject
        let ch : MoveChoiceSpec := { chooser := .player .you, count := .exact (.const 1), revealFirst := true }
        let (dest, verb) := if isExile then (DestZoneSpec.exile, ZoneVerb.exile) else (DestZoneSpec.graveyard, ZoneVerb.discard)
        return some { ctx := ctx1, steps := steps.push (none, .moveZone (.inZones (.handOf who) pred) dest verb { choice? := some ch }), idx := idx + 3 }

  -- 2d2. Multi-sentence reflexive trigger
  let reflPrefix? : Option (Option ObjectPred × String) :=
    if let some r := sl.dropPrefixLow? "when one or more cards are milled this way, " then some (none, r)
    else if let some r := sl.dropPrefixLow? "when you do, " then
      if idx + 1 < sents.size then some (none, r) else none
    else if let some afterWhen := sl.dropPrefixLow? "when " then
      if let some (evPart, bodyPart) := splitFirstUnquotedCI? afterWhen " this way, " then
        let filt? : Option ObjectPred :=
          let dRest? :=
            (dropPrefixCI? evPart "you discard one or more ").orElse fun _ =>
            (dropPrefixCI? evPart "you discard a ").orElse fun _ =>
            dropPrefixCI? evPart "you discard an "
          dRest?.bind fun dRest =>
            (parseNounPhrase dRest).map fun np =>
              match np.filter.pred with
              | .isKind .card => .anyObject
              | .all ps =>
                let kept := ps.filter (· != .isKind .card)
                match kept.toList with | [] => .anyObject | [p] => p | _ => .all kept
              | other => other
        let filtClean? := match filt? with | some .anyObject => none | other => other
        some (filtClean?, bodyPart)
      else none
    else none
  if let some (filt?, reflStart) := reflPrefix? then
    let mut reflSents : Array String := #[reflStart]
    for k in [idx + 1 : sents.size] do
      reflSents := reflSents.push (cleanClause sents[k]!)
    let reflJoined := String.intercalate ". " reflSents.toList
    if let some reflEff := recParse reflJoined { cardName, isTrigger := true, initNextVarIdx := ctx.nextVarIdx } then
      let v := ctx.lastActionVar?.getD ⟨0⟩
      let cond : Condition :=
        match filt? with
        | some fp => .exists (.filter (.stepObjects v) fp)
        | none => .stepSucceeded v
      return some { st with steps := steps.push (none, .ifCond cond (mkReflexiveWhenYouDo reflEff) .noop), idx := sents.size }

  -- 2d3. Multi-sentence delayed trigger
  if sl.startsWithLow "until end of turn, at the beginning of " ||
      sl.startsWithLow "at the beginning of the next combat this turn, " ||
      (sl.startsWithLow "at the beginning of the next end step, " &&
        (sLow.contains "reveal cards " || sLow.contains "look at " || idx + 1 < sents.size)) then
    let trigStr := (sl.dropPrefixLow? "until end of turn, ").getD sent
    let hdrs := parseTriggerClauses trigStr cardName
    if let some hdr := hdrs[0]? then
      let mut bodySents : Array String := #[hdr.effectText]
      for k in [idx + 1 : sents.size] do
        bodySents := bodySents.push (cleanClause sents[k]!)
      let bodyJoined := String.intercalate ". " bodySents.toList
      if let some bodyEff := recParse bodyJoined {
        cardName, isTrigger := true, initLastActionVar? := ctx.lastActionVar?,
        initLastSubject? := ctx.lastSubject?, initNextVarIdx := ctx.nextVarIdx
      } then
        let isOneShot := sl.startsWithLow "at the beginning of the next " || sl.startsWithLow "when you next "
        return some {
          st with
          steps := steps.push (none, .installEffect (.createDelayedTrigger {
            pattern := hdr.pattern
            grouping := hdr.grouping
            duration := .untilEndOfTurn
            oneShot := isOneShot
            interveningIf? := hdr.interveningIf?
            effect := bodyEff
          }))
          idx := sents.size
        }

  -- 2d4. Multi-sentence `"For each a player / an opponent, <s1>. <s2>"`
  if let some forRest := sl.dropPrefixLow? "for each " then
    if idx + 1 < sents.size then
      let nxt := cleanClause sents[idx + 1]!
      let nxtLow := lower nxt
      if nxtLow.startsWith "if that player does, " || nxtLow.startsWith "if the number of those objects " then
        if let some (iterStr0, bodyStart) := splitFirstUnquotedCI? forRest ", " then
          let iterStr := ((dropPrefixCI? iterStr0 "a ").orElse fun _ => dropPrefixCI? iterStr0 "an ") |>.getD iterStr0
          if let some pf := (parsePlayerFilter? iterStr0).orElse (fun _ => parsePlayerFilter? iterStr) then
            let (v, ctx1) := ctx.allocVar
            let subJoined := bodyStart ++ ". " ++ nxt
            if let some subEff := recParse subJoined {
              cardName, isTrigger := opts.isTrigger, initLastPlayer? := some (.stepPlayers v)
            } then
              return some { ctx := ctx1, steps := steps.push (none, .forEach (.eachPlayer pf) v subEff.body), idx := idx + 2 }

  -- 2d4b. `"Each opponent discards <N> cards. For each opponent who didn't discard <M> <pred> cards this way, <follow>."`
  if let some discRest := sl.dropPrefixLow? "each opponent discards " then
    if idx + 1 < sents.size then
      let nxt := cleanClause sents[idx + 1]!
      if let some afterWho := dropPrefixCI? nxt "for each opponent who didn't discard " then
        if let some (reqStr, followStr) := splitFirstUnquotedCI? afterWho " this way, " then
          let nStr := ((dropSuffixCI? discRest " cards").orElse fun _ => dropSuffixCI? discRest " card") |>.getD discRest
          if let some n := parseNatWord? nStr then
            let ws := splitWordsRaw reqStr
            if ws.size >= 2 then
              if let some m := parseNatWord? ws[0]! then
                let predRaw := String.intercalate " " (ws.extract 1 ws.size).toList
                let predCore := ((dropSuffixCI? predRaw " cards").orElse fun _ => dropSuffixCI? predRaw " card") |>.getD predRaw
                let filtPred : ObjectPred :=
                  if lower predCore == "nonland" then .not (.hasType .land)
                  else (parseNounPhrase ("a " ++ predCore)).map (·.filter.pred) |>.getD .anyObject
                if let some (followInstr, _, ctx1) := parseSingleClause qp ctx followStr then
                  let (vLoop, ctx2) := ctx1.allocLoopVar
                  let (vDisc, ctx3) := ctx2.allocLoopVar
                  let body := Instruction.bind vDisc (Instruction.discardFixed n (.stepPlayers vLoop))
                    (.ifCond (.cmp .lt (.aggregate .count .one (.filter (.stepObjects vDisc) filtPred)) (.const m)) followInstr .noop)
                  return some { ctx := ctx3, steps := steps.push (none, .forEach (.eachPlayer .opponent) vLoop body), idx := idx + 2 }

  -- 2e. `"If <castPred>, instead choose <altTarget>."`
  if let some ifRest := sl.dropPrefixLow? "if " then
    if let some (condStr, insteadRest) := splitFirstUnquotedCI? ifRest ", instead choose " then
      if let some cond := parseInstrCondition? condStr cardName (some ctx) then
        if let some altSlot := parseTargetSlot insteadRest then
          if !ctx.slots.isEmpty then
            let lastI := ctx.slots.size - 1
            return some {
              st with
              ctx := { ctx with slots := ctx.slots.set! lastI { ctx.slots[lastI]! with altDomainIf? := some (cond, altSlot.domain) } }
              idx := idx + 1
            }

  return none

/-- Multi-sentence replacement / bonus (`instead`, `also`) combinators (Section 2f). -/
private def tryParseInsteadOrBonus? (qp : QuotedAbilityParsers) (opts : EffectParseOpts)
    (recParse : String → EffectParseOpts → Option Effect)
    (sents : Array String) (sl : LowerSlice) (st : EffectLoopState) :
    Option EffectLoopState := Id.run do
  let steps := st.steps
  if steps.isEmpty then return none
  let ctx := st.ctx
  let idx := st.idx
  let cardName := opts.cardName

  -- Form 0: `"If <cond>, instead create N of those tokens that are tapped and attacking"`
  if let some ifRest := sl.dropPrefixLow? "if " then
    if let some (condStr, insteadRest) := splitFirstUnquotedCI? ifRest ", instead create " then
      let iLow := lower insteadRest
      if iLow.contains "of those tokens" && iLow.contains "attacking" then
        if let some cond := parseInstrCondition? condStr cardName (some { ctx with lastActionVar? := none }) then
          let (v?, prev) := steps[steps.size - 1]!
          match prev with
          | .create (.tokens w c sp m) =>
            let alt := Instruction.create (.tokens w c sp { m with tapped := true, attacking := true })
            return some { st with steps := steps.set! (steps.size - 1) (v?, .ifCond cond alt prev), idx := idx + 1 }
          | _ => pure ()

  -- Form 1: `"<alt> instead if <cond>"`
  if let some (altPart, condPart) := sl.splitFirstLow? " instead if " then
    if let some cond := parseInstrCondition? condPart cardName (some ctx) then
      let altRes? : Option (Instruction × TargetSpec) :=
        if !(lower altPart).contains "target " then
          (parseSingleClause qp { ctx with lastActionVar? := none } altPart).map fun (i, _, _) => (i, .none)
        else
          (recParse altPart { cardName, isTrigger := opts.isTrigger }).map fun e => (e.body, e.targets)
      if let some (altBody, altTargets) := altRes? then
        let (steps', ctx') := applyInsteadStep cond altBody altTargets steps ctx
        return some { ctx := ctx', steps := steps', idx := idx + 1 }

  -- Form 2: `"If <cond>, [also | <subj> also] <bonus>"`
  if let some ifRest := sl.dropPrefixLow? "if " then
    if let some (condStr, bonusRaw) := splitFirstUnquotedCI? ifRest ", " then
      let cleanedBonus? : Option String :=
        if let some r := dropPrefixCI? bonusRaw "also " then some r
        else if bonusRaw.contains " also " then some (bonusRaw.replace " also " " ")
        else none
      if let some bonusStr := cleanedBonus? then
        if let some cond := parseInstrCondition? condStr cardName (some ctx) then
          if let some (bonusInstr, bBonus, ctx1) := parseSingleClause qp ctx bonusStr then
            let (v?, ctx2) := if bBonus then let (v, c) := ctx1.allocVar; (some v, c) else (none, ctx1)
            return some { ctx := ctx2, steps := steps.push (v?, .ifCond cond bonusInstr .noop), idx := idx + 1 }

  -- Form 3: `"If <cond>, instead <alt>"`
  if let some ifRest := sl.dropPrefixLow? "if " then
    if let some (condStr, insteadBody) := splitFirstUnquotedCI? ifRest ", instead " then
      if let some cond := parseInstrCondition? condStr cardName (some ctx) then
        let altRes? : Option (Instruction × TargetSpec) :=
          if !(lower insteadBody).contains "target " then
            (parseSingleClause qp { ctx with lastActionVar? := none } insteadBody).map fun (i, _, _) => (i, .none)
          else
            (recParse insteadBody { cardName, isTrigger := opts.isTrigger }).map fun e => (e.body, e.targets)
        if let some (altBody, altTargets) := altRes? then
          let (steps', ctx') := applyInsteadStep cond altBody altTargets steps ctx
          return some { ctx := ctx', steps := steps', idx := idx + 1 }

  -- Form 4: `"If <cond>, <s1>. <s2>... instead."`
  if let some ifRest := sl.dropPrefixLow? "if " then
    let mut insteadIdx? : Option Nat := none
    for k in [idx : sents.size] do
      if (lower (cleanClause sents[k]!)).endsWith " instead" then
        insteadIdx? := some k
        break
    if let some endK := insteadIdx? then
      if let some (condStr, firstThen) := splitFirstUnquotedCI? ifRest ", " then
        if let some cond := parseInstrCondition? condStr cardName (some ctx) then
          let mut thenSents : Array String := #[]
          if endK == idx then
            thenSents := #[(dropSuffixCI? firstThen " instead").getD firstThen]
          else
            thenSents := thenSents.push firstThen
            for k in [idx + 1 : endK] do
              thenSents := thenSents.push (cleanClause sents[k]!)
            let lastRaw := cleanClause sents[endK]!
            thenSents := thenSents.push ((dropSuffixCI? lastRaw " instead").getD lastRaw)
          let thenJoined := String.intercalate ". " thenSents.toList
          let thoseTokensAlt? : Option (Instruction × TargetSpec) :=
            if thenSents.size == 1 then
              match dropPrefixCI? thenJoined "create ", steps[steps.size - 1]!.2 with
              | some cRest, .create (.tokens w _ sp mods) =>
                match dropSuffixCI? cRest " of those tokens" with
                | some nStr => (parseCountVal? nStr).map fun nv => (.create (.tokens w nv sp mods), .none)
                | none => none
              | _, _ => none
            else none
          let altBodyAndTargets? : Option (Instruction × TargetSpec) :=
            thoseTokensAlt?.orElse fun _ =>
              if thenSents.size == 1 && !(lower thenJoined).contains "target " then
                (parseSingleClause qp { ctx with lastActionVar? := none } thenJoined).map fun (i, _, _) => (i, .none)
              else
                (recParse thenJoined { cardName, isTrigger := opts.isTrigger }).map fun e => (e.body, e.targets)
          if let some (altBody, altTargets) := altBodyAndTargets? then
            let (steps', ctx') := applyInsteadStep cond altBody altTargets steps ctx
            return some { ctx := ctx', steps := steps', idx := endK + 1 }

  return none

/-- Multi-sentence optional & reflexive pairs (`[Then ]You may ... If/When you do, ...`,
`[Then ]<who> may ... If <who> does/doesn't, ...`) (Section 2g). -/
private def tryParseOptionalPair? (qp : QuotedAbilityParsers) (opts : EffectParseOpts)
    (recParse : String → EffectParseOpts → Option Effect)
    (sents : Array String) (sent : String) (sl : LowerSlice) (st : EffectLoopState) :
    Option EffectLoopState := Id.run do
  let idx := st.idx
  if idx + 1 >= sents.size then return none
  let ctx := st.ctx
  let steps := st.steps
  let cardName := opts.cardName
  let sentNoThenMay := (sl.dropPrefixLow? "then ").getD sent
  let smSl := LowerSlice.of sentNoThenMay
  let nxt := cleanClause sents[idx + 1]!
  let nxtSl := LowerSlice.of nxt

  if let some mayBody0 := smSl.dropPrefixLow? "you may " then
    let (mayBody, maxTimes, parsedCost?) := parseMayUpToCost cardName mayBody0
    if let some followStr := nxtSl.dropPrefixLow? "if you do, " then
      let mut onNo : Instruction := .noop
      let mut extraConsumed : Nat := 0
      let fLow := lower followStr
      let refsStepAction := fLow.contains "discarded this way" || fLow.contains "one of those objects"
      if !refsStepAction then
        if let some cost0 := parsedCost? then
          let hasSac := cost0.items.any fun | .sacrifice .. => true | _ => false
          let (vSac?, ctxForYes) :=
            if hasSac then
              let (v, c) := ctx.allocVar
              (some v, c)
            else (none, ctx)
          if let some (onYes, bYes, ctx1) := parseSingleClause qp ctxForYes followStr then
            let (cost, ctxBase) :=
              match vSac? with
              | some v =>
                if instrMentionsVar v onYes then ({ cost0 with bindVar? := some v }, ctx1)
                else (cost0, { ctx1 with lastActionVar? := ctx.lastActionVar? })
              | none => (cost0, ctx1)
            let mut ctxNext := ctxBase
            if idx + 2 < sents.size then
              let s2 := cleanClause sents[idx + 2]!
              if let some elseStr := (dropPrefixCI? s2 "otherwise, ").orElse (fun _ => dropPrefixCI? s2 "if you don't, ") then
                if let some (eInstr, _, ctx2) := parseSingleClause qp ctxBase elseStr then
                  onNo := eInstr; ctxNext := ctx2; extraConsumed := 1
            let (v?, ctxA) := if bYes then let (v, c) := ctxNext.allocVar; (some v, c) else (none, ctxNext)
            return some { ctx := ctxA, steps := steps.push (v?, .optional .you (some cost) onYes onNo maxTimes), idx := idx + 2 + extraConsumed }
      if let some (actInstr, b1, ctx1) := parseSingleClause qp ctx mayBody then
        let (v1?, ctxMid) := if b1 || refsStepAction then let (v, c) := ctx1.allocVar; (some v, c) else (none, ctx1)
        if let some (onYes, _, ctx2) := parseSingleClause qp ctxMid followStr then
          let combined := assembleBoundSteps #[(v1?, actInstr), (none, onYes)]
          return some { ctx := ctx2, steps := steps.push (none, .optional .you none combined .noop maxTimes), idx := idx + 2 }
    else if let some reflStr := nxtSl.dropPrefixLow? "when you do, " then
      let reflFull :=
        if idx + 2 < sents.size &&
            ((lower (cleanClause sents[idx + 2]!)).startsWith "if excess damage " ||
             (lower (cleanClause sents[idx + 2]!)).startsWith "if the excess damage ") then
          reflStr ++ ". " ++ cleanClause sents[idx + 2]!
        else reflStr
      let extraR := if reflFull != reflStr then 1 else 0
      if let some cost0 := parsedCost? then
        if let some reflEff := recParse reflFull { cardName, isTrigger := true, initNextVarIdx := ctx.nextVarIdx } then
          let (cost, reflInstr) : CostSpec × Instruction :=
            let isBolgSacRefl : Bool :=
              match reflEff.body with
              | .bind _ (.damage (.deal _ _ (.objectStat .power .triggerSubject) _)) _ => true
              | _ => false
            match cost0.items.toList with
            | [.sacrifice _ (.filter pred)] =>
              if isBolgSacRefl then
                ({ cost0 with bindVar? := some ⟨0⟩ },
                  .queueReflexiveTrigger { word := .when, pattern := .sacrifice .you pred, effect := reflEff })
              else
                (cost0, mkReflexiveWhenYouDo reflEff)
            | _ => (cost0, mkReflexiveWhenYouDo reflEff)
          return some { st with steps := steps.push (none, .optional .you (some cost) reflInstr .noop maxTimes), idx := idx + 2 + extraR }
      if let some (actInstr, b1, ctx1) := parseSingleClause qp ctx mayBody then
        let (v1?, ctx2) := if b1 then let (v, c) := ctx1.allocVar; (some v, c) else (none, ctx1)
        if let some reflEff := recParse reflFull { cardName, isTrigger := true, initNextVarIdx := ctx2.nextVarIdx } then
          let combined := assembleBoundSteps #[(v1?, actInstr), (none, mkReflexiveWhenYouDo reflEff)]
          return some { ctx := ctx2, steps := steps.push (none, .optional .you none combined .noop maxTimes), idx := idx + 2 + extraR }
    else if let some elseStr := (nxtSl.dropPrefixLow? "if you don't, ").orElse (fun _ => nxtSl.dropPrefixLow? "otherwise, ") then
      if let some (actInstr, _, ctx1) := parseSingleClause qp ctx mayBody then
        if let some (elseInstr, eb, ctx2) := parseSingleClause qp ctx1 elseStr then
          let (v?, ctxA) := if eb then let (v, c) := ctx2.allocVar; (some v, c) else (none, ctx2)
          return some { ctx := ctxA, steps := steps.push (v?, .optional .you none actInstr elseInstr maxTimes), idx := idx + 2 }

  if let some (whoStr, mayAct0) := smSl.splitFirstLow? " may " then
    if lower whoStr != "you" then
      let mayAct := (dropPrefixCI? mayAct0 "have you ").getD mayAct0
      if let some elseStr := nxtSl.dropPrefixLow? "otherwise, " then
        if let some (who, ctx1) := parsePlayerWithCtx ctx whoStr then
          if let some (actInstr, _, ctx2) := parseSingleClause qp ctx1 mayAct then
            if let some (eInstr, eb, ctx3) := parseSingleClause qp ctx2 elseStr then
              let (v?, ctxA) := if eb then let (v, c) := ctx3.allocVar; (some v, c) else (none, ctx3)
              return some { ctx := ctxA, steps := steps.push (v?, .optional who none actInstr eInstr), idx := idx + 2 }
      else if let some (_, afterIfDo) := (nxtSl.splitFirstLow? " does, ").orElse (fun _ => nxtSl.splitFirstLow? " do, ") then
        if nxtSl.startsWithLow "if " then
          if let some (who, ctx1) := parsePlayerWithCtx ctx whoStr then
            if let some (actInstr, b1, ctx2) := parseSingleClause qp { ctx1 with lastPlayer? := some who } mayAct then
              let (v1?, ctxMid) := if b1 then let (v, c) := ctx2.allocVar; (some v, c) else (none, ctx2)
              if let some (onYes, _, ctx3) := parseSingleClause qp ctxMid afterIfDo then
                let mut onNo : Instruction := .noop
                let mut extra := 0
                let mut ctxNext := ctx3
                if idx + 2 < sents.size then
                  let s2 := cleanClause sents[idx + 2]!
                  let s2Sl := LowerSlice.of s2
                  let eStr? : Option String :=
                    (s2Sl.dropPrefixLow? "otherwise, ").orElse fun _ =>
                    if s2Sl.startsWithLow "if they didn't " || s2Sl.startsWithLow "if that player didn't " then
                      (s2Sl.splitFirstLow? ", ").map Prod.snd
                    else none
                  if let some eStr := eStr? then
                    if let some (eI, _, ctx4) := parseSingleClause qp ctx3 eStr then
                      onNo := eI; ctxNext := ctx4; extra := 1
                let combined := assembleBoundSteps #[(v1?, actInstr), (none, onYes)]
                return some { ctx := ctxNext, steps := steps.push (none, .optional who none combined onNo), idx := idx + 2 + extra }
      else if let some (_, afterIfDont) := (nxtSl.splitFirstLow? " don't, ").orElse (fun _ => nxtSl.splitFirstLow? " doesn't, ") then
        if nxtSl.startsWithLow "if " then
          if let some (who, ctx1) := parsePlayerWithCtx ctx whoStr then
            let ml := lower mayAct
            let refersToTarget :=
              match ctx.lastSubject? with
              | some (.target _) =>
                ml == "exile it" || ml == "sacrifice it" || ml.startsWith "exile that " || ml.startsWith "sacrifice that "
              | _ => false
            let costNorm := replaceCardNameOutsideQuotes ((dropPrefixCI? mayAct "pay ").getD mayAct) cardName "this permanent"
            if !refersToTarget then
              if let some cost := parseCostSpec costNorm then
                if let some (onNo, _, ctx2) := parseSingleClause qp { ctx1 with lastPlayer? := some who } afterIfDont then
                  let instr :=
                    if ml.startsWith "pay " then Instruction.unlessPays who cost onNo
                    else Instruction.optional who (some cost) .noop onNo
                  return some { ctx := ctx2, steps := steps.push (none, instr), idx := idx + 2 }
            if let some (actInstr, _, ctx2) := parseSingleClause qp { ctx1 with lastPlayer? := some who } mayAct then
              if let some (onNo, _, ctx3) := parseSingleClause qp ctx2 afterIfDont then
                return some { ctx := ctx3, steps := steps.push (none, .optional who none actInstr onNo), idx := idx + 2 }

  return none

/-- Multi-sentence conditional & search/inspect-inside-conditional pairs (Sections 2h, 2i, 2j). -/
private def tryParseConditionalPair? (qp : QuotedAbilityParsers) (opts : EffectParseOpts)
    (sents : Array String) (sent : String) (sl : LowerSlice) (st : EffectLoopState) :
    Option EffectLoopState := Id.run do
  let ctx := st.ctx
  let steps := st.steps
  let idx := st.idx
  let cardName := opts.cardName

  -- 2h. `"If <cond>, <then>. Otherwise, <else>."` AND `"<then> if <cond>.[ Otherwise, <else>.]"`
  if let some ifRest := sl.dropPrefixLow? "if " then
    if idx + 1 < sents.size then
      let nxt := cleanClause sents[idx + 1]!
      if let some elseStr := dropPrefixCI? nxt "otherwise, " then
        if let some (condStr, thenStr) := splitFirstUnquotedCI? ifRest ", " then
          if let some cond := parseInstrCondition? condStr cardName (some ctx) then
            if idx + 2 < sents.size && (lower (cleanClause sents[idx + 2]!)).startsWith "otherwise, " && (lower thenStr).startsWith "you may " then
              let ifElseStr := (dropPrefixCI? (cleanClause sents[idx + 2]!) "otherwise, ").getD ""
              let mayAct := (dropPrefixCI? thenStr "you may ").getD thenStr
              match parseSingleClause qp ctx mayAct,
                    parseSingleClause qp ctx elseStr,
                    parseSingleClause qp ctx ifElseStr with
              | some (aI, _, _), some (bI, _, _), some (cI, _, ctx3) =>
                return some { ctx := ctx3, steps := steps.push (none, .ifCond cond (.optional .you none aI bI) cI), idx := idx + 3 }
              | _, _, _ => pure ()
            if let some (tInstr, _, ctx1) := parseSingleClause qp ctx thenStr then
              if let some (eInstr, _, ctx2) := parseSingleClause qp ctx1 elseStr then
                return some { ctx := ctx2, steps := steps.push (none, .ifCond cond tInstr eInstr), idx := idx + 2 }
  if !sl.startsWithLow "if " && !sl.low.contains " on it if it's " then
    if let some (thenPart, condPart) := sl.splitLastLow? " if " then
      if lower condPart != "able" then
        if let some cond := parseInstrCondition? condPart cardName (some ctx) then
          if let some (tInstr, bT, ctx1) := parseSingleClause qp ctx thenPart then
            let mut eInstr : Instruction := .noop
            let mut ctxOut := ctx1
            let mut consumed := 1
            if idx + 1 < sents.size then
              if let some elseStr := dropPrefixCI? (cleanClause sents[idx + 1]!) "otherwise, " then
                if let some (ei, _, ctx2) := parseSingleClause qp ctx1 elseStr then
                  eInstr := ei; ctxOut := ctx2; consumed := 2
            let (v?, ctxA) := if bT then let (v, c) := ctxOut.allocVar; (some v, c) else (none, ctxOut)
            return some { ctx := ctxA, steps := steps.push (v?, .ifCond cond tInstr eInstr), idx := idx + consumed }

  -- 2i. `"If you do, search ..."` spanning multiple sentences
  if let some followStr := sl.dropPrefixLow? "if you do, " then
    if (lower followStr).startsWith "search " then
      let mut fakeSents : Array String := #[followStr]
      for k in [idx + 1 : sents.size] do
        fakeSents := fakeSents.push sents[k]!
      if let some (searchI, consumed, ctx1) := parseSearchLibrarySeq? ctx fakeSents 0 then
        let cond := Condition.stepSucceeded (ctx.lastActionVar?.getD ⟨0⟩)
        return some { ctx := ctx1, steps := steps.push (none, .ifCond cond searchI .noop), idx := idx + consumed }

  -- 2j. `"[Then ]If <cond>, <InspectLibrarySeq>"` spanning multiple sentences
  let sentNoThen := (sl.dropPrefixLow? "then ").getD sent
  if let some ifRest := dropPrefixCI? sentNoThen "if " then
    if let some (condStr, afterIf) := splitFirstUnquotedCI? ifRest ", " then
      let aLow := lower afterIf
      if aLow.startsWith "reveal " || aLow.startsWith "look at " || aLow.startsWith "exile cards " then
        if let some cond := parseInstrCondition? condStr cardName (some ctx) then
          let mut fakeSents : Array String := #[afterIf]
          for k in [idx + 1 : sents.size] do
            fakeSents := fakeSents.push sents[k]!
          if let some (inspI, consumed, ctx1) := parseInspectLibrarySeq? ctx fakeSents 0 then
            return some { ctx := ctx1, steps := steps.push (none, .ifCond cond inspI .noop), idx := idx + consumed }

  return none

/-- Post-step sentence modifiers that fold into the immediately preceding step,
plus `copyAndCast` and `mayCastOrPlay` + `If you don't` pairs (Sections 2k, 2l0, 2l0b). -/
private def tryFoldPostStepModifier? (qp : QuotedAbilityParsers) (opts : EffectParseOpts)
    (sents : Array String) (sent : String) (sl : LowerSlice) (st : EffectLoopState) :
    Option EffectLoopState := Id.run do
  let ctx := st.ctx
  let steps := st.steps
  let idx := st.idx
  let sLow := sl.low
  let cardName := opts.cardName

  if !steps.isEmpty then
    let (v?, prev) := steps[steps.size - 1]!

    -- `"During that turn, power-up abilities can't be activated."`
    if sLow == "during that turn, power-up abilities can't be activated" then
      match prev with
      | .turn (.extraTurn who _) =>
        return some { st with steps := steps.set! (steps.size - 1) (v?, .turn (.extraTurn who (some (.player (.forbidAbilityActivation .any .powerUp))))), idx := idx + 1 }
      | _ => pure ()

    -- `"It's still a land."`
    if sLow == "it's still a land" then
      let steps' := match prev with
        | .installEffect (.applyContinuous dur o mod) =>
          steps.set! (steps.size - 1) (v?, .installEffect (.applyContinuous dur o (keepTypesOnAnim mod)))
        | _ => steps
      return some { st with steps := steps', idx := idx + 1 }

    -- `"The flashback cost is equal to its mana cost."`
    if sLow == "the flashback cost is equal to its mana cost" then
      return some { st with idx := idx + 1 }

    -- `"It/They can't be regenerated."`
    if sLow == "it can't be regenerated" || sLow == "they can't be regenerated" then
      match prev with
      | .moveZone obj .graveyard .destroy mods =>
        return some { st with steps := steps.set! (steps.size - 1) (v?, .moveZone obj .graveyard .destroy { mods with cantBeRegenerated := true }), idx := idx + 1 }
      | _ => pure ()

    -- `"At the beginning of that combat, untap all creatures that attacked this turn."`
    if sLow == "at the beginning of that combat, untap all creatures that attacked this turn" then
      match prev with
      | .turn (.extraPhase .combat ac ap fm _) =>
        return some { st with steps := steps.set! (steps.size - 1) (v?, .turn (.extraPhase .combat ac ap fm true)), idx := idx + 1 }
      | _ => pure ()

    -- `"It enters with X additional <c1> on it if it's <p1>..."`
    if sl.startsWithLow "it enters with " && sLow.contains " on it if it's " then
      let rest0 := (sl.dropPrefixLow? "it enters with ").getD ""
      let (bodyStr, xVal?) : String × Option ValueExpr :=
        match splitLastUnquotedCI? rest0 ", where x is " with
        | some (a, b) => (a, parseValueExpr b)
        | none => (rest0, none)
      let parts := bodyStr.splitOn " and "
      let mut condCtrs : Array (ObjectPred × CounterKind × ValueExpr) := #[]
      let mut allOk := !parts.isEmpty
      for part in parts do
        if let some (ctrRaw0, predRaw) := splitFirstUnquotedCI? part " on it if it's " then
          let ctrClean := ctrRaw0.replace " additional " " "
          let parsed? : Option (CounterKind × ValueExpr) :=
            (parseCounterSpec? ctrClean).orElse fun _ => Id.run do
              let cNoWord := ((dropSuffixCI? ctrClean " counters").orElse fun _ => dropSuffixCI? ctrClean " counter") |>.getD ""
              if cNoWord.isEmpty then return none
              let cws := splitWordsRaw cNoWord
              if cws.size < 2 then return none
              for kLen in #[1, 2] do
                if cws.size > kLen then
                  let kWords := (cws.extract (cws.size - kLen) cws.size).toList.map lower
                  if let some (k, consumed) := CounterKind.ofPrefix kWords then
                    if consumed == kLen then
                      let cntStr := String.intercalate " " (cws.extract 0 (cws.size - kLen)).toList
                      if let some v := (parseCountVal? cntStr).orElse (fun _ => parseValueExpr cntStr) then
                        return some (k, v)
              return none
          match parsed?, parseNounPhrase predRaw with
          | some (k, v0), some np =>
            let v := match xVal? with | some xv => substValueX xv v0 | none => v0
            condCtrs := condCtrs.push (np.filter.pred, k, v)
          | _, _ => allOk := false
        else allOk := false
      if allOk && !condCtrs.isEmpty then
        let patched? : Option Instruction :=
          match prev with
          | .moveZone obj dest rsn mods =>
            some (.moveZone obj dest rsn { mods with enterCountersIf := mods.enterCountersIf ++ condCtrs })
          | .optional w c (.moveZone obj dest rsn mods) noI mt =>
            some (.optional w c (.moveZone obj dest rsn { mods with enterCountersIf := mods.enterCountersIf ++ condCtrs }) noI mt)
          | _ => none
        if let some pI := patched? then
          return some { st with steps := steps.set! (steps.size - 1) (v?, pI), idx := idx + 1 }

    -- `"If you search your library this way, shuffle."`
    if sLow == "if you search your library this way, shuffle" || sLow == "if you searched your library this way, shuffle" then
      for k in [0 : steps.size] do
        let j := steps.size - 1 - k
        let (vj?, stj) := steps[j]!
        match stj with
        | .player (.searchLibrary spec) =>
          return some { st with steps := steps.set! j (vj?, .player (.searchLibrary { spec with shuffle := true })), idx := idx + 1 }
        | .optional who cost? (.player (.searchLibrary spec)) onNo =>
          return some { st with steps := steps.set! j (vj?, .optional who cost? (.player (.searchLibrary { spec with shuffle := true })) onNo), idx := idx + 1 }
        | _ => pure ()

    -- `"pay life equal to its mana value rather than pay its mana cost"`
    if sLow.contains "pay life equal to its mana value rather than pay its mana cost" then
      match prev with
      | .stack (.mayCastOrPlay o gpp) =>
        return some { st with steps := steps.set! (steps.size - 1) (v?, .stack (.mayCastOrPlay o { gpp with payLifeInsteadOfMana := true })), idx := idx + 1 }
      | .moveZone obj .exile .exile mods =>
        if let some gpp := mods.grantPlayPerm? then
          return some { st with steps := steps.set! (steps.size - 1) (v?, .moveZone obj .exile .exile { mods with grantPlayPerm? := some { gpp with payLifeInsteadOfMana := true } }), idx := idx + 1 }
      | _ => pure ()

    -- `"If an instant or sorcery spell cast this way would be put into your graveyard, exile it instead."`
    if sLow.contains "spell cast this way would be put into" && sLow.contains "exile it instead" then
      match prev with
      | .stack (.mayCastOrPlay o gpp) =>
        return some { st with steps := steps.set! (steps.size - 1) (v?, .stack (.mayCastOrPlay o { gpp with exileOnResolveInstead := true })), idx := idx + 1 }
      | _ => pure ()

    -- Trailing `"put/shuffle the rest ..."`
    let sLowRestCore :=
      let s1 := (sl.dropPrefixLow? "then ").map lower |>.getD sLow
      let s1Sl := LowerSlice.of s1
      (s1Sl.dropPrefixLow? "that player ").orElse (fun _ =>
      (s1Sl.dropPrefixLow? "they ").orElse (fun _ =>
      s1Sl.dropPrefixLow? "each opponent ")) |>.getD s1
    if sLowRestCore.startsWith "put the rest " || sLowRestCore.startsWith "puts the rest " ||
        sLowRestCore.startsWith "shuffle the rest " || sLowRestCore.startsWith "shuffles the rest " then
      let rp : RestPlacement :=
        if sLow.contains "random order" then .bottomRandom
        else if sLow.contains "bottom" then .bottomAnyOrder
        else if sLow.contains "shuffle" then .shuffleIntoLibrary
        else .graveyard
      let mut sawMayCast := false
      let mut inspVar? : Option VarId := none
      for k in [0 : steps.size] do
        let j := steps.size - 1 - k
        let (vj?, stj) := steps[j]!
        match stj with
        | .stack (.mayCastOrPlay ..) => sawMayCast := true
        | .player (.inspectLibrary spec) =>
          if sawMayCast then
            inspVar? := vj?; break
          else
            return some { st with steps := steps.set! j (vj?, .player (.inspectLibrary { spec with rest := rp })), idx := idx + 1 }
        | .moveZone (.topOfLibrary ..) .exile _ _ =>
          if sawMayCast then inspVar? := vj?; break
        | _ => pure ()
      if let some v := inspVar? then
        let dest : DestZoneSpec :=
          match rp with
          | .bottomRandom => .library .owner .bottomRandom
          | .bottomAnyOrder => .library .owner .bottom
          | .shuffleIntoLibrary => .library .owner .top
          | _ => .graveyard
        let mods : MoveMods := if rp == .shuffleIntoLibrary then { shuffleAfter := true } else {}
        return some { st with steps := steps.push (none, .moveZone (.stepObjects v) dest .put mods), idx := idx + 1 }

    -- `"Damage can't be prevented."`
    if sLow == "damage can't be prevented" then
      match prev with
      | .damage (.deal src to amt fl) =>
        return some { st with steps := steps.set! (steps.size - 1) (v?, .damage (.deal src to amt { fl with cantBePrevented := true })), idx := idx + 1 }
      | _ => pure ()

    -- `"You may choose new targets for the copy/copies."`
    if sLow == "you may choose new targets for the copy" || sLow == "you may choose new targets for the copies" then
      match prev with
      | .stack (.copyStackObject o n _) =>
        return some { st with steps := steps.set! (steps.size - 1) (v?, .stack (.copyStackObject o n true)), idx := idx + 1 }
      | .installEffect (.createDelayedTrigger spec) =>
        match spec.effect.body with
        | .stack (.copyStackObject o n _) =>
          let spec' := { spec with effect := { spec.effect with body := .stack (.copyStackObject o n true) } }
          return some { st with steps := steps.set! (steps.size - 1) (v?, .installEffect (.createDelayedTrigger spec')), idx := idx + 1 }
        | _ => pure ()
      | _ => pure ()

    -- Counter-exile / counter-free-cast modifiers
    if sl.startsWithLow "if that spell is countered this way, exile it" ||
        sl.startsWithLow "if a permanent spell is countered this way, exile it" then
      match prev with
      | .stack (.counterStack o _ fc) =>
        return some { st with steps := steps.set! (steps.size - 1) (v?, .stack (.counterStack o true fc)), idx := idx + 1 }
      | _ => pure ()
    if sLow == "if it's a permanent card, you may cast it without paying its mana cost" ||
        sLow == "if it is a permanent card, you may cast it without paying its mana cost" ||
        sLow == "you may cast that card without paying its mana cost for as long as it remains exiled" then
      match prev with
      | .stack (.counterStack o ex _) =>
        return some { st with steps := steps.set! (steps.size - 1) (v?, .stack (.counterStack o ex true)), idx := idx + 1 }
      | _ => pure ()

    -- `"A spell cast this way costs {N} more to cast."`
    if let some costTail := sl.dropPrefixLow? "a spell cast this way costs " then
      if let some manaStr := dropSuffixCI? costTail " more to cast" then
        if let some mc := parseManaCost? manaStr then
          let extraGen := match mc.symbols.toList with | [.generic n] => n | _ => 0
          if extraGen > 0 then
            let patchGpp (gpp : GrantPlayPermSpec) : GrantPlayPermSpec :=
              { gpp with extraGenericCost := gpp.extraGenericCost + extraGen }
            let patched? : Option Instruction :=
              match prev with
              | .stack (.mayCastOrPlay o gpp) => some (.stack (.mayCastOrPlay o (patchGpp gpp)))
              | .moveZone obj .exile .exile mods =>
                mods.grantPlayPerm?.map fun gpp => .moveZone obj .exile .exile { mods with grantPlayPerm? := some (patchGpp gpp) }
              | .optional w none (.moveZone obj .exile .exile mods) .noop =>
                mods.grantPlayPerm?.map fun gpp => .optional w none (.moveZone obj .exile .exile { mods with grantPlayPerm? := some (patchGpp gpp) }) .noop
              | .forEach it fv (.moveZone obj .exile .exile mods) =>
                mods.grantPlayPerm?.map fun gpp => .forEach it fv (.moveZone obj .exile .exile { mods with grantPlayPerm? := some (patchGpp gpp) })
              | _ => none
            if let some pInstr := patched? then
              return some { st with steps := steps.set! (steps.size - 1) (v?, pInstr), idx := idx + 1 }

    -- `"If you can't, <fallback>."` / `"If not (you do), <fallback>."`
    let cantRest? :=
      (sl.dropPrefixLow? "if you can't, ").orElse fun _ =>
      (sl.dropPrefixLow? "if not (you do), ").orElse fun _ =>
      (sl.dropPrefixLow? "if you don't draw a card this way, ").orElse fun _ =>
      sl.dropPrefixLow? "if you didn't draw a card this way, "
    if let some fbStr := cantRest? then
      let (vBind, ctxA, needPatch) :=
        match v? with
        | some v => (v, ctx, false)
        | none =>
          let (v, c) := ctx.allocVar
          (v, c, true)
      if let some (fbInstr, fbBind, ctx1) := parseSingleClause qp ctxA fbStr then
        let steps1 := if needPatch then steps.set! (steps.size - 1) (some vBind, prev) else steps
        let (vFb?, ctx2) := if fbBind then let (v, c) := ctx1.allocVar; (some v, c) else (none, ctx1)
        return some { ctx := ctx2, steps := steps1.push (vFb?, .ifCond (.not (.stepSucceeded vBind)) fbInstr .noop), idx := idx + 1 }

    -- `"It gains <kws>[ until end of turn]."` folding into preceding `CreateOp.tokens`
    let kwGrantTail? : Option String :=
      (sl.dropPrefixLow? "they gain ").orElse fun _ =>
      (sl.dropPrefixLow? "it gains ").orElse fun _ =>
      (sl.dropPrefixLow? "those tokens gain ").orElse fun _ =>
      sl.dropPrefixLow? "that token gains "
    if let some kwTail0 := kwGrantTail? then
      let kwTail := (dropSuffixCI? kwTail0 " until end of turn").getD kwTail0
      if let some kws := parseKeywordList? kwTail then
        match prev with
        | .create (.tokens w c sp m) =>
          return some { st with steps := steps.set! (steps.size - 1) (v?, .create (.tokens w c sp { m with grantKeywordsUntilEot := m.grantKeywordsUntilEot ++ kws })), idx := idx + 1 }
        | .forEach it fv (.create (.tokens w c sp m)) =>
          return some { st with steps := steps.set! (steps.size - 1) (v?, .forEach it fv (.create (.tokens w c sp { m with grantKeywordsUntilEot := m.grantKeywordsUntilEot ++ kws }))), idx := idx + 1 }
        | _ => pure ()

    -- Delayed token sacrifice/exile folding
    if sl.startsWithLow "sacrifice it at the beginning of the next end step" ||
        sl.startsWithLow "sacrifice them at the beginning of the next end step" ||
        sl.startsWithLow "sacrifice that token at the beginning of the next end step" ||
        sl.startsWithLow "sacrifice those tokens at the beginning of the next end step" ||
        sl.startsWithLow "exile it at the beginning of the next end step" ||
        sl.startsWithLow "exile them at the beginning of the next end step" ||
        sl.startsWithLow "exile that token at the beginning of the next end step" ||
        sl.startsWithLow "exile those tokens at the beginning of the next end step" ||
        sLow == "at the beginning of the next end step, sacrifice it" ||
        sLow == "at the beginning of the next end step, sacrifice them" ||
        sLow == "at the beginning of the next end step, exile it" ||
        sLow == "at the beginning of the next end step, exile them" ||
        sLow == "exile it at end of combat" || sLow == "exile them at end of combat" ||
        sLow == "exile that token at end of combat" || sLow == "exile those tokens at end of combat" ||
        sLow == "sacrifice it at end of combat" || sLow == "sacrifice them at end of combat" ||
        sLow == "sacrifice that token at end of combat" || sLow == "sacrifice those tokens at end of combat" then
      let isSac := sLow.contains "sacrifice "
      let isEoc := sLow.contains "end of combat"
      let da? : Option DelayedTokenAction :=
        if isEoc && !isSac then some .exileAtEndOfCombat
        else if !isSac then some .exileAtEndStep
        else if let some (_, uStr) := sl.splitFirstLow? " unless " then
          (parseInstrCondition? uStr cardName (some ctx)).map .sacrificeAtEndStepUnless
        else if !isEoc then some .sacrificeAtEndStep
        else none
      if let some da := da? then
        for k in [0 : steps.size] do
          let j := steps.size - 1 - k
          let (vj?, prevj) := steps[j]!
          match prevj with
          | .create (.tokens w c sp m) =>
            return some { st with steps := steps.set! j (vj?, .create (.tokens w c sp { m with delayedAction? := some da })), idx := idx + 1 }
          | .forEach it fv (.create (.tokens w c sp m)) =>
            return some { st with steps := steps.set! j (vj?, .forEach it fv (.create (.tokens w c sp { m with delayedAction? := some da }))), idx := idx + 1 }
          | _ => pure ()
      let obj := ctx.lastSubject?.getD (.target (ctx.lastTargetSlot?.getD 0))
      let pat : TriggerPattern :=
        if isEoc then .stepBegins .endOfCombat (.player .any)
        else .stepEachEndStep
      let baseBody : Instruction :=
        if isSac then .moveZone obj .graveyard .sacrifice {}
        else .moveZone obj .exile .exile {}
      let delBody? : Option Instruction :=
        if let some (_, uStr) := sl.splitFirstLow? " unless " then
          let paySplit? :=
            (splitFirstUnquotedCI? uStr " pays ").orElse fun _ => splitFirstUnquotedCI? uStr " pay "
          match paySplit? with
          | some (payerStr, costStr) =>
            match parsePlayerWithCtx ctx payerStr, parseCostSpec costStr with
            | some (payer, _), some cost => some (.unlessPays payer cost baseBody)
            | _, _ =>
              (parseInstrCondition? uStr cardName (some ctx)).map fun cond =>
                .ifCond (.not cond) baseBody .noop
          | none =>
            (parseInstrCondition? uStr cardName (some ctx)).map fun cond =>
              .ifCond (.not cond) baseBody .noop
        else some baseBody
      if let some delBody := delBody? then
        return some {
          st with
          steps := steps.push (none, .installEffect (.createDelayedTrigger {
            pattern := pat
            duration := if isEoc then .untilEndOfCombat else .untilEndOfTurn
            oneShot := true
            effect := { targets := .none, body := delBody }
          }))
          idx := idx + 1
        }

    -- Conditional exile-return-exile folding
    if sl.startsWithLow "if " && sLow.contains ", return it " then
      match prev with
      | .moveZone obj .exile .exile mods =>
        if mods.delayedReturn?.isNone then
          let parseMvLePred? (rawP : String) : Option ObjectPred :=
            let pSl := LowerSlice.ofClean rawP
            let mvTail? :=
              (pSl.dropPrefixLow? "permanent with mana value ").orElse fun _ =>
              (pSl.dropPrefixLow? "that permanent's mana value was ").orElse fun _ =>
              (pSl.dropPrefixLow? "that card's mana value was ").orElse fun _ =>
              pSl.dropPrefixLow? "its mana value was "
            match mvTail? with
            | some rest =>
              match dropSuffixCI? rest " or less" with
              | some nStr => (parseNatWord? nStr).map fun n => .stat .manaValue .le (.const (Int.ofNat n))
              | none => none
            | none => (parseNounPhrase rawP).map (·.filter.pred)
          let (condRaw?, retPart?, consumedN) : Option String × Option String × Nat :=
            if let some (beforeRet, afterRet) := sl.splitFirstLow? ", return it " then
              let condBody :=
                ((dropPrefixCI? beforeRet "if it is ").orElse fun _ =>
                 dropPrefixCI? beforeRet "if ") |>.getD beforeRet
              if (lower afterRet).contains "then exile it at the beginning of the next end step" then
                (some condBody, some afterRet, 1)
              else if idx + 1 < sents.size &&
                  lower (cleanClause sents[idx + 1]!) == "exile it at the beginning of the next end step" then
                (some condBody, some afterRet, 2)
              else (none, none, 0)
            else (none, none, 0)
          match condRaw?, retPart? with
          | some cRaw, some rPart =>
            if let some pred := parseMvLePred? cRaw then
              let rl := lower rPart
              let tap := rl.contains " tapped"
              let retOwner : DestOwnerSpec := if rl.contains "under your control" then .controller else .owner
              let dr : DelayedReturnSpec := .returnIfThenExileAtEndStep pred tap retOwner
              return some { st with steps := steps.set! (steps.size - 1) (v?, .moveZone obj .exile .exile { mods with delayedReturn? := some dr }), idx := idx + consumedN }
          | _, _ => pure ()
      | _ => pure ()

    -- `"Return it/them to the battlefield ... at the beginning of the next end step"`
    let sLowNoThen :=
      (sl.dropPrefixLow? "then ").orElse (fun _ => sl.dropPrefixLow? "if you do, ") |>.map lower |>.getD sLow
    if (sLowNoThen.startsWith "return it to the battlefield" || sLowNoThen.startsWith "return it onto the battlefield" ||
        sLowNoThen.startsWith "return them to the battlefield" || sLowNoThen.startsWith "return them onto the battlefield" ||
        sLowNoThen.startsWith "return that card to the battlefield" || sLowNoThen.startsWith "return those cards to the battlefield" ||
        sLowNoThen.startsWith "return those cards onto the battlefield" || sLowNoThen.startsWith "return those lands to the battlefield" ||
        sLowNoThen.startsWith "return those lands onto the battlefield") &&
        sLowNoThen.contains "at the beginning of the next end step" then
      match prev with
      | .moveZone obj .exile .exile mods =>
        if mods.delayedReturn?.isNone then
          let tap := sLowNoThen.contains " tapped"
          let retOwner : DestOwnerSpec := if sLowNoThen.contains "under your control" then .controller else .owner
          let dr : DelayedReturnSpec := .atNextEndStep tap retOwner
          return some { st with steps := steps.set! (steps.size - 1) (v?, .moveZone obj .exile .exile { mods with delayedReturn? := some dr }), idx := idx + 1 }
      | _ => pure ()

    -- Trailing play-permission sentence folding into preceding exile `MoveZone`
    let nextBlocksFold :=
      idx + 1 < sents.size &&
      let ns := lower (cleanClause sents[idx + 1]!)
      ns.startsWith "if you don't, " || ns.startsWith "if not (you do), " ||
      ns.startsWith "put the rest " || ns.startsWith "shuffle the rest " ||
      ns.contains "puts the rest " || ns.contains "put the rest " ||
      ns.startsWith "put those cards "
    if !nextBlocksFold then
      let normHandOwner (obj : ObjectExpr) (gpp : GrantPlayPermSpec) : GrantPlayPermSpec :=
        match obj, gpp.beneficiary? with
        | .inZones { zones := #[.hand], owner := .ofPlayer handOwner } _, some (.ownerOf _) =>
          { gpp with beneficiary? := if handOwner == .you then none else some handOwner }
        | _, _ => gpp
      match prev, v? with
      | .moveZone obj .exile .exile mods, some prevV =>
        if mods.grantPlayPerm?.isNone then
          if let some (playObj, gpp0, ctx1) := parseGrantPlayPermClause? ctx sent then
            if playObj == .stepObjects prevV || playObj == obj then
              let gpp := normHandOwner obj gpp0
              return some { ctx := ctx1, steps := steps.set! (steps.size - 1) (v?, .moveZone obj .exile .exile { mods with grantPlayPerm? := some gpp }), idx := idx + 1 }
      | .optional w none (.moveZone obj .exile .exile mods) .noop, _ =>
        if mods.grantPlayPerm?.isNone then
          if let some (_, gpp0, ctx1) := parseGrantPlayPermClause? ctx sent then
            let gpp := normHandOwner obj gpp0
            return some { ctx := ctx1, steps := steps.set! (steps.size - 1) (v?, .optional w none (.moveZone obj .exile .exile { mods with grantPlayPerm? := some gpp }) .noop), idx := idx + 1 }
      | .forEach it fv (.moveZone obj .exile .exile mods), _ =>
        if mods.grantPlayPerm?.isNone then
          if let some (_, gpp0, ctx1) := parseGrantPlayPermClause? ctx sent then
            let gpp := normHandOwner obj gpp0
            return some { ctx := ctx1, steps := steps.set! (steps.size - 1) (v?, .forEach it fv (.moveZone obj .exile .exile { mods with grantPlayPerm? := some gpp })), idx := idx + 1 }
      | _, _ => pure ()

  -- 2l0. `"Copy those [exiled] cards. You may cast ..."` -> `copyAndCast := true`
  if (sLow == "copy those cards" || sLow == "copy those exiled cards") && idx + 1 < sents.size &&
      !(lower sents[idx + 1]!).contains "the objects from step " then
    if let some (playObj, gpp, ctx1) := parseGrantPlayPermClause? ctx sents[idx + 1]! then
      return some { ctx := ctx1, steps := steps.push (none, .stack (.mayCastOrPlay playObj { gpp with copyAndCast := true })), idx := idx + 2 }

  -- 2l0b. `"You may cast/play <obj>. If you don't, <consequence>."`
  if idx + 1 < sents.size then
    let nextS := sents[idx + 1]!
    let negBody? :=
      (dropPrefixCI? nextS "if you don't, ").orElse fun _ =>
        dropPrefixCI? nextS "if not (you do), "
    if let some consStr := negBody? then
      if let some (playObj, gpp, ctx1) := parseGrantPlayPermClause? ctx sent then
        let (vCast, ctx2) := ctx1.allocLoopVar
        if let some (consInstr, _, ctx3) := parseSingleClause qp ctx2 consStr then
          return some {
            ctx := ctx3
            steps := steps.push (some vCast, .stack (.mayCastOrPlay playObj gpp))
                          |>.push (none, .ifCond (.not (.stepSucceeded vCast)) consInstr .noop)
            idx := idx + 2
          }

  return none

/-- Final canonical normalization of an assembled `Instruction` body. -/
private def finalizeEffectBody (steps : Array (Option VarId × Instruction)) : Instruction :=
  let body0 := normalizeBoundVars (assembleBoundSteps steps)
  let body0' : Instruction :=
    match body0 with
    | .bind v (.moveZone o (.hand .controller) .returnToHand mods) (.life (.gain .you (.stepMetric .sumPower v'))) =>
      if v == v' then
        .bind v (.moveZone o (.hand .owner) .returnToHand mods) (.life (.gain .you (.stepMetric .sumPower v')))
      else body0
    | _ => body0
  match body0' with
  | .seq #[.installEffect (.applyContinuous dur1 aff1 m1), .installEffect (.applyContinuous dur2 aff2 m2)] =>
    if dur1 == dur2 && aff1 == aff2 then
      .installEffect (.applyContinuous dur1 aff1 (.all #[m1, m2]))
    else body0'
  | _ => body0'

/-! ### Top-Level Compositional Effect Entry Point -/

/-- Parse a complete multi-sentence one-shot Oracle text into `Effect`,
configured via structured `EffectParseOpts`. -/
partial def parseCompositionalEffect (qp : QuotedAbilityParsers) (raw : String)
    (opts : EffectParseOpts := {}) : Option Effect := Id.run do
  let cleaned := (preprocessOracleLine raw).trimAscii.copy
  if cleaned.isEmpty then return none

  -- 1. Modal bullets `•`
  let recParse : String → EffectParseOpts → Option Effect :=
    fun raw o => parseCompositionalEffect qp raw o
  if cleaned.contains "•" then
    return tryParseModalEffect? qp cleaned opts recParse

  -- 2. Split top-level sentences (quote-aware)
  let sents := splitTopLevelSentences cleaned
  if sents.isEmpty then return none

  let initCtx : DiscourseCtx := {
    cardName := opts.cardName
    isTrigger := opts.isTrigger
    isSelfTrigger := opts.isSelfTrigger
    isSpell := opts.isSpell
    attachedHostCtx := opts.attachedHostCtx
    lastPlayer? := opts.initLastPlayer?
    lastSubject? := opts.initLastSubject?
    triggerPlayerRole? := opts.initTriggerPlayerRole?
    lastActionVar? := opts.initLastActionVar?
    nextVarIdx :=
      let a := opts.initLastActionVar?.map (·.idx + 1) |>.getD 0
      let b := match opts.initLastPlayer? with | some (.stepPlayers v) => v.idx + 1 | _ => 0
      max opts.initNextVarIdx (max a b)
  }
  let mut st : EffectLoopState := { ctx := initCtx, steps := #[], idx := 0 }

  while st.idx < sents.size do
    let sent := cleanClause sents[st.idx]!
    let sl := LowerSlice.of sent

    if let some st' := tryParseMultiSentenceIdiom? qp opts recParse sents sent sl st then
      st := st'; continue
    if let some st' := tryParseInsteadOrBonus? qp opts recParse sents sl st then
      st := st'; continue
    if let some st' := tryParseOptionalPair? qp opts recParse sents sent sl st then
      st := st'; continue
    if let some st' := tryParseConditionalPair? qp opts sents sent sl st then
      st := st'; continue
    if let some st' := tryFoldPostStepModifier? qp opts sents sent sl st then
      st := st'; continue

    -- Standard single-sentence clause
    match parseSingleClause qp st.ctx sent with
    | some (instr0, bindable, ctx1) =>
      let instr1 :=
        match st.steps.back?, instr0 with
        | some (_, .stack (.copyStackObject ..)), .stack (.mayCastOrPlay o gpp) =>
          if gpp.copyAndCast then .stack (.mayCastOrPlay o { gpp with copyAndCast := false, castNow := true })
          else instr0
        | _, _ => instr0
      let (instr, ctx1b) :=
        match st.ctx.boundX? with
        | some xv => (substInstrX xv instr1, { ctx1 with slots := substSlotsX xv ctx1.slots })
        | none => (instr1, ctx1)
      let (v?, ctx2a) := if bindable then let (v, c) := ctx1b.allocVar; (some v, c) else (none, ctx1b)
      let ctx2 :=
        match v?, instr with
        | some v, .installEffect (.applyContinuous _ _ (.gainControl .you)) =>
          { ctx2a with lastPlayer? := some (.stepPlayers v) }
        | _, _ => ctx2a
      let wasLife :=
        match instr with
        | .life _ | .forEach _ _ (.life _) => true
        | _ => false
      let ctrKind? :=
        match instr with
        | .permanent (.modifyCounters (.put k _) _ _) => some k
        | _ => ctx2.lastCounterKind?
      let nextSteps :=
        match v?, instr with
        | some _, .seq arr =>
          if arr.size >= 2 && (sl.splitFirstLow? ", then ").isSome then
            let pfx := (arr.extract 0 (arr.size - 1)).map (fun s => (none, s))
            (st.steps ++ pfx).push (v?, arr.back!)
          else st.steps.push (v?, instr)
        | _, _ => st.steps.push (v?, instr)
      st := {
        ctx := { ctx2 with lastActionWasLife := wasLife, lastCounterKind? := ctrKind? }
        steps := nextSteps
        idx := st.idx + 1
      }
    | none => return none

  if st.steps.isEmpty then return none
  return some { targets := st.ctx.toTargetSpec, body := finalizeEffectBody st.steps }

end Mtg.Engine.Parser
