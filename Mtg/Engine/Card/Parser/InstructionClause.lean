import Mtg.Engine.Card.Ability
import Mtg.Engine.Card.AstTransform
import Mtg.Engine.Card.Effect
import Mtg.Engine.Card.Trigger
import Mtg.Engine.Card.Parser.TextScan
import Mtg.Engine.Card.Parser.Lexer
import Mtg.Engine.Card.Parser.ExprNounValue
import Mtg.Engine.Card.Parser.TargetGrammar
import Mtg.Engine.Card.Parser.CostGrammar
import Mtg.Engine.Card.Parser.ManaGrammar
import Mtg.Engine.Card.Parser.TriggerGrammar
import Mtg.Engine.Card.Parser.DiscourseBind
import Mtg.Engine.Card.Parser.TokenEmblemGrammar
import Mtg.Engine.Card.Parser.RefObjCore
import Mtg.Engine.Card.Parser.RefObjValue
import Mtg.Engine.Card.Parser.InspectSearchGrammar
import Mtg.Engine.Card.Parser.ContinuousModGrammar
import Mtg.Engine.Card.Parser.InstructionSpecialClauses
import Mtg.Engine.Card.Parser.AtomicInstr.ZoneMove
import Mtg.Engine.Card.Parser.AtomicInstr.PermanentCounter
import Mtg.Engine.Card.Parser.AtomicInstr.DamageLife
import Mtg.Engine.Card.Parser.AtomicInstr.PlayerAction
import Mtg.Engine.Card.Parser.AtomicInstr.ContinuousRule


/-!
# Stage-4b-iii Single-Clause & Atomic Instruction Parser (`InstructionClause`)

`parseAtomicInstr`, `parseSingleClause`, `EffectLoopState`, and shared combinator
helpers (`parseMayUpToCost`, `condHasCastPred`, `applyInsteadStep`, `keepTypesOnAnim`)
used by the parallel modal, multi-sentence idiom, and conditional/reflexive modules.
One-shot replacement-effect and delayed-trigger clause branches live in
`Mtg/Engine/Card/Parser/InstructionSpecialClauses.lean`.
-/

namespace Mtg.Engine.Parser

open Mtg.Engine
open Mtg.Engine.OracleNorm

/-! ### Atomic Instruction Dispatcher (O(1) Lead-Verb Routing) -/

/-- Parse one atomic one-shot instruction clause using `O(1)` lead-word dispatch
across the parallel `AtomicInstr/*` modules, updating `DiscourseCtx`.
Returns `(Instruction × Bool_mayBind × DiscourseCtx)`. -/
partial def parseAtomicInstr (qp : QuotedAbilityParsers) (ctx : DiscourseCtx) (raw : String) :
    Option (Instruction × Bool × DiscourseCtx) := Id.run do
  let rawLow := lower (cleanClause raw)
  if rawLow == "manifest dread" then
    return some (.player (.manifestDread .you (.const 1)), true, ctx)
  let norm := cleanClause (replaceCardNameOutsideQuotes raw ctx.cardName "this permanent")
  if norm.isEmpty then return none
  let sl := LowerSlice.of norm

  -- 0. Standalone fixed idioms (`Std.HashMap`) and pre-verb spell rules
  if let some res := parseStandaloneIdiom? ctx norm sl then
    return some res
  if let some res := parseLeadingSpellRule? ctx norm sl then
    return some res

  let ws := splitWordsRaw norm
  let some w0 := ws[0]? | return none
  let lead := lower w0
  let hooks : AtomicInstrHooks := {
    parseAtomic := parseAtomicInstr qp
    parseSingleClause := fun _ _ => none
    parseEffect := fun _ _ => none
  }

  -- Target-only spell (`Indicate`: `"Target permanent."` / `"Indicate target permanent."`)
  let rawTrimLow := lower (cleanClause raw)
  if rawTrimLow == "target permanent" || rawTrimLow == "indicate target permanent" then
    let (slotIdx, ctx1) := ctx.pushTargetSlot { domain := .object .battlefield .anyObject }
    return some (.permanent (.indicate (.target slotIdx)), false, ctx1)

  -- 1. O(1) lead-verb dispatch
  let leadRes? : Option (Instruction × Bool × DiscourseCtx) :=
    match lead with
    | "manifest" =>
      (parseZoneMoveLead? ctx norm sl lead).orElse fun _ =>
        parsePlayerStackTurnLead? ctx norm sl lead
    | "cloak" | "destroy" | "exile" | "return"
    | "sacrifice" | "discard" | "mill" | "shuffle" =>
      parseZoneMoveLead? ctx norm sl lead
    | "put" =>
      (parsePutCounters? hooks ctx norm sl).orElse fun _ =>
        parsePutZoneMove? ctx norm sl
    | "move" =>
      (parseMoveCounters? ctx norm sl).orElse fun _ =>
        parseMoveZone? ctx norm sl
    | "create" | "conjure" | "indicate" | "distribute" | "remove" | "double"
    | "assimilate" | "tap" | "untap" | "attach" | "unattach"
    | "transform" | "convert" | "turn" | "goad" | "harness" | "suspect" | "note" | "monstrosity" | "regenerate" | "detain" | "unlock" | "lock" | "heal" | "exert" =>
      parsePermCounterLead? qp hooks ctx norm sl lead
    | "reselect" | "add" | "draw" | "scry" | "surveil" | "fateseal"
    | "discover" | "proliferate" | "time" | "learn" | "amass" | "empower"
    | "look" | "counter" | "copy" | "choose" | "take"
    | "flip" | "roll" | "blight" | "bolster" | "clash" | "airbend" | "earthbend" | "get" =>
      parsePlayerStackTurnLead? ctx norm sl lead
    | "gain" | "exchange" | "lose"
    | "prevent" | "deals" | "have" | "you" =>
      parseDamageLifeLead? qp hooks ctx norm sl lead
    | "for" | "until" | "during" | "this" | "whenever" | "if" =>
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
      | .permanent (.exert obj none) => .permanent (.exert obj (some (.stepPlayers v)))
      | other => other
  } : AstTransform).mapInstruction instr

@[noinline] private def parseForEachClause?
    (parseSub : DiscourseCtx → String → Option (Instruction × Bool × DiscourseCtx))
    (ctx : DiscourseCtx) (sl0 : LowerSlice) : Option (Instruction × Bool × DiscourseCtx) := Id.run do
  if let some rest := sl0.dropPrefixLow? "for any number of " then
    if let some (iterStr0, bodyStr) := splitFirstUnquotedCI? rest ", " then
      let iterLow0 := lower iterStr0
      let pfFilter? : Option PlayerFilter :=
        if iterLow0 == "opponents" then some .opponent
        else if iterLow0 == "players" then some .any
        else none
      if let some pfFilter := pfFilter? then
        let slotsBefore := ctx.slots.size
        let probeCtx := { ctx with lastPlayer? := some (.matching .anyPlayer .thatPlayer) }
        if let some (bodyT, bT, ctxT) := parseSub probeCtx bodyStr then
          if hslots : ctxT.slots.size = slotsBefore + 1 then
            let slot := ctxT.slots[slotsBefore]
            let normDom :=
              if pfFilter == .opponent then
                slot.domain.substitutePlayerFilter .thatPlayer .opponent
              else slot.domain
            let upgradedCount : CountRange :=
              match slot.count with
              | .exact n => .upTo n
              | other => other
            let newSlot : TargetSlot := { slot with count := upgradedCount, domain := normDom, forEach? := some pfFilter }
            let slots' := ctxT.slots.set slotsBefore newSlot (by omega)
            let lastSubj' := if ctxT.lastSubject? == some (.target slotsBefore) then some .allTargets else ctxT.lastSubject?
            return some (replaceTargetSlotWithAll slotsBefore bodyT, bT, { ctxT with slots := slots', lastSubject? := lastSubj' })
  if let some rest := sl0.dropPrefixLow? "for each " then
    if let some (iterStr0, bodyStr) := splitFirstUnquotedCI? rest ", " then
      let iterLow0 := lower iterStr0
      -- `Doppelgang`: `"For each of X target permanents, <bodyStr>"`
      if iterLow0 == "of x target permanents" then
        let (_, ctx1) := ctx.pushTargetSlot { domain := .object .battlefield .anyObject, count := .exactX }
        let (v, ctx2) := ctx1.allocLoopVar
        let iterCtx : DiscourseCtx := { ctx2 with lastSubject? := some (.stepObjects v) }
        if let some (body, b, ctx3) := parseSub iterCtx bodyStr then
          return some (.forEach (.eachObject .allTargets) v body, b, { ctx3 with lastSubject? := some .allTargets })
      -- `Whirlwind Denial`: `"For each spell and ability your opponents control, counter it unless its controller pays {4}."`
      if iterLow0 == "spell and ability your opponents control" ||
          iterLow0 == "spell or ability your opponents control" then
        let (v, ctx1) := ctx.allocLoopVar
        let iterCtx : DiscourseCtx := { ctx1 with lastSubject? := some (.stepObjects v) }
        if let some (body0, _, ctx2) := parseSub iterCtx bodyStr then
          let body :=
            ({ onInstrPost := fun
                | .stack (.counterStack o ex fc bf? _ af th we ep) =>
                  .stack (.counterStack o ex fc bf? true af th we ep)
                | other => other } : AstTransform).mapInstruction body0
          return some (.forEach (.eachObject (.inZones .stack (.controlledBy .opponent))) v body, true, { ctx2 with nextVarIdx := ctx.nextVarIdx })
      if iterLow0 == "of them" && (lower bodyStr).contains "reselect which player or permanent " then
        let subj := ctx.lastSubject?.getD .allTargets
        let isOpt := (lower bodyStr).startsWith "you may "
        return some (.permanent (.reselectAttackTarget subj isOpt), false, ctx)
      if iterLow0 == "opponent you attacked this turn" then
        if let some (.create (.tokens who cnt sp mods), bC, ctxC) := parseSub ctx bodyStr then
          let mult := ValueExpr.playerMetric .opponentsAttackedThisTurn .you
          let total := if cnt == .const 1 then mult else .binary .mul cnt mult
          return some (.create (.tokens who total sp mods), bC, ctxC)
      if iterLow0 == "card you've discarded this turn" || iterLow0 == "card you discarded this turn" then
        if let some (.create (.tokens who cnt sp mods), bC, ctxC) := parseSub ctx bodyStr then
          let mult := ValueExpr.playerMetric .cardsDiscardedThisTurn .you
          let total := if cnt == .const 1 then mult else .binary .mul cnt mult
          return some (.create (.tokens who total sp mods), bC, ctxC)
      if iterLow0 == "creature in your party" then
        let mult := ValueExpr.playerMetric .partySize .you
        if let some (innerB, bC, ctxC) := parseSub ctx bodyStr then
          match innerB with
          | .create (.tokens who cnt sp mods) =>
            let total := if cnt == .const 1 then mult else .binary .mul cnt mult
            return some (.create (.tokens who total sp mods), bC, ctxC)
          | .player (.drawCards who cnt) =>
            let total := if cnt == .const 1 then mult else .binary .mul cnt mult
            return some (.player (.drawCards who total), bC, ctxC)
          | .life (.gain who cnt) =>
            let total := if cnt == .const 1 then mult else .binary .mul cnt mult
            return some (.life (.gain who total), bC, ctxC)
          | .life (.lose who cnt) =>
            let total := if cnt == .const 1 then mult else .binary .mul cnt mult
            return some (.life (.lose who total), bC, ctxC)
          | .permanent (.modifyCounters (.put pk cnt) obj ch?) =>
            let total := if cnt == .const 1 then mult else .binary .mul cnt mult
            return some (.permanent (.modifyCounters (.put pk total) obj ch?), bC, ctxC)
          | _ => pure ()
      if iterLow0 == "time you descended this turn" || iterLow0 == "time you've descended this turn" ||
          iterLow0 == "time you have descended this turn" then
        let mult := ValueExpr.playerMetric .timesDescendedThisTurn .you
        if let some (innerB, bC, ctxC) := parseSub ctx bodyStr then
          match innerB with
          | .create (.tokens who cnt sp mods) =>
            let total := if cnt == .const 1 then mult else .binary .mul cnt mult
            return some (.create (.tokens who total sp mods), bC, ctxC)
          | .player (.drawCards who cnt) =>
            let total := if cnt == .const 1 then mult else .binary .mul cnt mult
            return some (.player (.drawCards who total), bC, ctxC)
          | .life (.gain who cnt) =>
            let total := if cnt == .const 1 then mult else .binary .mul cnt mult
            return some (.life (.gain who total), bC, ctxC)
          | .life (.lose who cnt) =>
            let total := if cnt == .const 1 then mult else .binary .mul cnt mult
            return some (.life (.lose who total), bC, ctxC)
          | _ => pure ()
      if iterLow0 == "spell you've cast this turn" || iterLow0 == "spell you cast this turn" then
        if let some (.create (.tokens who cnt sp mods), bC, ctxC) := parseSub ctx bodyStr then
          let mult := ValueExpr.aggregate .count .one (.spellsCastThisTurn .you false)
          let total := if cnt == .const 1 then mult else .binary .mul cnt mult
          return some (.create (.tokens who total sp mods), bC, ctxC)
      if iterLow0.startsWith "mana from " then
        if let some mult := parseValueExpr ("for each " ++ iterStr0) then
          if let some (.create (.tokens who cnt sp mods), bC, ctxC) := parseSub ctx bodyStr then
            let total := if cnt == .const 1 then mult else .binary .mul cnt mult
            return some (.create (.tokens who total sp mods), bC, ctxC)
      if iterLow0.contains " spent to cast " then
        if let some mult := parseValueExpr ("for each " ++ iterStr0) then
          let bLow := lower (cleanClause bodyStr)
          if bLow == "draw a card" || bLow == "you draw a card" then
            return some (.player (.drawCards .you mult), true, ctx)
          if bLow == "each opponent discards a card" then
            let (v, ctx1) := ctx.allocLoopVar
            let ch : MoveChoiceSpec := { chooser := .player (.stepPlayers v), count := .exact mult }
            let discI := Instruction.moveZone (.inZones (.handOf (.stepPlayers v)) .anyObject) .graveyard .discard { choice? := some ch }
            return some (.forEach (.eachPlayer .opponent) v discI, true, ctx1)
          if bLow == "it gets +1/+0 and gains trample and haste until end of turn" ||
              bLow == "this creature gets +1/+0 and gains trample and haste until end of turn" ||
              bLow == "this permanent gets +1/+0 and gains trample and haste until end of turn" then
            let buffI : Instruction :=
              .installEffect (.applyContinuous .untilEndOfTurn .this
                (.all #[.modifyPT mult (.const 0), .grantKeywords #[.simple .haste, .simple .trample]]))
            return some (.ifCond (.cmp .ge mult (.const 1)) buffI .noop, false, ctx)
          if let some (.permanent (.modifyCounters (.put pk (.const 1) ch?) obj c2), bC, ctxC) := parseSub ctx bodyStr then
            return some (.permanent (.modifyCounters (.put pk mult ch?) obj c2), bC, ctxC)
      if let some (ctrStr, onStr) := splitFirstCI? iterStr0 " counter on " then
        let onLow := lower (cleanClause onStr)
        if onLow == "it" || onLow == "this" || onLow.startsWith "this " then
          let kWords := (splitWordsRaw ctrStr).toList.map lower
          if let some (k, consumed) := CounterKind.ofPrefix kWords then
            if consumed == kWords.length then
              let mult : ValueExpr := .counterCount (some k) .this
              if let some (innerB, bB, ctxB) := parseSub ctx bodyStr then
                match innerB with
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
                | .permanent (.modifyCounters (.put pk c0) obj ch?) =>
                  let total := if c0 == .const 1 then mult else .binary .mul c0 mult
                  return some (.permanent (.modifyCounters (.put pk total) obj ch?), bB, ctxB)
                | .forEach (.eachPlayer _ _) _ (.unlessPays ..) | .unlessPays .. =>
                  let (vLoop, ctxL) := ctxB.allocLoopVar
                  return some (.forEach (.repeatTimes mult) vLoop innerB, bB, ctxL)
                | _ => pure ()
      let bodyLow := lower bodyStr
      let bodyRefsPerObjectOwner :=
        bodyLow.contains "its controller" || bodyLow.contains "its owner" ||
        bodyLow.contains "their controller" || bodyLow.contains "their owner" ||
        bodyLow.contains "copy of it" || bodyLow.contains "copy of that"
      if iterLow0 == "card you put on top of your library" ||
          iterLow0 == "card you put on top of your library this way" then
        if let some vSurveil := ctx.lastActionVar? then
          if let some (innerB, bB, ctxB) := parseSub ctx bodyStr then
            let (vLoop, ctxL) := ctxB.allocLoopVar
            return some (.forEach (.repeatTimes (.stepMetric .putOnTopCount vSurveil)) vLoop innerB, bB, ctxL)
      if iterLow0.endsWith " this way" && !bodyRefsPerObjectOwner then
        if ctx.lastActionVar?.isSome then
          if let some mult := parseStepWayCountValue? ctx iterStr0 (filterNonCards := true) then
            if let some (innerB, bB, ctxB) := parseSub ctx bodyStr then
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
      let (iterNoSim, isSim) :=
        match dropSuffixCI? iterStr0 " simultaneously" with
        | some a => (a, true)
        | none => (iterStr0, false)
      let iterStr := ((dropPrefixCI? iterNoSim "a ").orElse fun _ => dropPrefixCI? iterNoSim "an ") |>.getD iterNoSim
      if !isSim then
        let pfFilter? : Option PlayerFilter :=
          if iterLow0 == "other player" then some .opponent
          else (parsePlayerFilter? iterNoSim).orElse (fun _ => parsePlayerFilter? iterStr)
        if let some pfFilter := pfFilter? then
          if pfFilter == .opponent || pfFilter == .any then
            let slotsBefore := ctx.slots.size
            let probeCtx := { ctx with lastPlayer? := some (.matching .anyPlayer .thatPlayer) }
            if let some (bodyT, bT, ctxT) := parseSub probeCtx bodyStr then
              if hslots : ctxT.slots.size = slotsBefore + 1 then
                let slot := ctxT.slots[slotsBefore]
                if slot.domain != slot.domain.substitutePlayerFilter .thatPlayer .you then
                  let normDom :=
                    if pfFilter == .opponent then
                      slot.domain.substitutePlayerFilter .thatPlayer .opponent
                    else slot.domain
                  let newSlot : TargetSlot := { slot with domain := normDom, forEach? := some pfFilter }
                  let slots' := ctxT.slots.set slotsBefore newSlot (by omega)
                  let lastSubj' := if ctxT.lastSubject? == some (.target slotsBefore) then some .allTargets else ctxT.lastSubject?
                  return some (replaceTargetSlotWithAll slotsBefore bodyT, bT, { ctxT with slots := slots', lastSubject? := lastSubj' })
      let (v, ctx1) := ctx.allocLoopVar
      if let some (pf, iterCtx) :=
          (if iterLow0 == "of them" || iterLow0 == "each target" || iterLow0 == "of those cards" then
             let subj :=
               if iterLow0 == "of those cards" then
                 ctx.lastActionVar?.map ObjectExpr.stepObjects |>.orElse (fun _ => ctx.lastSubject?) |>.getD .allTargets
               else ctx.lastSubject?.getD (if ctx.isTrigger && ctx.slots.isEmpty then .triggerSubject else .allTargets)
             some (ForEachSpec.eachObject subj, { ctx1 with lastSubject? := some (.stepObjects v) })
           else if iterLow0 == "other opponent" || iterLow0 == "an opponent who does not (is the defending player)" ||
               iterLow0 == "opponent who does not (is the defending player)" then
             some (ForEachSpec.eachPlayer { relation := .opponent, pred := .not .isDefendingPlayer } isSim,
               { ctx1 with lastPlayer? := some (.stepPlayers v) })
           else match parsePlayerFilter? iterNoSim |>.orElse (fun _ => parsePlayerFilter? iterStr) with
           | some pf => some (ForEachSpec.eachPlayer pf isSim, { ctx1 with lastPlayer? := some (.stepPlayers v) })
           | none =>
             match parseObjWithCtx ctx1 iterStr0 with
             | some (oe, c2) =>
               let oeNorm :=
                 match oe with
                 | .allTargets =>
                   if hc2 : c2.slots.size = 1 then
                     if iterLow0.contains "target " then
                       match c2.slots[0].count with
                       | .between _ _ => ObjectExpr.target 0
                       | _ => oe
                     else oe
                   else oe
                 | _ => oe
               let cmpDiff? : Option (ValueExpr × ValueExpr) :=
                 match oeNorm with
                 | .inZones _ pred =>
                   let atoms := match pred with | .all ps => ps | p => #[p]
                   atoms.findSome? fun
                     | .stat sk .gt rhsV _ =>
                       let substCand : ExprTransform := { onObjectExpr := fun | .candidate => .stepObjects v | o => o }
                       some (.objectStat sk (.stepObjects v), substCand.mapValueExpr rhsV)
                     | _ => none
                 | _ => none
               some (ForEachSpec.eachObject oeNorm, { c2 with lastSubject? := some (.stepObjects v), lastCmpDiff? := cmpDiff?.orElse (fun _ => c2.lastCmpDiff?) })
             | none =>
               if iterLow0 == "target" then some (.eachTargetSlot, ctx1)
               else none) then
        if let some (body, _, ctx2) := parseSub iterCtx bodyStr then
          let isOptPutFromHand :=
            match body with
            | .optional _ none (.moveZone (.inZones { zones := #[.hand], .. } _) (.battlefield _) .put _) .noop _ => true
            | _ => false
          if isOptPutFromHand then
            return some (.forEach pf v body, false, { ctx2 with lastActionVar? := ctx.lastActionVar?, nextVarIdx := ctx.nextVarIdx })
          return some (.forEach pf v body, true, { ctx2 with nextVarIdx := ctx.nextVarIdx })
  return none

@[noinline] private def parseThenSplitClause?
    (parseSub : DiscourseCtx → String → Option (Instruction × Bool × DiscourseCtx))
    (ctx : DiscourseCtx) (sl0 : LowerSlice) : Option (Instruction × Bool × DiscourseCtx) := Id.run do
  if let some (lhs, rhs0) := sl0.splitFirstLow? ", then " then
    let lhsLow := lower lhs
    let rhsLow := lower rhs0
    if lhsLow.startsWith "if " && lhsLow.contains ", " then
      return none
    if (rhsLow == "shuffle" || rhsLow == "shuffle your library" || rhsLow == "shuffle their library") &&
        (lhsLow.contains " may each search " || lhsLow.contains " may search ") then
      return none
    -- Keep `"you may discard your hand, then draw ..."` under a single `optional` (`Clive, Ifrit's Dominant`)
    if lhsLow == "you may discard your hand" && rhsLow.startsWith "draw " then
      return none
    -- CR 701.42 Meld: `"exile them, then meld them into <MeldCard>"` / `"exile this permanent and <partner>, then meld them into <MeldCard>"`
    if let some meldName := dropPrefixCI? rhs0 "meld them into " then
      if let some meldCard := NamedMeldCard.ofName? meldName then
        let partnerPred? : Option ObjectPred :=
          if lhsLow == "exile them" then
            match meldCard with
            | .ragnarokDivineDeliverance => some (.all #[.hasType .creature, .named (.literal "Fang, Fearless l'Cie")])
            | .briselaVoiceOfNightmares => some (.all #[.hasType .creature, .named (.literal "Bruna, the Fading Light")])
            | .chitteringHost => some (.all #[.hasType .creature, .named (.literal "Midnight Scavengers")])
            | .hanweirTheWrithingTownship => some (.all #[.hasType .creature, .named (.literal "Hanweir Garrison")])
            | .mishraLostToPhyrexia => some (.all #[.combatRole .attacking, .hasType .creature, .named (.literal "Phyrexian Dragon Engine")])
            | .titaniaGaeaIncarnate => some (.all #[.hasType .land, .named (.literal "Argoth, Sanctum of Nature")])
            | .urzaPlaneswalker => some (.all #[.hasType .artifact, .named (.literal "The Mightstone and Weakstone")])
          else if let some afterEx := dropPrefixCI? lhs "exile " then
            match splitFirstUnquotedCI? afterEx " and " with
            | some (a, b) =>
              if DiscourseCtx.isSelfPhrase a then (parseNounPhrase b).map (·.filter.pred)
              else none
            | none => none
          else none
        if let some pp := partnerPred? then
          return some (.permanent (.meld pp meldCard), true, ctx)
    -- Keep `"each opponent/player <verb1>, then <verb2>"` inside a single `forEach` (`Vile Mutilator`)
    let is3rdSgThenVerb :=
      rhsLow.startsWith "sacrifices " || rhsLow.startsWith "discards " || rhsLow.startsWith "draws " ||
      rhsLow.startsWith "loses " || rhsLow.startsWith "gains " || rhsLow.startsWith "mills " ||
      rhsLow.startsWith "exiles " || rhsLow.startsWith "shuffles " || rhsLow.startsWith "puts "
    if is3rdSgThenVerb then
      for (pfx, pf) in #[("each opponent ", PlayerFilter.opponent), ("each player ", PlayerFilter.any)] do
        if let some restP := dropPrefixCI? lhs pfx then
          let (v, ctx1) := ctx.allocLoopVar
          let loopCtx : DiscourseCtx := { ctx1 with lastPlayer? := some (.stepPlayers v) }
          if let some (i1, b1, ctx2) := parseSub loopCtx ("that player " ++ restP) then
            if let some (i2, b2, ctx3) := parseSub ctx2 ("that player " ++ rhs0) then
              return some (.forEach (.eachPlayer pf) v (flattenInstrSeq #[i1, i2]), b1 || b2, ctx3)
    if let some (i1, b1, ctx1) := parseSub ctx lhs then
      -- Fold immediate flicker (`"Exile <obj>, then return it to the battlefield under ..."`) into `DelayedReturnSpec.immediately`
      let rl0 := (lower rhs0).replace " (front face up)" "" |>.replace "(front face up)" "" |>.trimAscii.copy
      let isImmFlickerRhs :=
        (rl0.startsWith "return it to the battlefield" || rl0.startsWith "return it onto the battlefield" ||
         rl0.startsWith "return them to the battlefield" || rl0.startsWith "return them onto the battlefield" ||
         rl0.startsWith "return that card to the battlefield" || rl0.startsWith "return that card onto the battlefield" ||
         rl0.startsWith "return those cards to the battlefield" || rl0.startsWith "return those cards onto the battlefield") &&
        !rl0.contains "at the beginning of" && !rl0.contains "with "
      if isImmFlickerRhs then
        let tap := rl0.contains " tapped"
        let atk := rl0.contains "attacking"
        let xform := rl0.contains "transformed" || rl0.contains "converted"
        let retOwner : DestOwnerSpec :=
          if rl0.contains "under your control" then .controller
          else if rl0.contains "under an opponent's control" || rl0.contains "under an opponent of your choice's control" then
            .player (.chosenBy .you (.exact 1) .opponent)
          else .owner
        let patchExile : Instruction → Option Instruction
          | .moveZone exObj .exile .exile exMods =>
            if exMods.delayedReturn?.isNone then
              some (.moveZone exObj .exile .exile { exMods with delayedReturn? := some (.immediately tap retOwner atk), enterTransformed := exMods.enterTransformed || xform })
            else none
          | .optional w c (.moveZone exObj .exile .exile exMods) .noop mt =>
            if exMods.delayedReturn?.isNone then
              some (.optional w c (.moveZone exObj .exile .exile { exMods with delayedReturn? := some (.immediately tap retOwner atk), enterTransformed := exMods.enterTransformed || xform }) .noop mt)
            else none
          | .ifCond cond (.moveZone exObj .exile .exile exMods) .noop =>
            if exMods.delayedReturn?.isNone then
              some (.ifCond cond (.moveZone exObj .exile .exile { exMods with delayedReturn? := some (.immediately tap retOwner atk), enterTransformed := exMods.enterTransformed || xform }) .noop)
            else none
          | _ => none
        if let some patched := patchExile i1 then
          return some (patched, b1, ctx1)
      let rhsRefsDraw := (lower rhs0).contains "drawn this way"
      let shouldBindI1 := b1 && !(rhsRefsDraw && match i1 with | .permanent (.modifyCounters ..) => true | _ => false)
      let (v1?, ctxMid0) := if shouldBindI1 then let (v, c) := ctx1.allocVar; (some v, c) else (none, ctx1)
      -- Fold `", then you may cast/play ..."` directly onto preceding `.moveZone _ .exile .exile` (`Etali, Primal Storm`)
      match i1, v1? with
      | .moveZone exObj .exile .exile exMods, some v1 =>
        if exMods.grantPlayPerm?.isNone then
          if let some (playObj, gpp, ctx2) := parseGrantPlayPermClause? ctxMid0 rhs0 then
            if playObj == .stepObjects v1 || playObj == exObj then
              let ctxFold := { ctx2 with nextVarIdx := ctx1.nextVarIdx, lastActionVar? := ctx1.lastActionVar? }
              return some (.moveZone exObj .exile .exile { exMods with grantPlayPerm? := some gpp }, b1, ctxFold)
      | _, _ => pure ()
      let ctxMid :=
        match v1?, i1 with
        | some v, .player (.choose _ .color)
        | some v, .player (.choose _ .colorOrColorless) =>
          { ctxMid0 with lastColorVar? := some v }
        | some v1, .moveZone _ (.battlefield _) _ _ =>
          if (lower rhs0).contains "to that token" && ctx.lastActionVar?.isSome then
            { ctxMid0 with lastSubject? := some (.stepObjects v1), lastActionVar? := ctx.lastActionVar? }
          else ctxMid0
        | some _, .create (.tokens _ cnt _ _) =>
          if cnt != .const 1 then { ctxMid0 with lastActionIsPlural := true } else ctxMid0
        | some v, .installEffect (.applyContinuous _ obj (.gainControl .you)) =>
          let subj' := match obj with | .target _ => ctxMid0.lastSubject? | _ => some (.stepObjects v)
          { ctxMid0 with lastPlayer? := some (.stepPlayers v), lastSubject? := subj' }
        | some v, .player (.bolster ..)
        | some v, .optional _ none (.player (.bolster ..)) .noop _ =>
          { ctxMid0 with lastSubject? := some (.stepObjects v) }
        | _, .player (.explore obj _) =>
          { ctxMid0 with lastSubject? := some obj }
        | _, _ =>
          if ctx.lastActionWasControl && !ctxMid0.lastActionWasControl then
            { ctxMid0 with lastActionWasControl := true }
          else ctxMid0
      let rl := lower rhs0
      let rhs :=
        if rl.startsWith "searches " || rl.startsWith "discards " || rl.startsWith "draws " ||
            rl.startsWith "loses " || rl.startsWith "gains " || rl.startsWith "sacrifices " ||
            rl.startsWith "mills " || rl.startsWith "exiles " || rl.startsWith "shuffles " ||
            rl.startsWith "fateseals " || rl == "time travels" || rl.startsWith "time travels " ||
            rl == "learns" || rl.startsWith "learns " then
          "that player " ++ rhs0
        else rhs0
      if let some (i2Raw, b2, ctx2) := parseSub ctxMid rhs then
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
  return none

@[noinline] private def parseUnlessClause?
    (parseSub : DiscourseCtx → String → Option (Instruction × Bool × DiscourseCtx))
    (ctx : DiscourseCtx) (sl0 : LowerSlice) : Option (Instruction × Bool × DiscourseCtx) := Id.run do
  if let some (actStr, unlessTail) := sl0.splitFirstLow? " unless " then
    -- Tresserhorn's Lord / Satya, Aetherflux Genius: `"<act> unless you <compound cost>"`
    if let some costStr := dropPrefixCI? unlessTail "you " then
      if let some valStr := dropPrefixCI? (cleanClause costStr) "pay an amount of {e} equal to " then
        if let some (act, b1, ctx1) := parseSub ctx actStr then
          let subjCtx :=
            match act with
            | .moveZone obj .. => if obj != .this then { ctx1 with lastSubject? := some obj } else ctx1
            | _ => ctx1
          if let some v := parseValueWithCtx subjCtx valStr then
            return some (.unlessPays .you (CostSpec.ofItem (.payPlayerCounters (.count v) .energy)) act, b1, ctx1)
      let costNorm := replaceCardNameOutsideQuotes costStr ctx.cardName "this permanent"
      if let some cost0 := parseCostSpec costNorm then
        if let some (act, b1, ctx1) := parseSub ctx actStr then
          let mut ctx2 := ctx1
          let mut items' : Array CostItem := #[]
          for it in cost0.items do
            match it with
            | .havePlayerDraw (.target _) cnt =>
              let pf : PlayerFilter :=
                if (lower costStr).contains "target opponent" then .opponent else .any
              let (slotIdx, cNext) := ctx2.pushTargetSlot { domain := .player pf }
              ctx2 := cNext
              items' := items'.push (.havePlayerDraw (.target slotIdx) cnt)
            | other => items' := items'.push other
          return some (.unlessPays .you { cost0 with items := items' } act, b1, ctx2)
    if let some (payerStr, costStr) := splitFirstUnquotedCI? unlessTail " pays " then
      if let some (act, b1, ctx1) := parseSub ctx actStr then
        if let some (payer, ctx2) := parsePlayerWithCtx ctx1 payerStr then
          let costNorm := replaceCardNameOutsideQuotes costStr ctx.cardName "this permanent"
          if let some valStr := dropPrefixCI? costNorm "mana equal to " then
            if let some v := parseValueWithCtx ctx2 valStr then
              return some (.unlessPays payer (CostSpec.ofItem (.payGenericValue v)) act, b1, ctx2)
          if let some cost := (parseCostSpec costNorm).orElse (fun _ => parseCostSpec ("pay " ++ costNorm)) then
            return some (.unlessPays payer cost act, b1, ctx2)
    if let some (payerStr, hasRest) := splitFirstUnquotedCI? unlessTail " has " then
      if let some (act, b1, ctx1) := parseSub ctx actStr then
        if let some (payer, ctx2) := parsePlayerWithCtx ctx1 payerStr then
          let costNorm := replaceCardNameOutsideQuotes ("has " ++ hasRest) ctx.cardName "this permanent"
          if let some cost := parseCostSpec costNorm then
            return some (.unlessPays payer cost act, b1, ctx2)
    if let some (payerStr, sacRest) := splitFirstUnquotedCI? unlessTail " sacrifices " then
      if lower (cleanClause sacRest) == "it" then
        if let some (act, b1, ctx1) := parseSub ctx actStr then
          if let some (payer, ctx2) := parsePlayerWithCtx ctx1 payerStr then
            let subj := ctx2.lastSubject?.getD (ctx1.lastSubject?.getD .this)
            let cost : CostSpec :=
              match subj with
              | .target i => CostSpec.ofItem (.sacrifice (.exact 1) (.filter (.sameAs (.target i))))
              | _ => CostSpec.ofItem (.sacrifice (.exact 1) .self)
            return some (.unlessPays payer cost act, b1, ctx2)
    if let some costStr := (dropPrefixCI? unlessTail "they ").orElse (fun _ => dropPrefixCI? unlessTail "that player ") then
      let costNorm0 := replaceCardNameOutsideQuotes costStr ctx.cardName "this permanent"
      let normThirdVerb (seg : String) : String :=
        let s := seg.trimAscii.copy
        let pairs : Array (String × String) := #[
          ("sacrifices ", "sacrifice "), ("discards ", "discard "), ("pays ", "pay "),
          ("exiles ", "exile "), ("taps ", "tap "), ("returns ", "return "),
          ("removes ", "remove "), ("mills ", "mill ")
        ]
        pairs.foldl (fun acc (a, b) =>
          match dropPrefixCI? acc a with
          | some r => b ++ r
          | none => acc) s
      let costNorm :=
        String.intercalate " or " ((costNorm0.splitOn " or ").map fun orSeg =>
          String.intercalate ", " ((orSeg.splitOn ", ").map normThirdVerb))
      if let some cost := parseCostSpec costNorm then
        let aLow := lower actStr
        if aLow.startsWith "each opponent " || aLow.startsWith "each player " then
          let pf : PlayerFilter := if aLow.startsWith "each opponent " then .opponent else .any
          let restAct := (dropPrefixCI? actStr "each opponent ").orElse (fun _ => dropPrefixCI? actStr "each player ") |>.getD actStr
          let (v, ctx1) := ctx.allocLoopVar
          if let some (act, b1, ctx2) := parseSub { ctx1 with lastPlayer? := some (.stepPlayers v) } ("that player " ++ restAct) then
            return some (.forEach (.eachPlayer pf) v (.unlessPays (.stepPlayers v) cost act), b1, ctx2)
        else if let some (act, b1, ctx1) := parseSub ctx actStr then
          let payer := ctx1.lastPlayer?.getD .opponents
          return some (.unlessPays payer cost act, b1, ctx1)
    let normThirdVerb2 (seg : String) : String :=
      let s := seg.trimAscii.copy
      let pairs : Array (String × String) := #[
        ("sacrifices ", "sacrifice "), ("discards ", "discard "), ("pays ", "pay "),
        ("exiles ", "exile "), ("taps ", "tap "), ("returns ", "return "),
        ("removes ", "remove "), ("mills ", "mill ")
      ]
      pairs.foldl (fun acc (a, b) =>
        match dropPrefixCI? acc a with
        | some r => b ++ r
        | none => acc) s
    for (verb3, verb1) in #[(" sacrifices ", "sacrifice "), (" discards ", "discard "),
        (" exiles ", "exile "), (" taps ", "tap "), (" returns ", "return "),
        (" removes ", "remove "), (" mills ", "mill ")] do
      if let some (payerStr, costTail) := splitFirstUnquotedCI? unlessTail verb3 then
        let costNorm0 := replaceCardNameOutsideQuotes (verb1 ++ costTail) ctx.cardName "this permanent"
        let costNorm :=
          String.intercalate " or " ((costNorm0.splitOn " or ").map fun orSeg =>
            String.intercalate ", " ((orSeg.splitOn ", ").map normThirdVerb2))
        if let some cost := parseCostSpec costNorm then
          if let some (act, b1, ctx1) := parseSub ctx actStr then
            if let some (payer, ctx2) := parsePlayerWithCtx ctx1 payerStr then
              return some (.unlessPays payer cost act, b1, ctx2)
    if !((lower actStr).startsWith "discard " && (lower unlessTail).startsWith "you discard ") then
      if let some cond := parseInstrCondition? unlessTail ctx.cardName (some ctx) then
        if let some (act, b1, ctx1) := parseSub ctx actStr then
          return some (.ifCond (.not cond) act .noop, b1, ctx1)
  return none

@[noinline] private def parseIfCondClause?
    (parseSub : DiscourseCtx → String → Option (Instruction × Bool × DiscourseCtx))
    (ctx : DiscourseCtx) (sl0 : LowerSlice) : Option (Instruction × Bool × DiscourseCtx) := Id.run do
  if sl0.low == "if you lost life this way, draw that many cards" ||
      sl0.low == "if you lost life this way, you draw that many cards" then
    let v := ctx.lastActionVar?.getD ⟨0⟩
    return some (.ifCond (.cmp .gt (.stepMetric .controllerLifeLost v) (.const 0))
      (.player (.drawCards .you (.stepMetric .controllerLifeLost v) false)) .noop, true, ctx)
  if let some ifRest := sl0.dropPrefixLow? "if " then
    for split? in #[splitFirstUnquotedCI? ifRest ", ", splitLastUnquotedCI? ifRest ", "] do
      if let some (condStr0, thenStr) := split? then
        let c0Low := lower condStr0
        let (condStr, ctxPre) : String × DiscourseCtx :=
          if c0Low.startsWith "target player's " then
            let (idx, c1) := ctx.pushTargetSlot { domain := .player .any }
            ("that player's " ++ (condStr0.drop "target player's ".length).copy, { c1 with lastPlayer? := some (.target idx) })
          else if c0Low.startsWith "target opponent's " then
            let (idx, c1) := ctx.pushTargetSlot { domain := .player .opponent }
            ("that player's " ++ (condStr0.drop "target opponent's ".length).copy, { c1 with lastPlayer? := some (.target idx) })
          else if c0Low.startsWith "target player " then
            let (idx, c1) := ctx.pushTargetSlot { domain := .player .any }
            ("that player " ++ (condStr0.drop "target player ".length).copy, { c1 with lastPlayer? := some (.target idx) })
          else if c0Low.startsWith "target opponent " then
            let (idx, c1) := ctx.pushTargetSlot { domain := .player .opponent }
            ("that player " ++ (condStr0.drop "target opponent ".length).copy, { c1 with lastPlayer? := some (.target idx) })
          else (condStr0, ctx)
        let targetChosenTypeRes? : Option (Condition × DiscourseCtx) :=
          if c0Low.startsWith "target " && c0Low.endsWith " is the chosen type" then
            match dropSuffixCI? condStr0 " is the chosen type" >>= parseTargetSlot with
            | some slot =>
              let (idx, c1) := ctx.pushTargetSlot slot
              some (.exists (.filter (.target idx) (.hasSubtype .chosenOnSource)), { c1 with lastSubject? := some (.target idx) })
            | none => none
          else none
        let (condOpt?, ctxPre) : Option Condition × DiscourseCtx :=
          match targetChosenTypeRes? with
          | some (c, c1) => (some c, c1)
          | none => (parseInstrCondition? condStr ctxPre.cardName (some ctxPre), ctxPre)
        if let some cond := condOpt? then
          let condCtx :=
            match cond with
            | .cmp _ (.counterCount (some k) obj) _ =>
              if obj == .this then { ctxPre with lastCounterKind? := some k, lastSubject? := some .this }
              else { ctxPre with lastCounterKind? := some k }
            | .all #[.exists .this, .cmp _ (.counterCount (some k) .this) _]
            | .all #[.cmp _ (.counterCount (some k) .this) _, .exists .this] =>
              { ctxPre with lastCounterKind? := some k, lastSubject? := some .this }
            | .cmp .lt (.playerMetric .poisonCounters _) (.const cap) => { ctxPre with diffThreshold? := some cap }
            | .cmp _ v@(.manaSpent _ _ _ _) _ => { ctxPre with condValueRef? := some v }
            | .cmp _ v@(.stepMetric .excessDamage _) _ => { ctxPre with condValueRef? := some v }
            | .cmp .gt a b => { ctxPre with lastCmpDiff? := some (a, b) }
            | .cmp .lt a b => { ctxPre with lastCmpDiff? := some (b, a) }
            | .playerPred (.stepPlayers v) .any => { ctxPre with lastPlayer? := some (.stepPlayers v) }
            | .exists (.filter .costPaidObjects _) => { ctxPre with lastSubject? := some .costPaidObjects }
            | .exists (.filter .this _) => { ctxPre with lastSubject? := some .this }
            | .castPred (.castFrom _ .this _) =>
              let tl := lower thenStr
              let hasTargetSubj := match ctxPre.lastSubject? with | some (.target _) => true | _ => false
              if !tl.contains "this way" && !tl.contains "those " && !tl.contains "them" &&
                  !tl.contains "they" && !tl.contains "that token" && !tl.contains "that card" && !hasTargetSubj then
                { ctxPre with lastSubject? := some .this, lastActionVar? := none }
              else ctxPre
            | _ => ctxPre
          if let some (tInstr, tb, ctx1) := parseSub condCtx thenStr then
            let ctx2 :=
              match cond with
              | .castPred (.wasKicked _) | .castPred (.wasBargained _) | .castPred (.giftPromised _)
              | .castPred (.teamworkPaid _) | .castPred (.sneakPaid _)
              | .castPred (.beamMeUpPaid _) | .castPred (.impendingPaid _)
              | .castPred (.additionalCostPaid _) | .castPred (.beheld _ _) =>
                if ctx1.slots.size > ctxPre.slots.size then
                  let slots' := Id.run do
                    let mut arr := ctx1.slots
                    for j in [ctxPre.slots.size : arr.size] do
                      if hj : j < arr.size then
                        if arr[j].onlyIf?.isNone then
                          arr := arr.set j { arr[j] with onlyIf? := some cond } hj
                    return arr
                  { ctx1 with slots := slots' }
                else ctx1
              | _ => ctx1
            let isOptMoveLastVar :=
              match ctx.lastActionVar?, tInstr with
              | some prevV, .optional _ none (.moveZone (.stepObjects v) _ _ _) .noop _ => v == prevV
              | some prevV, .permanent (.modifyCounters _ (.stepObjects v) _) => v == prevV
              | _, _ => false
            if isOptMoveLastVar then
              return some (.ifCond cond tInstr .noop, false, { ctx2 with lastActionVar? := ctx.lastActionVar? })
            return some (.ifCond cond tInstr .noop, tb, ctx2)
  return none

@[noinline] private def parseMayClause?
    (parseSub : DiscourseCtx → String → Option (Instruction × Bool × DiscourseCtx))
    (ctx : DiscourseCtx) (sl0 : LowerSlice) : Option (Instruction × Bool × DiscourseCtx) := Id.run do
  if let some mayRest := sl0.dropPrefixLow? "you may " then
    let ml := lower mayRest
    if ml == "forage" then
      return some (.optional .you (some .forage) .noop .noop, false, ctx)
    if ml == "pay any amount of {e}" then
      return some (.optional .you (some (CostSpec.ofItem (.payPlayerCounters .anyNumber .energy))) .noop .noop, false, ctx)
    if !ml.startsWith "cast " && !ml.startsWith "play " && !ml.startsWith "choose new targets" &&
        !ml.startsWith "activate loyalty abilities" && !ml.startsWith "reselect " then
      if let some (inner, b, ctx1) := parseSub ctx mayRest then
        match inner with
        | .permanent (.setTapped _ _ (some { count := .anyNumber, .. }))
        | .permanent (.modifyCounters (.removeAnyAmong _ _ false) ..) =>
          return some (inner, b, ctx1)
        | _ => return some (.optional .you none inner .noop, b, ctx1)
  if let some (whoStr, mayRest0) := sl0.splitFirstLow? " may " then
    if lower whoStr != "you" then
      let m0Low := lower mayRest0
      if m0Low.startsWith "play " || m0Low.startsWith "cast " then
        if let some (obj, perm, ctx1) := parseGrantPlayPermClause? ctx sl0.orig then
          return some (.stack (.mayCastOrPlay obj perm), false, ctx1)
      if let some (who, ctx1) := parsePlayerWithCtx ctx whoStr then
        match who with
        | .matching rel pred =>
          let (v, ctx2) := ctx1.allocLoopVar
          let loopCtx : DiscourseCtx := { ctx2 with lastPlayer? := some (.stepPlayers v) }
          if let some (inner0, b, ctx3) := parseSub loopCtx mayRest0 then
            let inner := bindLoopPlayerInstr v (lower mayRest0) inner0
            let isPutFromHand :=
              match inner with
              | .moveZone (.inZones { zones := #[.hand], .. } _) (.battlefield _) .put _ => true
              | _ => false
            if isPutFromHand then
              return some (.forEach (.eachPlayer { relation := rel, pred } true) v (.optional (.stepPlayers v) none inner .noop), false, { ctx3 with lastActionVar? := ctx.lastActionVar? })
            return some (.forEach (.eachPlayer { relation := rel, pred }) v (.optional (.stepPlayers v) none inner .noop), b, ctx3)
        | _ =>
          let (mayRestClean, hadEach) :=
            match dropPrefixCI? mayRest0 "each " with
            | some r => (r, true)
            | none => (mayRest0, false)
          let isMultiPlayerTarget : Bool :=
            match who with
            | .target idx =>
              match ctx1.slots[idx]? with
              | some sl => sl.count != .exact 1
              | none => false
            | _ => false
          if hadEach && isMultiPlayerTarget then
            let (v, ctx2) := ctx1.allocLoopVar
            let loopCtx : DiscourseCtx := { ctx2 with lastPlayer? := some (.stepPlayers v) }
            if let some (inner0, b, ctx3) := parseSub loopCtx mayRestClean then
              let inner :=
                match inner0 with
                | .player (.searchLibrary spec) =>
                  let zones' := { spec.zones with owner := .ofPlayer (.stepPlayers v) }
                  let dest' :=
                    match spec.dest with
                    | .battlefield .controller => DestZoneSpec.battlefield (.player (.stepPlayers v))
                    | .hand .controller => DestZoneSpec.hand (.player (.stepPlayers v))
                    | d => d
                  .player (.searchLibrary { spec with searcher := .stepPlayers v, zones := zones', dest := dest' })
                | other => bindLoopPlayerInstr v (lower mayRestClean) other
              return some (.forEach (.eachPlayer { relation := .anyPlayer, pred := .matchesExpr who }) v
                (.optional (.stepPlayers v) none inner .noop), b, ctx3)
          let tryInner :=
            (parseSub { ctx1 with lastPlayer? := some who } mayRestClean).orElse fun _ =>
              match dropPrefixCI? mayRestClean (whoStr ++ " ") with
              | some r => parseSub ctx1 r
              | none => none
          if let some (inner0, b, ctx2) := tryInner then
            let inner :=
              match inner0 with
              | .player (.drawCards .you n) => .player (.drawCards who n)
              | .permanent (.exert obj none) => .permanent (.exert obj (some who))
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
  return none

@[noinline] private def parseCompoundClause?
    (parseAtom parseSub : DiscourseCtx → String → Option (Instruction × Bool × DiscourseCtx))
    (ctx : DiscourseCtx) (sl0 : LowerSlice) : Option (Instruction × Bool × DiscourseCtx) := Id.run do
  -- Per-player compound actions (`"each opponent discards a card, loses 2 life, and exiles ..."`,
  -- `"each opponent sacrifices a creature of their choice and loses 3 life"`)
  for (pfx, pf) in #[("each opponent ", PlayerFilter.opponent), ("each player ", PlayerFilter.any)] do
    if let some restP := sl0.dropPrefixLow? pfx then
      let is3rdSgVerb (s : String) : Bool :=
        let l := lower s
        l.startsWith "discards " || l.startsWith "loses " || l.startsWith "gains " ||
        l.startsWith "draws " || l.startsWith "sacrifices " || l.startsWith "mills " ||
        l.startsWith "exiles " || l.startsWith "creates " || l.startsWith "puts "
      let parts? : Option (List String) :=
        match splitFirstUnquotedCI? restP ", " with
        | some (p1, p23) =>
          match splitFirstUnquotedCI? p23 ", and " with
          | some (p2, p3) =>
            if is3rdSgVerb p2 && is3rdSgVerb p3 then some [p1, p2, p3] else none
          | none => none
        | none =>
          match splitFirstUnquotedCI? restP " and " with
          | some (p1, p2) =>
            if is3rdSgVerb p2 then some [p1, p2] else none
          | none => none
      if let some parts := parts? then
        let (v, ctx1) := ctx.allocLoopVar
        let loopCtx : DiscourseCtx := { ctx1 with lastPlayer? := some (.stepPlayers v) }
        let mut curCtx := loopCtx
        let mut instrs : Array Instruction := #[]
        let mut anyBind := false
        let mut ok := true
        for p in parts do
          match parseSub curCtx ("that player " ++ p) with
          | some (pi, bi, cNext) =>
            instrs := instrs.push pi
            anyBind := anyBind || bi
            curCtx := cNext
          | none => ok := false; break
        if ok && instrs.size >= 2 then
          return some (.forEach (.eachPlayer pf) v (flattenInstrSeq instrs), anyBind, curCtx)
  -- Single-player compound `"<who> <verb1> and <verb2>"` (`North Pole Research Base`, `The Matrix of Time`)
  if let some (lhsP, rhsP) := sl0.splitFirstLow? " and " then
    let rLow := lower rhsP
    let is3rdSg :=
      rLow.startsWith "discards " || rLow.startsWith "loses " || rLow.startsWith "gains " ||
      rLow.startsWith "draws " || rLow.startsWith "sacrifices " || rLow.startsWith "mills " ||
      rLow.startsWith "exiles " || rLow.startsWith "creates " || rLow.startsWith "puts "
    if is3rdSg then
      if let some (i1, b1, ctx1) := parseAtom ctx lhsP then
        let lp? : Option PlayerExpr :=
          ctx1.lastPlayer?.orElse fun _ =>
            match i1 with
            | .player (.drawCards w ..) | .life (.lose w ..) | .life (.gain w ..)
            | .create (.tokens w ..) | .player (.scry w ..) | .player (.surveil w ..) =>
              if w != .you then some w else none
            | _ => none
        if let some lp := lp? then
          if let some (i2, b2, ctx2) := parseSub { ctx1 with lastPlayer? := some lp } ("that player " ++ rhsP) then
            return some (flattenInstrSeq #[i1, i2], b1 || b2, ctx2)
  -- Compound `"<A>, <B>, and <C>"` / `"<A>, <B>, then <C>"`
  if let some (headA, restBC) := sl0.splitFirstLow? ", " then
    let splitBC? :=
      if (lower restBC).contains ", and " then splitFirstUnquotedCI? restBC ", and "
      else if (lower restBC).contains ", then " then splitFirstUnquotedCI? restBC ", then "
      else none
    if let some (midB, tailC) := splitBC? then
      if let some (i1, b1, ctx1) := parseAtom ctx headA then
        let addPlayerSubj (s : String) : String :=
          let ml := lower s
          if ml.startsWith "lose " || ml.startsWith "gain " || ml.startsWith "draw " then "you " ++ s
          else if let some r := dropPrefixCI? s "untaps " then "untap " ++ r
          else if let some r := dropPrefixCI? s "taps " then "tap " ++ r
          else if let some r := dropPrefixCI? s "puts " then "put " ++ r
          else if ml.startsWith "discards " || ml.startsWith "loses " || ml.startsWith "gains " ||
              ml.startsWith "draws " || ml.startsWith "sacrifices " || ml.startsWith "mills " ||
              ml.startsWith "gets " then
            match ctx1.lastPlayer? with
            | some _ => "that player " ++ s
            | none => s
          else s
        if let some (i2, b2, ctx2) := parseSub ctx1 (addPlayerSubj midB) then
          if let some (i3, b3, ctx3) := parseSub ctx2 (addPlayerSubj tailC) then
            return some (flattenInstrSeq #[i1, i2, i3], b1 || b2 || b3, ctx3)

  -- Compound `"create <token> and put <counters> on it"` / `"create <token> and suspect it"` (binding the created token var so `"it"` targets the token)
  for (sep, verbPfx) in #[(" and put ", "put "), (" and suspect ", "suspect ")] do
    if let some (a, b) := sl0.splitFirstLow? sep then
      if let some (i1, b1, ctx1) := parseAtom ctx a then
        match i1 with
        | .create (.tokens ..) =>
          let (v1, ctxMid0) := ctx1.allocVar
          let ctxMid := { ctxMid0 with lastSubject? := some (.stepObjects v1) }
          if let some (i2, b2, ctx2) := parseSub ctxMid (verbPfx ++ b) then
            return some (assembleBoundSteps #[(some v1, i1), (none, i2)], b1 || b2, ctx2)
        | _ => pure ()

  -- Compound `"remove <obj> from combat and untap them"` (binding the removed creatures var so `"them"` / `"those creatures"` lock onto removed IDs)
  if let some (a, b) := sl0.splitFirstLow? " and " then
    if (lower a).startsWith "remove " && (lower a).endsWith " from combat" then
      if let some (i1@(.permanent (.removeFromCombat _)), true, ctx1) := parseAtom ctx a then
        let (v1, ctxMid0) := ctx1.allocVar
        let ctxMid := { ctxMid0 with lastSubject? := some (.stepObjects v1) }
        if let some (i2, b2, ctx2) := parseSub ctxMid b then
          return some (assembleBoundSteps #[(some v1, i1), (none, i2)], b2, ctx2)

  -- Compound `"<A>, and <B>"` / `"<A> and <B>"`
  for sep in #[", and ", " and "] do
    if let some (a, b) := sl0.splitFirstLow? sep then
      if let some (i1, b1, ctx1) := parseAtom ctx a then
        let bLowTrim := lower (cleanClause b)
        if bLowTrim == "you gain that much life" || bLowTrim == "gain that much life" then
          match i1 with
          | .damage (.deal _ _ amt _) =>
            if amt != .eventAmount then
              return some (.seq #[i1, .life (.gain .you amt)], b1, ctx1)
          | _ => pure ()
        let bindCounters :=
          b1 && (bLowTrim.contains "that much" || bLowTrim.contains "that many" || bLowTrim.contains "this way") &&
            (match i1 with | .permanent (.modifyCounters ..) => true | _ => false)
        let (vCtr?, ctx1b) :=
          if bindCounters then
            let (v, c) := ctx1.allocVar
            (some v, { c with lastActionWasCounters := true })
          else (none, ctx1)
        let bCandidate :=
          let bl := lower b
          if bl.startsWith "lose " || (bl.startsWith "gain " && !bl.startsWith "gain control ") then "you " ++ b
          else if bl.startsWith "get " then
            match ctx1b.lastPlayer? with
            | none | some .you => "you " ++ b
            | some _ => "that player " ++ b
          else if bl.startsWith "loses " || bl.startsWith "gains " || bl.startsWith "discards " || bl.startsWith "draws " ||
              bl.startsWith "gets " || bl.startsWith "sacrifice " || bl.startsWith "sacrifices " then
            match ctx1b.lastPlayer? with
            | some _ => "that player " ++ b
            | none => b
          else if bl.startsWith "can't " then
            (if ctx1b.lastSubject?.isSome then "it " else "this permanent ") ++ b
          else if let some uRest := dropPrefixCI? b "untaps " then
            "untap " ++ uRest
          else b
        if let some (i2, b2, ctx2) := parseSub ctx1b bCandidate then
          if let some v := vCtr? then
            return some (assembleBoundSteps #[(some v, i1), (none, i2)], b2, ctx2)
          return some (flattenInstrSeq #[i1, i2], b1 || b2, ctx2)

  -- Resolution-time 2-mode choice `"<A> or <B>"` when neither branch targets (`Ghostly Dancers`)
  if let some (a, b) := sl0.splitFirstLow? " or " then
    if let some (i1, _, ctx1) := parseAtom ctx a then
      if ctx1.slots.size == ctx.slots.size then
        if let some (i2, _, ctx2) := parseSub ctx b then
          if ctx2.slots.size == ctx.slots.size then
            return some (.chooseModes {
              minModes := .const 1
              maxModes := .const 1
              chooseAtResolution := true
              modes := #[{ body := i1 }, { body := i2 }]
            }, false, ctx)

  -- Compound `"<A>, <B>"`
  if let some (a, b) := sl0.splitFirstLow? ", " then
    let al := lower a
    if !al.startsWith "if " && !al.startsWith "when " && !al.startsWith "whenever " &&
        !al.startsWith "at " && !al.startsWith "for " && !al.startsWith "until " then
      if let some (i1, b1, ctx1) := parseAtom ctx a then
        if let some (i2, b2, ctx2) := parseAtom ctx1 b then
          return some (flattenInstrSeq #[i1, i2], b1 || b2, ctx2)
        if (lower b).startsWith "search " then
          if let some (i2, b2, ctx2) := parseSub ctx1 b then
            return some (flattenInstrSeq #[i1, i2], b1 || b2, ctx2)
  return none

@[noinline] private def parseSingleClauseSemiAndWhereX?
    (recParse : DiscourseCtx → String → Option (Instruction × Bool × DiscourseCtx))
    (ctx : DiscourseCtx) (s0 : String) (sl0 : LowerSlice) :
    Option (Instruction × Bool × DiscourseCtx) := Id.run do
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
      let semiArr := semiParts.toArray
      for hsi : siIdx in [0 : semiArr.size] do
        let sp := semiArr[siIdx]
        match recParse curCtx sp with
        | some (si, sb, cNext) =>
          let laterRefsLife :=
            (semiArr.extract (siIdx + 1) semiArr.size).any fun nxt =>
              let nl := lower nxt
              nl.contains "that much" || nl.contains "life lost this way" || nl.contains "life gained this way"
          let laterRefsAction :=
            (semiArr.extract (siIdx + 1) semiArr.size).any fun nxt =>
              let nl := lower nxt
              nl.contains "this way" || nl.contains "those " || nl.contains "the token" ||
              nl.contains "that card" || nl.contains "them"
          let laterRefsDraw :=
            (semiArr.extract (siIdx + 1) semiArr.size).any fun nxt =>
              let nl := lower nxt
              nl.contains "drawn this way" || nl.contains "that card" || nl.contains "those cards"
          let shouldBind :=
            match si with
            | .life _ => sb && laterRefsLife
            | .player (.drawCards _ .eventAmount _ _) | .create (.tokens _ .eventAmount _ _) =>
              sb && laterRefsAction
            | .player (.drawCards ..) =>
              sb && (curCtx.lastActionVar?.isNone || laterRefsDraw)
            | _ => sb
          let (sv?, cAlloc) := if shouldBind then let (v, c) := cNext.allocVar; (some v, c) else (none, cNext)
          let cNextFlags :=
            match sv?, si with
            | some v, .player (.choose _ .color)
            | some v, .player (.choose _ .colorOrColorless) => { cAlloc with lastColorVar? := some v }
            | some _, .player (.choose _ .basicLandType) => { cAlloc with lastChoiceIsBasicLand := true }
            | _, .permanent (.modifyCounters ..) => { cAlloc with lastActionWasCounters := true }
            | _, .life _ => { cAlloc with lastActionWasLife := true }
            | _, _ => cAlloc
          sSteps := sSteps.push (sv?, si)
          curCtx := cNextFlags
        | none => ok := false; break
      if ok && !sSteps.isEmpty then
        return some (assembleBoundSteps sSteps, false, curCtx)

  -- Split `", and that player ..."` before `", where X is "` (`Palantír of Orthanc`)
  if let some (lhs, rhs) := sl0.splitFirstLow? ", and that player " then
    if let some (i1, b1, ctx1) := recParse ctx lhs then
      let (v1?, ctxMid) := if b1 then let (v, c) := ctx1.allocVar; (some v, c) else (none, ctx1)
      if let some (i2, b2, ctx2) := recParse ctxMid ("that player " ++ rhs) then
        return some (assembleBoundSteps #[(v1?, i1), (none, i2)], b2, ctx2)

  -- Peel trailing `", where X is <ValueExpr>"` (or American-quote `," where X is <ValueExpr>`)
  let whereXSplit? : Option (String × String) :=
    match sl0.splitLastLow? ", where x is " with
    | some pair => some pair
    | none =>
      match s0.splitOn ",\" where X is " with
      | [p0, p1] => some (p0 ++ "\"", p1)
      | _ =>
        match s0.splitOn ",\" where x is " with
        | [p0, p1] => some (p0 ++ "\"", p1)
        | _ => none
  if let some (lhs, xStr0) := whereXSplit? then
    let xStr1 := cleanClause (replaceCardNameOutsideQuotes xStr0 ctx.cardName "this permanent")
    let xStr := (dropSuffixCI? xStr1 " as you activate this ability").getD xStr1
    if let some (instr, bindable, ctx1) := recParse ctx lhs then
      let xLow := lower xStr
      let (xStrEff, ctxVal) : String × DiscourseCtx :=
        if xLow.contains "target player's" then
          let (idx, c2) := ctx1.pushTargetSlot { domain := .player .any }
          (xStr.replace "target player's" "that player's", { c2 with lastPlayer? := some (.target idx) })
        else if xLow.contains "target opponent's" then
          let (idx, c2) := ctx1.pushTargetSlot { domain := .player .opponent }
          (xStr.replace "target opponent's" "that player's", { c2 with lastPlayer? := some (.target idx) })
        else if xLow.contains "target opponent controls" then
          let (idx, c2) := ctx1.pushTargetSlot { domain := .player .opponent }
          (xStr.replace "target opponent controls" "that player controls", { c2 with lastPlayer? := some (.target idx) })
        else if xLow.contains "target player controls" then
          let (idx, c2) := ctx1.pushTargetSlot { domain := .player .any }
          (xStr.replace "target player controls" "that player controls", { c2 with lastPlayer? := some (.target idx) })
        else (xStr, ctx1)
      if let some xVal0 := parseValueWithCtx ctxVal xStrEff then
        -- In `"Whenever you cast a creature spell, that creature enters with X ... where X is ... to cast it"`,
        -- `"to cast it"` refers to the cast spell (`.triggerSubject`), not `this`.
        let xVal :=
          if ctx.isTrigger && !ctx.isSelfTrigger && xLow.endsWith " to cast it" then
            match xVal0 with
            | .manaSpent .this isColors fromArt fromSub => .manaSpent .triggerSubject isColors fromArt fromSub
            | other => other
          else xVal0
        let slots' := substSlotsX xVal ctxVal.slots
        return some (substInstrX xVal instr, bindable, { ctxVal with slots := slots', boundX? := some xVal })
  return none

@[noinline] private def parseSingleClauseSearchReflSpecial?
    (qp : QuotedAbilityParsers)
    (recParse : DiscourseCtx → String → Option (Instruction × Bool × DiscourseCtx))
    (ctx : DiscourseCtx) (s0 : String) (sl0 : LowerSlice) :
    Option (Instruction × Bool × DiscourseCtx) := Id.run do
  let s0Low := sl0.low
  -- Keep `"Put <obj> on top of its owner's library, then shuffle"` and `"Conjure ... library, then shuffle"` atomic
  if (sl0.startsWithLow "put " || sl0.startsWithLow "conjure ") && sl0.endsWithLow "library, then shuffle" then
    if let some res := parseAtomicInstr qp ctx s0 then
      return some res

  -- Single-sentence search library / inspect library inside combinators
  if sl0.startsWithLow "search " || s0Low.contains " searches " then
    if let some (instr, _, ctx1) := parseSearchLibrarySeq? ctx #[s0] 0 then
      return some (instr, true, ctx1)
  if !sl0.startsWithLow "if " && !sl0.startsWithLow "when " && !sl0.startsWithLow "whenever " &&
      !sl0.startsWithLow "for each " && !sl0.startsWithLow "at the beginning of " &&
      !sl0.startsWithLow "until " && !sl0.startsWithLow "you may " then
    if let some (preS, afterS) := sl0.splitFirstLow? ", search " then
      if let some (i1, b1, ctx1) := parseAtomicInstr qp ctx preS then
        let (v1?, ctxMid) := if b1 then let (v, c) := ctx1.allocVar; (some v, c) else (none, ctx1)
        if let some (i2, _, ctx2) := parseSearchLibrarySeq? ctxMid #["search " ++ afterS] 0 then
          return some (assembleBoundSteps #[(v1?, i1), (none, i2)], true, ctx2)
  if sl0.startsWithLow "reveal cards from the top of " || sl0.startsWithLow "look at the top " ||
      sl0.startsWithLow "reveal the top " then
    if let some (instr, _, ctx1) := parseInspectLibrarySeq? ctx #[s0] 0 then
      return some (instr, true, ctx1)

  -- Replacement-effect one-shot sentences
  if let some res := parseOneShotReplacementClause? ctx sl0 then
    return some res

  -- `"If you do, when you do, <reflexive>"` (`Thorin, Mountain-king`)
  if let some reflStr := sl0.dropPrefixLow? "if you do, when you do, " then
    let reflCtx : DiscourseCtx := {
      cardName := ctx.cardName
      isTrigger := true
      lastSubject? := none
      lastPlayer? := ctx.lastPlayer?
      lastActionVar? := ctx.lastActionVar?
      nextVarIdx := ctx.nextVarIdx
    }
    if let some (reflBody, _, reflCtx') := recParse reflCtx reflStr then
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
      lastActionWasLife := ctx.lastActionWasLife
      lastActionWasCounters := ctx.lastActionWasCounters
      lastActionWasExile := ctx.lastActionWasExile
      lastActionWasControl := ctx.lastActionWasControl
      lastCounterKind? := ctx.lastCounterKind?
      lastColorVar? := ctx.lastColorVar?
      nextVarIdx := ctx.nextVarIdx
    }
    if let some (reflBody, _, reflCtx') := recParse reflCtx reflStr then
      let reflEff : Effect := { targets := reflCtx'.toTargetSpec, body := reflBody }
      return some (mkReflexiveWhenYouDo reflEff, false, ctx)

  -- `"<who> chooses <np> they control and puts <counters> on it"` (`Mikey & Mona, Mutant Sitters`)
  if let some (whoStr, afterCh) := sl0.splitFirstLow? " chooses " then
    if let some (npPart, actPart) := splitFirstUnquotedCI? afterCh " and " then
      if !(lower npPart).contains "target " then
        if let some (who, ctx1) := parsePlayerWithCtx ctx whoStr then
          let (npCore, theyCtrl) :=
            match (dropSuffixCI? npPart " they control").orElse (fun _ => dropSuffixCI? npPart " that player controls") with
            | some a => (a, true)
            | none => (npPart, false)
          if let some np := parseNounPhrase npCore then
            if !np.isTarget then
              let poolPred :=
                if theyCtrl then ObjectPred.andAll #[np.filter.pred, .controlledBy (.ofExpr who)]
                else np.filter.pred
              let pool := ObjectExpr.inZones np.filter.zones poolPred
              let (vCh, ctx2) := ctx1.allocLoopVar
              let actNorm :=
                match dropPrefixCI? actPart "puts " with
                | some r => "put " ++ r
                | none => actPart
              let bodyCtx : DiscourseCtx := { ctx2 with lastSubject? := some (.stepObjects vCh), lastPlayer? := some who, lastActionVar? := some vCh }
              if let some (body, b, ctx3) := recParse bodyCtx actNorm then
                return some (.forEach (.chosenObjects who pool (.exact (.const 1))) vCh body, b, ctx3)

  -- `"<who> choose[s] <cnt> of <objs>, then for each of them, <body>"` (`ForEachSpec.chosenObjects` round-trip)
  if let some (chooseHead, loopBodyStr) := sl0.splitFirstLow? ", then for each of them, " then
    let chSplit? :=
      (splitFirstUnquotedCI? chooseHead " choose ").orElse fun _ =>
        splitFirstUnquotedCI? chooseHead " chooses "
    if let some (whoStr, cntObjStr) := chSplit? then
      if let some (cntStr, objsStr) := splitFirstUnquotedCI? cntObjStr " of " then
        match parsePlayerWithCtx ctx whoStr, parseExprCountRange? (cntStr ++ " card") with
        | some (who, ctx1), some (cntR, _) =>
          let isTargetChooser := match who with | .target _ => true | _ => false
          let objCtx := if isTargetChooser then { ctx1 with lastPlayer? := some who } else ctx1
          if let some (objs0, ctx2) := parseObjWithCtx objCtx objsStr then
            let objs :=
              if isTargetChooser then
                ({ onObjectPred := fun
                     | .controlledBy { relation := .anyPlayer, pred := .thatPlayer } => .controlledBy (.ofExpr who)
                     | .ownedBy { relation := .anyPlayer, pred := .thatPlayer } => .ownedBy (.ofExpr who)
                     | p => p } : ExprTransform).mapObjectExpr objs0
              else objs0
            let (v, ctx3) := ctx2.allocLoopVar
            let loopCtx : DiscourseCtx := { ctx3 with lastSubject? := some (.stepObjects v), lastActionVar? := some v }
            if let some (body, _, ctx4) := recParse loopCtx loopBodyStr then
              return some (.forEach (.chosenObjects who objs cntR) v body, false, ctx4)
        | _, _ => pure ()

  -- Expropriate money vote (`"choose a permanent owned by the voter and gain control of it"`)
  if s0Low == "choose a permanent owned by the voter and gain control of it" then
    let voter := ctx.lastPlayer?.getD (.stepPlayers ⟨0⟩)
    let (v, ctx1) := ctx.allocLoopVar
    let pool : ObjectExpr := .inZones .battlefield (.ownedBy (.ofExpr voter))
    let body : Instruction := .installEffect (.applyContinuous .indefinite (.stepObjects v) (.gainControl .you))
    return some (.forEach (.chosenObjects .you pool (.exact (.const 1))) v body, false, ctx1)

  -- `"pay <N> life or <alt>"` (`Sylvan Library`)
  if let some payRest := sl0.dropPrefixLow? "pay " then
    if let some (lifePart, altStr) := splitFirstUnquotedCI? payRest " life or " then
      if let some amt := parseValueWithCtx ctx lifePart then
        if let some (altI, bAlt, ctx1) := recParse ctx altStr then
          return some (.unlessPays .you (.ofItem (.payLife amt)) altI, bAlt, ctx1)
  return none

/-- Parse one single-sentence clause (handling `", where X is ..."`, leading `"Then "`,
`", then "`, `"unless <player> pays <cost>"`, `"For each ..., ..."`, `"You may ..."`,
`"If <cond>, ..."`, `"When you do, ..."`, single-sentence search, compound `"A and B"`,
and atomic instructions). -/
partial def parseSingleClause (qp : QuotedAbilityParsers) (ctx : DiscourseCtx) (raw : String) :
    Option (Instruction × Bool × DiscourseCtx) := Id.run do
  let s0 := cleanClause raw
  if s0.isEmpty then return none
  let sl0 := LowerSlice.of s0
  let recParse := parseSingleClause qp

  -- Peel optional leading `"Then "` / `"Also "`
  if let some rest := (sl0.dropPrefixLow? "then ").orElse (fun _ => sl0.dropPrefixLow? "also ") then
    return recParse ctx rest

  if let some res := parseSingleClauseSemiAndWhereX? recParse ctx s0 sl0 then
    return some res
  if let some res := parseSingleClauseSearchReflSpecial? qp recParse ctx s0 sl0 then
    return some res

  -- `"For each <iter>, <body>"`
  if let some res := parseForEachClause? recParse ctx sl0 then
    return some res

  -- `", then "` sequential split
  if let some res := parseThenSplitClause? recParse ctx sl0 then
    return some res

  -- Delayed triggers (must run before `parseUnlessClause?` so `"At the beginning of ..., <act> unless <cost>"` keeps `unlessPays` inside the delayed trigger)
  if let some res := parseDelayedTriggerClause? recParse ctx s0 sl0 then
    return some res

  -- `"<action> unless <player> pays <cost>"` / `"<action> unless <cond>"`
  if let some res := parseUnlessClause? recParse ctx sl0 then
    return some res

  -- `"If <cond>, <then>"`
  if let some res := parseIfCondClause? recParse ctx sl0 then
    return some res

  -- `"You may <rest>"` / `"<player> may <rest>"`
  if let some res := parseMayClause? recParse ctx sl0 then
    return some res

  -- Direct atomic parse
  if let some res := parseAtomicInstr qp ctx s0 then
    return some res

  -- Trailing conditional (`"<clause> if <cond>"`)
  if let some (bodyStr, condStr) := sl0.splitLastLow? " if " then
    if !(lower bodyStr).startsWith "if " then
      if let some (inner, b, ctx1) := recParse ctx bodyStr then
        if let some cond := parseInstrCondition? condStr ctx.cardName (some ctx1) then
          return some (.ifCond cond inner .noop, b, ctx1)

  -- Compound `"<A>, <B>, and <C>"` / `"<A> and <B>"` / `"<A>, <B>"`
  if let some res := parseCompoundClause? (parseAtomicInstr qp) recParse ctx sl0 then
    return some res

  return none

/-- Split a `"you may <body0>"` clause into `(mayBody, maxTimes, parsedCost?)`. -/
def parseMayUpToCost (cardName mayBody0 : String) : String × Nat × Option CostSpec :=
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
  let isExileSelf :=
    match dropPrefixCI? costFullNorm "exile " with
    | some exObj => isSelfObjectPhrase exObj
    | none => false
  let isHaveTarget := (lower mayBody).startsWith "have target "
  let isRemoveAmong :=
    let ml := lower mayBody
    ml.startsWith "remove " && ml.contains " from among "
  let parsedCost? :=
    if isExileSelf || isHaveTarget || isRemoveAmong then none
    else (parseCostSpec costFullNorm).orElse (fun _ => parseCostSpec costStrippedNorm)
  (mayBody, maxTimes, parsedCost?)

/-- Threaded loop state for `parseCompositionalEffect`. -/
structure EffectLoopState where
  ctx : DiscourseCtx
  steps : Array (Option VarId × Instruction)
  idx : Nat

private def condHasCastPredFold : ExprFold Bool := {
  shortCircuit := id
  onCondition := fun c acc => acc || match c with | .castPred _ => true | _ => false
}

def condHasCastPred (c : Condition) : Bool :=
  condHasCastPredFold.foldCondition false c

def applyInsteadStep (cond : Condition) (altBody : Instruction) (altTargets : TargetSpec)
    (steps : Array (Option VarId × Instruction)) (ctx : DiscourseCtx) :
    Array (Option VarId × Instruction) × DiscourseCtx :=
  let ctx' :=
    if ctx.slots.isEmpty && !altTargets.slots.isEmpty then
      let gated := altTargets.slots.map fun sl =>
        if sl.onlyIf?.isNone then { sl with onlyIf? := some cond } else sl
      { ctx with
        slots := gated
        crossConstraints := ctx.crossConstraints ++ altTargets.crossSlotConstraints }
    else if h1 : ctx.slots.size = 1 then
      if h2 : altTargets.slots.size = 1 then
        let sl0 := ctx.slots[0]
        let sl1 :=
          if sl0.domain != altTargets.slots[0].domain then
            { sl0 with altDomainIf? := some (cond, altTargets.slots[0].domain) }
          else sl0
        let sl2 :=
          if sl1.count != altTargets.slots[0].count then
            { sl1 with altCountIf? := some (cond, altTargets.slots[0].count) }
          else sl1
        if sl2 != sl0 then
          { ctx with slots := ctx.slots.set 0 sl2 (by omega) }
        else ctx
      else ctx
    else ctx
  if hsteps : steps.size > 1 then
    let earlierBoundUsedByAlt : Bool :=
      (steps.extract 0 (steps.size - 1)).any fun (v?, _) =>
        match v? with
        | some v => instrMentionsVar v altBody
        | none => false
    if !condHasCastPred cond || earlierBoundUsedByAlt then
      let (v?, lastInstr) := steps[steps.size - 1]
      (steps.set (steps.size - 1) (v?, .ifCond cond altBody lastInstr) (by omega), ctx')
    else
      (#[(none, .ifCond cond altBody (assembleBoundSteps steps))], ctx')
  else
    -- `Emiel the Blessed`: `"you may pay {G/W}. If you do, put a +1/+1 counter on it. If it's a Unicorn, put two +1/+1 counters on it instead."`
    -- When the previous step is an optional-cost instruction and the replacement branch does not
    -- carry its own optional cost, fold the conditional replacement inside `onYes` so paying the
    -- cost remains required for the upgraded effect.
    let altHasOwnOpt : Bool := match altBody with | .optional _ (some _) .. => true | _ => false
    if h1s : steps.size = 1 then
      match steps[0]'(by omega) with
      | (v?, .optional who (some cost) onYes .noop mt) =>
        if !condHasCastPred cond && altTargets.slots.isEmpty && !altHasOwnOpt then
          (#[(v?, .optional who (some cost) (.ifCond cond altBody onYes) .noop mt)], ctx')
        else
          (#[(none, .ifCond cond altBody (assembleBoundSteps steps))], ctx')
      | _ =>
        (#[(none, .ifCond cond altBody (assembleBoundSteps steps))], ctx')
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

end Mtg.Engine.Parser
