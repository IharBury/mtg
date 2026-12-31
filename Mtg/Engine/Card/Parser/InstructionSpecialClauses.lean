import Mtg.Engine.Card.Ability
import Mtg.Engine.Card.AstTransform
import Mtg.Engine.Card.Parser.TextScan
import Mtg.Engine.Card.Parser.ExprNounValue
import Mtg.Engine.Card.Parser.TargetGrammar
import Mtg.Engine.Card.Parser.TriggerGrammar
import Mtg.Engine.Card.Parser.DiscourseBind

/-!
# Stage-4b-iii One-Shot Replacement & Delayed-Trigger Clauses (`InstructionSpecialClauses`)

Self-contained one-shot replacement-effect and delayed-trigger clause branches
extracted from `InstructionClause.parseSingleClause`, parameterized via a
sub-clause callback so they compile in parallel with `AtomicInstr/*` above
`Parser.ExprNounValue` and `Parser.TriggerGrammar`.
-/

namespace Mtg.Engine.Parser

open Mtg.Engine
open Mtg.Engine.OracleNorm

def substTriggerPatSubj (subj : ObjectRef) (pat : TriggerPattern) : TriggerPattern :=
  ({ expr := { onObjectPred := fun | .sameAs .this => .sameAs subj | p => p } } : AstTransform).mapTriggerPattern pat

private partial def rebindPatSubtype (v : VarId) : ObjectPred → ObjectPred
  | .all ps => .all (ps.map (rebindPatSubtype v))
  | .any ps => .any (ps.map (rebindPatSubtype v))
  | .not q => .not (rebindPatSubtype v q)
  | .hasSubtype (.fromStep _) | .hasSubtype .chosenOnSource => .hasSubtype (.fromStep v)
  | q => q

private def rebindPatVar (v : VarId) (p : ObjectPred) : ObjectPred :=
  let p1 := ({ onObjectRef := fun | .stepVar _ => .stepVar v | r => r } : ExprTransform).mapObjectPred p
  rebindPatSubtype v p1

/-- Parse one-shot replacement-effect sentences (`"If this spell would leave the stack,
exile it instead"`, `"If a spell cast this way would be put into a graveyard, exile it
instead"`, `"If <subj> would die [this turn], exile it instead"`). -/
def parseOneShotReplacementClause? (ctx : DiscourseCtx) (sl0 : LowerSlice) :
    Option (Instruction × Bool × DiscourseCtx) := Id.run do
  if sl0.startsWithLow "if this spell would leave the stack, exile it instead" then
    return some (.installEffect (.applyReplacement .untilEndOfTurn .exileOnLeaveStack), false, ctx)
  if sl0.startsWithLow "if a spell cast this way would be put into a graveyard, exile it instead" then
    return some (.installEffect (.applyReplacement .untilEndOfTurn (.exileInsteadOfDying { zones := .stack, pred := .anyObject } none)), false, ctx)
  -- `Forgotten Cellar` / `Yawgmoth's Will`: `"[Until end of turn, ]if a card would be put into your graveyard from anywhere[ this turn], exile it instead"`
  let exGyCore := (sl0.dropPrefixLow? "until end of turn, ").getD sl0.orig
  let exGyLow := lower exGyCore
  if exGyLow == "if a card would be put into your graveyard from anywhere this turn, exile it instead" ||
      exGyLow == "if a card would be put into your graveyard from anywhere, exile it instead" then
    return some (.installEffect (.applyReplacement .untilEndOfTurn (.exileInsteadOfGraveyard .you false none .anyObject false)), false, ctx)
  if sl0.low == "if it's a creature, it can't be regenerated this turn, and if it would die this turn, exile it instead" ||
      sl0.low == "if it is a creature, it can't be regenerated this turn, and if it would die this turn, exile it instead" ||
      sl0.low == "if target is a creature, it can't be regenerated until end of turn; if that creature would die this turn, exile it instead" ||
      sl0.low == "if it is a creature, it can't be regenerated until end of turn; if that creature would die this turn, exile it instead" then
    let slotIdx := ctx.lastTargetSlot?.getD 0
    let subjFilter : ObjectFilter := { zones := .battlefield, pred := .sameAs (.target slotIdx) }
    let cantRegen := Instruction.installEffect (.applyRule .untilEndOfTurn (.game (.cantBeRegenerated (.matching subjFilter))))
    let exileDie := Instruction.installEffect (.applyReplacement .untilEndOfTurn (.exileInsteadOfDying subjFilter none))
    return some (.ifCond (.exists (.filter (.target slotIdx) (.hasType .creature))) (.seq #[cantRegen, exileDie]) .noop, false, ctx)
  -- `Goblin Psychopath`: `"[Until end of turn, ]the next time <src> would deal [combat ]damage[ this turn], it deals that damage to <who> instead"`
  let redirSrcCore := (sl0.dropPrefixLow? "until end of turn, ").getD sl0.orig
  let rscSl := LowerSlice.of redirSrcCore
  if let some (nextRest, nextOnly) :=
      ((rscSl.dropPrefixLow? "the next time ").map (·, true)).orElse
        (fun _ => (rscSl.dropPrefixLow? "if ").map (·, false)) then
    if let some (srcStr, dmgTail, combatOnly) :=
        ((splitFirstUnquotedCI? nextRest " would deal combat damage").map fun (a, b) => (a, b, true)).orElse
          (fun _ => (splitFirstUnquotedCI? nextRest " would deal damage").map fun (a, b) => (a, b, false)) then
      let tailClean := (dropPrefixCI? dmgTail "this turn").getD dmgTail
      if let some toPart := (dropPrefixCI? tailClean ", it deals that damage to ").orElse
          (fun _ => dropPrefixCI? tailClean ", that source deals that damage to ") then
        if let some whoStr := dropSuffixCI? toPart " instead" then
          let src? : Option ObjectExpr :=
            if DiscourseCtx.isSelfPhrase srcStr || lower (cleanClause srcStr) == "it" then some .this
            else ctx.resolveObjectAnaphor? srcStr
          let who? : Option PlayerExpr :=
            if lower (cleanClause whoStr) == "you" then some .you
            else parsePlayerExpr? whoStr
          if let (some src, some who) := (src?, who?) then
            return some (.installEffect (.applyReplacement .untilEndOfTurn
              (.redirectDamageFromSource src who combatOnly nextOnly)), false, ctx)
  if let some restNextRedir := (sl0.dropPrefixLow? "until end of turn, the next ").orElse
      (fun _ => sl0.dropPrefixLow? "the next ") then
    if let some (amtStr, dmgTail) := splitFirstUnquotedCI? restNextRedir " damage that would be dealt to " then
      if let some (fromStr0, toPart) := splitFirstUnquotedCI? dmgTail " is dealt to " then
        if let some toObjStr := dropSuffixCI? toPart " instead" then
          if let some amt := parseValueExpr amtStr then
            let fromStr := (dropSuffixCI? fromStr0 " this turn").getD fromStr0
            let fromRecAndCtx? : Option (RecipientFilter × Option Nat × DiscourseCtx) :=
              if DiscourseCtx.isSelfPhrase fromStr then
                some (.object { zones := .battlefield, pred := .sameAs .this }, none, ctx)
              else if (lower fromStr).contains "target " then
                (parseTargetSlot fromStr).map fun slot =>
                  let (idx0, c0) := ctx.pushTargetSlot slot
                  (.object { zones := .battlefield, pred := .sameAs (.target idx0) }, some idx0, c0)
              else if let some pf := parsePlayerFilter? fromStr then some (.player pf, none, ctx)
              else (parseNounPhrase fromStr).map fun np => (.object np.filter, none, ctx)
            if let some (fromRec, fromIdx?, ctx0) := fromRecAndCtx? then
              let toObjAndCtx? : Option (ObjectExpr × DiscourseCtx) :=
                if (lower toObjStr).contains "target " then
                  let (isAnother, toSlotStr) :=
                    match (dropPrefixCI? toObjStr "another ").orElse (fun _ => dropPrefixCI? toObjStr "a second ") with
                    | some r => (true, r)
                    | none => (false, toObjStr)
                  (parseTargetSlot toSlotStr).map fun slot =>
                    let (idx1, c1) := ctx0.pushTargetSlot slot
                    let c2 :=
                      match isAnother, fromIdx? with
                      | true, some idx0 =>
                        { c1 with crossConstraints := c1.crossConstraints.push { slots := #[idx0, idx1], relation := .distinct } }
                      | _, _ => c1
                    (.target idx1, c2)
                else (ctx0.resolveObjectAnaphor? toObjStr).map (·, ctx0)
              if let some (toObj, ctx1) := toObjAndCtx? then
                return some (.installEffect (.applyReplacement .untilEndOfTurn (.redirectDamage fromRec toObj (some amt))), false, ctx1)
  if let some restRedir := (sl0.dropPrefixLow? "until end of turn, all damage that would be dealt this turn to ").orElse
      (fun _ => (sl0.dropPrefixLow? "until end of turn, all damage that would be dealt to ").orElse
      (fun _ => (sl0.dropPrefixLow? "all damage that would be dealt this turn to ").orElse
      (fun _ => sl0.dropPrefixLow? "all damage that would be dealt to "))) then
    if let some (fromStr, toPart0) := splitFirstUnquotedCI? restRedir " is dealt to " then
      let toPart := (dropSuffixCI? toPart0 " (if it's still on the battlefield)").getD toPart0
      if let some toObjStr := dropSuffixCI? toPart " instead" then
        let fromRec? : Option RecipientFilter :=
          if let some (pStr, oStr) := (splitFirstUnquotedCI? fromStr " and ").orElse
              (fun _ => splitFirstUnquotedCI? fromStr " or ") then
            match parsePlayerFilter? pStr, parseNounPhrase oStr with
            | some pf, some np => some (.playerOrObject pf np.filter)
            | _, _ => none
          else if let some pf := parsePlayerFilter? fromStr then some (.player pf)
          else (parseNounPhrase fromStr).map fun np => .object np.filter
        if let some fromRec := fromRec? then
          let toObj? : Option ObjectExpr :=
            if lower toObjStr == "the chosen creature" || lower toObjStr == "the chosen permanent" ||
                lower toObjStr == "it" || lower toObjStr == "those objects" then
              ctx.lastActionVar?.map .stepObjects |>.orElse fun _ =>
                ctx.lastSubject?.orElse fun _ => some (.target (ctx.lastTargetSlot?.getD 0))
            else ctx.resolveObjectAnaphor? toObjStr
          if let some toObj := toObj? then
            return some (.installEffect (.applyReplacement .untilEndOfTurn (.redirectDamage fromRec toObj)), false, ctx)
  if let some restRedir := (sl0.dropPrefixLow? "until end of turn, if damage would be dealt to ").orElse
      (fun _ => sl0.dropPrefixLow? "if damage would be dealt to ") then
    if let some (fromStr, toPart) := splitFirstUnquotedCI? restRedir ", it's dealt to " then
      if let some toObjStr := dropSuffixCI? toPart " instead" then
        let fromRec? : Option RecipientFilter :=
          if let some (pStr, oStr) := (splitFirstUnquotedCI? fromStr " or ").orElse
              (fun _ => splitFirstUnquotedCI? fromStr " and ") then
            match parsePlayerFilter? pStr, parseNounPhrase oStr with
            | some pf, some np => some (.playerOrObject pf np.filter)
            | _, _ => none
          else if let some pf := parsePlayerFilter? fromStr then some (.player pf)
          else (parseNounPhrase fromStr).map fun np => .object np.filter
        if let some fromRec := fromRec? then
          let toObj? : Option ObjectExpr := ctx.resolveObjectAnaphor? toObjStr
          if let some toObj := toObj? then
            return some (.installEffect (.applyReplacement .untilEndOfTurn (.redirectDamage fromRec toObj)), false, ctx)
  -- `Gatta and Luzzu`: `"If damage would be dealt to <obj> this turn, prevent that damage and put that many <k> counters on it"`
  if let some restPrev := (sl0.dropPrefixLow? "until end of turn, if damage would be dealt to ").orElse
      (fun _ => sl0.dropPrefixLow? "if damage would be dealt to ") then
    if let some (objStr0, afterPrev) := splitFirstUnquotedCI? restPrev ", prevent that damage and put that many " then
      if let some kTail := (dropSuffixCI? afterPrev " counters on it").orElse (fun _ => dropSuffixCI? afterPrev " counter on it") then
        let kWords := (splitWordsRaw kTail).toList.map lower
        if let some (k, consumed) := CounterKind.ofPrefix kWords then
          if consumed == kWords.length then
            let objStr := (dropSuffixCI? objStr0 " this turn").getD objStr0
            let ol := lower (cleanClause objStr)
            let (ref?, ctx1) : Option ObjectRef × DiscourseCtx :=
              if ol.contains "target " then
                match parseTargetSlot objStr with
                | some slot =>
                  let (idx, c1) := ctx.pushTargetSlot slot
                  (some (.target idx), c1)
                | none => (none, ctx)
              else if DiscourseCtx.isSelfPhrase ol then (some .this, ctx)
              else match ctx.resolveObjectAnaphor? objStr with
                | some (.target i) => (some (.target i), ctx)
                | some .this => (some .this, ctx)
                | some .attachedHost => (some .attachedHost, ctx)
                | some .triggerSubject => (some .triggerSubject, ctx)
                | _ => (some (.target (ctx.lastTargetSlot?.getD 0)), ctx)
            if let some ref := ref? then
              let subj : StaticSubject := .matching { zones := .battlefield, pred := .sameAs ref }
              return some (.installEffect (.applyReplacement .untilEndOfTurn
                (.preventDamage subj none none false none (some k) false true)), false, ctx1)
  -- One-shot ETB counters replacement (`Wildgrowth Archaic`: `"[Until end of turn, ]that creature/permanent enters with X additional +1/+1 counters on it"`)
  let etbCore := (sl0.dropPrefixLow? "until end of turn, ").getD sl0.orig
  let etbSl := LowerSlice.of etbCore
  if let some afterWith0 := (etbSl.dropPrefixLow? "that creature enters with ").orElse
      (fun _ => (etbSl.dropPrefixLow? "that permanent enters with ").orElse
        (fun _ => etbSl.dropPrefixLow? "it enters with ")) then
    let (afterWith1, perEach?) :=
      match splitFirstUnquotedCI? afterWith0 " for each " with
      | some (a, b) => (a, some b)
      | none => (afterWith0, none)
    let afterWith2 := (dropSuffixCI? afterWith1 " until end of turn").getD afterWith1
    let afterWith := (dropSuffixCI? afterWith2 " on it").getD afterWith2
    let isAdd := (lower afterWith).contains "additional "
    let ctrClean :=
      (dropPrefixCI? afterWith "an additional ").map ("a " ++ ·)
      |>.orElse (fun _ => (dropPrefixCI? afterWith "additional ").map ("a " ++ ·))
      |>.getD (afterWith.replace " additional " " ")
    if let some (k, v0) := parseCounterSpec? ctrClean then
      let v? : Option ValueExpr :=
        match perEach? with
        | none => some v0
        | some eachStr =>
          let eachNorm := eachStr.replace " and/or " " or "
          let mult? : Option ValueExpr :=
            ((parseNounPhrase eachNorm).map fun np => .aggregate .count .one np.filter.toExpr).orElse
              fun _ => (parseValueExpr ("for each " ++ eachNorm)).orElse fun _ => parseValueExpr eachNorm
          mult?.map fun m => if v0 == .const 1 then m else .binary .mul v0 m
      if let some v := v? then
        let subj : StaticSubject := .matching { zones := .battlefield, pred := .sameAs .triggerSubject }
        return some (.installEffect (.applyReplacement .untilEndOfTurn (.entersWithCounters subj k v isAdd)), false, ctx)
  -- `Goblin Goliath`: `"If a source you control would deal [noncombat] damage [to <rec>] this turn, it deals double/triple/... that damage ... instead"`
  if let some restDmg := sl0.dropPrefixLow? "if " then
    if let some (srcStr, dmgTail) := (splitFirstUnquotedCI? restDmg " would deal noncombat damage").orElse
        (fun _ => splitFirstUnquotedCI? restDmg " would deal damage") then
      let noncombat := sl0.low.contains " would deal noncombat damage"
      if let some (recPart0, replPart) := splitFirstUnquotedCI? dmgTail ", " then
        let recPart1 := recPart0.trimAscii.copy
        let recPart2 := (dropPrefixCI? recPart1 "this turn ").getD recPart1
        let recPart := (dropSuffixCI? recPart2 " this turn").getD recPart2
        let rec? : Option RecipientFilter :=
          if recPart.isEmpty then some .any
          else if let some toStr := dropPrefixCI? recPart "to " then
            let tl := lower toStr
            if tl == "a permanent or player" || tl == "a permanent or a player" || tl == "a player or permanent" then
              some .any
            else if let some (pPart, oPart) := splitFirstCI? toStr " or " then
              match parsePlayerFilter? pPart, parseNounPhrase oPart with
              | some pf, some np =>
                let bindAnaphora : ObjectPred → ObjectPred
                  | .controlledBy p => if p == .thatPlayer then .controlledBy pf else .controlledBy p
                  | .ownedBy p => if p == .thatPlayer then .ownedBy pf else .ownedBy p
                  | .all ps =>
                    .all (ps.map fun
                      | .controlledBy p => if p == .thatPlayer then .controlledBy pf else .controlledBy p
                      | .ownedBy p => if p == .thatPlayer then .ownedBy pf else .ownedBy p
                      | other => other)
                  | other => other
                let objFilter :=
                  if pf != .thatPlayer then { np.filter with pred := bindAnaphora np.filter.pred }
                  else np.filter
                some (.playerOrObject pf objFilter)
              | _, _ => none
            else if let some pf := parsePlayerFilter? toStr then some (.player pf)
            else if let some np := parseNounPhrase toStr then some (.object np.filter)
            else none
          else none
        let srcSc? : Option ObjectFilter :=
          let sLow := lower srcStr
          if sLow == "a source you control" then
            some { zones := .allZones, pred := .controlledBy .you }
          else if sLow == "another source you control" then
            some { zones := .allZones, pred := .all #[.otherThan .this, .controlledBy .you] }
          else (parseNounPhrase srcStr).map fun np =>
            if sLow.contains "source" then { np.filter with zones := .allZones } else np.filter
        if let (some srcSc, some rec) := (srcSc?, rec?) then
          let rLow := lower replPart
          if rLow.contains "instead" then
            if rLow.contains "triple" || rLow.contains "three times" then
              return some (.installEffect (.applyReplacement .untilEndOfTurn (.modifyDamage srcSc noncombat rec 3 (.const 0))), false, ctx)
            else if rLow.contains "double" || rLow.contains "twice that much" then
              return some (.installEffect (.applyReplacement .untilEndOfTurn (.modifyDamage srcSc noncombat rec 2 (.const 0))), false, ctx)
  if let some ifRest := sl0.dropPrefixLow? "if " then
    if let some (subjStr, _) := (splitFirstUnquotedCI? ifRest " would die this turn, exile it instead").orElse
        (fun _ => splitFirstUnquotedCI? ifRest " would die, exile it instead") then
      let subjNorm := cleanClause (replaceCardNameOutsideQuotes subjStr ctx.cardName "this permanent")
      let subjLow := lower subjNorm
      let scope : ObjectFilter :=
        if subjLow == "that creature" then
          let creaSlot? : Option Nat := Id.run do
            let mut found : Option Nat := none
            for i in [0 : ctx.slots.size] do
              if hi : i < ctx.slots.size then
                match ctx.slots[i].domain with
                | .object _ pred =>
                  let isCrea := match pred with
                    | .hasType .creature => true
                    | .all ps => ps.contains (.hasType .creature)
                    | _ => false
                  if isCrea then found := some i
                | .anyTarget _ => found := some i
                | _ => pure ()
            return found
          { zones := .battlefield, pred := .sameAs (.target (creaSlot?.getD (ctx.lastTargetSlot?.getD 0))) }
        else if subjLow == "it" then
          { zones := .battlefield, pred := .sameAs (.target (ctx.lastTargetSlot?.getD 0)) }
        else if subjLow == "a permanent dealt damage by this permanent" ||
            subjLow == "permanent dealt damage by this permanent this turn" ||
            subjLow == "a permanent dealt damage by this permanent this turn" then
          { zones := .battlefield, pred := .history .wasDealtDamageByThisThisTurn }
        else match parseNounPhrase subjNorm with
          | some np => np.filter
          | none => { zones := .battlefield, pred := .hasType .creature }
      return some (.installEffect (.applyReplacement .untilEndOfTurn (.exileInsteadOfDying scope none)), false, ctx)
  return none

/-- Parse one-shot delayed-trigger clauses (`"When you next ..."`, `"Until end of turn,
when/at ..."`, `"At the beginning of the next / your next / each ..."`, and
`"When(ever) ... until / this turn, ..."`), delegating the delayed trigger's effect
body through `parseSubClause`. -/
def parseDelayedTriggerClause?
    (parseSubClause : DiscourseCtx → String → Option (Instruction × Bool × DiscourseCtx))
    (ctx : DiscourseCtx) (s0 : String) (sl0 : LowerSlice) :
    Option (Instruction × Bool × DiscourseCtx) := Id.run do
  let s0Low := sl0.low
  if let some bodyBeforeUpk := (sl0.dropSuffixLow? " at the beginning of the next turn's upkeep").orElse
      (fun _ => sl0.dropSuffixLow? " at the beginning of the next upkeep") then
    let subCtx : DiscourseCtx := { cardName := ctx.cardName, isTrigger := true, lastSubject? := ctx.lastSubject?, lastPlayer? := ctx.lastPlayer?, lastActionVar? := ctx.lastActionVar?, nextVarIdx := ctx.nextVarIdx }
    if let some (effBody, _, subCtx') := parseSubClause subCtx bodyBeforeUpk then
      let eff : Effect := { targets := subCtx'.toTargetSpec, body := effBody }
      return some (.installEffect (.createDelayedTrigger {
        pattern := .stepBegins .upkeep (.player .any)
        duration := .indefinite
        oneShot := true
        effect := eff
      }), false, ctx)
  if !sl0.startsWithLow "if " && !sl0.startsWithLow "when " && !sl0.startsWithLow "whenever " then
    let s0Self := cleanClause (replaceCardNameOutsideQuotes s0 ctx.cardName "this permanent")
    let (s0Core, stillOnBf) : String × Bool :=
      match (dropSuffixCI? s0Self " if this permanent is still on the battlefield").orElse
          (fun _ => dropSuffixCI? s0Self " if this creature is still on the battlefield") with
      | some pre => (pre, true)
      | none => (s0, false)
    let s0CoreSl := LowerSlice.of s0Core
    if let some bodyBeforeEnd := s0CoreSl.dropSuffixLow? " at the beginning of the next end step" then
      let keepTrig := ctx.isTrigger && !ctx.isSelfTrigger && ctx.lastSubject?.isNone && ctx.lastActionVar?.isNone
      let subCtx : DiscourseCtx := { cardName := ctx.cardName, isTrigger := keepTrig, lastSubject? := ctx.lastSubject?, lastTargetSlot? := ctx.lastTargetSlot?, lastPlayer? := ctx.lastPlayer?, lastActionVar? := ctx.lastActionVar?, nextVarIdx := ctx.nextVarIdx }
      if let some (effBody, _, subCtx') := parseSubClause subCtx bodyBeforeEnd then
        let eff : Effect := { targets := subCtx'.toTargetSpec, body := effBody }
        let interv? : Option Condition :=
          if stillOnBf then some (.exists (.inZones .battlefield (.sameAs .this))) else none
        return some (.installEffect (.createDelayedTrigger {
          pattern := .stepEachEndStep
          duration := .untilEndOfTurn
          oneShot := true
          interveningIf? := interv?
          effect := eff
        }), false, ctx)
  if let some bodyYourNextEnd := (sl0.dropPrefixLow? "at the beginning of your next end step, ").orElse
      (fun _ => sl0.dropSuffixLow? " at the beginning of your next end step") then
    let keepTrig := ctx.isTrigger && !ctx.isSelfTrigger && ctx.lastSubject?.isNone && ctx.lastActionVar?.isNone
    let subCtx : DiscourseCtx := { cardName := ctx.cardName, isTrigger := keepTrig, isSelfTrigger := false, lastSubject? := ctx.lastSubject?, lastTargetSlot? := ctx.lastTargetSlot?, lastPlayer? := ctx.lastPlayer?, lastActionVar? := ctx.lastActionVar?, nextVarIdx := ctx.nextVarIdx }
    if let some (effBody, _, subCtx') := parseSubClause subCtx bodyYourNextEnd then
      let eff : Effect := { targets := subCtx'.toTargetSpec, body := effBody }
      return some (.installEffect (.createDelayedTrigger {
        pattern := .stepYourEndStep
        duration := .indefinite
        oneShot := true
        effect := eff
      }), false, ctx)
  if let some bodyNextTurnEnd := (sl0.dropPrefixLow? "at the beginning of the end step on your next turn, ").orElse
      (fun _ => sl0.dropSuffixLow? " at the beginning of the end step on your next turn") then
    let subCtx : DiscourseCtx := { cardName := ctx.cardName, isTrigger := false, lastSubject? := ctx.lastSubject?, lastTargetSlot? := ctx.lastTargetSlot?, lastPlayer? := ctx.lastPlayer?, lastActionVar? := ctx.lastActionVar?, nextVarIdx := ctx.nextVarIdx }
    if let some (effBody, _, subCtx') := parseSubClause subCtx bodyNextTurnEnd then
      let eff : Effect := { targets := subCtx'.toTargetSpec, body := effBody }
      return some (.installEffect (.createDelayedTrigger {
        pattern := .stepYourEndStep
        duration := .untilEndOfNextTurnOf .you
        oneShot := true
        afterCurrentTurn := true
        effect := eff
      }), false, ctx)
  if let some bodyBeforeMainThisTurn := (sl0.dropSuffixLow? " at the beginning of your next main phase this turn").orElse
      (fun _ => sl0.dropPrefixLow? "at the beginning of your next main phase this turn, ") then
    let subCtx : DiscourseCtx := { cardName := ctx.cardName, isTrigger := false, lastSubject? := ctx.lastSubject?, lastTargetSlot? := ctx.lastTargetSlot?, lastPlayer? := ctx.lastPlayer?, lastActionVar? := ctx.lastActionVar?, nextVarIdx := ctx.nextVarIdx }
    if let some (effBody, _, subCtx') := parseSubClause subCtx bodyBeforeMainThisTurn then
      let eff : Effect := { targets := subCtx'.toTargetSpec, body := effBody }
      return some (.installEffect (.createDelayedTrigger {
        pattern := .or .stepYourFirstMain (.stepBegins .postcombatMain (.player .you))
        duration := .untilEndOfTurn
        oneShot := true
        effect := eff
      }), false, ctx)
  if let some bodyBeforeMain := sl0.dropSuffixLow? " at the beginning of your next main phase" then
    let subCtx : DiscourseCtx := { cardName := ctx.cardName, isTrigger := false, lastSubject? := ctx.lastSubject?, lastTargetSlot? := ctx.lastTargetSlot?, lastPlayer? := ctx.lastPlayer?, lastActionVar? := ctx.lastActionVar?, nextVarIdx := ctx.nextVarIdx }
    if let some (effBody, _, subCtx') := parseSubClause subCtx bodyBeforeMain then
      let eff : Effect := { targets := subCtx'.toTargetSpec, body := effBody }
      return some (.installEffect (.createDelayedTrigger {
        pattern := .or .stepYourFirstMain (.stepBegins .postcombatMain (.player .you))
        duration := .indefinite
        oneShot := true
        effect := eff
      }), false, ctx)
  if let some bodyAfterFirstMain := (sl0.dropPrefixLow? "at the beginning of your next first main phase, ").orElse
      (fun _ => (sl0.dropPrefixLow? "at the beginning of your next precombat main phase, ").orElse
      (fun _ => (sl0.dropPrefixLow? "at the beginning of your first main phase, ").orElse
      (fun _ => sl0.dropPrefixLow? "at the beginning of your precombat main phase, "))) then
    let subCtx : DiscourseCtx := { cardName := ctx.cardName, isTrigger := false, lastSubject? := ctx.lastSubject?, lastTargetSlot? := ctx.lastTargetSlot?, lastPlayer? := ctx.lastPlayer?, lastActionVar? := ctx.lastActionVar?, nextVarIdx := ctx.nextVarIdx }
    if let some (effBody, _, subCtx') := parseSubClause subCtx bodyAfterFirstMain then
      let eff : Effect := { targets := subCtx'.toTargetSpec, body := effBody }
      return some (.installEffect (.createDelayedTrigger {
        pattern := .stepYourFirstMain
        duration := .indefinite
        oneShot := true
        effect := eff
      }), false, ctx)
  if let some bodyAfterMain := (sl0.dropPrefixLow? "at the beginning of your next main phase, ").orElse
      (fun _ => (sl0.dropPrefixLow? "at the beginning of your precombat main phase or your postcombat main phase, ").orElse
      (fun _ => sl0.dropPrefixLow? "at the beginning of your first main phase or your second main phase, ")) then
    let subCtx : DiscourseCtx := { cardName := ctx.cardName, isTrigger := false, lastSubject? := ctx.lastSubject?, lastTargetSlot? := ctx.lastTargetSlot?, lastPlayer? := ctx.lastPlayer?, lastActionVar? := ctx.lastActionVar?, nextVarIdx := ctx.nextVarIdx }
    if let some (effBody, _, subCtx') := parseSubClause subCtx bodyAfterMain then
      let eff : Effect := { targets := subCtx'.toTargetSpec, body := effBody }
      return some (.installEffect (.createDelayedTrigger {
        pattern := .or .stepYourFirstMain (.stepBegins .postcombatMain (.player .you))
        duration := .indefinite
        oneShot := true
        effect := eff
      }), false, ctx)
  if sl0.startsWithLow "when you next " || sl0.startsWithLow "when you cast your next " ||
      sl0.startsWithLow "until end of turn, when" ||
      sl0.startsWithLow "until your next turn, when" ||
      sl0.startsWithLow "until end of turn, at " || sl0.startsWithLow "at the beginning of the next " ||
      sl0.startsWithLow "at the beginning of your next " ||
      sl0.startsWithLow "at the beginning of each " ||
      ((sl0.startsWithLow "whenever " || sl0.startsWithLow "when ") && (s0Low.contains " until " || s0Low.contains " this turn," || s0Low.contains " this combat,")) then
    let (dur, trigStr0, oneShot) : DurationExpr × String × Bool :=
      if let some r := sl0.dropPrefixLow? "until end of turn, " then
        (.untilEndOfTurn, r, false)
      else if let some r := sl0.dropPrefixLow? "until your next turn, " then
        (.untilNextTurnOf .you, r, false)
      else if let some r := sl0.dropPrefixLow? "when you next " then
        (.untilEndOfTurn, "whenever you " ++ r.replace " this turn" "", true)
      else if let some r := sl0.dropPrefixLow? "when you cast your next " then
        (.untilEndOfTurn, "whenever you cast a " ++ r.replace " this turn" "", true)
      else if s0Low.contains " until your next turn," then
        (.untilNextTurnOf .you, s0.replace " until your next turn" "", false)
      else if s0Low.contains " until end of turn," then
        (.untilEndOfTurn, s0.replace " until end of turn" "", false)
      else if s0Low.contains " until end of combat," then
        (.untilEndOfCombat, s0.replace " until end of combat," ",", false)
      else if s0Low.contains " this combat," then
        (.untilEndOfCombat, s0.replace " this combat," ",", false)
      else if s0Low.contains " this turn," then
        (.untilEndOfTurn, s0.replace " this turn," ",", false)
      else if s0Low.contains " for the rest of the game," then
        (.indefinite, s0.replace " for the rest of the game" "", false)
      else if sl0.startsWithLow "at the beginning of the next upkeep," ||
          sl0.startsWithLow "at the beginning of your next upkeep," then
        (.indefinite, s0, true)
      else (.untilEndOfTurn, s0, true)
    let (trigStr, boundSubj?) : String × Option ObjectRef :=
      let tSl := LowerSlice.of trigStr0
      if let some r := (tSl.dropPrefixLow? "whenever any of those creatures ").orElse
          (fun _ => tSl.dropPrefixLow? "whenever either of those creatures ") then
        let ref : ObjectRef :=
          match ctx.lastSubject? with
          | some (.target i) => .target i
          | some .allTargets => .target (ctx.lastTargetSlot?.getD 0)
          | some (.stepObjects v) => .stepVar v
          | _ => if ctx.isTrigger then .triggerSubject else .this
        ("whenever this permanent " ++ r, some ref)
      else if let some r := (tSl.dropPrefixLow? "when target ").orElse (fun _ => tSl.dropPrefixLow? "whenever target ") then
        let ws := splitWordsRaw r
        if hws : ws.size >= 2 then
          if ws[0].all Char.isDigit then
            match ws[0].toNat? with
            | some n =>
              if n >= 1 then
                let restT := String.intercalate " " (ws.extract 1 ws.size).toList
                let kw := if tSl.startsWithLow "when " then "when " else "whenever "
                (kw ++ "this permanent " ++ restT, some (.target (n - 1)))
              else (trigStr0, none)
            | none => (trigStr0, none)
          else (trigStr0, none)
        else (trigStr0, none)
      else if let some r := (tSl.dropPrefixLow? "when the ").orElse (fun _ => tSl.dropPrefixLow? "whenever the ") then
        -- Match definite `"when the <slot description> dies..."` against prior target slots (`Fight for the Throne`)
        let kw := if tSl.startsWithLow "when " then "when " else "whenever "
        let matchSlot? : Option (Nat × String) := Id.run do
          for verb in #[" dies", " leaves the battlefield", " attacks", " blocks", " deals "] do
            if let some (subjPart, afterVerb) := splitFirstUnquotedCI? r verb then
              if let some np := parseNounPhrase subjPart then
                for i in [0 : ctx.slots.size] do
                  if hi : i < ctx.slots.size then
                    match ctx.slots[i].domain with
                    | .object zs pred =>
                      if zs == np.filter.zones && pred == np.filter.pred then
                        return some (i, verb ++ afterVerb)
                    | _ => pure ()
          return none
        match matchSlot? with
        | some (slotIdx, tailVerb) => (kw ++ "this permanent" ++ tailVerb, some (.target slotIdx))
        | none => (trigStr0, none)
      else
      let ref? : Option ObjectRef :=
        match ctx.lastSubject? with
        | some (.target i) => some (.target i)
        | some .allTargets => some (.target (ctx.lastTargetSlot?.getD 0))
        | some (.stepObjects v) => some (.stepVar v)
        | _ => none
      match ref? with
      | some ref =>
        if let some r := tSl.dropPrefixLow? "when it " then ("when this permanent " ++ r, some ref)
        else if let some r := tSl.dropPrefixLow? "whenever it " then ("whenever this permanent " ++ r, some ref)
        else if let some r := tSl.dropPrefixLow? "when that creature " then ("when this permanent " ++ r, some ref)
        else if let some r := tSl.dropPrefixLow? "whenever that creature " then ("whenever this permanent " ++ r, some ref)
        else if let some r := tSl.dropPrefixLow? "when that permanent " then ("when this permanent " ++ r, some ref)
        else if let some r := tSl.dropPrefixLow? "whenever that permanent " then ("whenever this permanent " ++ r, some ref)
        else (trigStr0, none)
      | none => (trigStr0, none)
    let hdrs := parseTriggerClauses trigStr ctx.cardName
    if let some hdr := hdrs[0]? then
      let pat0 := match boundSubj? with | some subj => substTriggerPatSubj subj hdr.pattern | none => hdr.pattern
      let pat :=
        match ctx.lastActionVar? with
        | some v =>
          match pat0 with
          | .zoneChange pr f t vc ch c et => .zoneChange (rebindPatVar v pr) f t vc ch c et
          | .damageDealt src r c n b q e =>
            if boundSubj?.isNone then .damageDealt (rebindPatVar v src) r c n b q e
            else pat0
          | .activateAbility w pr ak po fz tr sr os sp =>
            .activateAbility w (rebindPatVar v pr) ak po fz tr sr os sp
          | other => other
        | none => pat0
      let isObjEventPat : Bool :=
        match pat with
        | .stepBegins .. | .playerAction .. | .gainLife .. | .loseLife .. | .stateCondition .. => false
        | _ => true
      let effLow := lower hdr.effectText
      let refsOuterStep := effLow.contains "this way" || effLow.contains "the objects from step "
      let subSubj? :=
        if boundSubj?.isSome || (isObjEventPat && !refsOuterStep) then some .triggerSubject
        else match ctx.lastSubject? with
          | some (.target slotIdx) => some (.outerTarget slotIdx)
          | other => other
      let subCtx : DiscourseCtx := { cardName := ctx.cardName, isTrigger := true, lastSubject? := subSubj?, lastActionVar? := ctx.lastActionVar?, nextVarIdx := ctx.nextVarIdx }
      if let some (effBody0, _, subCtx') := parseSubClause subCtx hdr.effectText then
        let effBody1 :=
          if subCtx'.slots.isEmpty then
            ({ expr := { onObjectExpr := fun | .outerTarget s => .target s | o => o } } : AstTransform).mapInstruction effBody0
          else effBody0
        let effBody :=
          match pat, effBody1 with
          | .activateAbility .., .stack (.copyStackObject .triggerSubject copies mayRet copier chooseOne nonleg em fe false gks ft rad addT) =>
            .stack (.copyStackObject .triggerSubject copies mayRet copier chooseOne nonleg em fe true gks ft rad addT)
          | _, _ => effBody1
        let eff : Effect := { targets := subCtx'.toTargetSpec, body := effBody }
        return some (.installEffect (.createDelayedTrigger {
          pattern := pat
          grouping := hdr.grouping
          duration := dur
          oneShot
          interveningIf? := hdr.interveningIf?
          effect := eff
        }), false, ctx)
  return none

end Mtg.Engine.Parser
