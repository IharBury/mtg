import Mtg.Engine.Card.Ability
import Mtg.Engine.Card.AstTransform
import Mtg.Engine.Card.Parser.TextScan
import Mtg.Engine.Card.Parser.ExprNounValue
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

private def substTriggerPatSubj (subj : ObjectRef) (pat : TriggerPattern) : TriggerPattern :=
  ({ expr := { onObjectPred := fun | .sameAs .this => .sameAs subj | p => p } } : AstTransform).mapTriggerPattern pat

private def rebindPatVar (v : VarId) (p : ObjectPred) : ObjectPred :=
  ({ onObjectRef := fun | .stepVar _ => .stepVar v | r => r } : ExprTransform).mapObjectPred p

/-- Parse one-shot replacement-effect sentences (`"If this spell would leave the stack,
exile it instead"`, `"If a spell cast this way would be put into a graveyard, exile it
instead"`, `"If <subj> would die [this turn], exile it instead"`). -/
def parseOneShotReplacementClause? (ctx : DiscourseCtx) (sl0 : LowerSlice) :
    Option (Instruction × Bool × DiscourseCtx) := Id.run do
  if sl0.startsWithLow "if this spell would leave the stack, exile it instead" then
    return some (.installEffect (.applyReplacement .untilEndOfTurn .exileOnLeaveStack), false, ctx)
  if sl0.startsWithLow "if a spell cast this way would be put into a graveyard, exile it instead" then
    return some (.installEffect (.applyReplacement .untilEndOfTurn (.exileInsteadOfDying { zones := .stack, pred := .anyObject } none)), false, ctx)
  if sl0.low == "if it's a creature, it can't be regenerated this turn, and if it would die this turn, exile it instead" ||
      sl0.low == "if it is a creature, it can't be regenerated this turn, and if it would die this turn, exile it instead" ||
      sl0.low == "if target is a creature, it can't be regenerated until end of turn; if that creature would die this turn, exile it instead" ||
      sl0.low == "if it is a creature, it can't be regenerated until end of turn; if that creature would die this turn, exile it instead" then
    let slotIdx := ctx.lastTargetSlot?.getD 0
    let subjFilter : ObjectFilter := { zones := .battlefield, pred := .sameAs (.target slotIdx) }
    let cantRegen := Instruction.installEffect (.applyRule .untilEndOfTurn (.game (.cantBeRegenerated (.matching subjFilter))))
    let exileDie := Instruction.installEffect (.applyReplacement .untilEndOfTurn (.exileInsteadOfDying subjFilter none))
    return some (.ifCond (.exists (.filter (.target slotIdx) (.hasType .creature))) (.seq #[cantRegen, exileDie]) .noop, false, ctx)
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
        (.untilEndOfTurn, s0.replace " this turn," ",", sl0.startsWithLow "when you ")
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
      if let some (effBody, _, subCtx') := parseSubClause subCtx hdr.effectText then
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
