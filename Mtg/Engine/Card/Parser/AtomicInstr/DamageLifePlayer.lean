import Mtg.Engine.Card.Parser.AtomicInstr.DamageLife
import Mtg.Engine.Card.Parser.AtomicInstr.PlayerAction

/-!
# Stage-4b Atomic Instruction Grammar — Damage, Life, Player & Stack (`AtomicInstr/DamageLifePlayer`)

Thin dispatcher and re-export barrel combining parallel `AtomicInstr.DamageLife`
(`parseDamageLifeLead?`, `predHasPlaneswalker`, `parseSubjectDamageFight?`) and
`AtomicInstr.PlayerAction` (`parseStandaloneIdiom?`, `parsePlayerStackTurnLead?`,
`parseSubjectPlayerAction?`).
-/

namespace Mtg.Engine.Parser

open Mtg.Engine

/-- Lead-verb dispatcher delegating cleanly across `parseDamageLifeLead?` and
`parsePlayerStackTurnLead?`. -/
def parseDamageLifePlayerLead? (qp : QuotedAbilityParsers) (hooks : AtomicInstrHooks)
    (ctx : DiscourseCtx) (norm : String) (sl : LowerSlice) (lead : String) :
    Option (Instruction × Bool × DiscourseCtx) :=
  match lead with
  | "gain" | "exchange" | "lose" | "prevent" | "deals" | "you" =>
    parseDamageLifeLead? qp hooks ctx norm sl lead
  | _ =>
    parsePlayerStackTurnLead? ctx norm sl lead

end Mtg.Engine.Parser
