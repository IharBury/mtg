import Mtg.Engine.Card.Parser.StaticPlayCostRules
import Mtg.Engine.Card.Parser.StaticBoardReplRules

/-!
# Stage-4c-ii Core Unconditional Static Rules Dispatcher (`StaticCoreRules`)

Thin dispatcher (`parseCoreStaticRules`) guarding against triggered/activated
clauses, running `exactCoreStaticMap`, and delegating to parallel
`StaticPlayCostRules` (Enchant/cost-modifier/play rules, off `CostGrammar`) and
`StaticBoardReplRules` (board/replacement/card-level continuous rules, without
directly importing `TargetGrammar` and off `KeywordGrammar`).
-/

namespace Mtg.Engine.Parser

open Mtg.Engine
open Mtg.Engine.OracleNorm

def parseCoreStaticRules (raw : String) (cardName : String := "") :
    Option (Array StaticAbility) := Id.run do
  let cleaned := cleanClause (stripReminderText raw)
  if cleaned.isEmpty then return none
  let cleanSl := LowerSlice.of cleaned
  -- Do not intercept triggered abilities (`When`/`Whenever`/`At the beginning`) or activated abilities (`:`)
  -- unless the colon is inside quotes (`Creatures you control have "{T}: Add ..."`).
  if cleanSl.startsWithLow "when " || cleanSl.startsWithLow "whenever " || cleanSl.startsWithLow "at the beginning" then
    return none
  let beforeQuote := (cleaned.splitOn "\"").headD cleaned
  if beforeQuote.contains ':' then
    return none

  let selfNorm := cleanClause (replaceCardNameOutsideQuotes cleaned cardName "this permanent")
  let sl := LowerSlice.of selfNorm

  -- 0. O(1) exact-match unconditional rules
  if let some sas := exactCoreStaticMap.get? sl.low then
    return some sas

  -- 1–4. Enchant restrictions, cost modifiers, and play rules (preserving committed `none` rejections)
  if let some res := parseStaticPlayCostRules cleaned cleanSl sl cardName then
    return res

  -- 5–7. Board/trigger rules, ETB/replacement effects, and card-level continuous abilities
  parseStaticBoardReplRules cleaned sl cardName

end Mtg.Engine.Parser
