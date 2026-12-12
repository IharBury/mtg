import Mtg.Engine.OracleData
import Mtg.Engine.Tests.RulingLookup

/-!
# Magic: The Gathering—FINAL FANTASY (FIN) Oracle rulings table invariants

Every official Gatherer judge ruling for *Magic: The Gathering—FINAL FANTASY*
(FIN) is recorded in `uniqueOracleRulings`. Full FIN catalog-to-ruling card-name
coverage and `modellingError?` checks run natively in `Mtg/OracleRoundtrip.lean`.

Runtime gameplay checks for FIN rulings and mechanics live in
`Mtg.Engine.FinOracleTests2`, `Mtg.Engine.FinOracleTests3`,
`Mtg.Engine.FinOracleTests4`, and `Mtg.Engine.Tests.FinalFantasy`.
-/

namespace Mtg.Engine.FinRulingTests

open Mtg.Engine

#guard uniqueOracleRulingCount == 5766
#guard uniqueFinOracleRulingCount == 392
#guard uniqueFinOracleRulings.all (fun r => (finRuling r.id).id == r.id)
#guard uniqueFinOracleRulings.all (fun r => r.sets.any (· == "fin"))
#guard (uniqueFinOracleRulings.filter (fun r => r.id ≥ 5471)).size == 296

end Mtg.Engine.FinRulingTests
