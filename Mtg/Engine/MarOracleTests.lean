import Mtg.Engine.OracleData
import Mtg.Engine.Tests.RulingLookup

/-!
# Marvel Universe / Source Material Cards (MAR) Oracle rulings table invariants

Every official Gatherer judge ruling for *Source Material Cards* / *Marvel
Universe* (MAR) is recorded in `uniqueOracleRulings`. Full MAR
catalog-to-ruling card-name coverage and `modellingError?` checks run natively
in `Mtg/OracleRoundtrip.lean`.

Runtime gameplay checks for MAR rulings live in `Mtg.Engine.MarOracleTests2`,
`Mtg.Engine.MarOracleTests3`, and `Mtg.Engine.Tests.MarvelUniverse`.
-/

namespace Mtg.Engine.MarRulingTests

open Mtg.Engine

#guard uniqueOracleRulingCount == 5094
#guard uniqueMarOracleRulingCount == 314
#guard uniqueMarOracleRulings.all (fun r => (marRuling r.id).id == r.id)
#guard uniqueMarOracleRulings.all (fun r => r.sets.any (· == "mar"))
#guard (uniqueMarOracleRulings.filter (fun r => r.id ≥ 2912)).size == 228

end Mtg.Engine.MarRulingTests
