import Mtg.Engine.OracleData
import Mtg.Engine.Tests.RulingLookup

/-!
# Edge of Eternities (EOE) Oracle rulings table invariants

Every official Gatherer judge ruling for *Edge of Eternities* (EOE) is recorded
in `uniqueOracleRulings`. Full EOE catalog-to-ruling card-name coverage and
`modellingError?` checks run natively in `Mtg/OracleRoundtrip.lean`.

Runtime gameplay checks for EOE rulings live in `Mtg.Engine.EoeOracleTests2`,
`Mtg.Engine.EoeOracleTests3`, `Mtg.Engine.EoeOracleTests4`, and
`Mtg.Engine.Tests.EdgeOfEternities`.
-/

namespace Mtg.Engine.EoeRulingTests

open Mtg.Engine

#guard uniqueOracleRulingCount == 5420
#guard uniqueEoeOracleRulingCount == 257
#guard uniqueEoeOracleRulings.all (fun r => (eoeRuling r.id).id == r.id)
#guard uniqueEoeOracleRulings.all (fun r => r.sets.any (· == "eoe"))
#guard (uniqueEoeOracleRulings.filter (fun r => r.id ≥ 5095)).size == 200

end Mtg.Engine.EoeRulingTests
