import Mtg.Engine.OracleData
import Mtg.Engine.Tests.RulingLookup

/-!
# Edge of Eternities Commander (EOC) Oracle rulings table invariants

Every official Gatherer judge ruling for *Edge of Eternities Commander* (EOC)
is recorded in `uniqueOracleRulings`. Full EOC catalog-to-ruling card-name
coverage and `modellingError?` checks run natively in `Mtg/OracleRoundtrip.lean`.

Runtime gameplay checks for EOC rulings live in `Mtg.Engine.EocOracleTests2`,
`Mtg.Engine.EocOracleTests3`, and `Mtg.Engine.Tests.EdgeOfEternitiesCommander`.
-/

namespace Mtg.Engine.EocRulingTests

open Mtg.Engine

#guard uniqueOracleRulingCount == 5470
#guard uniqueEocOracleRulingCount == 291
#guard uniqueEocOracleRulings.all (fun r => (eocRuling r.id).id == r.id)
#guard uniqueEocOracleRulings.all (fun r => r.sets.any (· == "eoc"))
#guard (uniqueEocOracleRulings.filter (fun r => r.id ≥ 5295)).size == 126

end Mtg.Engine.EocRulingTests
