import Mtg.Engine.OracleData
import Mtg.Engine.Tests.RulingLookup

/-!
# Secrets of Strixhaven Commander (SOC) Oracle rulings table invariants

Every official Gatherer judge ruling for *Secrets of Strixhaven Commander* (SOC)
is recorded in `uniqueOracleRulings`. Full SOC catalog-to-ruling card-name
coverage and `modellingError?` checks run natively in `Mtg/OracleRoundtrip.lean`.

Runtime gameplay checks for SOC rulings live in `Mtg.Engine.SocOracleTests2`,
`Mtg.Engine.SocOracleTests3`, and `Mtg.Engine.Tests.SecretsOfStrixhavenCommander`.
-/

namespace Mtg.Engine.SocRulingTests

open Mtg.Engine

#guard uniqueOracleRulingCount == 5094
#guard uniqueSocOracleRulingCount == 826
#guard uniqueSocOracleRulings.all (fun r => (socRuling r.id).id == r.id)
#guard uniqueSocOracleRulings.all (fun r => r.sets.any (· == "soc"))
#guard (uniqueSocOracleRulings.filter (fun r => r.id ≥ 3307)).size == 535

end Mtg.Engine.SocRulingTests
