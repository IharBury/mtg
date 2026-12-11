import Mtg.Engine.OracleData
import Mtg.Engine.Tests.RulingLookup

/-!
# Secrets of Strixhaven Mystical Archive (SOA) Oracle rulings table invariants

Every official Gatherer judge ruling for *Secrets of Strixhaven Mystical Archive* (SOA)
is recorded in `uniqueOracleRulings`. Full SOA catalog-to-ruling card-name
coverage and `modellingError?` checks run natively in `Mtg/OracleRoundtrip.lean`.

Runtime gameplay checks for SOA rulings live in `Mtg.Engine.SoaOracleTests2`,
`Mtg.Engine.SoaOracleTests3`, and `Mtg.Engine.Tests.SecretsOfStrixhavenMysticalArchive`.
-/

namespace Mtg.Engine.SoaRulingTests

open Mtg.Engine

#guard uniqueOracleRulingCount == 4975
#guard uniqueSoaOracleRulingCount == 155
#guard uniqueSoaOracleRulings.all (fun r => (soaRuling r.id).id == r.id)
#guard uniqueSoaOracleRulings.all (fun r => r.sets.any (· == "soa"))
#guard (uniqueSoaOracleRulings.filter (fun r => r.id ≥ 3842)).size == 57

end Mtg.Engine.SoaRulingTests
