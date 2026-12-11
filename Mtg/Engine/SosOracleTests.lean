import Mtg.Engine.OracleData
import Mtg.Engine.Tests.RulingLookup

/-!
# Secrets of Strixhaven (SOS) Oracle rulings table invariants

Every official Gatherer judge ruling for *Secrets of Strixhaven* (SOS) is
recorded in `uniqueOracleRulings`. Full SOS catalog-to-ruling card-name
coverage and `modellingError?` checks run natively in `Mtg/OracleRoundtrip.lean`.

Runtime gameplay checks for SOS rulings live in `Mtg.Engine.SosOracleTests2`,
`Mtg.Engine.SosOracleTests3`, and `Mtg.Engine.Tests.SecretsOfStrixhaven`.
-/

namespace Mtg.Engine.SosRulingTests

open Mtg.Engine

#guard uniqueOracleRulingCount == 4975
#guard uniqueSosOracleRulingCount == 235
#guard uniqueSosOracleRulings.all (fun r => (sosRuling r.id).id == r.id)
#guard uniqueSosOracleRulings.all (fun r => r.sets.any (· == "sos"))
#guard (uniqueSosOracleRulings.filter (fun r => r.id ≥ 3140)).size == 167

end Mtg.Engine.SosRulingTests
