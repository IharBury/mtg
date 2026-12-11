import Mtg.Engine.OracleData
import Mtg.Engine.Tests.RulingLookup

/-!
# Lorwyn Eclipsed Commander (ECC) Oracle rulings table invariants

Every official Gatherer judge ruling for *Lorwyn Eclipsed Commander* (ECC) is
recorded in `uniqueOracleRulings`. Full ECC catalog-to-ruling card-name coverage
and `modellingError?` checks run natively in `Mtg/OracleRoundtrip.lean`.

Runtime gameplay checks for ECC rulings live in `Mtg.Engine.EccOracleTests2`,
`Mtg.Engine.EccOracleTests3`, and `Mtg.Engine.Tests.LorwynEclipsedCommander`.
-/

namespace Mtg.Engine.EccRulingTests

open Mtg.Engine

#guard uniqueOracleRulingCount == 5043
#guard uniqueEccOracleRulingCount == 340
#guard uniqueEccOracleRulings.all (fun r => (eccRuling r.id).id == r.id)
#guard uniqueEccOracleRulings.all (fun r => r.sets.any (· == "ecc"))
#guard (uniqueEccOracleRulings.filter (fun r => r.id ≥ 4402)).size == 185

end Mtg.Engine.EccRulingTests
