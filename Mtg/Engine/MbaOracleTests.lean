import Mtg.Engine.OracleData
import Mtg.Engine.Tests.RulingLookup

/-!
# Mystery Booster Commander Edition (Acorn) (MBA) Oracle rulings table invariants

Every official Gatherer judge ruling for *Mystery Booster Commander Edition
(Acorn)* (MBA) is recorded in `uniqueOracleRulings`. Full MBA catalog-to-ruling
card-name coverage and `modellingError?` checks run natively in
`Mtg/OracleRoundtrip.lean`.

Runtime gameplay checks for MBA rulings live in `Mtg.Engine.MbaOracleTests2`,
`Mtg.Engine.MbaOracleTests3`, and
`Mtg.Engine.Tests.MysteryBoosterCommanderAcorn`.
-/

namespace Mtg.Engine.MbaRulingTests

open Mtg.Engine

#guard uniqueOracleRulingCount == 5294
#guard uniqueMbaOracleRulingCount == 45
#guard uniqueMbaOracleRulings.all (fun r => (mbaRuling r.id).id == r.id)
#guard uniqueMbaOracleRulings.all (fun r => r.sets.any (· == "mba"))
#guard (uniqueMbaOracleRulings.filter (fun r => r.id ≥ 1924)).size == 40

end Mtg.Engine.MbaRulingTests
