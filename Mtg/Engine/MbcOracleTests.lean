import Mtg.Engine.OracleData
import Mtg.Engine.Tests.RulingLookup

/-!
# Mystery Booster Commander Edition (MBC) Oracle rulings table invariants

Every official Gatherer judge ruling for *Mystery Booster Commander Edition*
(MBC) is recorded in `uniqueOracleRulings`. Full MBC catalog-to-ruling
card-name coverage and `modellingError?` checks run natively in
`Mtg/OracleRoundtrip.lean`.

Runtime gameplay checks for MBC rulings live in `Mtg.Engine.MbcOracleTests2`,
`Mtg.Engine.MbcOracleTests3`, `Mtg.Engine.MbcOracleTests4`, and
`Mtg.Engine.Tests.MysteryBoosterCommander`.
-/

namespace Mtg.Engine.MbcRulingTests

open Mtg.Engine

#guard uniqueOracleRulingCount == 5294
#guard uniqueMbcOracleRulingCount == 199
#guard uniqueMbcOracleRulings.all (fun r => (mbcRuling r.id).id == r.id)
#guard uniqueMbcOracleRulings.all (fun r => r.sets.any (· == "mbc"))
#guard (uniqueMbcOracleRulings.filter (fun r => r.id ≥ 1778)).size == 146

end Mtg.Engine.MbcRulingTests
