import Mtg.Engine.OracleData
import Mtg.Engine.Tests.RulingLookup

/-!
# Marvel Super Heroes Commander (MSC) Oracle rulings table invariants

Every official Gatherer judge ruling for *Magic: The Gathering | Marvel Super
Heroes Commander* (MSC) is recorded in `uniqueOracleRulings`. Full MSC
catalog-to-ruling card-name coverage and `modellingError?` checks run natively
in `Mtg/OracleRoundtrip.lean`.

Runtime gameplay checks for MSC rulings live in `Mtg.Engine.MscOracleTests2`,
`Mtg.Engine.MscOracleTests3`, `Mtg.Engine.MscOracleTests4`, and
`Mtg.Engine.Tests.MarvelSuperHeroesCommander`.
-/

namespace Mtg.Engine.MscRulingTests

open Mtg.Engine

#guard uniqueOracleRulingCount == 5051
#guard uniqueMscOracleRulingCount == 612
#guard uniqueMscOracleRulings.all (fun r => (mscRuling r.id).id == r.id)
#guard uniqueMscOracleRulings.all (fun r => r.sets.any (· == "msc"))
#guard (uniqueMscOracleRulings.filter (fun r => r.id ≥ 2546)).size == 366

end Mtg.Engine.MscRulingTests
