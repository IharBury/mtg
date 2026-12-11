import Mtg.Engine.OracleData
import Mtg.Engine.Tests.RulingLookup

/-!
# Avatar: The Last Airbender (TLA) Oracle rulings table invariants

Every official Gatherer judge ruling for *Magic: The Gathering | Avatar: The
Last Airbender* (TLA) is recorded in `uniqueOracleRulings`. Full TLA
catalog-to-ruling card-name coverage and `modellingError?` checks run natively
in `Mtg/OracleRoundtrip.lean`.

Runtime gameplay checks for TLA rulings live in `Mtg.Engine.TlaOracleTests2`,
`Mtg.Engine.TlaOracleTests3`, `Mtg.Engine.TlaOracleTests4`, and
`Mtg.Engine.Tests.AvatarTheLastAirbender`.
-/

namespace Mtg.Engine.TlaRulingTests

open Mtg.Engine

#guard uniqueOracleRulingCount == 5094
#guard uniqueTlaOracleRulingCount == 277
#guard uniqueTlaOracleRulings.all (fun r => (tlaRuling r.id).id == r.id)
#guard uniqueTlaOracleRulings.all (fun r => r.sets.any (· == "tla"))
#guard (uniqueTlaOracleRulings.filter (fun r => r.id ≥ 4587)).size == 218

end Mtg.Engine.TlaRulingTests
