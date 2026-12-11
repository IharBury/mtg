import Mtg.Engine.OracleData
import Mtg.Engine.Tests.RulingLookup

/-!
# Avatar: The Last Airbender Extra (TLE) Oracle rulings table invariants

Every official Gatherer judge ruling for *Magic: The Gathering | Avatar: The
Last Airbender* Extra (TLE) is recorded in `uniqueOracleRulings`. Full TLE
catalog-to-ruling card-name coverage and `modellingError?` checks run natively
in `Mtg/OracleRoundtrip.lean`.

Runtime gameplay checks for TLE rulings live in `Mtg.Engine.TleOracleTests2`,
`Mtg.Engine.TleOracleTests3`, `Mtg.Engine.TleOracleTests4`, and
`Mtg.Engine.Tests.AvatarTheLastAirbenderExtra`.
-/

namespace Mtg.Engine.TleRulingTests

open Mtg.Engine

#guard uniqueOracleRulingCount == 5470
#guard uniqueTleOracleRulingCount == 320
#guard uniqueTleOracleRulings.all (fun r => (tleRuling r.id).id == r.id)
#guard uniqueTleOracleRulings.all (fun r => r.sets.any (· == "tle"))
#guard (uniqueTleOracleRulings.filter (fun r => r.id ≥ 4805)).size == 171

end Mtg.Engine.TleRulingTests
