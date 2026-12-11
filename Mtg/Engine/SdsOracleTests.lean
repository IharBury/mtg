import Mtg.Engine.OracleData
import Mtg.Engine.Tests.RulingLookup

/-!
# Star Trek Stardates (SDS) Oracle rulings table invariants

Every official Gatherer judge ruling for *Magic: The Gathering | Star Trek
Stardates* (SDS) is recorded in `uniqueOracleRulings`. Full SDS
catalog-to-ruling card-name coverage and `modellingError?` checks run natively
in `Mtg/OracleRoundtrip.lean`.

Runtime gameplay checks for SDS rulings live in `Mtg.Engine.SdsOracleTests2`,
`Mtg.Engine.SdsOracleTests3`, and `Mtg.Engine.Tests.StarTrekStardates`.
-/

namespace Mtg.Engine.SdsRulingTests

open Mtg.Engine

#guard uniqueOracleRulingCount == 4975
#guard uniqueSdsOracleRulingCount == 99
#guard uniqueSdsOracleRulings.all (fun r => (sdsRuling r.id).id == r.id)
#guard uniqueSdsOracleRulings.all (fun r => r.sets.any (· == "sds"))

end Mtg.Engine.SdsRulingTests
