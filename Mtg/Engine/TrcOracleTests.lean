import Mtg.Engine.OracleData
import Mtg.Engine.Tests.RulingLookup

/-!
# Star Trek Commander (TRC) Oracle rulings table invariants

Every official Gatherer judge ruling for *Magic: The Gathering | Star Trek
Commander* (TRC) is recorded in `uniqueOracleRulings`. Full TRC
catalog-to-ruling card-name coverage and `modellingError?` checks run natively
in `Mtg/OracleRoundtrip.lean`.

Runtime gameplay checks for TRC rulings live in `Mtg.Engine.TrcOracleTests2`
and `Mtg.Engine.Tests.StarTrekCommander`.
-/

namespace Mtg.Engine.TrcRulingTests

open Mtg.Engine

#guard uniqueOracleRulingCount == 5294
#guard uniqueTrcOracleRulingCount == 467
#guard uniqueTrcOracleRulings.all (fun r => (trcRuling r.id).id == r.id)
#guard uniqueTrcOracleRulings.all (fun r => r.sets.any (· == "trc"))

end Mtg.Engine.TrcRulingTests
