import Mtg.Engine.OracleData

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

/-- Look up a unique judge ruling by 1-based id in `uniqueOracleRulings`. -/
def trcRuling (id : Nat) : OracleRuling :=
  uniqueOracleRulings[id - 1]!

#guard uniqueOracleRulingCount == 1694
#guard uniqueTrcOracleRulingCount == 467
#guard uniqueTrcOracleRulings.all (fun r => (trcRuling r.id).id == r.id)
#guard uniqueTrcOracleRulings.all (fun r => r.sets.any (· == "trc"))

end Mtg.Engine.TrcRulingTests
