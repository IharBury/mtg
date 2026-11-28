import Mtg.Engine.OracleData

/-!
# Star Trek (TRK) Oracle rulings table invariants

Every official Gatherer judge ruling for *Magic: The Gathering | Star Trek*
(TRK) is recorded in `uniqueOracleRulings`. Full TRK catalog-to-ruling
card-name coverage and `modellingError?` checks run natively in
`Mtg/OracleRoundtrip.lean`.

Runtime gameplay checks for TRK rulings live in `Mtg.Engine.TrkOracleTests2`
and `Mtg.Engine.Tests.StarTrek`.
-/

namespace Mtg.Engine.TrkRulingTests

open Mtg.Engine

/-- Look up a unique judge ruling by 1-based id in `uniqueOracleRulings`. -/
def trkRuling (id : Nat) : OracleRuling :=
  uniqueOracleRulings[id - 1]!

#guard uniqueOracleRulingCount == 1694
#guard uniqueTrkOracleRulingCount == 302
#guard uniqueTrkOracleRulings.all (fun r => (trkRuling r.id).id == r.id)
#guard uniqueTrkOracleRulings.all (fun r => r.sets.any (· == "trk"))

end Mtg.Engine.TrkRulingTests
