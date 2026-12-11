import Mtg.Engine.OracleData
import Mtg.Engine.Tests.RulingLookup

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

#guard uniqueOracleRulingCount == 5043
#guard uniqueTrkOracleRulingCount == 302
#guard uniqueTrkOracleRulings.all (fun r => (trkRuling r.id).id == r.id)
#guard uniqueTrkOracleRulings.all (fun r => r.sets.any (· == "trk"))

end Mtg.Engine.TrkRulingTests
