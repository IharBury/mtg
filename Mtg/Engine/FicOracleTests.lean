import Mtg.Engine.OracleData
import Mtg.Engine.Tests.RulingLookup

/-!
# Magic: The Gathering—FINAL FANTASY Commander (FIC) Oracle rulings table invariants

Every official Gatherer judge ruling for *Magic: The Gathering—FINAL FANTASY
Commander* (FIC) is recorded in `uniqueOracleRulings`. Full FIC catalog-to-ruling
card-name coverage and `modellingError?` checks run natively in
`Mtg/OracleRoundtrip.lean`.

Runtime gameplay checks for FIC rulings and mechanics live in
`Mtg.Engine.FicOracleTests2`, `Mtg.Engine.FicOracleTests3`,
`Mtg.Engine.FicOracleTests4`, and `Mtg.Engine.Tests.FinalFantasyCommander`.
-/

namespace Mtg.Engine.FicRulingTests

open Mtg.Engine

#guard uniqueOracleRulingCount == 6076
#guard uniqueFicOracleRulingCount == 704
#guard uniqueFicOracleRulings.all (fun r => (ficRuling r.id).id == r.id)
#guard uniqueFicOracleRulings.all (fun r => r.sets.any (· == "fic"))
#guard (uniqueFicOracleRulings.filter (fun r => r.id ≥ 5767)).size == 310

end Mtg.Engine.FicRulingTests
