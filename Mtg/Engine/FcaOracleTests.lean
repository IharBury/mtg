import Mtg.Engine.OracleData
import Mtg.Engine.Tests.RulingLookup

/-!
# FINAL FANTASY: Through the Ages (FCA) Oracle rulings table invariants

Every official Gatherer judge ruling for *FINAL FANTASY: Through the Ages* (FCA)
is recorded in `uniqueOracleRulings`. Full FCA catalog-to-ruling card-name
coverage and `modellingError?` checks run natively in `Mtg/OracleRoundtrip.lean`.

Runtime gameplay checks for FCA rulings and mechanics live in
`Mtg.Engine.FcaOracleTests2`, `Mtg.Engine.FcaOracleTests3`,
`Mtg.Engine.FcaOracleTests4`, and `Mtg.Engine.Tests.FinalFantasyThroughTheAges`.
-/

namespace Mtg.Engine.FcaRulingTests

open Mtg.Engine

#guard uniqueOracleRulingCount == 6654
#guard uniqueFcaOracleRulingCount == 231
#guard uniqueFcaOracleRulings.all (fun r => (fcaRuling r.id).id == r.id)
#guard uniqueFcaOracleRulings.all (fun r => r.sets.any (· == "fca"))
#guard (uniqueFcaOracleRulings.filter (fun r => r.id ≥ 6077)).size == 116

end Mtg.Engine.FcaRulingTests
