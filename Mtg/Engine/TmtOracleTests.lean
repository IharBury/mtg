import Mtg.Engine.OracleData
import Mtg.Engine.Tests.RulingLookup

/-!
# Teenage Mutant Ninja Turtles (TMT) Oracle rulings table invariants

Every official Gatherer judge ruling for *Magic: The Gathering | Teenage Mutant
Ninja Turtles* (TMT) is recorded in `uniqueOracleRulings`. Full TMT
catalog-to-ruling card-name coverage and `modellingError?` checks run natively
in `Mtg/OracleRoundtrip.lean`.

Runtime gameplay checks for TMT rulings live in `Mtg.Engine.TmtOracleTests2`,
`Mtg.Engine.TmtOracleTests3`, and `Mtg.Engine.Tests.TeenageMutantNinjaTurtles`.
-/

namespace Mtg.Engine.TmtRulingTests

open Mtg.Engine

#guard uniqueOracleRulingCount == 5043
#guard uniqueTmtOracleRulingCount == 167
#guard uniqueTmtOracleRulings.all (fun r => (tmtRuling r.id).id == r.id)
#guard uniqueTmtOracleRulings.all (fun r => r.sets.any (· == "tmt"))
#guard (uniqueTmtOracleRulings.filter (fun r => r.id ≥ 3899)).size == 133

end Mtg.Engine.TmtRulingTests
