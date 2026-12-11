import Mtg.Engine.OracleData
import Mtg.Engine.Tests.RulingLookup

/-!
# Teenage Mutant Ninja Turtles Commander (TMC) Oracle rulings table invariants

Every official Gatherer judge ruling for *Magic: The Gathering | Teenage Mutant
Ninja Turtles Commander* (TMC) is recorded in `uniqueOracleRulings`. Full TMC
catalog-to-ruling card-name coverage and `modellingError?` checks run natively
in `Mtg/OracleRoundtrip.lean`.

Runtime gameplay checks for TMC rulings live in `Mtg.Engine.TmcOracleTests2`,
`Mtg.Engine.TmcOracleTests3`, and
`Mtg.Engine.Tests.TeenageMutantNinjaTurtlesCommander`.
-/

namespace Mtg.Engine.TmcRulingTests

open Mtg.Engine

#guard uniqueOracleRulingCount == 5051
#guard uniqueTmcOracleRulingCount == 155
#guard uniqueTmcOracleRulings.all (fun r => (tmcRuling r.id).id == r.id)
#guard uniqueTmcOracleRulings.all (fun r => r.sets.any (· == "tmc"))
#guard (uniqueTmcOracleRulings.filter (fun r => r.id ≥ 4032)).size == 87

end Mtg.Engine.TmcRulingTests
