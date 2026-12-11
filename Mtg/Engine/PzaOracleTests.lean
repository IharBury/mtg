import Mtg.Engine.OracleData
import Mtg.Engine.Tests.RulingLookup

/-!
# Teenage Mutant Ninja Turtles Source Material (PZA) Oracle rulings table invariants

Every official Gatherer judge ruling for *Magic: The Gathering | Teenage Mutant
Ninja Turtles Source Material* / *Borderless Source Material Cards* (PZA) is
recorded in `uniqueOracleRulings`. Full PZA catalog-to-ruling card-name coverage
and `modellingError?` checks run natively in `Mtg/OracleRoundtrip.lean`.

Runtime gameplay checks for PZA rulings live in `Mtg.Engine.PzaOracleTests2`,
`Mtg.Engine.PzaOracleTests3`, and
`Mtg.Engine.Tests.TeenageMutantNinjaTurtlesSourceMaterial`.
-/

namespace Mtg.Engine.PzaRulingTests

open Mtg.Engine

#guard uniqueOracleRulingCount == 4804
#guard uniquePzaOracleRulingCount == 73
#guard uniquePzaOracleRulings.all (fun r => (pzaRuling r.id).id == r.id)
#guard uniquePzaOracleRulings.all (fun r => r.sets.any (· == "pza"))
#guard (uniquePzaOracleRulings.filter (fun r => r.id ≥ 4119)).size == 52

end Mtg.Engine.PzaRulingTests
