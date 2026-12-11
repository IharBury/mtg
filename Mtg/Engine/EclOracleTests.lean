import Mtg.Engine.OracleData
import Mtg.Engine.Tests.RulingLookup

/-!
# Lorwyn Eclipsed (ECL) Oracle rulings table invariants

Every official Gatherer judge ruling for *Lorwyn Eclipsed* (ECL) is recorded in
`uniqueOracleRulings`. Full ECL catalog-to-ruling card-name coverage and
`modellingError?` checks run natively in `Mtg/OracleRoundtrip.lean`.

Runtime gameplay checks for ECL rulings live in `Mtg.Engine.EclOracleTests2`,
`Mtg.Engine.EclOracleTests3`, `Mtg.Engine.EclOracleTests4`, and
`Mtg.Engine.Tests.LorwynEclipsed`.
-/

namespace Mtg.Engine.EclRulingTests

open Mtg.Engine

#guard uniqueOracleRulingCount == 5051
#guard uniqueEclOracleRulingCount == 300
#guard uniqueEclOracleRulings.all (fun r => (eclRuling r.id).id == r.id)
#guard uniqueEclOracleRulings.all (fun r => r.sets.any (· == "ecl"))
#guard (uniqueEclOracleRulings.filter (fun r => r.id ≥ 4171)).size == 231

end Mtg.Engine.EclRulingTests
