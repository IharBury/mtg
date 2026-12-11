import Mtg.Engine.OracleData
import Mtg.Engine.Tests.RulingLookup

/-!
# Secret Lair Drop: The Zeta Set (SLZ) Oracle rulings table invariants

Every official Gatherer judge ruling for *Secret Lair Drop: The Zeta Set* (SLZ)
is recorded in `uniqueOracleRulings`. Full SLZ catalog-to-ruling card-name
coverage and `modellingError?` checks run natively in `Mtg/OracleRoundtrip.lean`.

Runtime gameplay checks for SLZ rulings live in `Mtg.Engine.SlzOracleTests2`,
`Mtg.Engine.SlzOracleTests3`, `Mtg.Engine.SlzOracleTests4`, and
`Mtg.Engine.Tests.TheZetaSet`.
-/

namespace Mtg.Engine.SlzRulingTests

open Mtg.Engine

#guard uniqueOracleRulingCount == 5294
#guard uniqueSlzOracleRulingCount == 261
#guard uniqueSlzOracleRulings.all (fun r => (slzRuling r.id).id == r.id)
#guard uniqueSlzOracleRulings.all (fun r => r.sets.any (· == "slz"))
#guard (uniqueSlzOracleRulings.filter (fun r => r.id ≥ 2322)).size == 196

end Mtg.Engine.SlzRulingTests
