import Mtg.Engine.OracleData
import Mtg.Engine.Tests.RulingLookup

/-!
# Promo Cards (PRM) Oracle rulings table invariants

Every official Gatherer judge ruling for *Promo Cards* (PRM) is recorded in
`uniqueOracleRulings`. Full PRM catalog-to-ruling card-name coverage and
`modellingError?` checks run natively in `Mtg/OracleRoundtrip.lean`.

Runtime gameplay checks for PRM rulings live in `Mtg.Engine.PrmOracleTests2`
and `Mtg.Engine.Tests.PromoCards`.
-/

namespace Mtg.Engine.PrmRulingTests

open Mtg.Engine

#guard uniqueOracleRulingCount == 5094
#guard uniquePrmOracleRulingCount == 84
#guard uniquePrmOracleRulings.all (fun r => (prmRuling r.id).id == r.id)
#guard uniquePrmOracleRulings.all (fun r => r.sets.any (· == "prm"))
#guard (uniquePrmOracleRulings.filter (fun r => r.id ≥ 2518)).size == 28

end Mtg.Engine.PrmRulingTests
