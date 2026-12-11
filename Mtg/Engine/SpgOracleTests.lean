import Mtg.Engine.OracleData
import Mtg.Engine.Tests.RulingLookup

/-!
# Special Guests (SPG) Oracle rulings table invariants

Every official Gatherer judge ruling for *Special Guests* (SPG) is recorded in
`uniqueOracleRulings`. Full SPG catalog-to-ruling card-name coverage and
`modellingError?` checks run natively in `Mtg/OracleRoundtrip.lean`.

Runtime gameplay checks for SPG rulings live in `Mtg.Engine.SpgOracleTests2`,
`Mtg.Engine.SpgOracleTests3`, `Mtg.Engine.SpgOracleTests4`, and
`Mtg.Engine.Tests.SpecialGuests`.
-/

namespace Mtg.Engine.SpgRulingTests

open Mtg.Engine

#guard uniqueOracleRulingCount == 4804
#guard uniqueSpgOracleRulingCount == 428
#guard uniqueSpgOracleRulings.all (fun r => (spgRuling r.id).id == r.id)
#guard uniqueSpgOracleRulings.all (fun r => r.sets.any (· == "spg"))
#guard (uniqueSpgOracleRulings.filter (fun r => r.id ≥ 1964)).size == 358

end Mtg.Engine.SpgRulingTests
