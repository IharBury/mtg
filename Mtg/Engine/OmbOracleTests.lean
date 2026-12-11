import Mtg.Engine.OracleData
import Mtg.Engine.Tests.RulingLookup

/-!
# Omenpaths Bonus Sheet (OMB) Oracle rulings table invariants

Every official Gatherer judge ruling for *Omenpaths Bonus Sheet* (OMB) is
recorded in `uniqueOracleRulings`. All 118 unique Gatherer OMB rulings (across
31 unique ruled OMB cards; the remaining 9 OMB cards have no official Gatherer
rulings) are shared with *Source Material Cards* / *Marvel Universe* (MAR) and
earlier sets, adding no new ruling ids. Full OMB catalog-to-ruling card-name
coverage and `modellingError?` checks run natively in `Mtg/OracleRoundtrip.lean`.

Live `Game` checks for OMB Oracle rulings live in `Mtg.Engine.OmbOracleTests2`
(alongside shared MAR/earlier-set checks in `Mtg.Engine.MarOracleTests2` and
`Mtg.Engine.MarOracleTests3`), and OMB card smoke checks live in
`Mtg.Engine.Tests.OmenpathsBonusSheet`.
-/

namespace Mtg.Engine.OmbRulingTests

open Mtg.Engine

#guard uniqueOracleRulingCount == 5470
#guard uniqueOmbOracleRulingCount == 118
#guard uniqueOmbOracleRulings.all (fun r => (ombRuling r.id).id == r.id)
#guard uniqueOmbOracleRulings.all (fun r => r.sets.any (· == "omb"))
#guard uniqueOmbOracleRulings.all (fun r => r.sets.any (· == "mar"))
#guard (uniqueOmbOracleRulings.filter (fun r => r.sets.all (· == "omb"))).size == 0

end Mtg.Engine.OmbRulingTests
