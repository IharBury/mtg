import Mtg.Engine.OracleData
import Mtg.Engine.Tests.RulingLookup

/-!
# Through the Omenpaths (OM1) Oracle rulings table invariants

Every official Gatherer judge ruling for *Through the Omenpaths* (OM1) is
recorded in `uniqueOracleRulings`. Full OM1 catalog-to-ruling card-name
coverage and `modellingError?` checks run natively in `Mtg/OracleRoundtrip.lean`.

Live `Game` checks for every new OM1 ruling (`5052`–`5094`) live in
`Mtg.Engine.Om1OracleTests2` and `Mtg.Engine.Om1OracleTests3`, and OM1 card and
mechanic checks live in `Mtg.Engine.Tests.ThroughTheOmenpaths`.
-/

namespace Mtg.Engine.Om1RulingTests

open Mtg.Engine

#guard uniqueOracleRulingCount == 5420
#guard uniqueOm1OracleRulingCount == 119
#guard uniqueOm1OracleRulings.all (fun r => (om1Ruling r.id).id == r.id)
#guard uniqueOm1OracleRulings.all (fun r => r.sets.any (· == "om1"))
#guard (uniqueOm1OracleRulings.filter (fun r => r.id ≥ 5052)).size == 43

end Mtg.Engine.Om1RulingTests
