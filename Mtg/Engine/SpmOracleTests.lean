import Mtg.Engine.OracleData
import Mtg.Engine.Tests.RulingLookup

/-!
# Marvel's Spider-Man (SPM) Oracle rulings table invariants

Every official Gatherer judge ruling for *Magic: The Gathering | Marvel's
Spider-Man* (SPM) is recorded in `uniqueOracleRulings`. Full SPM
catalog-to-ruling card-name coverage and `modellingError?` checks run natively
in `Mtg/OracleRoundtrip.lean`.

Runtime gameplay checks for SPM rulings live in `Mtg.Engine.SpmOracleTests2`,
`Mtg.Engine.SpmOracleTests3`, and `Mtg.Engine.Tests.MarvelsSpiderMan`.
-/

namespace Mtg.Engine.SpmRulingTests

open Mtg.Engine

#guard uniqueOracleRulingCount == 5043
#guard uniqueSpmOracleRulingCount == 123
#guard uniqueSpmOracleRulings.all (fun r => (spmRuling r.id).id == r.id)
#guard uniqueSpmOracleRulings.all (fun r => r.sets.any (· == "spm"))
#guard (uniqueSpmOracleRulings.filter (fun r => r.id ≥ 4976)).size == 68

end Mtg.Engine.SpmRulingTests
