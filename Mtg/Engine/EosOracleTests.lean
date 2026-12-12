import Mtg.Engine.OracleData
import Mtg.Engine.Tests.RulingLookup

/-!
# Edge of Eternities Bonus Sheet (EOS) Oracle rulings table invariants

Every official Gatherer judge ruling for *Edge of Eternities Bonus Sheet* (EOS)
is recorded in `uniqueOracleRulings`. Full EOS catalog-to-ruling card-name
coverage and `modellingError?` checks run natively in `Mtg/OracleRoundtrip.lean`.

Runtime gameplay checks for EOS rulings live in `Mtg.Engine.EosOracleTests2`,
`Mtg.Engine.EosOracleTests3`, and `Mtg.Engine.Tests.EdgeOfEternitiesBonusSheet`.
-/

namespace Mtg.Engine.EosRulingTests

open Mtg.Engine

#guard uniqueOracleRulingCount == 5766
#guard uniqueEosOracleRulingCount == 73
#guard uniqueEosOracleRulings.all (fun r => (eosRuling r.id).id == r.id)
#guard uniqueEosOracleRulings.all (fun r => r.sets.any (· == "eos"))
#guard (uniqueEosOracleRulings.filter (fun r => r.id ≥ 5421)).size == 50

end Mtg.Engine.EosRulingTests
