import Mtg.Engine.OracleData
import Mtg.Engine.Tests.RulingLookup

/-!
# Magic: The Gathering | Marvel's Spider-Man (SPE) Oracle rulings table invariants

Every official Gatherer judge ruling for *Magic: The Gathering | Marvel's
Spider-Man* (SPE) is recorded in `uniqueOracleRulings`. Full SPE
catalog-to-ruling card-name coverage and `modellingError?` checks run natively
in `Mtg/OracleRoundtrip.lean`.

Runtime gameplay checks for SPE rulings live in `Mtg.Engine.SpeOracleTests2`
and `Mtg.Engine.Tests.MarvelsSpiderManSpe`.
-/

namespace Mtg.Engine.SpeRulingTests

open Mtg.Engine

#guard uniqueOracleRulingCount == 5766
#guard uniqueSpeOracleRulingCount == 14
#guard uniqueSpeOracleRulings.all (fun r => (speRuling r.id).id == r.id)
#guard uniqueSpeOracleRulings.all (fun r => r.sets.any (· == "spe"))
#guard (uniqueSpeOracleRulings.filter (fun r => r.id ≥ 5044)).size == 8

end Mtg.Engine.SpeRulingTests
