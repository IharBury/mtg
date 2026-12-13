import Mtg.Engine.OracleData
import Mtg.Engine.Tests.RulingLookup

/-!
# Tarkir: Dragonstorm Commander (TDC) Oracle rulings table invariants

Every official Gatherer judge ruling for *Tarkir: Dragonstorm Commander* (TDC)
is recorded in `uniqueOracleRulings`. Full TDC catalog-to-ruling card-name
coverage and `modellingError?` checks run natively in `Mtg/OracleRoundtrip.lean`.

Runtime gameplay checks for TDC rulings and mechanics live in
`Mtg.Engine.TdcOracleTests2`, `Mtg.Engine.TdcOracleTests3`,
`Mtg.Engine.TdcOracleTests4`, and `Mtg.Engine.Tests.TarkirDragonstormCommander`.
-/

namespace Mtg.Engine.TdcRulingTests

open Mtg.Engine

#guard uniqueOracleRulingCount == 6654
#guard uniqueTdcOracleRulingCount == 675
#guard uniqueTdcOracleRulings.all (fun r => (tdcRuling r.id).id == r.id)
#guard uniqueTdcOracleRulings.all (fun r => r.sets.any (· == "tdc"))
#guard (uniqueTdcOracleRulings.filter (fun r => r.id ≥ 6358)).size == 297

end Mtg.Engine.TdcRulingTests
