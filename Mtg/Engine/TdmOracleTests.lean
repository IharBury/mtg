import Mtg.Engine.OracleData
import Mtg.Engine.Tests.RulingLookup

/-!
# Tarkir: Dragonstorm (TDM) Oracle rulings table invariants

Every official Gatherer judge ruling for *Tarkir: Dragonstorm* (TDM) is
recorded in `uniqueOracleRulings`. Full TDM catalog-to-ruling card-name
coverage and `modellingError?` checks run natively in `Mtg/OracleRoundtrip.lean`.

Runtime gameplay checks for TDM rulings and mechanics live in
`Mtg.Engine.TdmOracleTests2`, `Mtg.Engine.TdmOracleTests3`,
`Mtg.Engine.TdmOracleTests4`, and `Mtg.Engine.Tests.TarkirDragonstorm`.
-/

namespace Mtg.Engine.TdmRulingTests

open Mtg.Engine

#guard uniqueOracleRulingCount == 6357
#guard uniqueTdmOracleRulingCount == 215
#guard uniqueTdmOracleRulings.all (fun r => (tdmRuling r.id).id == r.id)
#guard uniqueTdmOracleRulings.all (fun r => r.sets.any (· == "tdm"))
#guard (uniqueTdmOracleRulings.filter (fun r => r.id ≥ 6193)).size == 165

end Mtg.Engine.TdmRulingTests
