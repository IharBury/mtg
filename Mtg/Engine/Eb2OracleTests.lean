import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.MysteryBooster2Eternal
import Mtg.Engine.OracleData
import Mtg.Engine.Tests.RulingLookup

/-!
# Mystery Booster 2: Convention Edition Eternal (EB2) Oracle rulings table invariants

Official Gatherer (https://gatherer.wizards.com/sets/EB2) publishes 0 judge
rulings across all 3 cards in *Mystery Booster 2: Convention Edition Eternal*
(EB2): `Mardu Outrider`, `Goblin Gang Leader`, and `Velukan Dragon`.
Full EB2 catalog-to-ruling card-name coverage and `modellingError?` checks run
natively in `Mtg/OracleRoundtrip.lean`, and live `Game` behavioral checks for
all 3 EB2 cards live in `Mtg.Engine.Tests.MysteryBooster2Eternal`.
-/

namespace Mtg.Engine.Eb2RulingTests.Part1
open Mtg.Engine

#guard uniqueOracleRulingCount == 13502
#guard uniqueEb2OracleRulingCount == 0
#guard uniqueEb2OracleRulings.isEmpty
#guard uniqueEb2OracleRulings.all (fun r => (eb2Ruling r.id).id == r.id)
#guard uniqueEb2OracleRulings.all (fun r => r.sets.any (· == "eb2"))
#guard (uniqueEb2OracleRulings.filter (fun r => r.sets.all (· == "eb2"))).size == 0

end Mtg.Engine.Eb2RulingTests.Part1
