import Mtg.Engine.Catalog.RealityFracture
import Mtg.Engine.Tests.Common

/-!
# `#guard`-Free Reality Fracture (FRA) Fixtures (`Mtg.Engine.Tests.RealityFractureFixtures`)

Shared Reality Fracture game-state fixtures extracted from
`Mtg.Engine.Tests.RealityFracture` so `FraOracleTests` and `Mtg.Demo.RenderTestsB`
elaborate in parallel without importing `#guard`-bearing sibling test suites.
-/

namespace Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

def empoweredJace : Game :=
  started.empowerJace ⟨0⟩ 2

def empoweredJaceAgain : Game :=
  empoweredJace.empowerJace ⟨0⟩ 3

/-- Put the angel on the battlefield and run enters-the-battlefield actions. -/
def preparedAngel : Game :=
  let g := skipTo (addPermanent started grayOgre ⟨0⟩ ⟨0⟩) .precombatMain 40
  let (g, obj) := g.allocObject blossomBlessedAngel ⟨0⟩ (.outside ⟨0⟩) none
  let (g, newId) := g.putOntoBattlefield obj.id ⟨0⟩ (summoningSick := false)
  g.afterPermanentEnters (g.object! newId)

def seedSutureCopy (g : Game) : GameObject :=
  match g.objects.find? (fun o => o.zone == .exile && o.name == "Seed Suture") with
  | some o => o
  | none => panic! "expected an exiled Seed Suture"

end Mtg.Engine.Tests
