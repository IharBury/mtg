import Mtg.Engine.Catalog.Hobbit
import Mtg.Engine.Catalog.StarTrek
import Mtg.Engine.Tests.Common

/-!
# `#guard`-Free Star Trek (TRK) Fixtures (`Mtg.Engine.Tests.StarTrekFixtures`)

Shared Star Trek game-state fixtures extracted from `Mtg.Engine.Tests.StarTrek`
so `TrkOracleTests2` and `Tests.StarTrek` elaborate in parallel without sibling
`#guard`-bearing imports.
-/

namespace Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

def trkMain : Game :=
  skipTo started .precombatMain 40

/-- Before reaching 7+ charge counters, *U.S.S. Enterprise-D, Galaxy-Class* is an
artifact Spacecraft and not a creature. -/
def trkStationSetup : Game :=
  let g := addPermanent trkMain ussEnterpriseDGalaxyClass ⟨0⟩ ⟨0⟩
  let g := addPermanent g (creature "Vulcan Guard" ManaCost.empty #[] 4 4) ⟨0⟩ ⟨0⟩
  addPermanent g (creature "Andorian Officer" ManaCost.empty #[] 3 3) ⟨0⟩ ⟨0⟩

/-- First Station activation taps the 4/4 Vulcan Guard, puts 4 charge counters on
Enterprise-D (still noncreature at 4 < 7), and triggers its first-charge-counter
exile-top-card ability. -/
def trkAfterStation1 : Game :=
  let ent := namedPermanent trkStationSetup "U.S.S. Enterprise-D, Galaxy-Class"
  let guard := namedPermanent trkStationSetup "Vulcan Guard"
  let g := mustApply trkStationSetup ⟨0⟩ (.activate ent.id 0)
  let g := if g.pending == .activateManaAbilities ⟨0⟩ then mustApply g ⟨0⟩ .pay else g
  let g := mustApply g ⟨0⟩ (.choosePermanents #[guard.id])
  -- Resolve Station ability, then resolve the charge-counter trigger.
  passBoth (passBoth g)

/-- Second Station activation taps the 3/3 Andorian Officer, bringing Enterprise-D
to 7 charge counters: CR 722.2 makes it a 4/5 artifact creature with flying and vigilance. -/
def trkAfterStation2 : Game :=
  let ent := namedPermanent trkAfterStation1 "U.S.S. Enterprise-D, Galaxy-Class"
  let off := namedPermanent trkAfterStation1 "Andorian Officer"
  let g := mustApply trkAfterStation1 ⟨0⟩ (.activate ent.id 0)
  let g := if g.pending == .activateManaAbilities ⟨0⟩ then mustApply g ⟨0⟩ .pay else g
  let g := mustApply g ⟨0⟩ (.choosePermanents #[off.id])
  passBoth g

/-- Casting *Federation Resupply* from the graveyard via Beam me up returns the chosen
creature to its owner's hand and exiles the spell when it leaves the stack. -/
def trkBeamSetup : Game :=
  let g := addPermanent trkMain grayOgre ⟨0⟩ ⟨0⟩
  let g := insertObject g federationResupply ⟨0⟩ (.graveyard ⟨0⟩) none
  withWhiteMana g ⟨0⟩ 4

/-- CR 700.17: Choosing TWO modes for a single spell (*Pinecone Strike* choosing both
modes) still counts as facing only ONE dilemma. -/
def trkTwoModeDilemma : Game :=
  let g := addPermanent trkMain sevenOfNine ⟨0⟩ ⟨0⟩
  let g := addPermanent g grayOgre ⟨1⟩ ⟨1⟩
  let g := addPermanent g Catalog.treasureToken ⟨1⟩ ⟨1⟩
  let g := insertObject g pineconeStrike ⟨0⟩ (.hand ⟨0⟩) none
  let g := withRedMana g ⟨0⟩ 2
  let ps := (g.objects.find? (fun o => o.name == "Pinecone Strike")).get!
  let ogre := namedPermanent g "Gray Ogre"
  let treas := namedPermanent g "Treasure"
  let g := mustApply g ⟨0⟩ (.cast ps.id)
  let g := mustApply g ⟨0⟩ (.chooseMode 0)
  let g := mustApply g ⟨0⟩ (.chooseMode 1)
  let g := mustApply g ⟨0⟩ (.target (.permanent ogre.id))
  let g := mustApply g ⟨0⟩ (.target (.permanent treas.id))
  let g := mustApply g ⟨0⟩ .pay
  passBoth (passBoth g)

/-- *Georgiou, Terran Emperor*: controller does not lose the game at 0 or less life. -/
def trkGeorgiouSurvives : Game :=
  let g := addPermanent trkMain georgiouTerranEmperor ⟨0⟩ ⟨0⟩
  (g.setLifeTotal ⟨0⟩ 0).checkSBA

/-- *Quark, Humble Proprietor*: controller cannot sacrifice a Treasure token for mana. -/
def trkQuarkSetup : Game :=
  let g := addPermanent trkMain quarkHumbleProprietor ⟨0⟩ ⟨0⟩
  addPermanent g Catalog.treasureToken ⟨0⟩ ⟨0⟩

end Mtg.Engine.Tests
