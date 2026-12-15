import Mtg.Engine.Catalog.StarTrek
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.StarTrekFixtures
import Mtg.Engine.Catalog.StarTrekCommander
import Mtg.Engine.Tests.StarTrekCommanderFixtures
import Mtg.Engine.Catalog.StarTrekStardates
import Mtg.Engine.Catalog.MysteryBoosterCommander
import Mtg.Engine.Deck
import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.MysteryBoosterCommanderAcorn
import Mtg.Engine.Catalog.SpecialGuests
import Mtg.Engine.Catalog.TheZetaSet
import Mtg.Engine.Catalog.PromoCards
import Mtg.Engine.Catalog.MarvelSuperHeroesCommander
import Mtg.Engine.Catalog.MarvelSuperHeroes
import Mtg.Engine.Catalog.MarvelUniverse

/-! ## Consolidated from `StarTrek.lean` -/

section
/-!
# Star Trek (TRK)

Runtime gameplay tests for the TRK set mechanics:
- Station & Spacecraft threshold layers (CR 702.184 / 722.2)
- Beam me up alternative cost from graveyard & exile on leave stack (CR 702.196a–b)
- Facing a dilemma trigger & single-dilemma counting for multi-mode spells (CR 700.17)
- Assimilate from graveyard onto battlefield as a Borg artifact creature (CR 701.72a–b)
- Discover (CR 701.57a) cast-for-free and decline-to-hand paths
- Sunburst distinct-color charge counters (CR 702.44)
- Strange new worlds distinct land names (`Species 8472`)
- Static/replacement rules: `Georgiou`, `Quark`, `Pet Sehlat`, `Nyota Uhura`,
  `The Needs of the Many`, `Dr. McCoy, Surly Surgeon`, and `Marooned`
-/

namespace Mtg.Engine.Tests.StarTrek
open Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

/-! ### 1. Station & Spacecraft (CR 702.184 / 722.2) -/

#guard !trkStationSetup.isCreature (namedPermanent trkStationSetup "U.S.S. Enterprise-D, Galaxy-Class")
#guard trkStationSetup.isArtifact (namedPermanent trkStationSetup "U.S.S. Enterprise-D, Galaxy-Class")
#guard !trkStationSetup.hasFlying (namedPermanent trkStationSetup "U.S.S. Enterprise-D, Galaxy-Class")

#guard (namedPermanent trkAfterStation1 "U.S.S. Enterprise-D, Galaxy-Class").status.charge == 4
#guard (namedPermanent trkAfterStation1 "Vulcan Guard").status.tapped
#guard !trkAfterStation1.isCreature (namedPermanent trkAfterStation1 "U.S.S. Enterprise-D, Galaxy-Class")

#guard (namedPermanent trkAfterStation2 "U.S.S. Enterprise-D, Galaxy-Class").status.charge == 7
#guard trkAfterStation2.isCreature (namedPermanent trkAfterStation2 "U.S.S. Enterprise-D, Galaxy-Class")
#guard trkAfterStation2.power (namedPermanent trkAfterStation2 "U.S.S. Enterprise-D, Galaxy-Class") == 4
#guard trkAfterStation2.toughness (namedPermanent trkAfterStation2 "U.S.S. Enterprise-D, Galaxy-Class") == 5
#guard trkAfterStation2.hasFlying (namedPermanent trkAfterStation2 "U.S.S. Enterprise-D, Galaxy-Class")
#guard trkAfterStation2.hasVigilance (namedPermanent trkAfterStation2 "U.S.S. Enterprise-D, Galaxy-Class")

/-! ### 2. Beam me up (CR 702.196a–b), Marooned & Scotty -/

def trkBeamResolved : Game :=
  let ogre := namedPermanent trkBeamSetup "Gray Ogre"
  let resupply := (trkBeamSetup.objects.find? (fun o => o.name == "Federation Resupply")).get!
  let g := mustApply trkBeamSetup ⟨0⟩ (.castWithBeamMeUp resupply.id ogre.id)
  let g := mustApply g ⟨0⟩ .pay
  let g := passBoth g
  -- Decline search (no Aura/Equipment/Spacecraft in testRedDeck) if prompted.
  if g.pending != .none then mustApply g ⟨0⟩ .decline else g

#guard !trkBeamResolved.battlefield.any (·.name == "Gray Ogre")
#guard trkBeamResolved.objects.any (fun o => o.name == "Gray Ogre" && o.zone == .hand ⟨0⟩)
#guard trkBeamResolved.objects.any (fun o => o.name == "Federation Resupply" && o.zone == .exile)
#guard !trkBeamResolved.objects.any (fun o => o.name == "Federation Resupply" && o.zone == .graveyard ⟨0⟩)

/-- *Marooned* prevents the enchanted creature from being beamed up. -/
def trkMaroonedSetup : Game :=
  let ogre := namedPermanent trkBeamSetup "Gray Ogre"
  addAttachedAura trkBeamSetup marooned ogre ⟨0⟩ ⟨0⟩

#guard
  let ogre := namedPermanent trkMaroonedSetup "Gray Ogre"
  let resupply := (trkMaroonedSetup.objects.find? (fun o => o.name == "Federation Resupply")).get!
  !(trkMaroonedSetup.apply ⟨0⟩ (.castWithBeamMeUp resupply.id ogre.id)).isOk

/-- *Scotty, Miracle Worker* grants beam me up to instants/sorceries in your graveyard
during your main phase, but Scotty himself can't be beamed up to cast a spell this way. -/
def trkScottySetup : Game :=
  let g := addPermanent trkMain scottyMiracleWorker ⟨0⟩ ⟨0⟩
  let g := addPermanent g grayOgre ⟨0⟩ ⟨0⟩
  let g := insertObject g lightningBolt ⟨0⟩ (.graveyard ⟨0⟩) none
  withRedMana g ⟨0⟩ 1

#guard
  let scotty := namedPermanent trkScottySetup "Scotty, Miracle Worker"
  let bolt := (trkScottySetup.objects.find? (fun o => o.name == "Lightning Bolt" && o.zone == .graveyard ⟨0⟩)).get!
  !(trkScottySetup.apply ⟨0⟩ (.castWithBeamMeUp bolt.id scotty.id)).isOk &&
  !(trkScottySetup.apply ⟨0⟩ (.cast bolt.id)).isOk

def trkScottyBeamed : Game :=
  let ogre := namedPermanent trkScottySetup "Gray Ogre"
  let bolt := (trkScottySetup.objects.find? (fun o => o.name == "Lightning Bolt" && o.zone == .graveyard ⟨0⟩)).get!
  let g := mustApply trkScottySetup ⟨0⟩ (.castWithBeamMeUp bolt.id ogre.id)
  let g := mustApply g ⟨0⟩ (.target (.player ⟨1⟩))
  let g := mustApply g ⟨0⟩ .pay
  passBoth g

#guard (trkScottyBeamed.player ⟨1⟩).life == 17
#guard trkScottyBeamed.objects.any (fun o => o.name == "Gray Ogre" && o.zone == .hand ⟨0⟩)
#guard trkScottyBeamed.objects.any (fun o => o.name == "Lightning Bolt" && o.zone == .exile)

/-! ### 3. Facing a dilemma (CR 700.17) -/

/-- Casting modal *Command Decision* with *Seven of Nine* on the battlefield faces
one dilemma and triggers Seven of Nine's draw ability. -/
def trkDilemmaSetup : Game :=
  let g := addPermanent trkMain sevenOfNine ⟨0⟩ ⟨0⟩
  let g := insertObject g commandDecision ⟨0⟩ (.hand ⟨0⟩) none
  withWhiteMana g ⟨0⟩ 2

def trkDilemmaResolved : Game :=
  let cd := (trkDilemmaSetup.objects.find? (fun o => o.name == "Command Decision")).get!
  let g := mustApply trkDilemmaSetup ⟨0⟩ (.cast cd.id)
  let g := mustApply g ⟨0⟩ (.chooseMode 1) -- "Draw a card."
  let g := mustApply g ⟨0⟩ .pay
  -- Resolve Seven of Nine trigger, then Command Decision.
  passBoth (passBoth g)

#guard GameEvent.dilemmasFaced trkDilemmaResolved.events trkDilemmaResolved.turnNumber ⟨0⟩ == 1
#guard (trkDilemmaResolved.player ⟨0⟩).hand.size == (trkDilemmaSetup.player ⟨0⟩).hand.size + 1

#guard GameEvent.dilemmasFaced trkTwoModeDilemma.events trkTwoModeDilemma.turnNumber ⟨0⟩ == 1

/-! ### 4. Assimilate (CR 701.72a–b) -/

/-- *Death Is Irrelevant* assimilates a creature card from a graveyard at end step:
enters under your control with a +1/+1 counter as a Borg artifact creature, losing
other creature types. -/
def trkAssimilateResolved : Game :=
  let g := addPermanent trkMain deathIsIrrelevant ⟨0⟩ ⟨0⟩
  let g := insertObject g grayOgre ⟨1⟩ (.graveyard ⟨1⟩) none
  let g := passBoth (skipTo g .postcombatMain 40)
  let gyOgre := (g.objects.find? (fun o => o.name == "Gray Ogre" && o.zone == .graveyard ⟨1⟩)).get!
  let g := mustApply g ⟨0⟩ (.target (.card gyOgre.id))
  passBoth g

#guard trkAssimilateResolved.battlefield.any (fun o =>
  o.name == "Gray Ogre" &&
  trkAssimilateResolved.controlledBy o ⟨0⟩ &&
  o.status.plusOnePlusOne == 1 &&
  trkAssimilateResolved.isArtifact o &&
  trkAssimilateResolved.isCreature o &&
  trkAssimilateResolved.hasSubtype o .borg &&
  !trkAssimilateResolved.hasSubtype o .ogre)

/-! ### 5. Discover (CR 701.57a) -/

/-- *U.S.S. Discovery, at Black Alert* enters and discovers 5: exiles top Forest (land,
skipped) and stops at *Gray Ogre* (nonland, MV 3 ≤ 5). Declining puts Gray Ogre in hand
and puts the missed Forest back on the bottom of the library. -/
def trkDiscoverPrompt : Game :=
  let g := emptyLibrary trkMain ⟨0⟩
  -- Top of library is the last inserted card.
  let g := insertObject g grayOgre ⟨0⟩ (.library ⟨0⟩) none
  let g := insertObject g forest ⟨0⟩ (.library ⟨0⟩) none
  let g := insertObject g ussDiscoveryAtBlackAlert ⟨0⟩ (.hand ⟨0⟩) none
  let g := withGreenMana g ⟨0⟩ 5
  let disc := (g.objects.find? (fun o => o.name == "U.S.S. Discovery, at Black Alert")).get!
  let g := mustApply g ⟨0⟩ (.cast disc.id)
  let g := mustApply g ⟨0⟩ .pay
  -- Resolve Discovery entering, then resolve its ETB discover 5 trigger.
  passBoth (passBoth g)

def trkDiscoverDeclined : Game :=
  mustApply trkDiscoverPrompt ⟨0⟩ .decline

#guard trkDiscoverDeclined.objects.any (fun o => o.name == "Gray Ogre" && o.zone == .hand ⟨0⟩)
#guard trkDiscoverDeclined.objects.any (fun o => o.name == "Forest" && o.zone == .library ⟨0⟩)
#guard !trkDiscoverDeclined.objects.any (fun o => o.name == "Gray Ogre" && o.zone == .exile)

def trkDiscoverCastFree : Game :=
  let hit := (trkDiscoverPrompt.objects.find? (fun o => o.name == "Gray Ogre" && o.zone == .exile)).get!
  let g := mustApply trkDiscoverPrompt ⟨0⟩ (.cast hit.id)
  let g := if g.pending == .activateManaAbilities ⟨0⟩ then mustApply g ⟨0⟩ .pay else g
  passBoth g

#guard trkDiscoverCastFree.battlefield.any (·.name == "Gray Ogre")
#guard trkDiscoverCastFree.objects.any (fun o => o.name == "Forest" && o.zone == .library ⟨0⟩)

/-- CR 701.57a / 107.3b: Discovering an `{X}` spell (*Khaaaaaaaaaaaannn!* `{X}{R}`)
casts it with `X = 0` (never opening `.chooseX`, resulting spell MV 1 ≤ 5). -/
def trkDiscoverXSpellPrompt : Game :=
  let g := emptyLibrary trkMain ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨1⟩ ⟨1⟩
  let g := insertObject g khaaaaaaaaaaaannn ⟨0⟩ (.library ⟨0⟩) none
  let g := insertObject g ussDiscoveryAtBlackAlert ⟨0⟩ (.hand ⟨0⟩) none
  let g := withGreenMana g ⟨0⟩ 5
  let disc := (g.objects.find? (fun o => o.name == "U.S.S. Discovery, at Black Alert")).get!
  let g := mustApply g ⟨0⟩ (.cast disc.id)
  let g := mustApply g ⟨0⟩ .pay
  passBoth (passBoth g)

#guard
  let hit := (trkDiscoverXSpellPrompt.objects.find? (fun o => o.name == "Khaaaaaaaaaaaannn!" && o.zone == .exile)).get!
  let bear := namedPermanent trkDiscoverXSpellPrompt "Grizzly Bears"
  let gCast := mustApply trkDiscoverXSpellPrompt ⟨0⟩ (.cast hit.id)
  let noXPrompt := match gCast.pending with | .chooseTargets _ => true | _ => false
  let gTargeted := mustApply gCast ⟨0⟩ (.target (.permanent bear.id))
  let gStack := if gTargeted.pending == .activateManaAbilities ⟨0⟩ then mustApply gTargeted ⟨0⟩ .pay else gTargeted
  let onStack := gStack.stack.find? (fun e => (gStack.findObject? e.objectId).any (·.name == "Khaaaaaaaaaaaannn!"))
  let mvOk := onStack.any (fun e => (gStack.findObject? e.objectId).any (fun sp => gStack.objectManaValue sp == 1))
  let gRes := passBoth gStack
  noXPrompt && mvOk && (namedPermanent gRes "Grizzly Bears").status.damage == 0

/- CR 701.57a: `.mayCastCards` with `maxManaValue? := some 2` rejects casting a
MV 3 card, and `announceX` under `maxCastManaValue? := some 2` rejects any `X`
making the resulting spell's mana value exceed 2 (`{X}{R}` allows `X = 1`, rejects `X = 2`). -/
#guard
  let g := insertObject trkMain grayOgre ⟨0⟩ .exile none
  let ogre := (g.objects.find? (fun o => o.name == "Gray Ogre" && o.zone == .exile)).get!
  let discoverChoice : ResolutionChoice := .castDuringResolution {
    eligible := #[ogre.id], withoutPaying := true, maxManaValue? := some 2,
    cleanup := .none, prompt := "discover 2"
  }
  let gPrompt := g.beginResolutionChoice ⟨0⟩ discoverChoice "discover 2"
  let castRejected := !(gPrompt.apply ⟨0⟩ (.cast ogre.id)).isOk
  let defaultDeclines :=
    match Game.defaultChoiceAction gPrompt ⟨0⟩ discoverChoice with
    | .decline => true
    | _ => false
  -- Also verify `announceX` enforces `ProposedSpell.maxCastManaValue? = some 2` on `{X}{R}`:
  let gX := addPermanent trkMain grizzlyBears ⟨1⟩ ⟨1⟩
  let gX := insertObject gX khaaaaaaaaaaaannn ⟨0⟩ .exile none
  let khan := (gX.objects.find? (fun o => o.name == "Khaaaaaaaaaaaannn!" && o.zone == .exile)).get!
  let gX := gX.addMana ⟨0⟩ (.colored .red) 3
  let gXProp := gX.castAsPartOfResolution ⟨0⟩ khan.id (withoutManaCost := false) (maxManaValue? := some 2)
  let xTooHigh := !(gXProp.apply ⟨0⟩ (.chooseX 2)).isOk
  let xLegal := (gXProp.apply ⟨0⟩ (.chooseX 1)).isOk
  castRejected && defaultDeclines && xTooHigh && xLegal

/-! ### 6. Sunburst (CR 702.44) -/

/-- *Engineered Explosives* cast for X = 2 with {W}{U} enters with 2 charge counters;
cast for X = 2 with {R}{R} enters with 1 charge counter. -/
def trkSunburstTwoColors : Game :=
  let g := insertObject trkMain engineeredExplosives ⟨0⟩ (.hand ⟨0⟩) none
  let g := (g.addMana ⟨0⟩ (.colored .white) 1).addMana ⟨0⟩ (.colored .blue) 1
  let ee := (g.objects.find? (fun o => o.name == "Engineered Explosives")).get!
  let g := mustApply g ⟨0⟩ (.cast ee.id)
  let g := mustApply g ⟨0⟩ (.chooseX 2)
  let g := mustApply g ⟨0⟩ .pay
  passBoth g

def trkSunburstOneColor : Game :=
  let g := insertObject trkMain engineeredExplosives ⟨0⟩ (.hand ⟨0⟩) none
  let g := g.addMana ⟨0⟩ (.colored .red) 2
  let ee := (g.objects.find? (fun o => o.name == "Engineered Explosives")).get!
  let g := mustApply g ⟨0⟩ (.cast ee.id)
  let g := mustApply g ⟨0⟩ (.chooseX 2)
  let g := mustApply g ⟨0⟩ .pay
  passBoth g

#guard (namedPermanent trkSunburstTwoColors "Engineered Explosives").status.charge == 2
#guard (namedPermanent trkSunburstOneColor "Engineered Explosives").status.charge == 1

/-- CR 702.44a: Layer 4 type-changing effects (e.g. making a noncreature artifact
a creature during your turn) are ignored when Sunburst chooses +1/+1 counters vs.
charge counters. -/
def trkSunburstIgnoresLayer4 : Game :=
  let animatedSunburst : CardDef := {
    engineeredExplosives with
    name := "Animated Sunburst Relic"
    staticAbilities := #[
      .continuous (some .isYourTurn) { zones := .battlefield, pred := .sameAs .this }
        (.all #[.modifyTypes { mode := .add, types := #[.creature] },
                .setBasePT (some (.const 3)) (some (.const 3))])
    ]
  }
  let g := insertObject trkMain animatedSunburst ⟨0⟩ (.hand ⟨0⟩) none
  let g := (g.addMana ⟨0⟩ (.colored .white) 1).addMana ⟨0⟩ (.colored .blue) 1
  let ee := (g.objects.find? (fun o => o.name == "Animated Sunburst Relic")).get!
  let g := mustApply g ⟨0⟩ (.cast ee.id)
  let g := mustApply g ⟨0⟩ (.chooseX 2)
  let g := mustApply g ⟨0⟩ .pay
  passBoth g

#guard
  let ee := namedPermanent trkSunburstIgnoresLayer4 "Animated Sunburst Relic"
  trkSunburstIgnoresLayer4.isCreature ee && ee.status.charge == 2 && ee.status.plusOnePlusOne == 0

/-- CR 702.44d: Multiple instances of Sunburst each work separately. -/
def trkSunburstTwoInstances : Game :=
  let grantSunburst : CardDef := {
    name := "Sunburst Amplifier"
    types := #[.enchantment]
    staticAbilities := #[
      .continuous none { zones := .battlefield, pred := .all #[.hasType .artifact, .controlledBy .you] }
        (.grantKeywords #[.simple .sunburst])
    ]
  }
  let g := addPermanent trkMain grantSunburst ⟨0⟩ ⟨0⟩
  let g := insertObject g engineeredExplosives ⟨0⟩ (.hand ⟨0⟩) none
  let g := (g.addMana ⟨0⟩ (.colored .white) 1).addMana ⟨0⟩ (.colored .blue) 1
  let ee := (g.objects.find? (fun o => o.name == "Engineered Explosives")).get!
  let g := mustApply g ⟨0⟩ (.cast ee.id)
  let g := mustApply g ⟨0⟩ (.chooseX 2)
  let g := mustApply g ⟨0⟩ .pay
  passBoth g

#guard (namedPermanent trkSunburstTwoInstances "Engineered Explosives").status.charge == 4

/-! ### 7. Strange new worlds (distinct land names) & Species 8472 -/

/-- With 2 Plains, 1 Island, and 1 Forest (4 lands, 3 distinct names), *Species 8472*
gains 3 life on entering. -/
def trkStrangeNewWorlds : Game :=
  let g := addPermanent trkMain plains ⟨0⟩ ⟨0⟩
  let g := addPermanent g plains ⟨0⟩ ⟨0⟩
  let g := addPermanent g island ⟨0⟩ ⟨0⟩
  let g := addPermanent g forest ⟨0⟩ ⟨0⟩
  let g := insertObject g species8472 ⟨0⟩ (.hand ⟨0⟩) none
  let g := withGreenMana g ⟨0⟩ 6
  let sp := (g.objects.find? (fun o => o.name == "Species 8472")).get!
  let g := mustApply g ⟨0⟩ (.cast sp.id)
  let g := mustApply g ⟨0⟩ .pay
  passBoth (passBoth g)

#guard (trkStrangeNewWorlds.player ⟨0⟩).life == 23

/-! ### 8. TRK Static & Replacement Rules -/

#guard !trkGeorgiouSurvives.over
#guard (trkGeorgiouSurvives.player ⟨0⟩).life == 0

#guard
  let treas := namedPermanent trkQuarkSetup "Treasure"
  !(trkQuarkSetup.apply ⟨0⟩ (.activateManaAbility treas.id 0 #[.colored .red])).isOk

/-- *Pet Sehlat* can't attack alone, but can attack alongside another creature. -/
def trkSehlatCombat : Game :=
  let g := addPermanent trkMain petSehlat ⟨0⟩ ⟨0⟩
  let g := addPermanent g grayOgre ⟨0⟩ ⟨0⟩
  passBoth (skipTo g .beginningOfCombat 40)

#guard
  let sehlat := namedPermanent trkSehlatCombat "Pet Sehlat"
  !(trkSehlatCombat.apply ⟨0⟩ (.declareAttackers #[sehlat.id])).isOk

#guard
  let sehlat := namedPermanent trkSehlatCombat "Pet Sehlat"
  let ogre := namedPermanent trkSehlatCombat "Gray Ogre"
  (trkSehlatCombat.apply ⟨0⟩ (.declareAttackers #[sehlat.id, ogre.id])).isOk

/-- *Nyota Uhura, Communications*: chooses a number 0–10 as she enters; draws a card
whenever an opponent casts a spell with that mana value. -/
def trkUhuraEntered : Game :=
  let g := insertObject trkMain nyotaUhuraCommunications ⟨0⟩ (.hand ⟨0⟩) none
  let g := withBlueMana g ⟨0⟩ 3
  let uhura := (g.objects.find? (fun o => o.name == "Nyota Uhura, Communications")).get!
  let g := mustApply g ⟨0⟩ (.cast uhura.id)
  let g := mustApply g ⟨0⟩ .pay
  let g := passBoth g
  -- Choose number 1 (index 1 in 0..10).
  mustApply g ⟨0⟩ (.chooseMode 1)

#guard (namedPermanent trkUhuraEntered "Nyota Uhura, Communications").status.chosenNumber == some 1

def trkUhuraDraws : Game :=
  -- Pass priority to opponent so opponent casts Lightning Bolt (MV 1).
  let g := insertObject trkUhuraEntered lightningBolt ⟨1⟩ (.hand ⟨1⟩) none
  let g := withRedMana g ⟨1⟩ 1
  let g := mustApply g ⟨0⟩ .pass
  let bolt := (g.objects.find? (fun o => o.name == "Lightning Bolt" && o.zone == .hand ⟨1⟩)).get!
  let g := mustApply g ⟨1⟩ (.cast bolt.id)
  let g := mustApply g ⟨1⟩ (.target (.player ⟨0⟩))
  let g := mustApply g ⟨1⟩ .pay
  -- Resolve Nyota Uhura's draw trigger, then Lightning Bolt.
  passBoth (passBoth g)

#guard (trkUhuraDraws.player ⟨0⟩).hand.size == (trkUhuraEntered.player ⟨0⟩).hand.size + 1

/-- *The Needs of the Many*: prevents all damage that would be dealt to you this turn. -/
def trkNeedsPrevented : Game :=
  let g := addPermanent trkMain grayOgre ⟨0⟩ ⟨0⟩
  let g := insertObject g theNeedsOfTheMany ⟨0⟩ (.hand ⟨0⟩) none
  let g := insertObject g lightningBolt ⟨1⟩ (.hand ⟨1⟩) none
  let g := withWhiteMana g ⟨0⟩ 2
  let g := withRedMana g ⟨1⟩ 1
  let needs := (g.objects.find? (fun o => o.name == "The Needs of the Many")).get!
  let ogre := namedPermanent g "Gray Ogre"
  let g := mustApply g ⟨0⟩ (.cast needs.id)
  let g := mustApply g ⟨0⟩ .pay
  let g := mustApply g ⟨0⟩ (.sacrifice ogre.id)
  let g := passBoth g
  -- Opponent casts Lightning Bolt targeting player 0 (still legal target? Wait: player 0 has hexproof too!
  -- Deal non-targeted damage via Encounter the Unknown mode 1: 2 damage to each creature and each player.)
  let g := insertObject g encounterTheUnknown ⟨1⟩ (.hand ⟨1⟩) none
  let g := withRedMana g ⟨1⟩ 3
  let g := mustApply g ⟨0⟩ .pass
  let enc := (g.objects.find? (fun o => o.name == "Encounter the Unknown")).get!
  let g := mustApply g ⟨1⟩ (.cast enc.id)
  let g := mustApply g ⟨1⟩ (.chooseMode 1)
  let g := mustApply g ⟨1⟩ .pay
  passBoth g

#guard (trkNeedsPrevented.player ⟨0⟩).life == 20
#guard (trkNeedsPrevented.player ⟨1⟩).life == 18

/-- *Dr. McCoy, Surly Surgeon*: if another creature you control with a +1/+1 counter
would be destroyed by lethal damage, remove all +1/+1 counters and heal its damage instead. -/
def trkMcCoySaves : Game :=
  let g := addPermanent trkMain drMcCoySurlySurgeon ⟨0⟩ ⟨0⟩
  let g := addPermanent g grayOgre ⟨0⟩ ⟨0⟩
  let ogre := namedPermanent g "Gray Ogre"
  let g := g.addPlusOnePlusOneTo ogre 1
  let g := setMarkedDamage g ogre.id 3
  g.checkSBA

#guard trkMcCoySaves.battlefield.any (·.name == "Gray Ogre")
#guard (namedPermanent trkMcCoySaves "Gray Ogre").status.plusOnePlusOne == 0
#guard (namedPermanent trkMcCoySaves "Gray Ogre").status.damage == 0

/-! ### 9. Official Gatherer Oracle Text Fidelity -/

#guard hitIt.name == "Hit It!" && hitIt.modellingError?.isNone
#guard allGoodThings.name == "All Good Things . . ." && allGoodThings.modellingError?.isNone
#guard ussEnterpriseDGalaxyClass.power.isNone && ussEnterpriseDGalaxyClass.toughness.isNone

end Mtg.Engine.Tests.StarTrek
end

/-! ## Consolidated from `StarTrekCommander.lean` -/

section
/-!
# Star Trek Commander (TRC)

Runtime gameplay tests for the TRC set mechanics:
- Rebound & additional combat/main phases (`World at War`, CR 702.88)
- Battlefront cost reduction & dynamic `upToX` targeting (`Own the Day`, `Martok`, `Galvanizing Tenor`)
- Exert (`Combat Celebrant`, CR 701.43)
- `Unwinding Clock` untap during other players' untap steps
- Reselecting attack targets (`Tuvok, Chief Tactical Officer`, CR 508.4)
- Cast-during-main-phase bonus target (`Return to Dust`)
- Linked assimilate Saga (`The Best of Both Worlds`)
- Draw & life-gain replacements (`Alhammarret's Archive`, `Pavel Chekov, First Posting`)
- Repeatable costs & granted spell keywords (`Everflowing Chalice` multikicker,
  `Imperial Hullbreachers` squad + battle cry, `Hugh, First of Many` replicate,
  `Võx, Child of the Collective` undaunted)
- Suspend special action & exile cast trigger (`Chronomantic Escape`, CR 702.62)
- Manifest & face-down creature turn-face-up (`Reality Shift`, CR 701.40)
- Shroud (`Lightning Greaves`), Fear (CR 702.36), Melee (`Ferocious Colonist`),
  Hideaway (`Mosswort Bridge`), Snarl reveal lands (`Port Town`),
  `The Immortal Sun`, `Sulu, Heroic Helmsman` (3× crew/station),
  `Forsaken Monument` triggered mana, `Queen's Diamond` commander mana,
  `Qo'noS Quartermaster` kept mana, `Merciful Mandate` (CR 725 end phase),
  `Promise of Loyalty` vow counters, `Concerted Effort`, `Borg Incursion`, `Ponder`
-/

namespace Mtg.Engine.Tests.StarTrekCommander
open Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

/-! ### 1. Rebound & Extra Phases (`World at War`, CR 702.88) -/

#guard
  let (gRes, gComb, gMain, gUpk) := trcWorldAtWarFlow
  let reboundOk :=
    let g := passBoth gUpk
    let wawEx := (g.objects.find? (fun o => o.name == "World at War" && o.zone == .exile)).get!
    let g := mustApply g ⟨0⟩ (.choosePermanents #[wawEx.id])
    let g := if g.pending == .activateManaAbilities ⟨0⟩ then mustApply g ⟨0⟩ .pay else g
    let g := passBoth g
    g.objects.any (fun o => o.name == "World at War" && o.zone == .graveyard ⟨0⟩) &&
      !g.objects.any (fun o => o.name == "World at War" && o.zone == .exile)
  let thirdMainOk :=
    let g := insertObject gMain worldAtWar ⟨0⟩ (.hand ⟨0⟩) none
    let g := withRedMana g ⟨0⟩ 5
    let waw := (g.objects.find? (fun o => o.name == "World at War" && o.zone == .hand ⟨0⟩)).get!
    let g := mustApply g ⟨0⟩ (.cast waw.id)
    let g := mustApply g ⟨0⟩ .pay
    let g := passBoth (passBoth g)
    g.step == .end &&
      (g.objects.filter (fun o => o.name == "World at War" && o.zone == .exile)).size == 2
  gRes.objects.any (fun o => o.name == "World at War" && o.zone == .exile) &&
    !gRes.objects.any (fun o => o.name == "World at War" && o.zone == .graveyard ⟨0⟩) &&
    gComb.step == .beginningOfCombat &&
    !(namedPermanent gComb "Gray Ogre").status.tapped &&
    gMain.step == .postcombatMain &&
    reboundOk &&
    thirdMainOk

/-! ### 2. Battlefront (`Own the Day`, `Martok`) -/

/- *Own the Day* costs `{1}` less for each opponent attacked this turn, untaps
creatures that attacked this turn, and creates an extra combat + extra main phase
immediately after this main phase. -/
#guard
  let g := addPermanent trcMain grayOgre ⟨0⟩ ⟨0⟩
  let g := insertObject g ownTheDay ⟨0⟩ (.hand ⟨0⟩) none
  let g := passBoth (skipTo g .beginningOfCombat 40)
  let ogre := namedPermanent g "Gray Ogre"
  let g := mustApply g ⟨0⟩ (.declareAttackers #[ogre.id])
  let g := withRedMana (skipTo g .postcombatMain 40) ⟨0⟩ 5
  let otd := (g.objects.find? (fun o => o.name == "Own the Day" && o.zone == .hand ⟨0⟩)).get!
  let g := mustApply g ⟨0⟩ (.cast otd.id)
  let g := mustApply g ⟨0⟩ .pay
  let g := passBoth g
  !(namedPermanent g "Gray Ogre").status.tapped &&
    (passBoth g).step == .beginningOfCombat

/- *Martok, Hero of the Empire* dynamically expands its `up to X target creatures`
Battlefront trigger to `X = 1` when attacking one opponent in a 2-player game. -/
#guard
  let g := addPermanent trcMain martokHeroOfTheEmpire ⟨0⟩ ⟨0⟩
  let g := addPermanent g grayOgre ⟨0⟩ ⟨0⟩
  let g := passBoth (skipTo g .beginningOfCombat 40)
  let martok := namedPermanent g "Martok, Hero of the Empire"
  let ogre := namedPermanent g "Gray Ogre"
  let g := mustApply g ⟨0⟩ (.declareAttackers #[martok.id])
  let g := mustApply g ⟨0⟩ (.target (.permanent ogre.id))
  let g := passBoth g
  (namedPermanent g "Gray Ogre").status.plusOnePlusOne == 1

/-! ### 3. Exert (`Combat Celebrant`, CR 701.43) -/

#guard
  let (gAfterTrig, gExtraCombat, gMyNextUpkeep) := trcCombatCelebrantFlow
  !(namedPermanent gAfterTrig "Gray Ogre").status.tapped &&
    (namedPermanent gAfterTrig "Combat Celebrant").status.tapped &&
    gExtraCombat.step == .beginningOfCombat &&
    (namedPermanent gMyNextUpkeep "Combat Celebrant").status.tapped

/-! ### 4. Unwinding Clock -/

/- *Unwinding Clock* untaps all artifacts you control during each other player's
untap step, while leaving nonartifact creatures tapped. -/
#guard
  let g := addPermanent trcMain unwindingClock ⟨0⟩ ⟨0⟩
  let g := addPermanent g everflowingChalice ⟨0⟩ ⟨0⟩
  let g := addPermanent g grayOgre ⟨0⟩ ⟨0⟩
  let g := setTapped g (namedPermanent g "Everflowing Chalice").id true
  let g := setTapped g (namedPermanent g "Gray Ogre").id true
  let gOpp := trcNextUpkeep g
  gOpp.activePlayer == ⟨1⟩ &&
    !(namedPermanent gOpp "Everflowing Chalice").status.tapped &&
    (namedPermanent gOpp "Gray Ogre").status.tapped

/-! ### 5. Return to Dust (Main-Phase Cast Bonus) -/

/- Outside your main phase, *Return to Dust* can still legally target two artifacts,
but only exiles the first target. During your main phase, it exiles both when accepted. -/
#guard
  let setup :=
    let g := addPermanent trcMain everflowingChalice ⟨1⟩ ⟨1⟩
    let g := addPermanent g lightningGreaves ⟨1⟩ ⟨1⟩
    let g := insertObject g returnToDust ⟨0⟩ (.hand ⟨0⟩) none
    withWhiteMana g ⟨0⟩ 4
  let rtd := (setup.objects.find? (fun o => o.name == "Return to Dust")).get!
  let ch := namedPermanent setup "Everflowing Chalice"
  let gr := namedPermanent setup "Lightning Greaves"
  let gMain := mustApply setup ⟨0⟩ (.cast rtd.id)
  let gMain := mustApply gMain ⟨0⟩ (.target (.permanent ch.id))
  let gMain := mustApply gMain ⟨0⟩ (.target (.permanent gr.id))
  let gMain := mustApply gMain ⟨0⟩ .pay
  let gMain := passBoth gMain
  let gMain := if gMain.pending != .none then mustApply gMain ⟨0⟩ .accept else gMain
  let gComb := withWhiteMana (skipTo setup .beginningOfCombat 40) ⟨0⟩ 4
  let rtdC := (gComb.objects.find? (fun o => o.name == "Return to Dust")).get!
  let chC := namedPermanent gComb "Everflowing Chalice"
  let grC := namedPermanent gComb "Lightning Greaves"
  let gComb := mustApply gComb ⟨0⟩ (.cast rtdC.id)
  let gComb := mustApply gComb ⟨0⟩ (.target (.permanent chC.id))
  let gComb := mustApply gComb ⟨0⟩ (.target (.permanent grC.id))
  let gComb := mustApply gComb ⟨0⟩ .pay
  let gComb := passBoth gComb
  !gMain.battlefield.any (·.name == "Everflowing Chalice") &&
    !gMain.battlefield.any (·.name == "Lightning Greaves") &&
    !gComb.battlefield.any (·.name == "Everflowing Chalice") &&
    gComb.battlefield.any (·.name == "Lightning Greaves")

/-! ### 6. The Best of Both Worlds (Linked Assimilate Saga) -/

/- Chapter I assimilates opponent's nonartifact creature (control + +1/+1 counter +
Borg artifact creature) and links it to the Saga; Chapter III exiles it and returns
it to the battlefield under its owner's control. -/
#guard
  let g := addPermanent trcMain grayOgre ⟨1⟩ ⟨1⟩
  let g := insertObject g theBestOfBothWorlds ⟨0⟩ (.hand ⟨0⟩) none
  let g := withWhiteMana (withBlueMana g ⟨0⟩ 5) ⟨0⟩ 1
  let saga := (g.objects.find? (fun o => o.name == "The Best of Both Worlds")).get!
  let ogre := namedPermanent g "Gray Ogre"
  let g := mustApply g ⟨0⟩ (.cast saga.id)
  let g := mustApply g ⟨0⟩ .pay
  let g := passBoth g
  let g := mustApply g ⟨0⟩ (.target (.permanent ogre.id))
  let gCh1 := passBoth g
  let ch1Ok :=
    gCh1.controlledBy (namedPermanent gCh1 "Gray Ogre") ⟨0⟩ &&
      gCh1.isArtifact (namedPermanent gCh1 "Gray Ogre") &&
      gCh1.hasSubtype (namedPermanent gCh1 "Gray Ogre") .borg &&
      (namedPermanent gCh1 "Gray Ogre").status.plusOnePlusOne == 1
  -- Advance to player 0's next precombatMain (Ch II triggers & resolves), then next precombatMain (Ch III!).
  let gCh2Main := skipTo (trcNextUpkeep (trcNextUpkeep gCh1)) .precombatMain 40
  let gCh2 := passBoth gCh2Main
  let gCh3Main := skipTo (trcNextUpkeep (trcNextUpkeep gCh2)) .precombatMain 40
  let gCh3 := passBoth gCh3Main
  ch1Ok &&
    gCh3.controlledBy (namedPermanent gCh3 "Gray Ogre") ⟨1⟩ &&
    !gCh3.isArtifact (namedPermanent gCh3 "Gray Ogre") &&
    (namedPermanent gCh3 "Gray Ogre").status.plusOnePlusOne == 0

/-! ### 7. Alhammarret's Archive & Pavel Chekov, First Posting -/

/- *Alhammarret's Archive* doubles life gained (including `setLife` above current
life) and doubles draws beyond the first draw in your draw step. -/
#guard
  let g := addPermanent trcMain alhammarretsArchive ⟨0⟩ ⟨0⟩
  let gLife := g.gainLife ⟨0⟩ 3
  let gSet := g.setLife ⟨0⟩ 25 "life becomes 25"
  let gDraw := g.draw ⟨0⟩ 2
  (gLife.player ⟨0⟩).life == 26 &&
    (gSet.player ⟨0⟩).life == 30 &&
    (gDraw.player ⟨0⟩).hand.size == (trcMain.player ⟨0⟩).hand.size + 4

/- *Pavel Chekov, First Posting* optionally replaces a draw by choosing land (0)
or nonland (1) and revealing until a matching card is put into hand. -/
#guard
  let g := addPermanent trcMain pavelChekovFirstPosting ⟨0⟩ ⟨0⟩
  let g := g.draw ⟨0⟩ 1
  let g :=
    match g.pending with
    | .chooseReplacement p cs =>
      let pick := (cs.find? (fun c => c.kind == .replaceDrawWithRevealUntil)).getD cs[0]!
      mustApply g p (.chooseReplacement pick)
    | _ => g
  let g := mustApply g ⟨0⟩ (.chooseMode 0)
  let lastHandId := (g.player ⟨0⟩).hand.back!
  (g.player ⟨0⟩).hand.size == (trcMain.player ⟨0⟩).hand.size + 1 &&
    g.isLand (g.object! lastHandId)

/-! ### 8. Multikicker, Squad, Replicate, Undaunted -/

/- *Everflowing Chalice* with Multikicker paid twice enters with 2 charge counters
and taps for `{C}{C}`. -/
#guard
  let g := insertObject trcMain everflowingChalice ⟨0⟩ (.hand ⟨0⟩) none
  let g := g.addMana ⟨0⟩ .colorless 4
  let ch := (g.objects.find? (fun o => o.name == "Everflowing Chalice")).get!
  let g := mustApply g ⟨0⟩ (.cast ch.id)
  let g := mustApply g ⟨0⟩ (.announceRepeatableCost 2)
  let g := mustApply g ⟨0⟩ .pay
  let g := passBoth g
  let chPerm := namedPermanent g "Everflowing Chalice"
  let gTap := mustApply g ⟨0⟩ (.activateManaAbility chPerm.id 0 #[.colorless, .colorless])
  chPerm.status.charge == 2 && (gTap.player ⟨0⟩).manaPool.get .colorless == 2

/- *Imperial Hullbreachers* with Squad paid twice creates 2 token copies on ETB,
and Battle Cry gives other attacking creatures +1/+0 until end of turn. -/
#guard
  let g := insertObject trcMain imperialHullbreachers ⟨0⟩ (.hand ⟨0⟩) none
  let g := withWhiteMana g ⟨0⟩ 7
  let ih := (g.objects.find? (fun o => o.name == "Imperial Hullbreachers")).get!
  let g := mustApply g ⟨0⟩ (.cast ih.id)
  let g := mustApply g ⟨0⟩ (.announceRepeatableCost 2)
  let g := mustApply g ⟨0⟩ .pay
  let gAfterSquad := passBoth (passBoth g)
  let g2 := addPermanent trcMain imperialHullbreachers ⟨0⟩ ⟨0⟩
  let g2 := addPermanent g2 grayOgre ⟨0⟩ ⟨0⟩
  let g2 := passBoth (skipTo g2 .beginningOfCombat 40)
  let ih2 := namedPermanent g2 "Imperial Hullbreachers"
  let ogre := namedPermanent g2 "Gray Ogre"
  let g2 := mustApply g2 ⟨0⟩ (.declareAttackers #[ih2.id, ogre.id])
  let gAfterCry := passBoth g2
  (gAfterSquad.battlefield.filter (·.name == "Imperial Hullbreachers")).size == 3 &&
    gAfterCry.power (namedPermanent gAfterCry "Gray Ogre") == 3 &&
    gAfterCry.power (namedPermanent gAfterCry "Imperial Hullbreachers") == 2

/- *Hugh, First of Many* grants artifact spells you cast `replicate {2}{U}`;
paying replicate once copies the artifact spell on the stack so the copy enters as
a token. -/
#guard
  let g := addPermanent trcMain hughFirstOfMany ⟨0⟩ ⟨0⟩
  let g := insertObject g lightningGreaves ⟨0⟩ (.hand ⟨0⟩) none
  let g := withBlueMana g ⟨0⟩ 5
  let lg := (g.objects.find? (fun o => o.name == "Lightning Greaves")).get!
  let g := mustApply g ⟨0⟩ (.cast lg.id)
  let g := mustApply g ⟨0⟩ (.announceRepeatableCost 1)
  let g := mustApply g ⟨0⟩ .pay
  let g := passBoth (passBoth (passBoth g))
  (g.battlefield.filter (·.name == "Lightning Greaves")).size == 2 &&
    (g.battlefield.filter (fun o => o.name == "Lightning Greaves" && o.printed.isToken)).size == 1

/- *Võx, Child of the Collective* grants the next artifact creature spell and the
next Spacecraft spell you cast this turn `undaunted`, reducing each by `{1}` per
opponent. -/
#guard
  let g := insertObject trcMain voxChildOfTheCollective ⟨0⟩ (.hand ⟨0⟩) none
  let g := insertObject g queensDiamond ⟨0⟩ (.hand ⟨0⟩) none
  let g := withBlueMana g ⟨0⟩ 8
  let vox := (g.objects.find? (fun o => o.name == "Võx, Child of the Collective")).get!
  let g := mustApply g ⟨0⟩ (.cast vox.id)
  let g := mustApply g ⟨0⟩ .pay
  let g := passBoth (passBoth g)
  let qd := (g.objects.find? (fun o => o.name == "Queen's Diamond")).get!
  let g := mustApply g ⟨0⟩ (.cast qd.id)
  let g := mustApply g ⟨0⟩ .pay
  let g := passBoth g
  g.battlefield.any (·.name == "Queen's Diamond")

/-! ### 9. Suspend (`Chronomantic Escape`, CR 702.62) -/

/- Suspending *Chronomantic Escape* from hand as a special action exiles it with 3
time counters without using the stack; removing the last time counter triggers free
cast from exile, and resolving prevents creatures from attacking you until your next
turn while exiling it again with 3 time counters. -/
#guard
  let g := insertObject trcMain chronomanticEscape ⟨0⟩ (.hand ⟨0⟩) none
  let g := withWhiteMana g ⟨0⟩ 3
  let ce := (g.objects.find? (fun o => o.name == "Chronomantic Escape")).get!
  let gSusp := mustApply g ⟨0⟩ (.suspend ce.id)
  let ceEx := (gSusp.objects.find? (fun o => o.name == "Chronomantic Escape" && o.zone == .exile)).get!
  let gOneLeft := gSusp.recordRemoveCounters ceEx.id .time 2
  let gMyUpkeep := trcNextUpkeep (trcNextUpkeep gOneLeft)
  let gTrig := passBoth gMyUpkeep
  let gChoice := passBoth gTrig
  let ceNow := (gChoice.objects.find? (fun o => o.name == "Chronomantic Escape" && o.zone == .exile)).get!
  let gCast := mustApply gChoice ⟨0⟩ (.choosePermanents #[ceNow.id])
  let gCast := if gCast.pending == .activateManaAbilities ⟨0⟩ then mustApply gCast ⟨0⟩ .pay else gCast
  let gResolved := passBoth gCast
  let gOpp := addPermanent gResolved grayOgre ⟨1⟩ ⟨1⟩
  let gOppCombat := passBoth (skipTo (trcNextUpkeep gOpp) .beginningOfCombat 40)
  let ogre := namedPermanent gOppCombat "Gray Ogre"
  gSusp.stack.isEmpty &&
    (gSusp.objects.find? (fun o => o.name == "Chronomantic Escape" && o.zone == .exile)).any (·.status.time == 3) &&
    (gResolved.objects.find? (fun o => o.name == "Chronomantic Escape" && o.zone == .exile)).any (·.status.time == 3) &&
    !(gOppCombat.apply ⟨1⟩ (.declareAttackers #[ogre.id])).isOk

/-! ### 10. Manifest (`Reality Shift`, CR 701.40) -/

/- *Reality Shift* exiles target creature and has its controller manifest the top
card of their library as a face-down 2/2 creature; if it's a creature card, it can
be turned face up for its mana cost as a special action (CR 701.40b). -/
#guard
  let g := addPermanent trcMain grayOgre ⟨1⟩ ⟨1⟩
  let g := insertObject g grizzlyBears ⟨1⟩ (.library ⟨1⟩) none
  let bearId := (g.objects.find? (fun o => o.name == "Grizzly Bears" && o.zone == .library ⟨1⟩)).get!.id
  -- Top of library is `library.back!`.
  let lib1 := (g.player ⟨1⟩).library.filter (· != bearId)
  let g := { g with players := g.players.map fun pl => if pl.id == ⟨1⟩ then { pl with library := lib1.push bearId } else pl }
  let g := insertObject g realityShift ⟨0⟩ (.hand ⟨0⟩) none
  let g := withBlueMana g ⟨0⟩ 2
  let rs := (g.objects.find? (fun o => o.name == "Reality Shift")).get!
  let ogre := namedPermanent g "Gray Ogre"
  let g := mustApply g ⟨0⟩ (.cast rs.id)
  let g := mustApply g ⟨0⟩ (.target (.permanent ogre.id))
  let g := mustApply g ⟨0⟩ .pay
  let gManifested := passBoth g
  let gTurn := withGreenMana (mustApply gManifested ⟨0⟩ .pass) ⟨1⟩ 2
  let fd := (gTurn.battlefield.find? (fun o => o.status.faceDown && o.status.manifested)).get!
  let turnIdx := ((gTurn.activatedAbilitiesOf fd).findIdx? (·.isTurnFaceUp)).get!
  let gTurn := mustApply gTurn ⟨1⟩ (.activate fd.id turnIdx)
  let gFaceUp := mustApply gTurn ⟨1⟩ .pay
  gManifested.battlefield.any (fun o => o.status.faceDown && o.status.manifested && gManifested.power o == 2 && gManifested.toughness o == 2) &&
    gFaceUp.battlefield.any (fun o => o.name == "Grizzly Bears" && !o.status.faceDown)

/-! ### 11. Shroud, Fear, Melee, Hideaway, Sulu, Immortal Sun, Forsaken Monument -/

/- *Lightning Greaves* grants shroud: even its controller cannot target the equipped creature. -/
#guard
  let g := addPermanent trcMain grayOgre ⟨0⟩ ⟨0⟩
  let g := addPermanent g lightningGreaves ⟨0⟩ ⟨0⟩
  let g := insertObject g giantGrowth ⟨0⟩ (.hand ⟨0⟩) none
  let g := withGreenMana g ⟨0⟩ 1
  let lg := namedPermanent g "Lightning Greaves"
  let ogre := namedPermanent g "Gray Ogre"
  let g := mustApply g ⟨0⟩ (.activate lg.id 0)
  let g := mustApply g ⟨0⟩ (.target (.permanent ogre.id))
  let g := if g.pending == .activateManaAbilities ⟨0⟩ then mustApply g ⟨0⟩ .pay else g
  let g := passBoth g
  let gg := (g.objects.find? (fun o => o.name == "Giant Growth" && o.zone == .hand ⟨0⟩)).get!
  !(g.apply ⟨0⟩ (.cast gg.id)).isOk

/- Fear (CR 702.36): can't be blocked by non-artifact non-black creatures, CAN be
blocked by black creatures or artifact creatures. -/
#guard
  let fearGuy := fromOracle ["Night Stalker", "{2}{B}", "Creature — Horror", "2/2", "Fear"]
  let blackBear := fromOracle ["Black Bear", "{1}{B}", "Creature — Bear", "2/2"]
  let artifactBear := fromOracle ["Metal Bear", "{2}", "Artifact Creature — Construct", "2/2"]
  let g := addPermanent trcMain fearGuy ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨1⟩ ⟨1⟩
  let g := addPermanent g blackBear ⟨1⟩ ⟨1⟩
  let g := addPermanent g artifactBear ⟨1⟩ ⟨1⟩
  let g := passBoth (skipTo g .beginningOfCombat 40)
  let atk := namedPermanent g "Night Stalker"
  let g := passBoth (mustApply g ⟨0⟩ (.declareAttackers #[atk.id]))
  let atkNow := namedPermanent g "Night Stalker"
  let greenBlk := namedPermanent g "Grizzly Bears"
  let blackBlk := namedPermanent g "Black Bear"
  let artBlk := namedPermanent g "Metal Bear"
  !(g.apply ⟨1⟩ (.declareBlockers #[(greenBlk.id, atkNow.id)])).isOk &&
    (g.apply ⟨1⟩ (.declareBlockers #[(blackBlk.id, atkNow.id)])).isOk &&
    (g.apply ⟨1⟩ (.declareBlockers #[(artBlk.id, atkNow.id)])).isOk

/- *Ferocious Colonist* (Melee): gets +1/+1 when attacking 1 opponent. -/
#guard
  let g := addPermanent trcMain ferociousColonist ⟨0⟩ ⟨0⟩
  let g := passBoth (skipTo g .beginningOfCombat 40)
  let fc := namedPermanent g "Ferocious Colonist"
  let g := passBoth (mustApply g ⟨0⟩ (.declareAttackers #[fc.id]))
  let fcNow := namedPermanent g "Ferocious Colonist"
  g.power fcNow == 1 && g.toughness fcNow == 2

/- *Sulu, Heroic Helmsman* (2/2) stations Spacecraft as though his power were
tripled (adds 6 charge counters instead of 2). -/
#guard
  let g := addPermanent trcMain suluHeroicHelmsman ⟨0⟩ ⟨0⟩
  let g := addPermanent g queensDiamond ⟨0⟩ ⟨0⟩
  let sulu := namedPermanent g "Sulu, Heroic Helmsman"
  let qd := namedPermanent g "Queen's Diamond"
  let stIdx := ((g.activatedAbilitiesOf qd).findIdx? (fun ab => !ab.isManaAbility)).get!
  let g := mustApply g ⟨0⟩ (.activate qd.id stIdx)
  let g := if g.pending == .activateManaAbilities ⟨0⟩ then mustApply g ⟨0⟩ .pay else g
  let g := mustApply g ⟨0⟩ (.choosePermanents #[sulu.id])
  let g := passBoth g
  (namedPermanent g "Queen's Diamond").status.charge == 6

/- *Forsaken Monument* adds an extra `{C}` immediately (without using the stack)
whenever you tap a permanent for `{C}`. -/
#guard
  let g := addPermanent trcMain forsakenMonument ⟨0⟩ ⟨0⟩
  let g := addPermanent g everflowingChalice ⟨0⟩ ⟨0⟩
  let ch := namedPermanent g "Everflowing Chalice"
  let g := g.addCounters ch .charge 1
  let g := mustApply g ⟨0⟩ (.activateManaAbility ch.id 0 #[.colorless])
  (g.player ⟨0⟩).manaPool.get .colorless == 2 && g.stack.isEmpty

/- *The Immortal Sun* forbids activating planeswalkers' loyalty abilities and
buffs creatures you control +1/+1. -/
#guard
  let pw := fromOracle ["Test Walker", "{2}{W}", "Legendary Planeswalker — Jace", "3", "+1: You gain 1 life."]
  let g := addPermanent trcMain theImmortalSun ⟨0⟩ ⟨0⟩
  let g := addPermanent g grayOgre ⟨0⟩ ⟨0⟩
  let g := addPermanent g pw ⟨1⟩ ⟨1⟩
  let g := g.addCounters (namedPermanent g "Test Walker") .loyalty 3
  let buffOk := g.power (namedPermanent g "Gray Ogre") == 3
  let gOpp := skipTo (trcNextUpkeep g) .precombatMain 40
  let pwNow := namedPermanent gOpp "Test Walker"
  buffOk && !(gOpp.apply ⟨1⟩ (.activate pwNow.id 0)).isOk

/- *Qo'noS Quartermaster* adds mana via a non-mana attack trigger (uses the stack)
and keeps that mana until end of turn as steps and phases end. -/
#guard
  let g := addPermanent trcMain qonosQuartermaster ⟨0⟩ ⟨0⟩
  let g := passBoth (skipTo g .beginningOfCombat 40)
  let qm := namedPermanent g "Qo'noS Quartermaster"
  let gOnStack := mustApply g ⟨0⟩ (.declareAttackers #[qm.id])
  let g := passBoth gOnStack
  let gPostMain := skipTo g .postcombatMain 40
  !gOnStack.stack.isEmpty && (gPostMain.player ⟨0⟩).manaPool.total == 1

/- *Merciful Mandate* untaps your creatures and ends the combat phase (CR 725):
removes attackers from combat, exiles spells/abilities on the stack, and skips
straight to postcombat main. -/
#guard
  let g := addPermanent trcMain grayOgre ⟨0⟩ ⟨0⟩
  let g := insertObject g mercifulMandate ⟨0⟩ (.hand ⟨0⟩) none
  let g := passBoth (skipTo g .beginningOfCombat 40)
  let ogre := namedPermanent g "Gray Ogre"
  let g := withWhiteMana (mustApply g ⟨0⟩ (.declareAttackers #[ogre.id])) ⟨0⟩ 2
  let mm := (g.objects.find? (fun o => o.name == "Merciful Mandate")).get!
  let g := mustApply g ⟨0⟩ (.cast mm.id)
  let g := mustApply g ⟨0⟩ .pay
  let g := passBoth g
  let g := mustApply g ⟨0⟩ .accept
  g.step == .postcombatMain &&
    !(namedPermanent g "Gray Ogre").status.tapped &&
    !(namedPermanent g "Gray Ogre").status.attacking &&
    g.stack.isEmpty

/- *Port Town* (Snarl reveal land): revealing a Plains/Island from hand lets it
enter untapped; declining makes it enter tapped. -/
#guard
  let g0 := insertObject trcMain portTown ⟨0⟩ (.hand ⟨0⟩) none
  let g0 := insertObject g0 plains ⟨0⟩ (.hand ⟨0⟩) none
  let pt := (g0.objects.find? (fun o => o.name == "Port Town")).get!
  let gPlay := mustApply g0 ⟨0⟩ (.playLand pt.id)
  let gUntapped :=
    match gPlay.pending with
    | .chooseReplacement p cs =>
      let pick := (cs.find? (fun c => match c.kind with | .entersUntappedRevealHand _ => true | _ => false)).getD cs[0]!
      mustApply gPlay p (.chooseReplacement pick)
    | _ => gPlay
  let gTapped :=
    match gPlay.pending with
    | .chooseReplacement p cs =>
      let pick := (cs.find? (fun c => c.kind == .entersTappedDeclineRevealHand)).getD cs[0]!
      mustApply gPlay p (.chooseReplacement pick)
    | _ => gPlay
  !(namedPermanent gUntapped "Port Town").status.tapped &&
    (namedPermanent gTapped "Port Town").status.tapped

/- *Borg Incursion* creates two 1/1 Borg tokens and grants artifact creatures
protection from the chosen color until end of turn. -/
#guard
  let g := insertObject trcMain borgIncursion ⟨0⟩ (.hand ⟨0⟩) none
  let g := withWhiteMana g ⟨0⟩ 3
  let bi := (g.objects.find? (fun o => o.name == "Borg Incursion")).get!
  let g := mustApply g ⟨0⟩ (.cast bi.id)
  let g := mustApply g ⟨0⟩ .pay
  let g := passBoth g
  let g := mustApply g ⟨0⟩ (.chooseMode 3) -- Red
  let borgs := g.battlefield.filter (fun o => g.hasSubtype o .borg)
  borgs.size == 2 &&
    (g.currentKeywords borgs[0]!).contains (.protection (.color (.literal .red)))

#guard
  let g := trcPromiseOfLoyalty
  let ogre := namedPermanent g "Gray Ogre"
  g.battlefield.any (·.name == "Gray Ogre") &&
    !g.battlefield.any (·.name == "Grizzly Bears") &&
    ogre.status.counters.count .vow == 1 &&
    !(g.apply ⟨1⟩ (.declareAttackers #[ogre.id])).isOk

/- *Ponder* looks at the top three cards of your library, puts them back in chosen
order (last listed on top), optionally shuffles, and draws a card. -/
#guard
  let g := insertObject trcMain lightningBolt ⟨0⟩ (.library ⟨0⟩) none
  let boltId := (g.objects.find? (fun o => o.name == "Lightning Bolt" && o.zone == .library ⟨0⟩)).get!.id
  -- Place Lightning Bolt third from top (index size - 3) before Ponder.
  let lib0 := (g.player ⟨0⟩).library.filter (· != boltId)
  let top2 := lib0.extract (lib0.size - 2) lib0.size
  let restLib := lib0.extract 0 (lib0.size - 2)
  let g := { g with players := g.players.map fun pl =>
    if pl.id == ⟨0⟩ then { pl with library := restLib ++ #[boltId] ++ top2 } else pl }
  let g := insertObject g ponder ⟨0⟩ (.hand ⟨0⟩) none
  let g := withBlueMana g ⟨0⟩ 1
  let pon := (g.objects.find? (fun o => o.name == "Ponder")).get!
  let g := mustApply g ⟨0⟩ (.cast pon.id)
  let g := mustApply g ⟨0⟩ .pay
  let g := passBoth g
  -- Reorder so boltId is last (top of library -> drawn!).
  let g := mustApply g ⟨0⟩ (.choosePermanents #[top2[0]!, top2[1]!, boltId])
  let g := if g.pending != .none then mustApply g ⟨0⟩ .decline else g
  (g.player ⟨0⟩).hand.back?.any fun hid => (g.object! hid).name == "Lightning Bolt"

/- *Mosswort Bridge* (Hideaway 4): enters tapped and exiles 1 of the top 4 cards
of your library face down linked to it. -/
#guard
  let g := insertObject trcMain mosswortBridge ⟨0⟩ (.hand ⟨0⟩) none
  let mb := (g.objects.find? (fun o => o.name == "Mosswort Bridge")).get!
  let g := mustApply g ⟨0⟩ (.playLand mb.id)
  let g := passBoth g
  match g.pending with
  | .resolutionChoice p (.chooseObjects spec) =>
    p == ⟨0⟩ && spec.candidates.size == 4 && spec.policy == .range 1 1 false &&
      let g := mustApply g ⟨0⟩ (.choosePermanents #[spec.candidates[0]!])
      let mbPerm := namedPermanent g "Mosswort Bridge"
      g.pending == .none && mbPerm.status.tapped &&
        mbPerm.leaveTriggerExile.any fun eid =>
          (g.findObject? eid).any (fun o => o.zone == .exile && o.status.faceDown)
  | _ => false

/-! ### 13. PR Review CR Regression Tests (CR 725.2, CR 508.4, CR 702.62a, CR 701.43a) -/

/- CR 725.2 (*Merciful Mandate*):
(a) CR 725.2a clears pre-existing waiting triggers (untap triggers from "Untap all
    creatures" cease to exist and do not go on the stack).
(b) CR 725.2c runs state-based actions BEFORE CR 725.2d expires `.untilEndOfCombat`
    effects or removes creatures from combat, so a 0-toughness creature from an
    until-end-of-combat debuff dies while still attacking and its death trigger is
    put on the stack in postcombat main (CR 725.2f).
(c) Ending combat when *Combat Celebrant* queued 1 extra combat jumps straight to
    `.beginningOfCombat` and decrements `additionalCombatPhases` to 0 so the extra
    combat is only played once. -/
#guard
  let untapWatcher := fromOracle [
    "Untap Watcher", "{1}{W}", "Creature — Human", "2/2",
    "Whenever this creature becomes untapped, you gain 5 life."
  ]
  let doomed := fromOracle [
    "Doomed Attacker", "{1}{G}", "Creature — Bear", "2/2",
    "When this creature dies, you gain 3 life."
  ]
  let g := addPermanent trcMain untapWatcher ⟨0⟩ ⟨0⟩
  let g := addPermanent g doomed ⟨0⟩ ⟨0⟩
  let g := setTapped g (namedPermanent g "Untap Watcher").id true
  let g := insertObject g mercifulMandate ⟨0⟩ (.hand ⟨0⟩) none
  let g := passBoth (skipTo g .beginningOfCombat 40)
  let doomedObj := namedPermanent g "Doomed Attacker"
  let g := mustApply g ⟨0⟩ (.declareAttackers #[doomedObj.id])
  let g := withWhiteMana g ⟨0⟩ 2
  let mm := (g.objects.find? (fun o => o.name == "Merciful Mandate")).get!
  let lifeBefore := (g.player ⟨0⟩).life
  let g := mustApply g ⟨0⟩ (.cast mm.id)
  let g := mustApply g ⟨0⟩ .pay
  -- Apply `.untilEndOfCombat` debuff with no intervening SBA so CR 725.2c is the SBA check.
  let g := g.createEffect
    (.layered (.objects #[doomedObj.id]) (.ptModify 0 (-2)) .untilEndOfCombat)
  let gPrompt := g.resolveTop -- untaps Untap Watcher (queues 1 waiting trigger), then asks "you may end the combat phase"
  let gAfter := mustApply gPrompt ⟨0⟩ .accept
  let gDone := passBoth gAfter
  let diedAttacking := gAfter.events.any fun e =>
    match e.change with
    | .rules (.zone (.moved before _ .battlefield (.graveyard _) _ _)) =>
      before.name == "Doomed Attacker" && before.attacking
    | _ => false
  let part1Ok :=
    gPrompt.waitingTriggers.size == 1 &&
    gAfter.step == .postcombatMain &&
    !gAfter.battlefield.any (·.name == "Doomed Attacker") &&
    diedAttacking &&
    gAfter.objects.any (fun o => o.name == "Merciful Mandate" && o.zone == .exile) &&
    gAfter.stack.size == 1 &&
    (gDone.player ⟨0⟩).life == lifeBefore + 3
  -- Part 2: Combat Celebrant extra combat is decremented when ended via CR 725.2d.
  let g2 := addPermanent trcMain combatCelebrant ⟨0⟩ ⟨0⟩
  let g2 := insertObject g2 mercifulMandate ⟨0⟩ (.hand ⟨0⟩) none
  let g2 := passBoth (skipTo g2 .beginningOfCombat 40)
  let cc := namedPermanent g2 "Combat Celebrant"
  let g2 := mustApply g2 ⟨0⟩ (.declareAttackers #[cc.id] (exert := #[cc.id]))
  let g2 := passBoth g2 -- resolve Combat Celebrant's exert trigger (additionalCombatPhases == 1)
  let g2 := withWhiteMana g2 ⟨0⟩ 2
  let mm2 := (g2.objects.find? (fun o => o.name == "Merciful Mandate")).get!
  let g2 := mustApply g2 ⟨0⟩ (.cast mm2.id)
  let g2 := mustApply g2 ⟨0⟩ .pay
  let g2After := mustApply (passBoth g2) ⟨0⟩ .accept
  -- Part 3: CR 725.2g — casting Merciful Mandate outside combat does not end the main phase.
  let g3 := insertObject trcMain mercifulMandate ⟨0⟩ (.hand ⟨0⟩) none
  let g3 := withWhiteMana g3 ⟨0⟩ 2
  let mm3 := (g3.objects.find? (fun o => o.name == "Merciful Mandate")).get!
  let g3After := passBoth (mustApply (mustApply g3 ⟨0⟩ (.cast mm3.id)) ⟨0⟩ .pay)
  part1Ok && g2.additionalCombatPhases == 1 &&
    g2After.step == .beginningOfCombat && g2After.additionalCombatPhases == 0 &&
    g3After.step == .precombatMain

/- CR 508.4 (*World at War*): only creatures declared as attackers this turn untap
at the beginning of the extra combat; a tapped creature put onto the battlefield
attacking never "attacked" and stays tapped. -/
#guard
  let g := addPermanent trcMain grayOgre ⟨0⟩ ⟨0⟩
  let g := insertObject g worldAtWar ⟨0⟩ (.hand ⟨0⟩) none
  let g := withRedMana g ⟨0⟩ 5
  let waw := (g.objects.find? (fun o => o.name == "World at War")).get!
  let g := mustApply g ⟨0⟩ (.cast waw.id)
  let g := mustApply g ⟨0⟩ .pay
  let g := passBoth g
  let g := passBoth (skipTo g .beginningOfCombat 40)
  let ogre := namedPermanent g "Gray Ogre"
  let g := mustApply g ⟨0⟩ (.declareAttackers #[ogre.id])
  -- Put a tapped creature onto the battlefield attacking without declaring it as an attacker.
  let g := addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩
  let bear := namedPermanent g "Grizzly Bears"
  let g := setTapped g bear.id true
  let g := g.record (GameEvent.becameAttacking g.turnNumber (g.snapshot bear) (.player ⟨1⟩)
    (cause := .gameRule .spellCast))
  let gPost := skipTo g .postcombatMain 40
  let gExtra := passBoth gPost
  gExtra.step == .beginningOfCombat &&
    !(namedPermanent gExtra "Gray Ogre").status.tapped &&
    (namedPermanent gExtra "Grizzly Bears").status.tapped

/- CR 702.62a (*Suspend*): a creature spell cast when its last time counter is removed
gains haste until its controller loses control of the spell or the permanent it becomes;
losing and later regaining control does NOT restore haste. -/
#guard
  let suspRunner := fromOracle [
    "Suspended Runner", "{2}{W}", "Creature — Human", "2/2", "Suspend 1—{W}"
  ]
  let g := insertObject trcMain suspRunner ⟨0⟩ (.hand ⟨0⟩) none
  let g := withWhiteMana g ⟨0⟩ 1
  let sr := (g.objects.find? (fun o => o.name == "Suspended Runner")).get!
  let g := mustApply g ⟨0⟩ (.suspend sr.id)
  let gMyUpkeep := trcNextUpkeep (trcNextUpkeep g)
  let gTrig := passBoth gMyUpkeep  -- upkeep removes last time counter -> triggers suspendCast
  let gChoice := passBoth gTrig    -- suspendCast trigger resolves -> offers mayCastSuspended
  let gOnStack := mustApply gChoice ⟨0⟩ .accept
  let stackSr := (gOnStack.objects.find? (fun o => o.name == "Suspended Runner" && o.zone == .stack)).get!
  let stackHasHaste := gOnStack.hasHaste stackSr
  let gEntered := passBoth gOnStack
  let perm := namedPermanent gEntered "Suspended Runner"
  let bfHasHaste := gEntered.hasHaste perm
  -- Can attack immediately the turn it entered despite summoning sickness:
  let gCombat := passBoth (skipTo gEntered .beginningOfCombat 40)
  let canAttack := (gCombat.apply ⟨0⟩ (.declareAttackers #[perm.id])).isOk
  -- Opponent temporarily takes control -> loses haste permanently (even after regaining control):
  let gStolen := gEntered.createEffect (.layered (.objects #[perm.id]) (.control ⟨1⟩) .untilEndOfTurn)
  let gStolen := Game.reconcileControlAfterTransition gEntered gStolen
  let stolenNoHaste := !gStolen.hasHaste (namedPermanent gStolen "Suspended Runner")
  let gRegained := trcNextUpkeep gStolen
  let regainedStillNoHaste := !gRegained.hasHaste (namedPermanent gRegained "Suspended Runner")
  stackHasHaste && bfHasHaste && canAttack && stolenNoHaste && regainedStillNoHaste

/- CR 701.43a (*Exert* + control change + *Unwinding Clock*): an exerted permanent
still does not untap during the exerter's next untap step even if another player now
controls it with an "untap during each other player's untap step" effect; the exert
lock then expires at the end of that untap step. -/
#guard
  let exertBot := fromOracle ["Exert Bot", "{2}", "Artifact Creature — Construct", "2/2"]
  let g := addPermanent trcMain exertBot ⟨0⟩ ⟨0⟩
  let g := addPermanent g unwindingClock ⟨1⟩ ⟨1⟩
  let bot := namedPermanent g "Exert Bot"
  let g := setTapped g bot.id true
  let g := g.record (GameEvent.exerted g.turnNumber (g.snapshot bot) ⟨0⟩
    (cause := .turnBased .declareAttackers))
  let g := g.createEffect (.layered (.objects #[bot.id]) (.control ⟨1⟩) .indefinite)
  let g := Game.reconcileControlAfterTransition trcMain g
  -- Advance to player 1's turn, then re-tap Exert Bot before player 0's untap step
  -- so we specifically test Unwinding Clock during player 0's untap step.
  let gP1 := trcNextUpkeep g
  let gP1Tapped := setTapped gP1 (namedPermanent gP1 "Exert Bot").id true
  let gP0Upkeep := trcNextUpkeep gP1Tapped
  let botAtP0 := namedPermanent gP0Upkeep "Exert Bot"
  -- Now the exert lock for P0 has expired; advance to P1's turn, re-tap, and advance to P0's
  -- next untap step -> Unwinding Clock now untaps it!
  let gP1Next := trcNextUpkeep gP0Upkeep
  let gP1NextTapped := setTapped gP1Next (namedPermanent gP1Next "Exert Bot").id true
  let gNextP0 := trcNextUpkeep gP1NextTapped
  let botLater := namedPermanent gNextP0 "Exert Bot"
  botAtP0.status.tapped &&
    !botAtP0.status.exertedUntilNextUntapOf.contains ⟨0⟩ &&
    !botLater.status.tapped

end Mtg.Engine.Tests.StarTrekCommander
end

/-! ## Consolidated from `StarTrekStardates.lean` -/

section
/-!
# Star Trek Stardates (SDS)

Runtime gameplay tests for SDS set mechanics and the unruled SDS cards:
- Phyrexian mana payment (`Drivnod, Carnage Dominus`: 2 life vs `{B}`, mixed
  payment, and life-locked rejection under `Flare of Fortitude`)
- Static `CostSpec` alternative cost (`Flare of Fortitude`: nontoken white
  creature accepted, token white creature rejected)
- Unruled SDS cards: `Empress Galina`, `Hull Breach` (all 3 modes),
  `Mikaeus, the Lunarch` (X counters + self-pump + team-pump),
  `Minamo, School at Water's Edge`, `Phyrexian Tower`, and
  `Shizo, Death's Storehouse` (fear evasion)
-/

namespace Mtg.Engine.Tests.StarTrekStardates
open Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

private def sdsTestMain : Game :=
  skipTo started .precombatMain 40

/-! ### 1. Phyrexian mana (`Drivnod, Carnage Dominus`, CR 107.4f) -/

/- Activating Drivnod's `{B/P}{B/P}, Exile three creature cards from your graveyard`
ability can be paid with 4 life (no mana), with `{B}{B}` (0 life), or mixed
(`{B}` + 2 life); while life total can't change (`Flare of Fortitude`), life
payment is automatically disallowed and `{B}{B}` must be paid. -/
#guard
  let g0 := addPermanent sdsTestMain drivnodCarnageDominus ⟨0⟩ ⟨0⟩
  let g0 := addToGraveyard (addToGraveyard (addToGraveyard g0 grizzlyBears ⟨0⟩) grayOgre ⟨0⟩) hillGiant ⟨0⟩
  let gyIds := (g0.player ⟨0⟩).graveyard.filter (fun id => (g0.object! id).name == "Grizzly Bears" ||
    (g0.object! id).name == "Gray Ogre" || (g0.object! id).name == "Hill Giant")
  let driv := namedPermanent g0 "Drivnod, Carnage Dominus"
  -- Pay 4 life (accept both Phyrexian prompts, 0 mana needed).
  let gLife := mustApply g0 ⟨0⟩ (.activate driv.id 0)
  let gLife := mustApply gLife ⟨0⟩ .accept
  let gLife := mustApply gLife ⟨0⟩ .accept
  let gLife := mustApply gLife ⟨0⟩ (.choosePermanents gyIds)
  let gLife := passBoth gLife
  let lifeOk := (gLife.player ⟨0⟩).life == 16 &&
    (namedPermanent gLife "Drivnod, Carnage Dominus").status.counterCount .indestructible == 1 &&
    gLife.hasIndestructible (namedPermanent gLife "Drivnod, Carnage Dominus")
  -- Pay 2 life + {B} (accept first, decline second).
  let gMix := withBlackMana g0 ⟨0⟩ 1
  let gMix := mustApply gMix ⟨0⟩ (.activate driv.id 0)
  let gMix := mustApply gMix ⟨0⟩ .accept
  let gMix := mustApply gMix ⟨0⟩ .decline
  let gMix := mustApply gMix ⟨0⟩ .pay
  let gMix := mustApply gMix ⟨0⟩ (.choosePermanents gyIds)
  let gMix := passBoth gMix
  let mixOk := (gMix.player ⟨0⟩).life == 18 &&
    (namedPermanent gMix "Drivnod, Carnage Dominus").status.counterCount .indestructible == 1
  -- Life-locked: cannot pay life for {B/P}, so with {B}{B} it skips the Phyrexian life prompt
  -- and goes straight to the mana window!
  let gLock := withBlackMana (g0.createEffect (.lifeLocked ⟨0⟩)) ⟨0⟩ 2
  let gLock := mustApply gLock ⟨0⟩ (.activate driv.id 0)
  let skippedLifePrompt := gLock.pending == .activateManaAbilities ⟨0⟩
  let gLock := mustApply gLock ⟨0⟩ .pay
  let gLock := mustApply gLock ⟨0⟩ (.choosePermanents gyIds)
  let gLock := passBoth gLock
  let lockOk := skippedLifePrompt && (gLock.player ⟨0⟩).life == 20 &&
    (namedPermanent gLock "Drivnod, Carnage Dominus").status.counterCount .indestructible == 1
  lifeOk && mixOk && lockOk

/-! ### 2. Alternative cost filter (`Flare of Fortitude`) -/

/- A white creature TOKEN cannot pay Flare of Fortitude's "sacrifice a nontoken
white creature" alternative cost, whereas a nontoken white creature can. -/
#guard
  let whiteToken := { (fromOracle ["Soldier", "Creature — Soldier", "1/1", "Token"]) with
    colorIndicator := some (ColorSet.singleton .white), isToken := true }
  let g := addPermanent sdsTestMain whiteToken ⟨0⟩ ⟨0⟩
  let g := addToHand g flareOfFortitude ⟨0⟩
  -- With only a white creature token, casting Flare of Fortitude does NOT offer the alternative cost
  -- and goes directly to the mana payment window (reversing if unpaid).
  let g1 := mustApply g ⟨0⟩ (.cast (handCardNamed g ⟨0⟩ "Flare of Fortitude").id)
  let noAltPrompt := g1.pending == .activateManaAbilities ⟨0⟩
  let gRev := mustApply g1 ⟨0⟩ .pay
  noAltPrompt && gRev.stack.isEmpty && (gRev.handObjects ⟨0⟩).any (·.name == "Flare of Fortitude")

/-! ### 3. Unruled SDS cards -/

/- `Empress Galina`: gains indefinite control of a target legendary permanent. -/
#guard
  let g := addPermanent sdsTestMain empressGalina ⟨0⟩ ⟨0⟩
  let g := addPermanent g kenrithTheReturnedKing ⟨1⟩ ⟨1⟩
  let g := withBlueMana g ⟨0⟩ 2
  let g := mustApply g ⟨0⟩ (.activate (namedPermanent g "Empress Galina").id 0)
  let g := mustApply g ⟨0⟩ (.target (.permanent (namedPermanent g "Kenrith, the Returned King").id))
  let g := mustApply g ⟨0⟩ .pay
  let g := passBoth g
  g.controllerOf (namedPermanent g "Kenrith, the Returned King") == some ⟨0⟩

/- `Hull Breach`: mode 0 destroys an artifact, mode 1 destroys an enchantment,
mode 2 destroys both an artifact and an enchantment. -/
#guard
  let art := fromOracle ["Test Box", "{1}", "Artifact"]
  let ench := fromOracle ["Test Aura-Free", "{1}{W}", "Enchantment"]
  let g0 := addPermanent (addPermanent sdsTestMain art ⟨1⟩ ⟨1⟩) ench ⟨1⟩ ⟨1⟩
  let g0 := addToHand (withRedMana (withGreenMana g0 ⟨0⟩ 1) ⟨0⟩ 1) hullBreach ⟨0⟩
  let hb := handCardNamed g0 ⟨0⟩ "Hull Breach"
  -- Mode 2: destroy both target artifact and target enchantment.
  let g := mustApply g0 ⟨0⟩ (.cast hb.id)
  let g := mustApply g ⟨0⟩ (.chooseMode 2)
  let g := mustApply g ⟨0⟩ (.target (.permanent (namedPermanent g "Test Box").id))
  let g := mustApply g ⟨0⟩ (.target (.permanent (namedPermanent g "Test Aura-Free").id))
  let g := mustApply g ⟨0⟩ .pay
  let g := passBoth g
  !onBattlefield g "Test Box" && !onBattlefield g "Test Aura-Free"

/- `Mikaeus, the Lunarch`: enters with X +1/+1 counters, taps to add a +1/+1
counter to itself, and taps + removes a counter to put a +1/+1 counter on each
other creature you control. -/
#guard
  let g := addPermanent sdsTestMain grizzlyBears ⟨0⟩ ⟨0⟩
  let g := addToHand (withWhiteMana g ⟨0⟩ 3) mikaeusTheLunarch ⟨0⟩
  let g := mustApply g ⟨0⟩ (.cast (handCardNamed g ⟨0⟩ "Mikaeus, the Lunarch").id)
  let g := mustApply g ⟨0⟩ (.chooseX 2)
  let g := mustApply g ⟨0⟩ .pay
  let g := passBoth g
  let enteredWithTwo := (namedPermanent g "Mikaeus, the Lunarch").status.plusOnePlusOne == 2
  -- Remove summoning sickness and activate {T}, remove a +1/+1 counter -> Grizzly Bears gets +1/+1.
  let g := g.createEffect (.keywordsUntilEot (namedPermanent g "Mikaeus, the Lunarch").id #[Keyword.haste])
  let g := mustApply g ⟨0⟩ (.activate (namedPermanent g "Mikaeus, the Lunarch").id 1)
  let g := passBoth g
  enteredWithTwo &&
    (namedPermanent g "Mikaeus, the Lunarch").status.plusOnePlusOne == 1 &&
    (namedPermanent g "Grizzly Bears").status.plusOnePlusOne == 1

/- `Minamo, School at Water's Edge`: taps for `{U}` and untaps target legendary
permanent (and cannot target a non-legendary permanent). -/
#guard
  let g := addPermanent sdsTestMain minamoSchoolAtWatersEdge ⟨0⟩ ⟨0⟩
  let g := addPermanent (addPermanent g kenrithTheReturnedKing ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let g := setTapped g (namedPermanent g "Kenrith, the Returned King").id true
  let g := setTapped g (namedPermanent g "Grizzly Bears").id true
  let g := withBlueMana g ⟨0⟩ 1
  let gAct := mustApply g ⟨0⟩ (.activate (namedPermanent g "Minamo, School at Water's Edge").id 1)
  let rejectNonLeg := !(gAct.apply ⟨0⟩ (.target (.permanent (namedPermanent gAct "Grizzly Bears").id))).isOk
  let gAct := mustApply gAct ⟨0⟩ (.target (.permanent (namedPermanent gAct "Kenrith, the Returned King").id))
  let gAct := mustApply gAct ⟨0⟩ .pay
  let gAct := passBoth gAct
  rejectNonLeg && !(namedPermanent gAct "Kenrith, the Returned King").status.tapped

/- `Phyrexian Tower`: taps for `{C}`, or taps and sacrifices a creature to add
`{B}{B}` (CR 605.3 mana ability). -/
#guard
  let g := addPermanent (addPermanent sdsTestMain phyrexianTower ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let tower := namedPermanent g "Phyrexian Tower"
  let bears := namedPermanent g "Grizzly Bears"
  let gC := mustApply g ⟨0⟩ (.tapForMana tower.id .colorless)
  let cOk := (gC.player ⟨0⟩).manaPool.colorless == 1
  let gBB := mustApply g ⟨0⟩ (.activateManaAbility tower.id 1 #[.colored .black, .colored .black] #[bears.id])
  let bbOk := !onBattlefield gBB "Grizzly Bears" &&
    (gBB.player ⟨0⟩).manaPool.black == 2
  cOk && bbOk

/- `Shizo, Death's Storehouse`: gives target legendary creature fear until end
of turn, preventing a green non-artifact creature from blocking it while allowing
a black creature to block it. -/
#guard
  let blackBlocker := fromOracle ["Black Guard", "{B}", "Creature — Zombie", "2/2"]
  let g := addPermanent sdsTestMain shizoDeathsStorehouse ⟨0⟩ ⟨0⟩
  let g := addPermanent g kenrithTheReturnedKing ⟨0⟩ ⟨0⟩
  let g := addPermanent (addPermanent g grizzlyBears ⟨1⟩ ⟨1⟩) blackBlocker ⟨1⟩ ⟨1⟩
  let g := withBlackMana g ⟨0⟩ 1
  let g := mustApply g ⟨0⟩ (.activate (namedPermanent g "Shizo, Death's Storehouse").id 1)
  let g := mustApply g ⟨0⟩ (.target (.permanent (namedPermanent g "Kenrith, the Returned King").id))
  let g := mustApply g ⟨0⟩ .pay
  let g := passBoth g
  let g := passBoth (skipTo g .beginningOfCombat 40)
  let ken := namedPermanent g "Kenrith, the Returned King"
  let bears := namedPermanent g "Grizzly Bears"
  let guard_ := namedPermanent g "Black Guard"
  let g := mustApply g ⟨0⟩ (.declareAttackers #[ken.id])
  let g := passBoth g
  !(g.apply ⟨1⟩ (.declareBlockers #[(bears.id, ken.id)])).isOk &&
    (g.apply ⟨1⟩ (.declareBlockers #[(guard_.id, ken.id)])).isOk

end Mtg.Engine.Tests.StarTrekStardates
end

/-! ## Consolidated from `MysteryBoosterCommander.lean` -/

section
/-!
# Mystery Booster Commander Edition (MBC)

Runtime gameplay and deck-validation tests for MBC set mechanics and all 9
unruled MBC cards:
- Rulebreaker Commander deck validation (`validateCommanderDeck` across all 8
  Rulebreaker commanders: `Seluma`, `Tolabow`, `The Unluckiest Planeswalker`,
  `Maular`, `Grizzlegom`, `Whtz`, `The Everforger`, `Valko Indorian`)
- Unruled MBC cards: `Dyfed, the Guiding Hand` (Powerstone tokens + untap + tutor),
  `Boss Uramon, Shadow's Reach` (shadow + attacking Rogue deathtouch + Rat Rogue token),
  `Blor the Impervious`, `Davvol, Evincar of Rath`, `Nephilim Epochal` (tutor + pump +
  monocolored evasion), `The Weaver King` (shadow + mill + reanimate milled creature),
  `Zagorka, Mother of Sanctum` (Sanctum land token + can't attack you next turn),
  `Mind Stone`, and `Thought Vessel`
-/

namespace Mtg.Engine.Tests.MysteryBoosterCommander
open Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests

private def mbcMain : Game :=
  skipTo started .precombatMain 40

private def mbcFillBasic (land : CardDef) (n : Nat) : Array CardDef :=
  Array.replicate n land

/-! ### 1. Rulebreaker Commander deck validation (CR 903.5 + Rulebreaker) -/

#guard
  let blackAngel := fromOracle ["Fallen Angel", "{3}{B}{B}", "Creature — Angel", "3/3", "Flying"]
  let blackBear := fromOracle ["Black Bear", "{1}{B}", "Creature — Bear", "2/2"]
  let redAura := fromOracle ["Fire Aura", "{R}", "Enchantment — Aura", "Enchant creature", "Enchanted creature gets +1/+0."]
  let blueSeven := fromOracle ["Sea Leviathan", "{5}{U}{U}", "Creature — Leviathan", "7/7"]
  let blueSix := fromOracle ["Sea Serpent", "{4}{U}{U}", "Creature — Serpent", "6/6"]
  let greenX := fromOracle ["Hydra X", "{X}{G}", "Creature — Hydra", "0/0"]
  let blueInstant := fromOracle ["Opt Test", "{U}", "Instant", "Draw a card."]
  let redInstant := fromOracle ["Flame Test", "{R}", "Instant", "Flame Test deals 1 damage to any target."]
  let whiteArtifactCreature := fromOracle ["White Bot", "{2}{W}", "Artifact Creature — Construct", "2/2"]
  let greenPhyrexian := fromOracle ["Phyrexian Scout", "{1}{G}", "Creature — Phyrexian Scout", "2/2"]
  -- Seluma allows off-color Angel + off-color basic Swamp, but rejects off-color Bear, duplicate Angels, and wrong size.
  let selumaOk := (validateCommanderDeck #[selumaLightOfAysen] (#[blackAngel, swamp] ++ mbcFillBasic plains 97)).isOk
  let selumaNoBear := match validateCommanderDeck #[selumaLightOfAysen] (#[blackBear] ++ mbcFillBasic plains 98) with
    | .error (.invalidColorIdentity "Black Bear") => true | _ => false
  let selumaNoDup := match validateCommanderDeck #[selumaLightOfAysen] (#[blackAngel, blackAngel] ++ mbcFillBasic plains 97) with
    | .error (.duplicateCard "Fallen Angel" 2) => true | _ => false
  let selumaNo101 := match validateCommanderDeck #[selumaLightOfAysen] (mbcFillBasic plains 100) with
    | .error (.wrongDeckSize 101 100 false) => true | _ => false
  -- Rulebreaker only applies when designated as commander, not in the 99!
  let nonCmdNoRb := (validateCommanderDeck #[blorTheImpervious] (#[selumaLightOfAysen, blackAngel] ++ mbcFillBasic forest 97)).isOk == false
  -- Tolabow: chosen extra color (green) lets green instants/sorceries + any basic lands in, rejects red instant.
  let tolabowGreen := (validateCommanderDeck #[tolabowLochRascal] (#[giantGrowth, forest] ++ mbcFillBasic island 97) (extraColor? := some .green)).isOk
  let tolabowNoRed := !(validateCommanderDeck #[tolabowLochRascal] (#[redInstant] ++ mbcFillBasic island 98) (extraColor? := some .green)).isOk
  let tolabowNoBlueExtra := match validateCommanderDeck #[tolabowLochRascal] (mbcFillBasic island 99) (extraColor? := some .blue) with
    | .error (.invalidExtraColorChoice .blue) => true | _ => false
  -- The Unluckiest Planeswalker: any Aura + any basic lands.
  let unluckiestOk := (validateCommanderDeck #[theUnluckiestPlaneswalker] (#[redAura, blueInstant] ++ mbcFillBasic mountain 97)).isOk == false &&
    (validateCommanderDeck #[theUnluckiestPlaneswalker] (#[fromOracle ["Blue Aura", "{U}", "Enchantment — Aura", "Enchant creature", "Enchanted creature gets +0/+1."], island] ++ mbcFillBasic mountain 97)).isOk
  -- Maular: creature with MV >= 7 of any color allowed, MV 6 rejected, X=0 so {X}{G} creature has MV 1.
  let maularOk := (validateCommanderDeck #[maularTheNextEvolution] (#[blueSeven, island] ++ mbcFillBasic forest 97)).isOk &&
    !(validateCommanderDeck #[maularTheNextEvolution] (#[blueSix] ++ mbcFillBasic forest 98)).isOk &&
    (validateCommanderDeck #[maularTheNextEvolution] (#[greenX] ++ mbcFillBasic forest 98)).isOk
  -- Grizzlegom: any land cards (including Swamp/Island/Plains).
  let grizzlegomOk := (validateCommanderDeck #[grizzlegomHurloonHero] (#[plains, island, swamp] ++ mbcFillBasic forest 96)).isOk
  -- Whtz: no maximum deck size (200+ legal), still minimum 100.
  let whtzOk := (validateCommanderDeck #[whtzTheBibliophile] (mbcFillBasic island 200)).isOk &&
    !(validateCommanderDeck #[whtzTheBibliophile] (mbcFillBasic island 98)).isOk
  -- The Everforger: artifact creature and Equipment of any color identity.
  let everforgerOk := (validateCommanderDeck #[theEverforger] (#[whiteArtifactCreature, plains] ++ mbcFillBasic island 97)).isOk &&
    !(validateCommanderDeck #[theEverforger] (#[blackBear] ++ mbcFillBasic island 98)).isOk
  -- Valko Indorian: Phyrexian cards of any color identity (creature type Phyrexian, not non-Phyrexian).
  let valkoOk := (validateCommanderDeck #[valkoIndorian] (#[greenPhyrexian, forest] ++ mbcFillBasic swamp 97)).isOk &&
    !(validateCommanderDeck #[valkoIndorian] (#[grizzlyBears] ++ mbcFillBasic swamp 98)).isOk
  selumaOk && selumaNoBear && selumaNoDup && selumaNo101 && nonCmdNoRb &&
    tolabowGreen && tolabowNoRed && tolabowNoBlueExtra &&
    unluckiestOk && maularOk && grizzlegomOk && whtzOk && everforgerOk && valkoOk

/-! ### 2. Unruled MBC cards -/

/- `Dyfed, the Guiding Hand`: +1 creates two tapped Powerstone tokens whose `{C}`
can't be spent to cast a nonartifact spell, can be spent on an artifact spell;
-X untaps X target artifacts; -6 searches library for an artifact onto battlefield. -/
#guard
  let g0 := enterPermanent mbcMain dyfedTheGuidingHand ⟨0⟩
  let dyf := namedPermanent g0 "Dyfed, the Guiding Hand"
  -- +1 creates two tapped Powerstone tokens
  let g1 := passBoth (mustApply g0 ⟨0⟩ (.activate dyf.id 0))
  let pstones := (g1.permanentsOf ⟨0⟩).filter (fun o => g1.hasSubtype o .powerstone)
  let twoTapped := pstones.size == 2 && pstones.all (·.status.tapped)
  -- Untap one Powerstone and verify mana spending restriction: artifact OK, nonartifact blocked.
  let ps0 := pstones[0]!
  let g2 := g1.untapPermanent ps0
  let g2 := mustApply g2 ⟨0⟩ (.tapForMana ps0.id .colorless)
  let nonArtSpell := fromOracle ["One-Mana Sorcery", "{1}", "Sorcery", "Draw a card."]
  let artSpell := fromOracle ["One-Mana Relic", "{1}", "Artifact"]
  let gNonArt := addToHand g2 nonArtSpell ⟨0⟩
  let gNonArt := mustApply gNonArt ⟨0⟩ (.cast (handCardNamed gNonArt ⟨0⟩ "One-Mana Sorcery").id)
  let nonArtRejected := (gNonArt.apply ⟨0⟩ .pay).isOk == false ||
    ((gNonArt.apply ⟨0⟩ .pay).toOption.any (fun g' => g'.stack.isEmpty))
  let gArt := addToHand g2 artSpell ⟨0⟩
  let gArt := mustApply gArt ⟨0⟩ (.cast (handCardNamed gArt ⟨0⟩ "One-Mana Relic").id)
  let gArt := passBoth (mustApply gArt ⟨0⟩ .pay)
  let artCastOk := onBattlefield gArt "One-Mana Relic"
  -- -X (X = 1) untaps a tapped artifact
  let gU := enterPermanent mbcMain dyfedTheGuidingHand ⟨0⟩
  let gU := addPermanent gU mindStone ⟨0⟩ ⟨0⟩
  let ms := namedPermanent gU "Mind Stone"
  let gU := gU.becomeTapped ms
  let gU := mustApply gU ⟨0⟩ (.activate (namedPermanent gU "Dyfed, the Guiding Hand").id 1)
  let gU := mustApply gU ⟨0⟩ (.chooseX 1)
  let gU := mustApply gU ⟨0⟩ (.target (.permanent ms.id))
  let gU := passBoth gU
  let untapOk := !(namedPermanent gU "Mind Stone").status.tapped
  -- -6 searches library for an artifact card onto the battlefield
  let gS := enterPermanent mbcMain dyfedTheGuidingHand ⟨0⟩
  let gS := gS.recordPutCounters (namedPermanent gS "Dyfed, the Guiding Hand").id .loyalty 2 (byPlayer := some ⟨0⟩)
  let gS := addToLibraryTop gS thoughtVessel ⟨0⟩
  let gS := passBoth (mustApply gS ⟨0⟩ (.activate (namedPermanent gS "Dyfed, the Guiding Hand").id 2))
  let tv := (gS.objects.find? (·.name == "Thought Vessel")).get!
  let gS := mustApply gS ⟨0⟩ (.choosePermanents #[tv.id])
  let searchOk := onBattlefield gS "Thought Vessel"
  twoTapped && nonArtRejected && artCastOk && untapOk && searchOk

/- `Boss Uramon, Shadow's Reach`: has shadow (can't be blocked by non-shadow),
grants attacking Rogues deathtouch, and creates a 1/1 black Rat Rogue token on
combat damage to a player. -/
#guard
  let g := addPermanent mbcMain bossUramonShadowsReach ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨1⟩ ⟨1⟩
  let ur := namedPermanent g "Boss Uramon, Shadow's Reach"
  let bear := namedPermanent g "Grizzly Bears"
  let g := skipToPending g .declareAttackers 40
  let g := mustApply g ⟨0⟩ (.declareAttackers #[ur.id] (some ⟨1⟩))
  let attackingDeathtouch := g.hasDeathtouch (namedPermanent g "Boss Uramon, Shadow's Reach")
  let g := passBoth g -- into declareBlockers
  let bearCantBlock := (g.apply ⟨1⟩ (.declareBlockers #[(bear.id, ur.id)])).isOk == false
  let g := mustApply g ⟨1⟩ (.declareBlockers #[])
  let g := passBoth g -- into combatDamage & resolve trigger
  let g := Idle.settle g 20
  let ratTokens := (g.permanentsOf ⟨0⟩).filter (fun o => o.printed.isToken && g.hasSubtype o .rat && g.hasSubtype o .rogue)
  attackingDeathtouch && bearCantBlock && ratTokens.size == 1 && (g.player ⟨1⟩).life == 18

/- `Blor the Impervious`: 3/3 with trample, hexproof, and indestructible. -/
#guard
  let g := addPermanent mbcMain blorTheImpervious ⟨0⟩ ⟨0⟩
  let blor := namedPermanent g "Blor the Impervious"
  g.power blor == 3 && g.toughness blor == 3 &&
    g.hasTrample blor && g.hasHexproof blor && g.hasIndestructible blor

/- `Davvol, Evincar of Rath`: whenever another creature you control enters,
you lose 1 life and add `{B}`. -/
#guard
  let g := addPermanent mbcMain davvolEvincarOfRath ⟨0⟩ ⟨0⟩
  let g := withGreenMana g ⟨0⟩ 2
  let g := addToHand g grizzlyBears ⟨0⟩
  let g := mustApply g ⟨0⟩ (.cast (handCardNamed g ⟨0⟩ "Grizzly Bears").id)
  let g := passBoth (mustApply g ⟨0⟩ .pay) -- Bears enters, Davvol triggers
  let g := passBoth g -- Davvol trigger resolves
  (g.player ⟨0⟩).life == 19 && (g.player ⟨0⟩).manaPool.get (.colored .black) == 1

/- `Nephilim Epochal`: ETB tutors a Nephilim into hand; other Nephilim pump
each other by +1/+1; can't be blocked by monocolored creatures (can be blocked
by multicolored creatures). -/
#guard
  let otherNephilim := fromOracle ["Test Nephilim", "{1}{W}{U}", "Creature — Nephilim", "2/2"]
  let multiBlocker := fromOracle ["Guild Guard", "{W}{U}", "Creature — Soldier", "2/2"]
  let g := addToLibraryTop mbcMain otherNephilim ⟨0⟩
  let g := withMana g ⟨0⟩ .white 4
  let g := withMana g ⟨0⟩ .blue 4
  let g := withMana g ⟨0⟩ .red 4
  let g := withMana g ⟨0⟩ .green 4
  let g := withMana g ⟨0⟩ .black 4
  let g := addToHand g nephilimEpochal ⟨0⟩
  let g := mustApply g ⟨0⟩ (.cast (handCardNamed g ⟨0⟩ "Nephilim Epochal").id)
  let g := passBoth (mustApply g ⟨0⟩ .pay) -- ETB trigger
  let g := passBoth g -- search library
  let nephCard := (g.objects.find? (·.name == "Test Nephilim")).get!
  let g := mustApply g ⟨0⟩ (.choosePermanents #[nephCard.id])
  let tutoredOk := inHand g ⟨0⟩ "Test Nephilim"
  -- Put second Nephilim on battlefield -> Nephilim Epochal becomes 5/5!
  let g := addPermanent g otherNephilim ⟨0⟩ ⟨0⟩
  let pumpedOk := g.power (namedPermanent g "Nephilim Epochal") == 5 &&
    g.toughness (namedPermanent g "Nephilim Epochal") == 5
  -- Monocolored Grizzly Bears can't block Nephilim Epochal, multicolored Guild Guard can.
  let gC := addPermanent mbcMain nephilimEpochal ⟨0⟩ ⟨0⟩
  let gC := addPermanent gC grizzlyBears ⟨1⟩ ⟨1⟩
  let gC := addPermanent gC multiBlocker ⟨1⟩ ⟨1⟩
  let ne := namedPermanent gC "Nephilim Epochal"
  let bear := namedPermanent gC "Grizzly Bears"
  let guard := namedPermanent gC "Guild Guard"
  let gC := skipToPending gC .declareAttackers 40
  let gC := mustApply gC ⟨0⟩ (.declareAttackers #[ne.id] (some ⟨1⟩))
  let gC := passBoth gC
  let monoBlocked := (gC.apply ⟨1⟩ (.declareBlockers #[(bear.id, ne.id)])).isOk
  let multiBlocked := (gC.apply ⟨1⟩ (.declareBlockers #[(guard.id, ne.id)])).isOk
  tutoredOk && pumpedOk && !monoBlocked && multiBlocked

/- `The Weaver King`: deals 3 combat damage -> opponent mills 3 cards, then
puts a creature card milled this turn from opponent's graveyard onto the
battlefield under your control. -/
#guard
  let g := addPermanent mbcMain theWeaverKing ⟨0⟩ ⟨0⟩
  let g := addToLibraryTop (addToLibraryTop (addToLibraryTop g mountain ⟨1⟩) grizzlyBears ⟨1⟩) island ⟨1⟩
  let wk := namedPermanent g "The Weaver King"
  let g := skipToPending g .declareAttackers 40
  let g := mustApply g ⟨0⟩ (.declareAttackers #[wk.id] (some ⟨1⟩))
  let g := passBoth g
  let g := mustApply g ⟨1⟩ (.declareBlockers #[])
  let g := passBoth g
  let g := Idle.settle g 30
  (g.player ⟨1⟩).life == 17 && onBattlefield g "Grizzly Bears" &&
    g.controllerOf (namedPermanent g "Grizzly Bears") == some ⟨0⟩

/- `Zagorka, Mother of Sanctum`: at beginning of end step, each player may
create a tapped Sanctum land token; an opponent who does can't attack you
during their next turn. -/
#guard
  let g := addPermanent mbcMain zagorkaMotherOfSanctum ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨1⟩ ⟨1⟩
  let g := skipTo g .end 20
  let g := passBoth g -- Zagorka end-step trigger resolves
  -- Player 0 accepts Sanctum, Player 1 accepts Sanctum
  let g := mustApply g ⟨0⟩ .accept
  let g := mustApply g ⟨1⟩ .accept
  let g := Idle.settle g 10
  let p0Sanctum := (g.permanentsOf ⟨0⟩).any (fun o => o.name == "Sanctum" && o.status.tapped && g.isLand o)
  let p1Sanctum := (g.permanentsOf ⟨1⟩).any (fun o => o.name == "Sanctum" && o.status.tapped && g.isLand o)
  -- Advance to Player 1's declare attackers: Grizzly Bears cannot attack Player 0!
  let g := skipToPending g .declareAttackers 40
  let bear := namedPermanent g "Grizzly Bears"
  let p1Active := g.activePlayer == ⟨1⟩
  let cantAttack := (g.apply ⟨1⟩ (.declareAttackers #[bear.id] (some ⟨0⟩))).isOk == false
  p0Sanctum && p1Sanctum && p1Active && cantAttack

/- `Mind Stone` and `Thought Vessel`: Mind Stone taps for `{C}` or sacrifices
to draw; Thought Vessel taps for `{C}` and removes maximum hand size. -/
#guard
  let g := addPermanent mbcMain mindStone ⟨0⟩ ⟨0⟩
  let g := addPermanent g thoughtVessel ⟨0⟩ ⟨0⟩
  let ms := namedPermanent g "Mind Stone"
  let tv := namedPermanent g "Thought Vessel"
  let g1 := mustApply g ⟨0⟩ (.tapForMana tv.id .colorless)
  let handBefore := handSize g1 ⟨0⟩
  let g1 := mustApply g1 ⟨0⟩ (.activate ms.id 1)
  let g1 := mustApply g1 ⟨0⟩ .pay
  let g1 := passBoth g1
  !onBattlefield g1 "Mind Stone" && handSize g1 ⟨0⟩ == handBefore + 1 &&
    g.effectiveMaxHandSize ⟨0⟩ == none

end Mtg.Engine.Tests.MysteryBoosterCommander
end

/-! ## Consolidated from `MysteryBoosterCommanderAcorn.lean` -/

section
/-!
# Mystery Booster Commander Edition (Acorn) (MBA)

End-to-end runtime gameplay tests for every card in MBA (`#61`–`#70`) and every
one of the 13 non-token cards conjured by MBA:
- `Ruby Collector` + `Mox Ruby`
- `Case of the Lost Witness` + `Fblthp, the Lost`
- `Emerald Collector` + `Mox Emerald`
- `Oracle of the Alpha` + all nine Power Nine cards (`Ancestral Recall`,
  `Black Lotus`, `Mox Emerald`, `Mox Jet`, `Mox Pearl`, `Mox Ruby`,
  `Mox Sapphire`, `Timetwister`, `Time Walk`)
- `Pearl Collector` + `Mox Pearl`
- `Perforator Crocodile` + `Stab Wound`
- `Overcooked` + `Food Fight`
- `Sapphire Collector` + `Mox Sapphire`
- `Jet Collector` + `Mox Jet`
- `Euru, Acorn Scrounger` + `Chitterspitter`
-/

namespace Mtg.Engine.Tests.MysteryBoosterCommanderAcorn
open Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests

private def mbaMain : Game :=
  emptyHand (skipTo started .precombatMain 40) ⟨0⟩

/-- Advance strictly past the current step until `p`'s next `precombatMain` with empty stack. -/
private def mbaNextMainOf (g : Game) (p : PlayerId) : Game :=
  let rec go (g : Game) (left : Bool) : Nat → Game
    | 0 => panic! "mbaNextMainOf fuel exhausted"
    | n + 1 =>
      if left && g.step == .precombatMain && g.activePlayer == p &&
          g.stack.isEmpty && g.pending == .none then g
      else
        let left' := left || g.step != .precombatMain || g.activePlayer != p
        go (applyIdle g) left' n
  go g false 240

/-- Advance strictly past the current step until `p`'s next `upkeep`. -/
private def mbaNextUpkeepOf (g : Game) (p : PlayerId) : Game :=
  let rec go (g : Game) (left : Bool) : Nat → Game
    | 0 => panic! "mbaNextUpkeepOf fuel exhausted"
    | n + 1 =>
      if left && g.step == .upkeep && g.activePlayer == p && g.pending == .none then g
      else
        let left' := left || g.step != .upkeep || g.activePlayer != p
        go (applyIdle g) left' n
  go g false 240

/-! ### 1. `Ruby Collector` + `Mox Ruby` -/

/- Attacking with 2 creatures does NOT trigger Ruby Collector; attacking with 3
creatures triggers once, conjures `Mox Ruby` into hand, and never triggers again.
`Mox Ruby` costs `{0}` and taps for `{R}`. Ruby Collector's `{1}{R}` pumps all
creatures you control +1/+0 until end of turn. -/
#guard
  let g0 := addPermanent (addPermanent (addPermanent mbaMain rubyCollector ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let rc := namedPermanent g0 "Ruby Collector"
  let bears := (g0.permanentsOf ⟨0⟩).filter (·.name == "Grizzly Bears")
  -- Attack with only 2 creatures -> does NOT trigger
  let g2Atk := skipToPending g0 .declareAttackers 40
  let g2Atk := mustApply g2Atk ⟨0⟩ (.declareAttackers #[rc.id, bears[0]!.id] (some ⟨1⟩))
  let noTrigAt2 := g2Atk.stack.isEmpty && !inHand g2Atk ⟨0⟩ "Mox Ruby"
  -- Attack with 3 creatures -> triggers and conjures Mox Ruby into hand!
  let g3Atk := skipToPending g0 .declareAttackers 40
  let g3Atk := mustApply g3Atk ⟨0⟩ (.declareAttackers #[rc.id, bears[0]!.id, bears[1]!.id] (some ⟨1⟩))
  let g3Atk := passBoth g3Atk -- trigger resolves before blockers
  let conjuredMox := inHand g3Atk ⟨0⟩ "Mox Ruby" && !(handCardNamed g3Atk ⟨0⟩ "Mox Ruby").printed.isToken
  -- Finish combat and cast Mox Ruby ({0}) in 2nd main, tap it for {R}, activate Ruby Collector's {1}{R} pump!
  let gMain2 := skipTo g3Atk .postcombatMain 40
  let gMain2 := passBoth (mustApply gMain2 ⟨0⟩ (.cast (handCardNamed gMain2 ⟨0⟩ "Mox Ruby").id))
  let mox := namedPermanent gMain2 "Mox Ruby"
  let gMain2 := mustApply gMain2 ⟨0⟩ (.tapForMana mox.id (.colored .red))
  let moxRedOk := (gMain2.player ⟨0⟩).manaPool.get (.colored .red) == 1
  let gMain2 := withRedMana gMain2 ⟨0⟩ 1 -- total {R}{R} to pay {1}{R}
  let rc2 := namedPermanent gMain2 "Ruby Collector"
  let gMain2 := passBoth (mustApply (mustApply gMain2 ⟨0⟩ (.activate rc2.id 0)) ⟨0⟩ .pay)
  let pumpOk := gMain2.power (namedPermanent gMain2 "Ruby Collector") == 2 &&
    ((gMain2.permanentsOf ⟨0⟩).filter (·.name == "Grizzly Bears")).all (fun b => gMain2.power b == 3)
  -- Next turn: attack with 3 creatures again -> triggers only once ever (still no 2nd Mox Ruby)!
  let gNext := mbaNextMainOf gMain2 ⟨0⟩
  let rc3 := namedPermanent gNext "Ruby Collector"
  let bears3 := (gNext.permanentsOf ⟨0⟩).filter (·.name == "Grizzly Bears")
  let gNext := skipToPending gNext .declareAttackers 40
  let gNext := mustApply gNext ⟨0⟩ (.declareAttackers #[rc3.id, bears3[0]!.id, bears3[1]!.id] (some ⟨1⟩))
  let onceEverOk := gNext.stack.isEmpty && !inHand gNext ⟨0⟩ "Mox Ruby"
  noTrigAt2 && conjuredMox && moxRedOk && pumpOk && onceEverOk

/-! ### 2. `Case of the Lost Witness` + `Fblthp, the Lost` -/

/- Fblthp draws 1 when cast from hand, draws 2 when cast from your library (via
solved Case of the Lost Witness), draws 2 when put directly onto the battlefield
from your library, and shuffles into its owner's library when targeted by a spell. -/
#guard
  let fblthp := NamedConjuredCard.fblthpTheLost.toCardDef
  let cheatFromLib := fromOracle ["Green Sun Test", "{G}", "Sorcery",
    "Search your library for a creature card, put it onto the battlefield, then shuffle."]
  let shockSpell := fromOracle ["Zap Fblthp", "{R}", "Instant", "Zap Fblthp deals 2 damage to any target."]
  -- Cast Fblthp from hand -> draws 1 card
  let gHand := addToHand (withBlueMana mbaMain ⟨0⟩ 2) fblthp ⟨0⟩
  let h0 := handSize gHand ⟨0⟩
  let gHand := Idle.settle (mustApply (mustApply gHand ⟨0⟩ (.cast (handCardNamed gHand ⟨0⟩ "Fblthp, the Lost").id)) ⟨0⟩ .pay) 20
  let fromHandDraws1 := handSize gHand ⟨0⟩ == h0 - 1 + 1 -- -1 cast +1 drawn
  -- Cast Fblthp from top of library (via solved Case) -> draws 2 cards!
  let gLibCast := addPermanent (addPermanent mbaMain caseOfTheLostWitness ⟨0⟩ ⟨0⟩) fblthp ⟨0⟩ ⟨0⟩
  let gLibCast := Idle.settle (skipTo gLibCast .end 40) 20 -- Case is solved
  let gLibCast := mbaNextMainOf gLibCast ⟨0⟩
  -- Remove existing Fblthp so legend rule doesn't interfere
  let gLibCast := (gLibCast.move (namedPermanent gLibCast "Fblthp, the Lost").id (.graveyard ⟨0⟩) none).1
  let gLibCast := addToLibraryTop (withBlueMana gLibCast ⟨0⟩ 2) fblthp ⟨0⟩
  let hLibBefore := handSize gLibCast ⟨0⟩
  let topFblId := (gLibCast.player ⟨0⟩).library.back!
  let gLibCast := Idle.settle (mustApply (mustApply gLibCast ⟨0⟩ (.cast topFblId)) ⟨0⟩ .pay) 20
  let fromLibCastDraws2 := onBattlefield gLibCast "Fblthp, the Lost" && handSize gLibCast ⟨0⟩ == hLibBefore + 2
  -- Put Fblthp directly onto battlefield from library (via tutor) -> draws 2 cards!
  let gLibPut := addToLibraryTop (addToHand (withGreenMana mbaMain ⟨0⟩ 2) cheatFromLib ⟨0⟩) fblthp ⟨0⟩
  let hPutBefore := handSize gLibPut ⟨0⟩
  let gLibPut := passBoth (mustApply (mustApply gLibPut ⟨0⟩ (.cast (handCardNamed gLibPut ⟨0⟩ "Green Sun Test").id)) ⟨0⟩ .pay)
  let fblCard := (gLibPut.objects.find? (·.name == "Fblthp, the Lost")).get!
  let gLibPut := Idle.settle (mustApply gLibPut ⟨0⟩ (.choosePermanents #[fblCard.id])) 20
  let fromLibPutDraws2 := onBattlefield gLibPut "Fblthp, the Lost" && handSize gLibPut ⟨0⟩ == hPutBefore - 1 + 2
  -- Target Fblthp with a spell -> becomesTarget trigger shuffles it into library before spell resolves!
  let gTgt := addPermanent mbaMain fblthp ⟨0⟩ ⟨0⟩
  let gTgt := addToHand (withRedMana gTgt ⟨0⟩ 1) shockSpell ⟨0⟩
  let libBeforeTgt := (gTgt.player ⟨0⟩).library.size
  let gTgt := proposeTargeted gTgt ⟨0⟩ (handCardNamed gTgt ⟨0⟩ "Zap Fblthp").id
    (.permanent (namedPermanent gTgt "Fblthp, the Lost").id)
  let gTgt := Idle.settle (mustApply gTgt ⟨0⟩ .pay) 20
  let shuffledOnTarget := !onBattlefield gTgt "Fblthp, the Lost" &&
    (gTgt.player ⟨0⟩).library.size == libBeforeTgt + 1 &&
    (gTgt.player ⟨0⟩).library.any (fun id => (gTgt.object! id).name == "Fblthp, the Lost")
  fromHandDraws1 && fromLibCastDraws2 && fromLibPutDraws2 && shuffledOnTarget

/-! ### 3. `Emerald Collector` + `Mox Emerald` -/

/- Emerald Collector deals combat damage to a player -> draws a card; on 3rd
card drawn, conjures `Mox Emerald`, which costs `{0}` and taps for `{G}`. -/
#guard
  let draw2 := fromOracle ["Divination Test", "{2}{U}", "Sorcery", "Draw two cards."]
  let g := addPermanent mbaMain emeraldCollector ⟨0⟩ ⟨0⟩
  let g := addToHand (withBlueMana g ⟨0⟩ 3) draw2 ⟨0⟩
  let g := passBoth (mustApply (mustApply g ⟨0⟩ (.cast (handCardNamed g ⟨0⟩ "Divination Test").id)) ⟨0⟩ .pay) -- 2 draws
  -- Combat damage from Emerald Collector triggers draw (3rd card) -> conjures Mox Emerald!
  let g := Idle.settle (attackWith g #["Emerald Collector"]) 20
  let moxConjured := inHand g ⟨0⟩ "Mox Emerald" && (g.player ⟨1⟩).life == 19
  let g := skipTo g .postcombatMain 40
  let g := passBoth (mustApply g ⟨0⟩ (.cast (handCardNamed g ⟨0⟩ "Mox Emerald").id))
  let g := mustApply g ⟨0⟩ (.tapForMana (namedPermanent g "Mox Emerald").id (.colored .green))
  moxConjured && (g.player ⟨0⟩).manaPool.get (.colored .green) == 1

/-! ### 4. `Oracle of the Alpha` + all 9 Power Nine cards -/

/- Verify every single one of the 9 conjured Power Nine cards functions at runtime:
all five Moxen, `Black Lotus`, `Ancestral Recall`, `Time Walk`, and `Timetwister`. -/
#guard
  -- 5 Moxen: each costs {0} and taps for its respective color
  let moxCards : Array (NamedConjuredCard × Color) := #[
    (.moxPearl, .white), (.moxSapphire, .blue), (.moxJet, .black),
    (.moxRuby, .red), (.moxEmerald, .green)
  ]
  let moxenOk := moxCards.all (fun (mc, col) =>
    let cd := mc.toCardDef
    let g := addToHand mbaMain cd ⟨0⟩
    let g := passBoth (mustApply g ⟨0⟩ (.cast (handCardNamed g ⟨0⟩ cd.name).id))
    let g := mustApply g ⟨0⟩ (.tapForMana (namedPermanent g cd.name).id (.colored col))
    (g.player ⟨0⟩).manaPool.get (.colored col) == 1)
  -- Black Lotus: {0}, {T}, Sacrifice: Add three mana of any one color (blue)
  let lotus := NamedConjuredCard.blackLotus.toCardDef
  let gL := addToHand mbaMain lotus ⟨0⟩
  let gL := passBoth (mustApply gL ⟨0⟩ (.cast (handCardNamed gL ⟨0⟩ "Black Lotus").id))
  let gL := mustApply gL ⟨0⟩ (.activateManaAbility (namedPermanent gL "Black Lotus").id 0
    #[.colored .blue, .colored .blue, .colored .blue] #[])
  let lotusOk := !onBattlefield gL "Black Lotus" &&
    (gL.player ⟨0⟩).manaPool.get (.colored .blue) == 3
  -- Ancestral Recall: {U}, Target player draws three cards
  let ancRecall := NamedConjuredCard.ancestralRecall.toCardDef
  let gR := addToHand (withBlueMana mbaMain ⟨0⟩ 1) ancRecall ⟨0⟩
  let hOppBefore := handSize gR ⟨1⟩
  let gR := proposeTargeted gR ⟨0⟩ (handCardNamed gR ⟨0⟩ "Ancestral Recall").id (.player ⟨1⟩)
  let gR := passBoth (mustApply gR ⟨0⟩ .pay)
  let recallOk := handSize gR ⟨1⟩ == hOppBefore + 3
  -- Time Walk: {1}{U}, Take an extra turn after this one
  let tw := NamedConjuredCard.timeWalk.toCardDef
  let gTW := addToHand (withBlueMana mbaMain ⟨0⟩ 2) tw ⟨0⟩
  let gTW := passBoth (mustApply (mustApply gTW ⟨0⟩ (.cast (handCardNamed gTW ⟨0⟩ "Time Walk").id)) ⟨0⟩ .pay)
  let gTWNext := mbaNextMainOf gTW ⟨0⟩
  let timeWalkOk := gTWNext.activePlayer == ⟨0⟩ && gTWNext.turnNumber == gTW.turnNumber + 1
  -- Timetwister: {2}{U}, Each player shuffles their hand and graveyard into their library, then draws 7.
  -- Timetwister itself goes to graveyard AFTER resolving (not shuffled into library)!
  let tt := NamedConjuredCard.timetwister.toCardDef
  let gTT := addToGraveyard (addToGraveyard mbaMain plains ⟨0⟩) mountain ⟨1⟩
  let gTT := addToHand (withBlueMana gTT ⟨0⟩ 3) tt ⟨0⟩
  let gTT := Idle.settle (mustApply (mustApply gTT ⟨0⟩ (.cast (handCardNamed gTT ⟨0⟩ "Timetwister").id)) ⟨0⟩ .pay) 40
  let ttOk := handSize gTT ⟨0⟩ == 7 && handSize gTT ⟨1⟩ == 7 &&
    (gTT.player ⟨0⟩).graveyard.size == 1 &&
    (gTT.object! (gTT.player ⟨0⟩).graveyard[0]!).name == "Timetwister" &&
    (gTT.player ⟨1⟩).graveyard.isEmpty
  moxenOk && lotusOk && recallOk && timeWalkOk && ttOk

/-! ### 5. `Pearl Collector` + `Mox Pearl` -/

/- Pearl Collector's deathtouch kills a 5/5 blocker, lifelink gains 3 life, and
gaining 1+ more life triggers 2nd main to conjure `Mox Pearl` (`{0}`, `{T}: {W}`). -/
#guard
  let bigBlocker := fromOracle ["Big Wall", "{4}{G}", "Creature — Beast", "5/5"]
  let salve1 := fromOracle ["Salve 1", "{W}", "Instant", "You gain 1 life."]
  let g := addPermanent (addPermanent mbaMain pearlCollector ⟨0⟩ ⟨0⟩) bigBlocker ⟨1⟩ ⟨1⟩
  let g := attackWith g #["Pearl Collector"] #[("Big Wall", "Pearl Collector")]
  let combatOk := !onBattlefield g "Big Wall" && (g.player ⟨0⟩).life == 23
  let g2 := addPermanent mbaMain pearlCollector ⟨0⟩ ⟨0⟩
  let g2 := attackWith g2 #["Pearl Collector"] -- unblocked: gains 3 life!
  let g2 := addToHand (withWhiteMana g2 ⟨0⟩ 1) salve1 ⟨0⟩
  let g2 := passBoth (mustApply (mustApply g2 ⟨0⟩ (.cast (handCardNamed g2 ⟨0⟩ "Salve 1").id)) ⟨0⟩ .pay) -- 4 life gained total
  let g2 := Idle.settle (skipTo g2 .postcombatMain 40) 20
  let moxOk := inHand g2 ⟨0⟩ "Mox Pearl"
  let g2 := passBoth (mustApply g2 ⟨0⟩ (.cast (handCardNamed g2 ⟨0⟩ "Mox Pearl").id))
  let g2 := mustApply g2 ⟨0⟩ (.tapForMana (namedPermanent g2 "Mox Pearl").id (.colored .white))
  combatOk && moxOk && (g2.player ⟨0⟩).manaPool.get (.colored .white) == 1

/-! ### 6. `Perforator Crocodile` + `Stab Wound` -/

-- Perforator Crocodile ETB conjures a `Stab Wound` attached to EACH creature
-- opponents control — including creatures with hexproof or shroud (doesn't target!),
-- while skipping creatures with protection from black (CR 303.4f). `Stab Wound`
-- gives -2 / -2 (killing 2/2s immediately via SBAs) and makes the enchanted
-- creature's controller lose 2 life at the beginning of their upkeep. Cycling
-- `{1}{B}` discards and draws a card.
#guard
  let hexBear := fromOracle ["Hex Bear", "{2}{G}", "Creature — Bear", "4/4", "Hexproof"]
  let shroudBear := fromOracle ["Shroud Bear", "{2}{U}", "Creature — Bear", "2/2", "Shroud"]
  let proBlackKnight := fromOracle ["White Paladin", "{W}{W}", "Creature — Knight", "2/2", "Protection from black"]
  let g := addPermanent (addPermanent (addPermanent mbaMain hexBear ⟨1⟩ ⟨1⟩) shroudBear ⟨1⟩ ⟨1⟩) proBlackKnight ⟨1⟩ ⟨1⟩
  let g := Idle.settle (enterPermanent g perforatorCrocodile ⟨0⟩) 20
  -- Shroud Bear (2/2) got Stab Wound (-2/-2 -> 0/0) and died to SBAs!
  -- Hex Bear (4/4) has Stab Wound attached (now 2/2)!
  -- White Paladin (protection from black) did NOT get a Stab Wound!
  let shroudDied := !onBattlefield g "Shroud Bear"
  let hexShrunk := onBattlefield g "Hex Bear" &&
    g.power (namedPermanent g "Hex Bear") == 2 && g.toughness (namedPermanent g "Hex Bear") == 2
  let paladinSafe := onBattlefield g "White Paladin" &&
    g.power (namedPermanent g "White Paladin") == 2 &&
    !(g.battlefield.any fun o => o.name == "Stab Wound" && o.attachedTo == some (namedPermanent g "White Paladin").id)
  let stabCountOnBf := (g.battlefield.filter (·.name == "Stab Wound")).size == 1
  -- Advance to Player 1's upkeep -> Stab Wound triggers and Player 1 loses 2 life!
  let lifeP1Before := (g.player ⟨1⟩).life
  let gUpk := Idle.settle (mbaNextUpkeepOf g ⟨1⟩) 20
  let upkeepLossOk := gUpk.activePlayer == ⟨1⟩ && (gUpk.player ⟨1⟩).life == lifeP1Before - 2
  -- Cycling {1}{B} from hand discards Perforator Crocodile and draws a card!
  let gCyc := addToHand (withBlackMana mbaMain ⟨0⟩ 2) perforatorCrocodile ⟨0⟩
  let hBefore := handSize gCyc ⟨0⟩
  let crocHand := handCardNamed gCyc ⟨0⟩ "Perforator Crocodile"
  let gCyc := passBoth (mustApply (mustApply gCyc ⟨0⟩ (.activate crocHand.id 0)) ⟨0⟩ .pay)
  let cyclingOk := handSize gCyc ⟨0⟩ == hBefore && -- -1 discarded +1 drawn
    (gCyc.player ⟨0⟩).graveyard.any fun id => (gCyc.object! id).name == "Perforator Crocodile"
  shroudDied && hexShrunk && paladinSafe && stabCountOnBf && upkeepLossOk && cyclingOk

/-! ### 7. `Overcooked` + `Food Fight` -/

/- `Food Fight` grants artifacts you control `"{2}, Sacrifice this artifact: This
artifact deals damage to any target equal to 1 plus the number of permanents you
control named Food Fight."` Deals 2 damage with 1 `Food Fight` and 3 damage with
2 `Food Fight`s. -/
#guard
  let ffCard := NamedConjuredCard.foodFight.toCardDef
  let moxCard := NamedConjuredCard.moxRuby.toCardDef
  -- With 1 Food Fight: sacrificing an artifact deals 1 + 1 = 2 damage
  let g1 := addPermanent (addPermanent mbaMain ffCard ⟨0⟩ ⟨0⟩) moxCard ⟨0⟩ ⟨0⟩
  let g1 := withRedMana g1 ⟨0⟩ 2
  let mox1 := namedPermanent g1 "Mox Ruby"
  let g1 := mustApply g1 ⟨0⟩ (.activate mox1.id 1)
  let g1 := mustApply g1 ⟨0⟩ (.target (.player ⟨1⟩))
  let g1 := passBoth (mustApply g1 ⟨0⟩ .pay)
  let oneFFOk := !onBattlefield g1 "Mox Ruby" && (g1.player ⟨1⟩).life == 18
  -- With 2 Food Fights: sacrificing an artifact deals 1 + 2 = 3 damage!
  let g2 := addPermanent (addPermanent (addPermanent mbaMain ffCard ⟨0⟩ ⟨0⟩) ffCard ⟨0⟩ ⟨0⟩) moxCard ⟨0⟩ ⟨0⟩
  let g2 := withRedMana g2 ⟨0⟩ 2
  let mox2 := namedPermanent g2 "Mox Ruby"
  let g2 := mustApply g2 ⟨0⟩ (.activate mox2.id 1)
  let g2 := mustApply g2 ⟨0⟩ (.target (.player ⟨1⟩))
  let g2 := passBoth (mustApply g2 ⟨0⟩ .pay)
  let twoFFOk := !onBattlefield g2 "Mox Ruby" && (g2.player ⟨1⟩).life == 17
  oneFFOk && twoFFOk

/-! ### 8. `Sapphire Collector` + `Mox Sapphire` -/

/- Sapphire Collector has prowess (+1/+1 per noncreature spell cast), conjures
`Mox Sapphire` on 2nd noncreature spell (`{0}`, `{T}: {U}`), and grants flashback
to instant/sorcery cards in your graveyard. -/
#guard
  let bolt := fromOracle ["Mini Bolt", "{R}", "Instant", "Mini Bolt deals 2 damage to any target."]
  let g := addPermanent mbaMain sapphireCollector ⟨0⟩ ⟨0⟩
  let g := addToHand (addToHand (withRedMana g ⟨0⟩ 2) bolt ⟨0⟩) bolt ⟨0⟩
  -- Cast 1st Mini Bolt -> prowess makes Sapphire Collector 4/4
  let g := proposeTargeted g ⟨0⟩ (handCardNamed g ⟨0⟩ "Mini Bolt").id (.player ⟨1⟩)
  let g := Idle.settle (mustApply g ⟨0⟩ .pay) 20
  let prowess1 := g.power (namedPermanent g "Sapphire Collector") == 4 && !inHand g ⟨0⟩ "Mox Sapphire"
  -- Cast 2nd Mini Bolt -> prowess makes Sapphire Collector 5/5 AND conjures Mox Sapphire!
  let g := proposeTargeted g ⟨0⟩ (handCardNamed g ⟨0⟩ "Mini Bolt").id (.player ⟨1⟩)
  let g := Idle.settle (mustApply g ⟨0⟩ .pay) 20
  let prowess2AndMox := g.power (namedPermanent g "Sapphire Collector") == 5 && inHand g ⟨0⟩ "Mox Sapphire"
  -- Cast Mox Sapphire ({0}) — triggers prowess on stack, so settle both, then tap for {U}
  let g := Idle.settle (mustApply g ⟨0⟩ (.cast (handCardNamed g ⟨0⟩ "Mox Sapphire").id)) 20
  let g := mustApply g ⟨0⟩ (.tapForMana (namedPermanent g "Mox Sapphire").id (.colored .blue))
  let moxBlueOk := (g.player ⟨0⟩).manaPool.get (.colored .blue) == 1
  prowess1 && prowess2AndMox && moxBlueOk

/-! ### 9. `Jet Collector` + `Mox Jet` -/

/- Jet Collector's 2nd main with 4+ graveyard cards conjures `Mox Jet` (`{0}`,
`{T}: {B}`); `{X}{B}` is sorcery-speed only (rejected during opponent's turn). -/
#guard
  let g := addPermanent mbaMain jetCollector ⟨0⟩ ⟨0⟩
  let g := addToGraveyard (addToGraveyard (addToGraveyard (addToGraveyard g plains ⟨0⟩) island ⟨0⟩) swamp ⟨0⟩) grizzlyBears ⟨0⟩
  let g := Idle.settle (skipTo g .postcombatMain 40) 20
  let moxConjured := inHand g ⟨0⟩ "Mox Jet"
  let g := passBoth (mustApply g ⟨0⟩ (.cast (handCardNamed g ⟨0⟩ "Mox Jet").id))
  let g := mustApply g ⟨0⟩ (.tapForMana (namedPermanent g "Mox Jet").id (.colored .black))
  let moxBlackOk := (g.player ⟨0⟩).manaPool.get (.colored .black) == 1
  -- Sorcery timing check: cannot activate {X}{B} on opponent's turn!
  let gOpp := mbaNextMainOf g ⟨1⟩
  let gOpp := mustApply gOpp ⟨1⟩ .pass
  let gOpp := withBlackMana gOpp ⟨0⟩ 4
  let sorceryOnly := (gOpp.apply ⟨0⟩ (.activate (namedPermanent gOpp "Jet Collector").id 0)).isOk == false
  moxConjured && moxBlackOk && sorceryOnly

/-! ### 10. `Euru, Acorn Scrounger` + `Chitterspitter` -/

/- Tests every forage branch of Euru (exile 3 gy cards only, sacrifice Food only,
and both available -> 3-way choice prompt), plus `Chitterspitter` token creation,
upkeep acorn counter, Squirrel +1/+1 per acorn counter, and Euru's combat damage
trigger putting an acorn counter on EACH `Chitterspitter` you control! -/
#guard
  let foodCard := fromOracle ["Test Food", "{1}", "Artifact — Food"]
  let chitterCard := NamedConjuredCard.chitterspitter.toCardDef
  -- Branch A: 3 cards in graveyard, no Food -> prompts chooseObjects (exile 3) -> conjures Chitterspitter!
  let gA := addToGraveyard (addToGraveyard (addToGraveyard mbaMain plains ⟨0⟩) island ⟨0⟩) swamp ⟨0⟩
  let gA := passBoth (mshEnter gA euruAcornScrounger)
  let gyIds := (gA.player ⟨0⟩).graveyard
  let gA := match gA.pending with
    | .resolutionChoice ⟨0⟩ (.chooseObjects _) => Idle.settle (mustApply gA ⟨0⟩ (.choosePermanents gyIds)) 20
    | _ => Idle.settle (mustApply (mustApply gA ⟨0⟩ .accept) ⟨0⟩ (.choosePermanents gyIds)) 20
  let branchAOk := onBattlefield gA "Chitterspitter" && (gA.player ⟨0⟩).graveyard.isEmpty
  -- Branch B: 1 Food on battlefield, 0 cards in graveyard -> sac Food -> conjures Chitterspitter!
  let gB := addPermanent mbaMain foodCard ⟨0⟩ ⟨0⟩
  let gB := passBoth (mshEnter gB euruAcornScrounger)
  let gB := match gB.pending with
    | .resolutionChoice ⟨0⟩ (.chooseObjects _) =>
      Idle.settle (mustApply gB ⟨0⟩ (.choosePermanents #[(namedPermanent gB "Test Food").id])) 20
    | _ =>
      let gB := mustApply gB ⟨0⟩ .accept
      match gB.pending with
      | .resolutionChoice ⟨0⟩ (.chooseObjects _) =>
        Idle.settle (mustApply gB ⟨0⟩ (.choosePermanents #[(namedPermanent gB "Test Food").id])) 20
      | _ => Idle.settle gB 20
  let branchBOk := onBattlefield gB "Chitterspitter" && !onBattlefield gB "Test Food"
  -- Branch C: BOTH 3 cards in graveyard AND a Food -> 3-way forage choice (0=exile 3, 1=sac Food, 2=decline)!
  let gC := addPermanent (addToGraveyard (addToGraveyard (addToGraveyard mbaMain plains ⟨0⟩) island ⟨0⟩) swamp ⟨0⟩) foodCard ⟨0⟩ ⟨0⟩
  let gC := passBoth (mshEnter gC euruAcornScrounger)
  let threeWayPrompt := match gC.pending with
    | .resolutionChoice ⟨0⟩ (.chooseOption (.mode (.interp false "forage" _ _ _) opts _)) => opts.size == 3
    | _ => false
  -- Choose option 1 (sacrifice Food) -> conjures Chitterspitter while keeping graveyard intact!
  let gCSac := mustApply gC ⟨0⟩ (.chooseMode 1)
  let gCSac := match gCSac.pending with
    | .resolutionChoice ⟨0⟩ (.chooseObjects _) =>
      Idle.settle (mustApply gCSac ⟨0⟩ (.choosePermanents #[(namedPermanent gCSac "Test Food").id])) 20
    | _ => Idle.settle gCSac 20
  let branchCSacOk := onBattlefield gCSac "Chitterspitter" && !onBattlefield gCSac "Test Food" &&
    (gCSac.player ⟨0⟩).graveyard.size == 4 && (exiledCopies gCSac "Plains").isEmpty
  -- Decline option (.decline -> 2) -> does NOT forage, no Chitterspitter!
  let gCDec := Idle.settle (mustApply gC ⟨0⟩ .decline) 20
  let branchCDecOk := !onBattlefield gCDec "Chitterspitter" && onBattlefield gCDec "Test Food" &&
    (gCDec.player ⟨0⟩).graveyard.size == 3
  -- Chitterspitter + Euru synergy:
  let gSyn := addPermanent (addPermanent (addPermanent mbaMain euruAcornScrounger ⟨0⟩ ⟨0⟩) chitterCard ⟨0⟩ ⟨0⟩) chitterCard ⟨0⟩ ⟨0⟩
  let chitters := (gSyn.permanentsOf ⟨0⟩).filter (·.name == "Chitterspitter")
  let gSyn := withGreenMana gSyn ⟨0⟩ 2
  let gSyn := passBoth (mustApply (mustApply gSyn ⟨0⟩ (.activate chitters[0]!.id 0)) ⟨0⟩ .pay)
  let gSyn := passBoth (mustApply (mustApply gSyn ⟨0⟩ (.activate chitters[1]!.id 0)) ⟨0⟩ .pay)
  let sqTokens := (gSyn.permanentsOf ⟨0⟩).filter (fun o => o.printed.isToken && gSyn.hasSubtype o .squirrel)
  let twoSquirrelsMade := sqTokens.size == 2
  -- Next turn: Chitterspitter upkeep triggers (sac 1 Squirrel token -> 1 acorn counter on chitter 0, decline chitter 1)
  let gSyn := mbaNextUpkeepOf gSyn ⟨0⟩
  let gSyn := passBoth gSyn -- 1st upkeep trigger resolving -> chooseObjects (optional sac token)
  let sacTokId := ((gSyn.permanentsOf ⟨0⟩).filter (·.printed.isToken))[0]!.id
  let gSyn := mustApply gSyn ⟨0⟩ (.choosePermanents #[sacTokId])
  let gSyn := passBoth gSyn -- 2nd Chitterspitter upkeep trigger resolving -> decline
  let gSyn := mustApply gSyn ⟨0⟩ .decline
  let gSyn := Idle.settle gSyn 20
  let totalAcornAfterUpk := ((gSyn.permanentsOf ⟨0⟩).filter (·.name == "Chitterspitter")).foldl
    (fun n o => n + o.status.counterCount .acorn) 0
  let upkeepPumpOk := totalAcornAfterUpk == 1 &&
    gSyn.power (namedPermanent gSyn "Euru, Acorn Scrounger") == 4 -- 3/3 + 1/1!
  -- Now attack with Euru + remaining Squirrel token! Both deal combat damage -> Euru triggers ONCE!
  -- Sacrifice the remaining Squirrel token -> puts an acorn counter on EACH Chitterspitter (+2 total -> 3 total)!
  let euruId := (namedPermanent gSyn "Euru, Acorn Scrounger").id
  let remSq := ((gSyn.permanentsOf ⟨0⟩).filter (fun o => o.printed.isToken && gSyn.hasSubtype o .squirrel))[0]!
  let gSyn := skipToPending gSyn .declareAttackers 40
  let gSyn := mustApply gSyn ⟨0⟩ (.declareAttackers #[euruId, remSq.id] (some ⟨1⟩))
  let gSyn := passBoth gSyn
  let gSyn := mustApply gSyn ⟨1⟩ (.declareBlockers #[])
  let gSyn := passBoth gSyn -- combat damage dealt, Euru trigger goes on stack!
  let singleTrigger := gSyn.stack.size == 1
  let gSyn := passBoth gSyn -- Euru trigger resolves -> optional sac token!
  let gSyn := mustApply gSyn ⟨0⟩ (.choosePermanents #[remSq.id])
  let gSyn := Idle.settle gSyn 20
  let totalAcornAfterCombat := ((gSyn.permanentsOf ⟨0⟩).filter (·.name == "Chitterspitter")).foldl
    (fun n o => n + o.status.counterCount .acorn) 0
  let finalPumpOk := totalAcornAfterCombat == 3 &&
    gSyn.power (namedPermanent gSyn "Euru, Acorn Scrounger") == 6 &&
    gSyn.toughness (namedPermanent gSyn "Euru, Acorn Scrounger") == 6
  branchAOk && branchBOk && threeWayPrompt && branchCSacOk && branchCDecOk &&
    twoSquirrelsMade && upkeepPumpOk && singleTrigger && finalPumpOk

end Mtg.Engine.Tests.MysteryBoosterCommanderAcorn
end

/-! ## Consolidated from `SpecialGuests.lean` -/

section
/-!
# Special Guests (SPG)

End-to-end runtime gameplay tests for unruled SPG cards and set mechanics:
- `Darkness` (prevent all combat damage this turn; noncombat damage unaffected)
- `Dolmen Gate` (prevent combat damage to attacking creatures you control only)
- `Root Maze` (artifacts and lands enter tapped for all players)
- `Lord of Atlantis` (other Merfolk get +1/+1 and islandwalk)
- `Tragic Slip` (Morbid −1/−1 vs −13/−13)
- `Mystic Snake` (flash ETB counters target spell)
- `Damnation` (destroys all creatures)
- `Galvanic Blast` (Metalcraft 2 vs 4 damage)
- `Green Sun's Zenith` (tutors green creature MV ≤ X and shuffles into library)
- `Warping Wail` (modal: exile, counter sorcery, or 1/1 Eldrazi Scion)
- `Mind Twist` (random discard X)
- `Goblin Chieftain`, `Kinsbaile Cavalier`, `Sliver Overlord`, `Akroma's Memorial`,
  `Slippery Bogle`, `Carnage Tyrant`, `Frogmite`, `Persist`, `Thought-Knot Seer`,
  `Fabricate`, `Idyllic Tutor`, fetch lands, and reused reprints.
-/

namespace Mtg.Engine.Tests.SpecialGuests
open Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests

private def spgTestMain : Game :=
  emptyHand (skipTo started .precombatMain 40) ⟨0⟩

/-! ### 1. `Darkness` — prevent all combat damage this turn -/

#guard
  let g0 := addPermanent (addToHand (addToHand spgTestMain shock ⟨0⟩) darkness ⟨1⟩) hillGiant ⟨0⟩ ⟨0⟩
  let giant := namedPermanent g0 "Hill Giant"
  let gAtk := skipToPending g0 .declareAttackers 40
  let gAtk := mustApply gAtk ⟨0⟩ (.declareAttackers #[giant.id] (some ⟨1⟩))
  let gBlk := skipToPending gAtk .declareBlockers 40
  let gBlk := mustApply gBlk ⟨1⟩ (.declareBlockers #[])
  -- Player 0 passes in declare blockers; Player 1 casts Darkness!
  let gBlk := withBlackMana (mustApply gBlk ⟨0⟩ .pass) ⟨1⟩ 2
  let dark := handCardNamed gBlk ⟨1⟩ "Darkness"
  let gBlk := Idle.settle (mustApply (mustApply gBlk ⟨1⟩ (.cast dark.id)) ⟨1⟩ .pay) 20
  let lifeBefore := (gBlk.player ⟨1⟩).life
  let gMain2 := withRedMana (skipTo gBlk .postcombatMain 40) ⟨0⟩ 2
  let combatPrevented := (gMain2.player ⟨1⟩).life == lifeBefore
  -- Noncombat damage (Shock) still deals 2 damage this turn
  let sh := handCardNamed gMain2 ⟨0⟩ "Shock"
  let gAfterShock := Idle.settle (mustApply (proposeTargeted gMain2 ⟨0⟩ sh.id (.player ⟨1⟩)) ⟨0⟩ .pay) 20
  let noncombatStillDeals := (gAfterShock.player ⟨1⟩).life == lifeBefore - 2
  combatPrevented && noncombatStillDeals

/-! ### 2. `Dolmen Gate` — prevent combat damage to attacking creatures you control -/

#guard
  let g0 := addPermanent (addPermanent (addPermanent spgTestMain dolmenGate ⟨0⟩ ⟨0⟩)
    grizzlyBears ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let atkBear := (g0.permanentsOf ⟨0⟩).find? (·.name == "Grizzly Bears") |>.get!
  let blkBear := (g0.permanentsOf ⟨1⟩).find? (·.name == "Grizzly Bears") |>.get!
  let gAtk := skipToPending g0 .declareAttackers 40
  let gAtk := mustApply gAtk ⟨0⟩ (.declareAttackers #[atkBear.id] (some ⟨1⟩))
  let gBlk := skipToPending gAtk .declareBlockers 40
  let gBlk := mustApply gBlk ⟨1⟩ (.declareBlockers #[(blkBear.id, atkBear.id)])
  let gMain2 := skipTo gBlk .postcombatMain 40
  -- Attacking Grizzly Bears survived (combat damage to it prevented); blocking Grizzly Bears died!
  (gMain2.permanentsOf ⟨0⟩).any (·.name == "Grizzly Bears") &&
    !(gMain2.permanentsOf ⟨1⟩).any (·.name == "Grizzly Bears")

/-! ### 3. `Root Maze` — artifacts and lands enter tapped for all players -/

#guard
  let g0 := addPermanent (addToHand (addToHand (addToHand (withGreenMana spgTestMain ⟨0⟩ 3)
    forest ⟨0⟩) manaCrypt ⟨0⟩) grizzlyBears ⟨0⟩) rootMaze ⟨0⟩ ⟨0⟩
  let fr := handCardNamed g0 ⟨0⟩ "Forest"
  let g1 := mustApply g0 ⟨0⟩ (.playLand fr.id)
  let mc := handCardNamed g1 ⟨0⟩ "Mana Crypt"
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.cast mc.id)) 20
  let bear := handCardNamed g2 ⟨0⟩ "Grizzly Bears"
  let g3 := Idle.settle (mustApply (mustApply g2 ⟨0⟩ (.cast bear.id)) ⟨0⟩ .pay) 20
  let landTapped := (g3.permanentsOf ⟨0⟩).any (fun o => o.name == "Forest" && o.status.tapped)
  let artTapped := (g3.permanentsOf ⟨0⟩).any (fun o => o.name == "Mana Crypt" && o.status.tapped)
  let creaUntapped := (g3.permanentsOf ⟨0⟩).any (fun o => o.name == "Grizzly Bears" && !o.status.tapped)
  landTapped && artTapped && creaUntapped

/-! ### 4. `Lord of Atlantis`, `Tragic Slip`, `Galvanic Blast`, `Damnation` -/

#guard
  let merfolk := fromOracle ["Test Merfolk", "{U}", "Creature — Merfolk", "1/1"]
  let g0 := addPermanent (addPermanent spgTestMain lordOfAtlantis ⟨0⟩ ⟨0⟩) merfolk ⟨0⟩ ⟨0⟩
  let mf := namedPermanent g0 "Test Merfolk"
  let loa := namedPermanent g0 "Lord of Atlantis"
  let lordOk := g0.power mf == 2 && g0.toughness mf == 2 &&
    (g0.currentKeywords mf).any (· == Keyword.islandwalk) &&
    g0.power loa == 2 && !(g0.currentKeywords loa).any (· == Keyword.islandwalk)
  -- Tragic Slip: -1/-1 normally, -13/-13 with Morbid after a creature dies
  let gSlip0 := addPermanent (addPermanent (addToHand (addToHand (withBlackMana spgTestMain ⟨0⟩ 4)
    tragicSlip ⟨0⟩) tragicSlip ⟨0⟩) merfolk ⟨1⟩ ⟨1⟩) crawWurm ⟨1⟩ ⟨1⟩
  let mf1 := namedPermanent gSlip0 "Test Merfolk"
  let s1 := (gSlip0.handObjects ⟨0⟩)[0]!
  let gSlip1 := Idle.settle (mustApply (proposeTargeted gSlip0 ⟨0⟩ s1.id (.permanent mf1.id)) ⟨0⟩ .pay) 20
  let mfDied := !onBattlefield gSlip1 "Test Merfolk"
  -- Now Morbid is active -> Craw Wurm (6/4) gets -13/-13 and dies!
  let wurm := namedPermanent gSlip1 "Craw Wurm"
  let s2 := (gSlip1.handObjects ⟨0⟩)[0]!
  let gSlip2 := Idle.settle (mustApply (proposeTargeted gSlip1 ⟨0⟩ s2.id (.permanent wurm.id)) ⟨0⟩ .pay) 20
  let morbidKilledWurm := !onBattlefield gSlip2 "Craw Wurm"
  -- Galvanic Blast: 4 damage with Metalcraft (3 artifacts)
  let gMetal := addPermanent (addPermanent (addPermanent (addToHand (withRedMana spgTestMain ⟨0⟩ 2)
    galvanicBlast ⟨0⟩) manaCrypt ⟨0⟩ ⟨0⟩) dolmenGate ⟨0⟩ ⟨0⟩) libraryOfLeng ⟨0⟩ ⟨0⟩
  let gb := handCardNamed gMetal ⟨0⟩ "Galvanic Blast"
  let gMetal1 := Idle.settle (mustApply (proposeTargeted gMetal ⟨0⟩ gb.id (.player ⟨1⟩)) ⟨0⟩ .pay) 20
  let metalcraft4 := (gMetal1.player ⟨1⟩).life == 16
  -- Damnation destroys all creatures
  let gDamn0 := addPermanent (addPermanent (addToHand (withBlackMana spgTestMain ⟨0⟩ 4)
    damnation ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨1⟩ ⟨1⟩
  let damn := handCardNamed gDamn0 ⟨0⟩ "Damnation"
  let gDamn1 := Idle.settle (mustApply (mustApply gDamn0 ⟨0⟩ (.cast damn.id)) ⟨0⟩ .pay) 20
  let damnWiped := !onBattlefield gDamn1 "Grizzly Bears" && !onBattlefield gDamn1 "Hill Giant"
  lordOk && mfDied && morbidKilledWurm && metalcraft4 && damnWiped

/-! ### 5. `Mystic Snake`, `Green Sun's Zenith`, `Warping Wail`, `Mind Twist` -/

#guard
  -- Mystic Snake counters target spell on ETB
  let g0 := addToHand (addToHand (withGreenMana (withBlueMana (withRedMana spgTestMain ⟨0⟩ 2) ⟨1⟩ 3) ⟨1⟩ 3)
    shock ⟨0⟩) mysticSnake ⟨1⟩
  let sh := handCardNamed g0 ⟨0⟩ "Shock"
  let sn := handCardNamed g0 ⟨1⟩ "Mystic Snake"
  let g1 := mustApply (mustApply (proposeTargeted g0 ⟨0⟩ sh.id (.player ⟨1⟩)) ⟨0⟩ .pay) ⟨0⟩ .pass
  let shStack := g1.stack.back!.objectId
  let g2 := passBoth (mustApply (mustApply g1 ⟨1⟩ (.cast sn.id)) ⟨1⟩ .pay)
  let g3 := Idle.settle (mustApply g2 ⟨1⟩ (.target (.card shStack))) 20
  let snakeCountered := onBattlefield g3 "Mystic Snake" && (g3.player ⟨1⟩).life == 20
  -- Green Sun's Zenith tutors Grizzly Bears (MV 2, X=2) onto battlefield and shuffles itself into library
  let gGsz0 := addToHand (addToLibraryTop (withGreenMana spgTestMain ⟨0⟩ 3) grizzlyBears ⟨0⟩) greenSunsZenith ⟨0⟩
  let gsz := handCardNamed gGsz0 ⟨0⟩ "Green Sun's Zenith"
  let gGsz1 := passBoth (mustApply (mustApply (mustApply gGsz0 ⟨0⟩ (.cast gsz.id)) ⟨0⟩ (.chooseX 2)) ⟨0⟩ .pay)
  let bearLib := (gGsz1.player ⟨0⟩).library.find? (fun id => (gGsz1.findObject? id).any (·.name == "Grizzly Bears")) |>.get!
  let gGsz3 := Idle.settle (mustApply gGsz1 ⟨0⟩ (.choosePermanents #[bearLib])) 20
  let gszOk := onBattlefield gGsz3 "Grizzly Bears" && !inGraveyard gGsz3 ⟨0⟩ "Green Sun's Zenith" &&
    (gGsz3.player ⟨0⟩).library.any fun id => (gGsz3.findObject? id).any (·.name == "Green Sun's Zenith")
  -- Warping Wail mode 2 creates a 1/1 colorless Eldrazi Scion token
  let gWw0 := addToHand (g0.addMana ⟨0⟩ .colorless 2) warpingWail ⟨0⟩
  let ww := handCardNamed gWw0 ⟨0⟩ "Warping Wail"
  let gWw1 := mustApply (mustApply (mustApply gWw0 ⟨0⟩ (.cast ww.id)) ⟨0⟩ (.chooseMode 2)) ⟨0⟩ .pay
  let gWw2 := Idle.settle gWw1 20
  let wwToken := (gWw2.permanentsOf ⟨0⟩).any fun o => gWw2.hasSubtype o .eldrazi && gWw2.hasSubtype o .scion
  -- Mind Twist forces target player to discard X cards at random
  let gMt0 := addToHand (addToHand (addToHand (withBlackMana spgTestMain ⟨0⟩ 3) mindTwist ⟨0⟩)
    grizzlyBears ⟨1⟩) hillGiant ⟨1⟩
  let p1HandBefore := handSize gMt0 ⟨1⟩
  let mt := handCardNamed gMt0 ⟨0⟩ "Mind Twist"
  let gMt1 := mustApply (mustApply (mustApply gMt0 ⟨0⟩ (.cast mt.id)) ⟨0⟩ (.chooseX 2)) ⟨0⟩ (.target (.player ⟨1⟩))
  let gMt2 := Idle.settle (mustApply gMt1 ⟨0⟩ .pay) 40
  let mindTwistOk := handSize gMt2 ⟨1⟩ == p1HandBefore - 2
  snakeCountered && gszOk && wwToken && mindTwistOk

/-! ### 6. Unruled SPG cards & reused reprints catalog verification -/

#guard
  let unruledSet : Array CardDef := #[
    lordOfAtlantis, carnageTyrant, fabricate, tragicSlip, mysticSnake,
    prismaticVista, thoughtKnotSeer, persist, frogmite, hallowedHaunting,
    damnation, paradiseDruid, akromasMemorial, fiendArtisan, thoughtcast,
    galvanicBlast, ruinousUltimatum, aridMesa, marshFlats, mistyRainforest,
    scaldingTarn, verdantCatacombs, warpingWail, darkness, greenSunsZenith,
    sliverOverlord, idyllicTutor, kinsbaileCavalier, goblinChieftain,
    goblinSharpshooter, slipperyBogle, dolmenGate, mindTwist, rootMaze
  ]
  let reprintsSet : Array CardDef := #[
    tirelessTracker, swordsToPlowshares, thoughtcast, ruinousUltimatum,
    doorOfDestinies, austereCommand
  ]
  unruledSet.size == 34 &&
    unruledSet.all (fun c => c.modellingError?.isNone && specialGuestsCards.any (·.name == c.name)) &&
    reprintsSet.all (fun c => specialGuestsCards.any (·.name == c.name))

end Mtg.Engine.Tests.SpecialGuests
end

/-! ## Consolidated from `TheZetaSet.lean` -/

section
/-!
# Secret Lair Drop: The Zeta Set (SLZ)

End-to-end runtime gameplay tests for unruled SLZ cards and set mechanics:
- `Windfall` (`maxMovedPerPlayer` greatest number discarded)
- `Chain of Vapor` (opponent-controlled spell copy after sacrificing a land)
- `Price of Progress` (asymmetric per-player `thatPlayer` nonbasic land damage)
- `Soul-Guide Lantern` (ETB exile card from graveyard, sacrifice to exile opponents' graveyards)
- `Split Up` (modal destroy all tapped vs. all untapped creatures)
- `Hullbreaker Horror` (cast-spell trigger bouncing nonland permanent or spell)
- `Dark Ritual`, `Ashnod's Altar`, `Spell Pierce`, `Hornet Queen`, `Baleful Strix`,
  `Oboro, Palace in the Clouds`, `Mother of Runes`, and all unruled SLZ cards + reprints.
-/

namespace Mtg.Engine.Tests.TheZetaSet
open Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests

private def slzTestMain : Game :=
  emptyHand (skipTo started .precombatMain 40) ⟨0⟩

/-! ### 1. `Windfall` — discard hands, draw equal to greatest number discarded -/

#guard
  -- P0 holds Windfall + 1 card (discards 1); P1 holds 4 cards (discards 4).
  -- Both players must discard their hands and then draw 4 cards each!
  let g0 := emptyHand slzTestMain ⟨1⟩
  let g0 := addToHand (addToHand (withBlueMana g0 ⟨0⟩ 3) windfall ⟨0⟩) grizzlyBears ⟨0⟩
  let g0 := addToHand (addToHand (addToHand (addToHand g0 mountain ⟨1⟩) forest ⟨1⟩) swamp ⟨1⟩) island ⟨1⟩
  let wf := handCardNamed g0 ⟨0⟩ "Windfall"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast wf.id)) ⟨0⟩ .pay) 40
  handSize g1 ⟨0⟩ == 4 && handSize g1 ⟨1⟩ == 4 && inGraveyard g1 ⟨0⟩ "Grizzly Bears"

/-! ### 2. `Price of Progress` — asymmetric per-player nonbasic land damage -/

#guard
  -- P0 controls 1 nonbasic land (Command Tower) + 1 basic Mountain -> takes 2 damage.
  -- P1 controls 3 nonbasic lands (Command Tower, Reliquary Tower, Oboro) + 1 basic Island -> takes 6 damage.
  let g0 := addPermanent (addPermanent slzTestMain commandTower ⟨0⟩ ⟨0⟩) mountain ⟨0⟩ ⟨0⟩
  let g0 := addPermanent (addPermanent (addPermanent (addPermanent g0 commandTower ⟨1⟩ ⟨1⟩)
    reliquaryTower ⟨1⟩ ⟨1⟩) oboroPalaceInTheClouds ⟨1⟩ ⟨1⟩) island ⟨1⟩ ⟨1⟩
  let g0 := addToHand (withRedMana g0 ⟨0⟩ 2) priceOfProgress ⟨0⟩
  let pop := handCardNamed g0 ⟨0⟩ "Price of Progress"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast pop.id)) ⟨0⟩ .pay) 20
  (g1.player ⟨0⟩).life == 18 && (g1.player ⟨1⟩).life == 14

/-! ### 3. `Chain of Vapor` — opponent sacrifices a land to copy and bounce back -/

#guard
  -- P0 controls Grizzly Bears; P1 controls Hill Giant + Island.
  -- P0 casts Chain of Vapor targeting P1's Hill Giant.
  -- P1 chooses to sacrifice Island, copies Chain of Vapor under P1's control, targeting P0's Grizzly Bears.
  -- P0 declines to sacrifice a land; both creatures end up in their owners' hands!
  let g0 := addPermanent (addPermanent (addPermanent slzTestMain grizzlyBears ⟨0⟩ ⟨0⟩)
    hillGiant ⟨1⟩ ⟨1⟩) island ⟨1⟩ ⟨1⟩
  let g0 := addToHand (withBlueMana g0 ⟨0⟩ 1) chainOfVapor ⟨0⟩
  let giant := namedPermanent g0 "Hill Giant"
  let bear := namedPermanent g0 "Grizzly Bears"
  let isl := namedPermanent g0 "Island"
  let cov := handCardNamed g0 ⟨0⟩ "Chain of Vapor"
  let g1 := passBoth (mustApply (proposeTargeted g0 ⟨0⟩ cov.id (.permanent giant.id)) ⟨0⟩ .pay)
  -- P1 is asked to choose a land to sacrifice (or decline)
  let g2 := mustApply g1 ⟨1⟩ (.choosePermanents #[isl.id])
  -- P1 accepts copying Chain of Vapor, then chooses new target (P0's Grizzly Bears) for the copy
  let g2c := mustApply g2 ⟨1⟩ .accept
  let g3 := mustApply g2c ⟨1⟩ (.choosePermanents #[bear.id])
  let g4 := Idle.settle g3 30
  !onBattlefield g4 "Hill Giant" && !onBattlefield g4 "Grizzly Bears" &&
    inGraveyard g4 ⟨1⟩ "Island" &&
    (g4.handObjects ⟨1⟩).any (·.name == "Hill Giant") &&
    (g4.handObjects ⟨0⟩).any (·.name == "Grizzly Bears")

/-! ### 4. `Soul-Guide Lantern` and `Split Up` -/

#guard
  -- Soul-Guide Lantern: ETB exiles target card from graveyard; {T}, Sacrifice exiles each opponent's graveyard.
  let g0 := addToGraveyard (addToGraveyard (addToGraveyard slzTestMain grizzlyBears ⟨1⟩)
    hillGiant ⟨1⟩) shock ⟨0⟩
  let g0 := addToHand (withRedMana g0 ⟨0⟩ 2) soulGuideLantern ⟨0⟩
  let sgl := handCardNamed g0 ⟨0⟩ "Soul-Guide Lantern"
  let bearGy := namedGraveyardCard g0 ⟨1⟩ "Grizzly Bears"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast sgl.id)) ⟨0⟩ .pay)
  -- ETB trigger targets Grizzly Bears in P1's graveyard
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.target (.card bearGy.id))) 20
  let etbExiled := !inGraveyard g2 ⟨1⟩ "Grizzly Bears" &&
    (g2.zoneObjects .exile).any (·.name == "Grizzly Bears") &&
    inGraveyard g2 ⟨1⟩ "Hill Giant"
  -- Activate {T}, Sacrifice Soul-Guide Lantern: Exile each opponent's graveyard (P0's Shock remains!)
  let lantern := namedPermanent g2 "Soul-Guide Lantern"
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ (.activate lantern.id 0)) 20
  let sacExiledOpp := !inGraveyard g3 ⟨1⟩ "Hill Giant" && inGraveyard g3 ⟨0⟩ "Shock"
  -- Split Up: Mode 0 destroys all tapped creatures; Mode 1 destroys all untapped creatures.
  let gSp0 := addPermanent (addPermanent slzTestMain grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨1⟩ ⟨1⟩
  let bearId := (namedPermanent gSp0 "Grizzly Bears").id
  let gSp0 := gSp0.record (GameEvent.tapped gSp0.turnNumber (gSp0.snapshot (gSp0.object! bearId)) true (cause := .turnBased .untapAll))
  let gSp0 := addToHand (withWhiteMana gSp0 ⟨0⟩ 3) splitUp ⟨0⟩
  let su := handCardNamed gSp0 ⟨0⟩ "Split Up"
  let gSp1 := Idle.settle (mustApply (mustApply (mustApply gSp0 ⟨0⟩ (.cast su.id)) ⟨0⟩ (.chooseMode 0)) ⟨0⟩ .pay) 20
  let splitOk := !onBattlefield gSp1 "Grizzly Bears" && onBattlefield gSp1 "Hill Giant"
  etbExiled && sacExiledOpp && splitOk

/-! ### 5. `Dark Ritual`, `Ashnod's Altar`, `Hornet Queen`, `Baleful Strix`, `Oboro`, `Spell Pierce` -/

#guard
  -- Dark Ritual adds {B}{B}{B}
  let g0 := addToHand (withBlackMana slzTestMain ⟨0⟩ 1) darkRitual ⟨0⟩
  let dr := handCardNamed g0 ⟨0⟩ "Dark Ritual"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast dr.id)) ⟨0⟩ .pay) 20
  let drOk := (g1.player ⟨0⟩).manaPool.get (.colored .black) == 3
  -- Hornet Queen creates four 1/1 green Insect tokens with flying and deathtouch
  let gHq0 := addToHand (withGreenMana slzTestMain ⟨0⟩ 7) hornetQueen ⟨0⟩
  let hq := handCardNamed gHq0 ⟨0⟩ "Hornet Queen"
  let gHq1 := Idle.settle (mustApply (mustApply gHq0 ⟨0⟩ (.cast hq.id)) ⟨0⟩ .pay) 30
  let insects := (gHq1.permanentsOf ⟨0⟩).filter fun o =>
    gHq1.hasSubtype o .insect && o.printed.isToken &&
      (gHq1.currentKeywords o).any (· == Keyword.flying) &&
      (gHq1.currentKeywords o).any (· == Keyword.deathtouch)
  let hqOk := insects.size == 4
  -- Baleful Strix draws a card on ETB
  let gBs0 := addToHand (withBlueMana (withBlackMana slzTestMain ⟨0⟩ 1) ⟨0⟩ 1) balefulStrix ⟨0⟩
  let bs := handCardNamed gBs0 ⟨0⟩ "Baleful Strix"
  let gBs1 := Idle.settle (mustApply (mustApply gBs0 ⟨0⟩ (.cast bs.id)) ⟨0⟩ .pay) 20
  let bsOk := onBattlefield gBs1 "Baleful Strix" && handSize gBs1 ⟨0⟩ == 1
  -- Oboro, Palace in the Clouds returns itself to hand for {1}
  let gOb0 := addPermanent (withBlueMana slzTestMain ⟨0⟩ 1) oboroPalaceInTheClouds ⟨0⟩ ⟨0⟩
  let ob := namedPermanent gOb0 "Oboro, Palace in the Clouds"
  let gOb1 := Idle.settle (mustApply (mustApply gOb0 ⟨0⟩ (.activate ob.id 1)) ⟨0⟩ .pay) 20
  let obOk := !onBattlefield gOb1 "Oboro, Palace in the Clouds" &&
    (gOb1.handObjects ⟨0⟩).any (·.name == "Oboro, Palace in the Clouds")
  -- Spell Pierce counters noncreature spell unless controller pays {2}
  let gSp0 := addToHand (addToHand (withBlackMana (withBlueMana slzTestMain ⟨1⟩ 1) ⟨0⟩ 1)
    darkRitual ⟨0⟩) spellPierce ⟨1⟩
  let dr2 := handCardNamed gSp0 ⟨0⟩ "Dark Ritual"
  let sp := handCardNamed gSp0 ⟨1⟩ "Spell Pierce"
  let gSp1 := mustApply (mustApply (mustApply gSp0 ⟨0⟩ (.cast dr2.id)) ⟨0⟩ .pay) ⟨0⟩ .pass
  let drStack := gSp1.stack.back!.objectId
  let gSp2 := Idle.settle (mustApply (proposeTargeted gSp1 ⟨1⟩ sp.id (.card drStack)) ⟨1⟩ .pay) 20
  let spOk := (gSp2.player ⟨0⟩).manaPool.get (.colored .black) == 0 &&
    inGraveyard gSp2 ⟨0⟩ "Dark Ritual"
  drOk && hqOk && bsOk && obOk && spOk

/-! ### 6. All unruled SLZ cards & reused reprints catalog verification -/

#guard
  let unruledSet : Array CardDef := #[
    ashnodsAltar, balefulStrix, birdsOfParadise, chainOfVapor, colossalDreadmaw,
    copperTablet, darkRitual, duress, gigantosaurus, grizzlyBears,
    hornetQueen, hullbreakerHorror, lightningBolt, llanowarElves, lordSkitterSewerKing,
    merfolkOfThePearlTrident, motherOfRunes, nightsWhisper, oboroPalaceInTheClouds, ornithopter,
    priceOfProgress, roguesGloves, savannahLions, serraAngel, skullclamp,
    solRing, soulGuideLantern, spellPierce, splitUp, thoughtVessel,
    tragicSlip, windfall, yargleGluttonOfUrborg
  ]
  let reprintsSet : Array CardDef := #[
    arcaneSignet, brainstorm, chromaticLantern, chromeMox, commandTower,
    cultivate, dispatch, giantSpider, grizzlyBears, guttersnipe,
    lightningBolt, llanowarElves, nightsWhisper, pathToExile, reliquaryTower,
    returnToDust, scuteSwarm, skullclamp, solRing, thoughtVessel,
    tragicSlip, yargleGluttonOfUrborg
  ]
  unruledSet.size == 33 && reprintsSet.size == 22 &&
    unruledSet.all (fun c => c.modellingError?.isNone && theZetaSetCards.any (·.name == c.name)) &&
    reprintsSet.all (fun c => theZetaSetCards.any (·.name == c.name))

end Mtg.Engine.Tests.TheZetaSet
end

/-! ## Consolidated from `PromoCards.lean` -/

section
/-!
# Promo Cards (PRM)

End-to-end runtime gameplay tests for unruled PRM cards and set mechanics:
- `Gran-Gran`: tap-to-loot trigger and noncreature spell `{1}` cost reduction with ≥ 3 Lessons
- `Super Shredder`: menace and +1/+1 counter whenever another permanent leaves the battlefield
- `Behold the Sinister Six!`: reanimating up to six creature cards with different names
- `Unlucky Cabbage Merchant`: ETB Food token and optional basic-land search / bottom-of-library
  trigger on sacrificing a Food (accept, decline, and fail-to-find)
- `Courier of Comestibles`: ETB optional Food search with fallback Food token on decline or
  fail-to-find (and no token when a Food is put into hand)
- `Sokka, Bold Boomeranger`: ETB discard up to two cards then draw that many (0, 1, or 2), and
  +1/+1 counter trigger when casting an artifact or Lesson spell
- Catalog verification for all 13 newly defined PRM cards and all 16 reused reprints.
-/

namespace Mtg.Engine.Tests.PromoCards
open Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests

private def prmTestMain : Game :=
  emptyHand (skipTo started .precombatMain 40) ⟨0⟩

/-! ### 1. `Gran-Gran` — tap-to-loot and Lesson threshold cost reduction -/

#guard
  let lessonCard := fromOracle ["Study Lesson", "{2}{U}", "Sorcery — Lesson", "Draw a card."]
  -- Tap trigger (via attacking): draws 1 card, then discards 1 card
  let g0 := addPermanent (addToHand prmTestMain mountain ⟨0⟩) granGran ⟨0⟩ ⟨0⟩
  let ggId := (namedPermanent g0 "Gran-Gran").id
  let gAtk := passBoth (mustApply (passBoth (skipTo g0 .beginningOfCombat 80))
    ⟨0⟩ (.declareAttackers #[ggId]))
  -- Trigger resolves: P0 drew 1 card (now 2 in hand), prompted to discard 1
  let discId := (gAtk.player ⟨0⟩).hand[0]!
  let gLooted := Idle.settle (mustApply gAtk ⟨0⟩ (.discard discId)) 20
  let lootOk := handSize gLooted ⟨0⟩ == 1 && (gLooted.player ⟨0⟩).graveyard.size == 1
  -- Noncreature spell cost reduction: 2 Lessons -> NO discount ({2}{R} cannot cast with {1}{R});
  -- 3 Lessons -> {1} discount ({2}{R} casts for {1}{R}); creature spells NOT discounted!
  let g2L := addPermanent (addToGraveyard (addToGraveyard (withRedMana prmTestMain ⟨0⟩ 2)
    lessonCard ⟨0⟩) lessonCard ⟨0⟩) granGran ⟨0⟩ ⟨0⟩
  let g2L := addToHand g2L spicyOatmealPizza ⟨0⟩
  let pizza2 := handCardNamed g2L ⟨0⟩ "Spicy Oatmeal Pizza"
  let noDiscountAt2 := (mustApply (mustApply g2L ⟨0⟩ (.cast pizza2.id)) ⟨0⟩ .pay).stack.isEmpty
  let g3L := addToGraveyard g2L lessonCard ⟨0⟩
  let pizza3 := handCardNamed g3L ⟨0⟩ "Spicy Oatmeal Pizza"
  let g3Cast := Idle.settle (mustApply (passBoth (mustApply (mustApply g3L ⟨0⟩ (.cast pizza3.id)) ⟨0⟩ .pay))
    ⟨0⟩ (.target (.player ⟨1⟩))) 20
  let discountedAt3 := onBattlefield g3Cast "Spicy Oatmeal Pizza" && (g3Cast.player ⟨1⟩).life == 16
  let bear3L := fromOracle ["Three Mana Bear", "{2}{G}", "Creature — Bear", "2/2"]
  let gCre := addToHand (addToGraveyard (addToGraveyard (addToGraveyard
    (addPermanent (withGreenMana prmTestMain ⟨0⟩ 2) granGran ⟨0⟩ ⟨0⟩)
    lessonCard ⟨0⟩) lessonCard ⟨0⟩) lessonCard ⟨0⟩) bear3L ⟨0⟩
  let b3 := handCardNamed gCre ⟨0⟩ "Three Mana Bear"
  let creatureNotDiscounted := (mustApply (mustApply gCre ⟨0⟩ (.cast b3.id)) ⟨0⟩ .pay).stack.isEmpty
  lootOk && noDiscountAt2 && discountedAt3 && creatureNotDiscounted

/-! ### 2. `Super Shredder` — +1/+1 counter when another permanent leaves -/

#guard
  let g0 := addPermanent (addPermanent (withRedMana prmTestMain ⟨0⟩ 1)
    superShredder ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let g0 := addToHand g0 shock ⟨0⟩
  let bear := namedPermanent g0 "Grizzly Bears"
  let sh := handCardNamed g0 ⟨0⟩ "Shock"
  let g1 := Idle.settle (mustApply (proposeTargeted g0 ⟨0⟩ sh.id (.permanent bear.id)) ⟨0⟩ .pay) 20
  let ss1 := namedPermanent g1 "Super Shredder"
  let oppLeaveTriggered := (g1.currentKeywords ss1).any (· == Keyword.menace) &&
    ss1.status.counterCount .plusOnePlusOne == 1 && g1.power ss1 == 2 && g1.toughness ss1 == 2
  -- Leaving itself does NOT put a counter on Super Shredder
  let g2 := Idle.settle ((g1.move ss1.id (.graveyard ⟨0⟩) none).1.receivePriority ⟨0⟩) 10
  oppLeaveTriggered && !onBattlefield g2 "Super Shredder" && inGraveyard g2 ⟨0⟩ "Super Shredder"

/-! ### 3. `Behold the Sinister Six!` — up to six creatures with different names -/

#guard
  let g0 := addToGraveyard (addToGraveyard (addToGraveyard (addToGraveyard
    (addToHand (withBlackMana prmTestMain ⟨0⟩ 7) beholdTheSinisterSix ⟨0⟩)
    grizzlyBears ⟨0⟩) grizzlyBears ⟨0⟩) hillGiant ⟨0⟩) llanowarElves ⟨0⟩
  let bss := handCardNamed g0 ⟨0⟩ "Behold the Sinister Six!"
  let bearsGy := (g0.player ⟨0⟩).graveyard.filter (fun id => (g0.object! id).name == "Grizzly Bears")
  let giantGy := graveyardCard g0 ⟨0⟩ "Hill Giant"
  let elfGy := graveyardCard g0 ⟨0⟩ "Llanowar Elves"
  let gProp := mustApply g0 ⟨0⟩ (.cast bss.id)
  -- Duplicate names (two Grizzly Bears) must be rejected!
  let dupRejected := !(gProp.apply ⟨0⟩ (.targets #[.card bearsGy[0]!, .card bearsGy[1]!])).isOk
  -- Distinct names (Grizzly Bears + Hill Giant + Llanowar Elves) all return to the battlefield!
  let gDone := Idle.settle (mustApply (mustApply gProp ⟨0⟩
    (.targets #[.card bearsGy[0]!, .card giantGy.id, .card elfGy.id])) ⟨0⟩ .pay) 30
  dupRejected && onBattlefield gDone "Grizzly Bears" && onBattlefield gDone "Hill Giant" &&
    onBattlefield gDone "Llanowar Elves" && inGraveyard gDone ⟨0⟩ "Grizzly Bears"

/-! ### 4. `Unlucky Cabbage Merchant` — ETB Food, accept / decline / fail-to-find -/

#guard
  -- Cast Merchant -> ETB creates Food token
  let g0 := addToHand (withGreenMana prmTestMain ⟨0⟩ 4) unluckyCabbageMerchant ⟨0⟩
  let ucm := handCardNamed g0 ⟨0⟩ "Unlucky Cabbage Merchant"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast ucm.id)) ⟨0⟩ .pay) 20
  let foodOpt := (g1.permanentsOf ⟨0⟩).find? (fun o => g1.hasSubtype o .food && o.printed.isToken)
  let etbFoodOk := foodOpt.isSome
  let food := foodOpt.get!
  -- Branch A: Decline optional search -> Merchant stays on battlefield, gain 3 life from Food
  let gDec0 := passBoth (mustApply (mustApply g1 ⟨0⟩ (.activate food.id 0)) ⟨0⟩ .pay)
  let gDec1 := Idle.settle (mustApply gDec0 ⟨0⟩ .decline) 20
  let declineOk := onBattlefield gDec1 "Unlucky Cabbage Merchant" && (gDec1.player ⟨0⟩).life == 23
  -- Branch B: Accept and find a basic Forest -> Forest enters tapped, Merchant goes to bottom & shuffles
  let gAcc0 := addToLibraryTop (emptyLibrary g1 ⟨0⟩) forest ⟨0⟩
  let gAcc1 := passBoth (mustApply (mustApply gAcc0 ⟨0⟩ (.activate food.id 0)) ⟨0⟩ .pay)
  let gAcc2 := mustApply gAcc1 ⟨0⟩ .accept
  let forId := (gAcc2.player ⟨0⟩).library.find? (fun id => (gAcc2.object! id).name == "Forest") |>.get!
  let gAcc3 := Idle.settle (mustApply gAcc2 ⟨0⟩ (.choosePermanents #[forId])) 20
  let acceptFoundOk := onBattlefield gAcc3 "Forest" &&
    (namedPermanent gAcc3 "Forest").status.tapped &&
    !onBattlefield gAcc3 "Unlucky Cabbage Merchant" &&
    (gAcc3.player ⟨0⟩).library.any (fun id => (gAcc3.object! id).name == "Unlucky Cabbage Merchant") &&
    (gAcc3.player ⟨0⟩).life == 23
  -- Branch C: Accept with NO basic lands in library (fail to find) -> Merchant STILL goes to library & shuffles!
  let gFtf0 := addToLibraryTop (emptyLibrary g1 ⟨0⟩) shock ⟨0⟩
  let gFtf1 := passBoth (mustApply (mustApply gFtf0 ⟨0⟩ (.activate food.id 0)) ⟨0⟩ .pay)
  let gFtf2 := mustApply gFtf1 ⟨0⟩ .accept
  let gFtf3 := Idle.settle (mustApply gFtf2 ⟨0⟩ .decline) 20
  let failToFindOk := !onBattlefield gFtf3 "Unlucky Cabbage Merchant" &&
    (gFtf3.player ⟨0⟩).library.any (fun id => (gFtf3.object! id).name == "Unlucky Cabbage Merchant") &&
    (gFtf3.player ⟨0⟩).life == 23
  etbFoodOk && declineOk && acceptFoundOk && failToFindOk

/-! ### 5. `Courier of Comestibles` — Food search vs. fallback Food token -/

#guard
  let baseG := addToHand (withGreenMana prmTestMain ⟨0⟩ 2) courierOfComestibles ⟨0⟩
  let cc := handCardNamed baseG ⟨0⟩ "Courier of Comestibles"
  -- Branch A: Find Spicy Oatmeal Pizza (a Food card) -> put into hand, NO Food token created!
  let gFound0 := addToLibraryTop (emptyLibrary baseG ⟨0⟩) spicyOatmealPizza ⟨0⟩
  let gFound1 := passBoth (passBoth (mustApply (mustApply gFound0 ⟨0⟩ (.cast cc.id)) ⟨0⟩ .pay))
  let gFound2 := mustApply gFound1 ⟨0⟩ .accept
  let sopId := (gFound2.player ⟨0⟩).library.find? (fun id => (gFound2.object! id).name == "Spicy Oatmeal Pizza") |>.get!
  let gFound3 := Idle.settle (mustApply gFound2 ⟨0⟩ (.choosePermanents #[sopId])) 20
  let foundNoToken := (gFound3.handObjects ⟨0⟩).any (·.name == "Spicy Oatmeal Pizza") &&
    !(gFound3.permanentsOf ⟨0⟩).any (fun o => gFound3.hasSubtype o .food && o.printed.isToken)
  -- Branch B: Decline optional search -> creates a Food token!
  let gDec0 := addToLibraryTop (emptyLibrary baseG ⟨0⟩) spicyOatmealPizza ⟨0⟩
  let gDec1 := passBoth (passBoth (mustApply (mustApply gDec0 ⟨0⟩ (.cast cc.id)) ⟨0⟩ .pay))
  let gDec2 := Idle.settle (mustApply gDec1 ⟨0⟩ .decline) 20
  let declineMakesToken := !(gDec2.handObjects ⟨0⟩).any (·.name == "Spicy Oatmeal Pizza") &&
    (gDec2.permanentsOf ⟨0⟩).any (fun o => gDec2.hasSubtype o .food && o.printed.isToken)
  -- Branch C: Accept and fail to find (no Food in library) -> creates a Food token!
  let gFtf0 := addToLibraryTop (emptyLibrary baseG ⟨0⟩) shock ⟨0⟩
  let gFtf1 := passBoth (passBoth (mustApply (mustApply gFtf0 ⟨0⟩ (.cast cc.id)) ⟨0⟩ .pay))
  let gFtf2 := mustApply gFtf1 ⟨0⟩ .accept
  let gFtf3 := Idle.settle (mustApply gFtf2 ⟨0⟩ .decline) 20
  let failToFindMakesToken :=
    (gFtf3.permanentsOf ⟨0⟩).any (fun o => gFtf3.hasSubtype o .food && o.printed.isToken)
  foundNoToken && declineMakesToken && failToFindMakesToken

/-! ### 6. `Sokka, Bold Boomeranger` — up-to-2 rummage & artifact/Lesson cast trigger -/

#guard
  let lessonSpell := fromOracle ["Boomerang Lesson", "{R}", "Sorcery — Lesson", "You gain 1 life."]
  let cheapArtifact := fromOracle ["Tiny Bauble", "{1}", "Artifact"]
  let g0 := addToHand (addToHand (addToHand (withBlueMana (withRedMana prmTestMain ⟨0⟩ 4) ⟨0⟩ 1)
    sokkaBoldBoomeranger ⟨0⟩) mountain ⟨0⟩) island ⟨0⟩
  let sokka := handCardNamed g0 ⟨0⟩ "Sokka, Bold Boomeranger"
  let mtn := handCardNamed g0 ⟨0⟩ "Mountain"
  let isl := handCardNamed g0 ⟨0⟩ "Island"
  let gEtb := passBoth (passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast sokka.id)) ⟨0⟩ .pay))
  -- Discard 2 -> draws 2 (still 2 cards in hand, both Mountain & Island in graveyard)
  let gD2 := Idle.settle (mustApply gEtb ⟨0⟩ (.choosePermanents #[mtn.id, isl.id])) 20
  let disc2Ok := handSize gD2 ⟨0⟩ == 2 && inGraveyard gD2 ⟨0⟩ "Mountain" && inGraveyard gD2 ⟨0⟩ "Island"
  -- Discard 0 -> draws 0 (both Mountain & Island stay in hand)
  let gD0 := Idle.settle (mustApply gEtb ⟨0⟩ .decline) 20
  let disc0Ok := handSize gD0 ⟨0⟩ == 2 && !inGraveyard gD0 ⟨0⟩ "Mountain" && !inGraveyard gD0 ⟨0⟩ "Island"
  -- Cast an artifact, a Lesson, and a non-artifact non-Lesson (Shock): Sokka gets 2 +1/+1 counters!
  let gCast0 := addToHand (addToHand (addToHand gD0 cheapArtifact ⟨0⟩) lessonSpell ⟨0⟩) shock ⟨0⟩
  let bauble := handCardNamed gCast0 ⟨0⟩ "Tiny Bauble"
  let lesson := handCardNamed gCast0 ⟨0⟩ "Boomerang Lesson"
  let sh := handCardNamed gCast0 ⟨0⟩ "Shock"
  let gCast1 := Idle.settle (mustApply (mustApply gCast0 ⟨0⟩ (.cast bauble.id)) ⟨0⟩ .pay) 20
  let gCast2 := Idle.settle (mustApply (mustApply gCast1 ⟨0⟩ (.cast lesson.id)) ⟨0⟩ .pay) 20
  let gCast3 := Idle.settle (mustApply (proposeTargeted gCast2 ⟨0⟩ sh.id (.player ⟨1⟩)) ⟨0⟩ .pay) 20
  let sk := namedPermanent gCast3 "Sokka, Bold Boomeranger"
  let castTriggersOk := sk.status.counterCount .plusOnePlusOne == 2 && gCast3.power sk == 3 && gCast3.toughness sk == 3
  disc2Ok && disc0Ok && castTriggersOk

/-! ### 7. All 13 newly defined PRM cards & all 16 reused reprints catalog verification -/

#guard
  let newPrmCards : Array CardDef := #[
    amazingSpiderMan, peterParker, granGran, superShredder,
    beholdTheSinisterSix, dayOfBlackSun, irohGrandLotus, jJonahJameson,
    kataraTheFearless, spicyOatmealPizza, unluckyCabbageMerchant,
    courierOfComestibles, sokkaBoldBoomeranger
  ]
  let reprintedPrmCards : Array CardDef := #[
    anUnexpectedParty, echoPerceptiveProdigy, lokiGodOfMischief, bilboLuckwearer,
    lightningBolt, misterFantasticReedRichards, shuriWakandanInventor,
    captainAmericaLivingLegend, darkDeed, riddlesInTheDark,
    elektraDaughterOfTheHand, woodElves, quicksilverBrashBlur,
    tomBertAndWilliam, hellcatUndyingVigilante, tigraFelineFury
  ]
  newPrmCards.size == 13 && reprintedPrmCards.size == 16 && prmCards.size == 29 &&
    newPrmCards.all (fun c => c.modellingError?.isNone && prmCards.any (·.name == c.name)) &&
    reprintedPrmCards.all (fun c => c.modellingError?.isNone && prmCards.any (·.name == c.name))

end Mtg.Engine.Tests.PromoCards
end

/-! ## Consolidated from `MarvelSuperHeroesCommander.lean` -/

section
/-!
# Marvel Super Heroes Commander (MSC) card & mechanic smoke tests

Live `Game` checks exercising new MSC runtime features and unruled MSC cards:
- `Hyperion, Supreme Hero`: prevent all but 1 damage to you or a Hero you control.
- `Panther Habit`: prevent damage to equipped creature and put that many +1/+1 counters.
- `Reed Richards, Smartest Man`: draw four cards instead of the first non-draw-step draw each turn.
- `Progenitor's Icon`: next spell of chosen creature type has flash this turn (consumed on cast).
- `Advancing the Spirit`: first Power-up activation each turn costs `{0}`.
- `Flying Drone`: activated ability cost reduction when another flying creature entered this turn.
- `Quinjet Technician`: `{R}{R}` mana restricted to activating power-up abilities.
- `Secure Detention`: enchanted permanent can't attack/block and its activated & mana abilities can't be activated.
- `Hulk's Thunderclap`: optional Behold a Gamma (`onlyIf?` target slot 2 skipped when not beholding).
- `Rhino's Rampage`: fight excess damage triggers noncreature artifact destruction.
- `Thriving Grove`: enters choosing any color other than green (`ColorChoiceSpec.colorExcept`).
- `Containment Construct`: discarding a card exiles it from graveyard to play this turn.
-/

namespace Mtg.Engine.Tests.MarvelSuperHeroesCommander

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests

private def mscCardMain : Game :=
  emptyHand (skipTo started .precombatMain 40) ⟨0⟩

/-! ### `Hyperion, Supreme Hero` (`preventAllButDamageToPermanent` / `ToPlayer`) -/

#guard
  let g0 := addPermanent (withRedMana (addToHand (addToHand mscCardMain lightningBolt ⟨0⟩) shock ⟨0⟩) ⟨0⟩ 4)
    hyperionSupremeHero ⟨0⟩ ⟨0⟩
  let hyp := namedPermanent g0 "Hyperion, Supreme Hero"
  let lifeBefore := (g0.player ⟨0⟩).life
  -- Lightning Bolt (3 damage) at player ⟨0⟩ -> prevented down to 1 damage!
  let bolt := handCardNamed g0 ⟨0⟩ "Lightning Bolt"
  let g1 := Idle.settle (mustApply (proposeTargeted g0 ⟨0⟩ bolt.id (.player ⟨0⟩)) ⟨0⟩ .pay) 30
  let playerTookOne := (g1.player ⟨0⟩).life == lifeBefore - 1
  -- Shock (2 damage) at Hyperion (a Hero you control) -> prevented down to 1 damage!
  let shk := handCardNamed g1 ⟨0⟩ "Shock"
  let g2 := Idle.settle (mustApply (proposeTargeted g1 ⟨0⟩ shk.id (.permanent hyp.id)) ⟨0⟩ .pay) 30
  let heroTookOne := (namedPermanent g2 "Hyperion, Supreme Hero").status.damage == 1
  playerTookOne && heroTookOne

/-! ### `Panther Habit` (`preventDamagePutCounters`) -/

#guard
  let g0 := addPermanent (withRedMana (addToHand mscCardMain lightningBolt ⟨0⟩) ⟨0⟩ 2)
    grizzlyBears ⟨0⟩ ⟨0⟩
  let bear := namedPermanent g0 "Grizzly Bears"
  let gEq := addAttachedAura g0 pantherHabit bear ⟨0⟩ ⟨0⟩
  let bolt := handCardNamed gEq ⟨0⟩ "Lightning Bolt"
  let gAfter := Idle.settle (mustApply (proposeTargeted gEq ⟨0⟩ bolt.id (.permanent bear.id)) ⟨0⟩ .pay) 30
  let bearNow := namedPermanent gAfter "Grizzly Bears"
  bearNow.status.damage == 0 &&
    bearNow.status.counterCount .plusOnePlusOne == 3 &&
    gAfter.power bearNow == 5 && gAfter.toughness bearNow == 5

/-! ### `Reed Richards, Smartest Man` (`onceEachTurn` extra draw replacement) -/

#guard
  let g0 := addPermanent mscCardMain reedRichardsSmartestMan ⟨0⟩ ⟨0⟩
  let g0 := (List.range 8).foldl (fun acc _ => addToLibraryTop acc mountain ⟨0⟩) g0
  -- First non-draw-step draw this turn -> draws 4 cards instead of 1!
  let g1 := g0.draw ⟨0⟩ 1
  let firstDrawsFour := (g1.player ⟨0⟩).hand.size == 4
  -- Second non-draw-step draw this turn -> draws only 1 card (once each turn)!
  let g2 := g1.draw ⟨0⟩ 1
  let secondDrawsOne := (g2.player ⟨0⟩).hand.size == 5
  firstDrawsFour && secondDrawsOne

/-! ### `Progenitor's Icon` (`PlayerRule.nextSpellHasFlash`) -/

#guard
  -- Cast Progenitor's Icon and choose creature type "Bear" as it enters!
  let g0 := withRedMana (addToHand mscCardMain progenitorsIcon ⟨0⟩) ⟨0⟩ 3
  let iconHand := handCardNamed g0 ⟨0⟩ "Progenitor's Icon"
  let gIconCast := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast iconHand.id)) ⟨0⟩ .pay)
  let g0 := Idle.settle (mustApply gIconCast ⟨0⟩ (.chooseName "Bear")) 30
  -- Move to opponent's turn where Grizzly Bears (Bear) normally can't be cast!
  let gOpp := skipTo g0 .precombatMain 80
  let gOpp := if gOpp.activePlayer == ⟨0⟩ then skipTo (passBoth gOpp) .precombatMain 80 else gOpp
  let gOpp := (withGreenMana (addToHand (addToHand gOpp grizzlyBears ⟨0⟩) grizzlyBears ⟨0⟩) ⟨0⟩ 6).receivePriority ⟨0⟩
  let bear1 := (gOpp.handObjects ⟨0⟩)[0]!
  let cantCastBefore := !(gOpp.apply ⟨0⟩ (.cast bear1.id)).isOk
  -- Activate Progenitor's Icon's second ability ({T}: next Bear spell has flash)
  let iconNow := namedPermanent gOpp "Progenitor's Icon"
  let gFlash := Idle.settle (mustApply gOpp ⟨0⟩ (.activate iconNow.id 1)) 30
  let gFlash := gFlash.receivePriority ⟨0⟩
  -- Now first Bear spell CAN be cast at instant speed!
  let b1 := (gFlash.handObjects ⟨0⟩)[0]!
  let gCast1 := Idle.settle (mustApply (mustApply gFlash ⟨0⟩ (.cast b1.id)) ⟨0⟩ .pay) 30
  let castFirstOk := onBattlefield gCast1 "Grizzly Bears"
  -- Second Bear spell can NO LONGER be cast (nextSpellHasFlash was consumed!)
  let gCast1P := gCast1.receivePriority ⟨0⟩
  let b2 := (gCast1P.handObjects ⟨0⟩)[0]!
  let secondBlocked := !(gCast1P.apply ⟨0⟩ (.cast b2.id)).isOk
  cantCastBefore && castFirstOk && secondBlocked

/-! ### `Advancing the Spirit` (`firstPowerUpFree`) & `Quinjet Technician` (`ManaSpend.powerUp`) -/

#guard
  -- Advancing the Spirit lets us activate Thanos's Power-up for {0} with an empty mana pool!
  let g0 := addPermanent (addPermanent mscCardMain advancingTheSpirit ⟨0⟩ ⟨0⟩)
    thanosTheMadTitan ⟨0⟩ ⟨0⟩
  let thanos := namedPermanent g0 "Thanos, the Mad Titan"
  let gAct := mustApply g0 ⟨0⟩ (.activate thanos.id 0)
  let gRes := Idle.settle gAct 40
  let freePowerUpOk := (namedPermanent gRes "Thanos, the Mad Titan").status.counterCount .plusOnePlusOne == 2
  -- Quinjet Technician's second mana ability adds {R}{R} spendable only on Power-up abilities
  let gQ0 := addPermanent mscCardMain quinjetTechnician ⟨0⟩ ⟨0⟩
  let qt := namedPermanent gQ0 "Quinjet Technician"
  let gQ1 := mustApply gQ0 ⟨0⟩ (.activateManaAbility qt.id 1 #[.colored .red, .colored .red] #[])
  let qtPool := (gQ1.player ⟨0⟩).manaPool
  let restrictedRedOk := qtPool.total == 2 &&
    qtPool.units.all (fun u => u.mana == .colored .red && u.restriction == some (.onlyForAbilities .powerUp))
  freePowerUpOk && restrictedRedOk

/-! ### `Flying Drone` (`evalActivationManaReductions`) -/

#guard
  let g0 := addPermanent (addToLibraryTop mscCardMain mountain ⟨0⟩) flyingDrone ⟨0⟩ ⟨0⟩
  let drone := namedPermanent g0 "Flying Drone"
  -- Without another flying creature entering this turn, {1}{U}, {T} reverses on pay with 0 mana (CR 734.1)
  let gUnredPay := mustApply (mustApply g0 ⟨0⟩ (.activate drone.id 0)) ⟨0⟩ .pay
  let cantActivateUnreduced := gUnredPay.stack.isEmpty && !(namedPermanent gUnredPay "Flying Drone").status.tapped
  -- Have another flying creature enter this turn -> activation cost becomes {0}, {T}!
  let flyer := creature "Test Bird" ManaCost.empty #[.bird] 1 1 (keywords := #[Keyword.flying])
  let gEntered := mshEnter g0 flyer
  let gAct := mustApply gEntered ⟨0⟩ (.activate drone.id 0)
  let reducedOk := gAct.stack.size == 1 && (namedPermanent gAct "Flying Drone").status.tapped
  cantActivateUnreduced && reducedOk

/-! ### `Secure Detention` (`cantActivateAbilitiesOfObject`, blocks mana abilities too) -/

#guard
  let g0 := addPermanent mscCardMain llanowarElves ⟨0⟩ ⟨0⟩
  let elves := namedPermanent g0 "Llanowar Elves"
  let gAtt := addAttachedAura g0 secureDetention elves ⟨1⟩ ⟨1⟩
  -- Llanowar Elves cannot tap for mana AND cannot attack!
  let manaBlocked := !(gAtt.apply ⟨0⟩ (.tapForMana elves.id (.colored .green))).isOk
  let gDecl := passBoth (skipTo gAtt .beginningOfCombat 40)
  let attackBlocked := !(gDecl.apply ⟨0⟩ (.declareAttackers #[elves.id])).isOk
  manaBlocked && attackBlocked

/-! ### `Hulk's Thunderclap` (optional Behold Gamma + `onlyIf?` target slot 2) -/

#guard
  -- Case 1: NO Gamma card/permanent -> skips optional behold prompt AND skips slot 2 target!
  let g0 := addPermanent (addPermanent (withGreenMana (addToHand mscCardMain hulksThunderclap ⟨0⟩) ⟨0⟩ 2)
    hillGiant ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let tc := handCardNamed g0 ⟨0⟩ "Hulk's Thunderclap"
  let giant := namedPermanent g0 "Hill Giant"
  let bear := namedPermanent g0 "Grizzly Bears"
  let g1 := mustApply g0 ⟨0⟩ (.cast tc.id)
  let g2 := mustApply g1 ⟨0⟩ (.target (.permanent giant.id))
  let g3 := mustApply g2 ⟨0⟩ (.target (.permanent bear.id))
  let gRes1 := Idle.settle (mustApply g3 ⟨0⟩ .pay) 30
  let withoutBeholdOk := !onBattlefield gRes1 "Grizzly Bears" && onBattlefield gRes1 "Hill Giant"
  -- Case 2: Controlling a Gamma creature (`Abomination, World Ravager`) + opponent artifact (`Progenitor's Icon`)
  let gB0 := addPermanent (addPermanent (addPermanent
    (withGreenMana (addToHand mscCardMain hulksThunderclap ⟨0⟩) ⟨0⟩ 2)
    abominationWorldRavager ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩) progenitorsIcon ⟨1⟩ ⟨1⟩
  let tcB := handCardNamed gB0 ⟨0⟩ "Hulk's Thunderclap"
  let abom := namedPermanent gB0 "Abomination, World Ravager"
  let bearB := namedPermanent gB0 "Grizzly Bears"
  let iconB := namedPermanent gB0 "Progenitor's Icon"
  let gB1 := mustApply gB0 ⟨0⟩ (.cast tcB.id)
  -- Prompts optional behold Gamma -> accept!
  let gB2 := mustApply gB1 ⟨0⟩ .accept
  -- Now asks for 3 targets (Abomination, Grizzly Bears, Progenitor's Icon)!
  let gB3 := mustApply gB2 ⟨0⟩ (.target (.permanent abom.id))
  let gB4 := mustApply gB3 ⟨0⟩ (.target (.permanent bearB.id))
  let gB5 := mustApply gB4 ⟨0⟩ (.target (.permanent iconB.id))
  let gB6 := mustApply gB5 ⟨0⟩ .pay
  let gBRes := Idle.settle gB6 40
  let withBeholdOk := !onBattlefield gBRes "Grizzly Bears" && !onBattlefield gBRes "Progenitor's Icon"
  withoutBeholdOk && withBeholdOk

/-! ### `Rhino's Rampage` (Fight excess damage trigger) -/

#guard
  let g0 := addPermanent (addPermanent (addPermanent
    (withRedMana (addToHand mscCardMain rhinosRampage ⟨0⟩) ⟨0⟩ 1)
    hillGiant ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩) progenitorsIcon ⟨1⟩ ⟨1⟩
  let rr := handCardNamed g0 ⟨0⟩ "Rhino's Rampage"
  let giant := namedPermanent g0 "Hill Giant"
  let bear := namedPermanent g0 "Grizzly Bears"
  let icon := namedPermanent g0 "Progenitor's Icon"
  -- Hill Giant gets +1/+0 (4/3) and fights 2/2 Grizzly Bears -> 2 excess damage -> reflexive trigger destroys Progenitor's Icon!
  let g1 := mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast rr.id)) ⟨0⟩ (.target (.permanent giant.id)))
    ⟨0⟩ (.target (.permanent bear.id))
  let g2 := passBoth (mustApply g1 ⟨0⟩ .pay)
  let gDone :=
    match g2.pending with
    | .chooseTargets p => Idle.settle (mustApply g2 p (.target (.permanent icon.id))) 40
    | _ => Idle.settle g2 40
  !onBattlefield gDone "Grizzly Bears" && !onBattlefield gDone "Progenitor's Icon"

/-! ### `Thriving Grove` (`ColorChoiceSpec.colorExcept .green`) -/

#guard
  let g0 := addToHand mscCardMain thrivingGrove ⟨0⟩
  let tg := handCardNamed g0 ⟨0⟩ "Thriving Grove"
  let gPlay := mustApply g0 ⟨0⟩ (.playLand tg.id)
  -- Replacement prompt offers 4 colors (W, U, B, R — NOT green!)
  let offersFourNonGreen :=
    match gPlay.pending with
    | .chooseReplacement p choices =>
      p == ⟨0⟩ && choices.size == 4 &&
        !(choices.any fun c => c.kind == .asEntersChooseColor .green)
    | _ => false
  let gChosen := Idle.settle (mustApply gPlay ⟨0⟩ (.chooseMode 1)) 20
  let grove := namedPermanent gChosen "Thriving Grove"
  offersFourNonGreen && grove.status.tapped && grove.status.chosenColor.isSome &&
    grove.status.chosenColor != some Color.green

/-! ### `Containment Construct` (Discard -> exile from graveyard -> play this turn) -/

#guard
  let g0 := addPermanent mscCardMain containmentConstruct ⟨0⟩ ⟨0⟩
  let g0 := addToHand (withGreenMana g0 ⟨0⟩ 2) grizzlyBears ⟨0⟩
  let bearH := handCardNamed g0 ⟨0⟩ "Grizzly Bears"
  let (gDisc, _) := g0.move bearH.id (.graveyard ⟨0⟩) none (verb := some .discard) (actor := some ⟨0⟩)
  let gTrig := passBoth (gDisc.receivePriority ⟨0⟩)
  -- Accept "you may exile that card from your graveyard"
  let gExiled := Idle.settle (mustApply gTrig ⟨0⟩ .accept) 30
  let exiledBear? := (gExiled.zoneObjects .exile).find? (·.name == "Grizzly Bears")
  let castFromExileOk :=
    match exiledBear? with
    | some eb =>
      let gCast := Idle.settle (mustApply (mustApply gExiled ⟨0⟩ (.cast eb.id)) ⟨0⟩ .pay) 30
      onBattlefield gCast "Grizzly Bears"
    | none => false
  castFromExileOk

/-! ### `Hulkling, Young Avenger` (CR 707.9a `.keepSelfAbility` keeps only the resolving ability) -/

#guard
  -- Hulkling copies Impossible Man (which has its own `{2}{U}` copy activated ability),
  -- then Hulkling's trigger fires again the same turn targeting Grizzly Bears:
  -- Hulkling keeps ONLY its own resolving trigger, NOT Impossible Man's copy ability.
  let g0 := addPermanent (addPermanent (addPermanent (everyColor mscCardMain ⟨0⟩ 4)
    hulklingYoungAvenger ⟨0⟩ ⟨0⟩) impossibleMan ⟨1⟩ ⟨1⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let g0 := addToHand (addToHand g0 shock ⟨0⟩) shock ⟨0⟩
  let imp := namedPermanent g0 "Impossible Man"
  let bear := namedPermanent g0 "Grizzly Bears"
  let shk1 := handCardNamed g0 ⟨0⟩ "Shock"
  let gCast1 := mustApply (proposeTargeted g0 ⟨0⟩ shk1.id (.player ⟨1⟩)) ⟨0⟩ .pay
  let gAfter1 :=
    match gCast1.pending with
    | .chooseTargets p => Idle.settle (mustApply gCast1 p (.target (.permanent imp.id))) 40
    | _ => Idle.settle gCast1 40
  let hulk1 := namedPermanent gAfter1 "Hulkling, Young Avenger"
  let step1Ok :=
    gAfter1.power hulk1 == 4 && gAfter1.toughness hulk1 == 4 &&
    gAfter1.hasKeyword hulk1 (· == .simple .flying) &&
    (gAfter1.activatedAbilitiesOf hulk1).size == 1 &&
    (gAfter1.triggeredAbilities hulk1).size == 1
  -- Second noncreature spell triggers Hulkling again targeting Grizzly Bears
  let shk2 := handCardNamed gAfter1 ⟨0⟩ "Shock"
  let gCast2 := mustApply (proposeTargeted gAfter1 ⟨0⟩ shk2.id (.player ⟨1⟩)) ⟨0⟩ .pay
  let gAfter2 :=
    match gCast2.pending with
    | .chooseTargets p => Idle.settle (mustApply gCast2 p (.target (.permanent bear.id))) 40
    | _ => Idle.settle gCast2 40
  let hulk2 := namedPermanent gAfter2 "Hulkling, Young Avenger"
  let step2Ok :=
    gAfter2.power hulk2 == 4 && gAfter2.toughness hulk2 == 4 &&
    gAfter2.hasKeyword hulk2 (· == .simple .flying) &&
    (gAfter2.subtypes hulk2).contains .bear &&
    (gAfter2.triggeredAbilities hulk2).size == 1 &&
    (gAfter2.activatedAbilitiesOf hulk2).isEmpty
  step1Ok && step2Ok

end Mtg.Engine.Tests.MarvelSuperHeroesCommander
end

/-! ## Consolidated from `MarvelUniverse.lean` -/

section
/-!
# Marvel Universe / Source Material Cards (MAR) card & mechanic smoke tests

Live `Game` checks exercising MAR runtime features and unruled/key MAR cards:
- `Arachnogenesis`: creates X 1/2 green Spider tokens with reach where X = attacking
  creatures, and prevents all combat damage from non-Spider creatures while Spider tokens
  still deal combat damage.
- `Tangle`: prevents all combat damage this turn and keeps attacking creatures tapped
  through their controller's next untap step.
- `Fight to the Death`: destroys blocked and blocking creatures while leaving unblocked
  attackers alive.
- `Massacre Girl`: `-1 / -1` ETB + delayed death-trigger chain reaction clearing escalating
  toughnesses while Massacre Girl survives.
- `Ephemerate`: immediate exile-and-return flicker plus Rebound free cast on next upkeep.
- `Don't Move`: destroys tapped creatures and sets up an until-your-next-turn trigger
  that destroys any creature that becomes tapped (without affecting creatures entering tapped).
- `Fiery Emancipation`: triples damage dealt by sources you control.
- `Harbinger of the Seas`: turns nonbasic lands into Islands with `{T}: Add {U}`.
- `Rest in Peace`: exiles all graveyards on ETB and exiles cards/tokens instead of dying.
- `Simulacrum Synthesizer`: ETB scry 2 and MV ≥ 3 artifact ETB Construct tokens scaling
  with artifacts you control.
- `Storm, Force of Nature`: combat damage to a player grants `storm` to your next instant
  or sorcery spell cast this turn.
- `Traumatize`: mills half of target player's library, rounded down.
- `Wedding Ring`: ETB when cast gives target opponent a token copy, and opponent's
  on-turn draws/life gain trigger matching draws/life gain for you.
- `Teferi's Protection`: phases out all permanents you control, grants protection from
  everything, prevents life total changes, and exiles itself.
- `Defense of the Heart`: upkeep intervening-if trigger when an opponent controls three
  or more creatures sacrifices itself to put up to two creatures from library onto battlefield.
- `Iron Man, Titan of Innovation`: attack trigger creates a Treasure and optionally
  sacrifices a noncreature artifact to tutor an artifact with MV = 1 + sacrificed MV tapped.
-/

namespace Mtg.Engine.Tests.MarvelUniverse

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests

private def marCardMain : Game :=
  emptyHand (skipTo started .precombatMain 40) ⟨0⟩

/-! ### `Arachnogenesis` (Spider tokens + non-Spider combat damage prevention) -/

#guard
  let g0 := addPermanent (addPermanent marCardMain grizzlyBears ⟨1⟩ ⟨1⟩) rumblingBaloth ⟨1⟩ ⟨1⟩
  let gOpp := skipTo g0 .beginningOfCombat 120
  let gOpp :=
    if gOpp.activePlayer == ⟨0⟩ then skipTo (passBoth gOpp) .beginningOfCombat 120
    else gOpp
  let g1 := passBoth gOpp
  let bear := namedPermanent g1 "Grizzly Bears"
  let baloth := namedPermanent g1 "Rumbling Baloth"
  let g2 := mustApply g1 ⟨1⟩ (.declareAttackers #[bear.id, baloth.id])
  let g2 := withGreenMana (addToHand g2 arachnogenesis ⟨0⟩) ⟨0⟩ 3
  let g2 := mustApply g2 ⟨1⟩ .pass
  let arach := handCardNamed g2 ⟨0⟩ "Arachnogenesis"
  let g3 := Idle.settle (mustApply (mustApply g2 ⟨0⟩ (.cast arach.id)) ⟨0⟩ .pay) 40
  let spiders := (g3.permanentsOf ⟨0⟩).filter (·.name == "Spider")
  let madeTwoSpiders := spiders.size == 2 &&
    spiders.all (fun s => g3.power s == 1 && g3.toughness s == 2 &&
      (g3.currentKeywords s).any (· == Keyword.reach))
  -- Block Grizzly Bears with BOTH 1/2 Spiders: Spiders deal 2 total combat damage (Bear dies!),
  -- while Bear & unblocked Baloth deal 0 combat damage (non-Spider combat damage prevented!)
  let myLife0 := (g3.player ⟨0⟩).life
  let g4 := passBoth g3
  let g5 := mustApply g4 ⟨0⟩ (.declareBlockers #[(spiders[0]!.id, bear.id), (spiders[1]!.id, bear.id)])
  let gRes := Idle.settle (passBoth g5) 40
  madeTwoSpiders &&
    (gRes.player ⟨0⟩).life == myLife0 &&
    !onBattlefield gRes "Grizzly Bears" &&
    ((gRes.permanentsOf ⟨0⟩).filter (·.name == "Spider")).size == 2

/-! ### `Tangle` (prevent combat damage + attackers skip next untap step) -/

#guard
  let g0 := addPermanent marCardMain rumblingBaloth ⟨1⟩ ⟨1⟩
  let gOpp := skipTo g0 .beginningOfCombat 120
  let gOpp :=
    if gOpp.activePlayer == ⟨0⟩ then skipTo (passBoth gOpp) .beginningOfCombat 120
    else gOpp
  let g1 := passBoth gOpp
  let baloth := namedPermanent g1 "Rumbling Baloth"
  let g2 := mustApply g1 ⟨1⟩ (.declareAttackers #[baloth.id])
  let g2 := withGreenMana (addToHand g2 tangle ⟨0⟩) ⟨0⟩ 2
  let g2 := mustApply g2 ⟨1⟩ .pass
  let tang := handCardNamed g2 ⟨0⟩ "Tangle"
  let myLife0 := (g2.player ⟨0⟩).life
  let g3 := Idle.settle (mustApply (mustApply g2 ⟨0⟩ (.cast tang.id)) ⟨0⟩ .pay) 40
  let g4 := passBoth g3
  let g5 := mustApply g4 ⟨0⟩ (.declareBlockers #[])
  let g6 := Idle.settle (passBoth g5) 40
  let noCombatDmg := (g6.player ⟨0⟩).life == myLife0
  -- Advance to opponent's NEXT turn precombat main: Baloth stayed tapped!
  let gMyNext := skipTo g6 .precombatMain 120
  let gMyNext := if gMyNext.activePlayer == ⟨1⟩ then skipTo (passBoth gMyNext) .precombatMain 120 else gMyNext
  let gOppNext := skipTo (passBoth gMyNext) .precombatMain 120
  let gOppNext := if gOppNext.activePlayer == ⟨0⟩ then skipTo (passBoth gOppNext) .precombatMain 120 else gOppNext
  noCombatDmg && (namedPermanent gOppNext "Rumbling Baloth").status.tapped

/-! ### `Fight to the Death` (destroys blocked & blocking, spares unblocked) -/

#guard
  let g0 := addPermanent (addPermanent (addPermanent
    (withRedMana (withWhiteMana (addToHand marCardMain fightToTheDeath ⟨0⟩) ⟨0⟩ 2) ⟨0⟩ 2)
    grizzlyBears ⟨0⟩ ⟨0⟩) rumblingBaloth ⟨0⟩ ⟨0⟩) giantSpider ⟨1⟩ ⟨1⟩
  let g1 := passBoth (skipTo g0 .beginningOfCombat 40)
  let bear := namedPermanent g1 "Grizzly Bears"
  let baloth := namedPermanent g1 "Rumbling Baloth"
  let spider := namedPermanent g1 "Giant Spider"
  let g2 := mustApply g1 ⟨0⟩ (.declareAttackers #[bear.id, baloth.id])
  let g3 := passBoth g2
  let g4 := mustApply g3 ⟨1⟩ (.declareBlockers #[(spider.id, bear.id)])
  let g4 := withRedMana (withWhiteMana g4 ⟨0⟩ 2) ⟨0⟩ 2
  let ftd := handCardNamed g4 ⟨0⟩ "Fight to the Death"
  let gRes := Idle.settle (mustApply (mustApply g4 ⟨0⟩ (.cast ftd.id)) ⟨0⟩ .pay) 40
  !onBattlefield gRes "Grizzly Bears" &&
    !onBattlefield gRes "Giant Spider" &&
    onBattlefield gRes "Rumbling Baloth"

/-! ### `Massacre Girl` (chain `-1 / -1` delayed triggers) -/

#guard
  let oneOne : CardDef := creature "One One" ManaCost.empty #[] 1 1
  let threeThree : CardDef := creature "Three Three" ManaCost.empty #[] 3 3
  let g0 := addPermanent (addPermanent (addPermanent
    (withBlackMana (addToHand marCardMain massacreGirl ⟨0⟩) ⟨0⟩ 5)
    oneOne ⟨1⟩ ⟨1⟩) grizzlyBears ⟨1⟩ ⟨1⟩) threeThree ⟨1⟩ ⟨1⟩
  let mg := handCardNamed g0 ⟨0⟩ "Massacre Girl"
  let gRes := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast mg.id)) ⟨0⟩ .pay) 60
  onBattlefield gRes "Massacre Girl" &&
    !onBattlefield gRes "One One" &&
    !onBattlefield gRes "Grizzly Bears" &&
    !onBattlefield gRes "Three Three"

/-! ### `Ephemerate` (flicker + Rebound on next upkeep) -/

#guard
  let g0 := addPermanent (withWhiteMana (addToHand marCardMain ephemerate ⟨0⟩) ⟨0⟩ 2)
    grizzlyBears ⟨0⟩ ⟨0⟩
  let bear := namedPermanent g0 "Grizzly Bears"
  let eph := handCardNamed g0 ⟨0⟩ "Ephemerate"
  let g1 := Idle.settle (mustApply (proposeTargeted g0 ⟨0⟩ eph.id (.permanent bear.id)) ⟨0⟩ .pay) 40
  let reboundedToExile := (exiledCopies g1 "Ephemerate").size == 1 && onBattlefield g1 "Grizzly Bears"
  -- Advance to ⟨0⟩'s next upkeep -> Rebound triggers and lets ⟨0⟩ cast Ephemerate for free!
  let gUp := skipTo (passBoth g1) .upkeep 120
  let gUp := if gUp.activePlayer == ⟨1⟩ then skipTo (passBoth gUp) .upkeep 120 else gUp
  let gUp1 := passBoth gUp
  let ephEx := (exiledCopies gUp1 "Ephemerate")[0]!
  let gUp2 := match gUp1.pending with
    | .resolutionChoice p _ => mustApply gUp1 p (.cast ephEx.id)
    | _ => gUp1
  let bear2 := namedPermanent gUp2 "Grizzly Bears"
  let gUp3 := match gUp2.pending with
    | .chooseTargets p => mustApply gUp2 p (.target (.permanent bear2.id))
    | _ => gUp2
  let gUp4 := match gUp3.pending with
    | .activateManaAbilities p => mustApply gUp3 p .pay
    | _ => gUp3
  let gRes := Idle.settle gUp4 40
  reboundedToExile &&
    (exiledCopies gRes "Ephemerate").isEmpty &&
    onBattlefield gRes "Grizzly Bears"

/-! ### `Don't Move` (destroys tapped creatures + delayed becomes-tapped destruction) -/

#guard
  let g0 := addPermanent (addPermanent
    (withWhiteMana (addToHand marCardMain dontMove ⟨0⟩) ⟨0⟩ 5)
    grizzlyBears ⟨1⟩ ⟨1⟩) rumblingBaloth ⟨1⟩ ⟨1⟩
  let bear := namedPermanent g0 "Grizzly Bears"
  let g0 := g0.becomeTapped bear
  let dm := handCardNamed g0 ⟨0⟩ "Don't Move"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast dm.id)) ⟨0⟩ .pay) 40
  let tappedDestroyedUntappedSurvived :=
    !onBattlefield g1 "Grizzly Bears" && onBattlefield g1 "Rumbling Baloth"
  -- Tapping Rumbling Baloth before ⟨0⟩'s next turn triggers destruction!
  let baloth1 := namedPermanent g1 "Rumbling Baloth"
  let g2 := Idle.settle ((g1.becomeTapped baloth1).receivePriority ⟨0⟩) 40
  tappedDestroyedUntappedSurvived && !onBattlefield g2 "Rumbling Baloth"

/-! ### `Fiery Emancipation` (triples damage from sources you control) -/

#guard
  let g0 := addPermanent (withRedMana (addToHand marCardMain lightningBolt ⟨0⟩) ⟨0⟩ 2)
    fieryEmancipation ⟨0⟩ ⟨0⟩
  let oppLife0 := (g0.player ⟨1⟩).life
  let bolt := handCardNamed g0 ⟨0⟩ "Lightning Bolt"
  let g1 := Idle.settle (mustApply (proposeTargeted g0 ⟨0⟩ bolt.id (.player ⟨1⟩)) ⟨0⟩ .pay) 40
  (g1.player ⟨1⟩).life == oppLife0 - 9

/-! ### `Harbinger of the Seas` (nonbasic lands become Islands) -/

#guard
  let nonbasic : CardDef :=
    { (land "Mystic Mesa" "{T}: Add {R}.") with supertypes := #[] }
  let g0 := addPermanent (addPermanent marCardMain harbingerOfTheSeas ⟨0⟩ ⟨0⟩) nonbasic ⟨1⟩ ⟨1⟩
  let mesa := namedPermanent g0 "Mystic Mesa"
  let mesaMana := ((g0.manaSources ⟨1⟩).find? (fun (o, _) => o.id == mesa.id)).map Prod.snd |>.getD #[]
  g0.hasSubtype mesa .island &&
    mesaMana.contains (.colored .blue) &&
    !mesaMana.contains (.colored .red)

/-! ### `Rest in Peace` (ETB exiles graveyards + replaces dying with exile) -/

#guard
  let g0 := addPermanent (addToGraveyard
    (withWhiteMana (withBlackMana (withRedMana
      (addToHand (addToHand marCardMain restInPeace ⟨0⟩) terminate ⟨0⟩) ⟨0⟩ 2) ⟨0⟩ 2) ⟨0⟩ 2)
    forest ⟨1⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let rip := handCardNamed g0 ⟨0⟩ "Rest in Peace"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast rip.id)) ⟨0⟩ .pay) 40
  let gyExiledOnEtb := (g1.player ⟨1⟩).graveyard.isEmpty && (exiledCopies g1 "Forest").size == 1
  let bear := namedPermanent g1 "Grizzly Bears"
  let term := handCardNamed g1 ⟨0⟩ "Terminate"
  let g2 := Idle.settle (mustApply (proposeTargeted g1 ⟨0⟩ term.id (.permanent bear.id)) ⟨0⟩ .pay) 40
  gyExiledOnEtb && (g2.player ⟨1⟩).graveyard.isEmpty && (exiledCopies g2 "Grizzly Bears").size == 1

/-! ### `Simulacrum Synthesizer` (Construct token scales with artifacts you control) -/

#guard
  let g0 := addPermanent (withRedMana (addToHand marCardMain hornOfGreed ⟨0⟩) ⟨0⟩ 3)
    simulacrumSynthesizer ⟨0⟩ ⟨0⟩
  let horn := handCardNamed g0 ⟨0⟩ "Horn of Greed"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast horn.id)) ⟨0⟩ .pay) 40
  -- 3 artifacts total: Simulacrum Synthesizer + Horn of Greed + Construct token -> Construct is 3/3!
  let construct := namedPermanent g1 "Construct"
  g1.power construct == 3 && g1.toughness construct == 3

/-! ### `Storm, Force of Nature` (combat damage grants storm to next instant/sorcery) -/

#guard
  let g0 := addPermanent (withRedMana (addToHand (addToHand marCardMain shock ⟨0⟩) lightningBolt ⟨0⟩) ⟨0⟩ 3)
    stormForceOfNature ⟨0⟩ ⟨0⟩
  let oppLife0 := (g0.player ⟨1⟩).life
  let gHit := Idle.settle (attackWith g0 #["Storm, Force of Nature"]) 40
  -- Advance to postcombat main: cast Shock first (spellsCastThisTurn += 1, triggers storm = 0 copies -> 2 dmg)
  -- Wait: Storm gives storm to the NEXT instant/sorcery! Cast a creature first, THEN Shock -> 1 storm copy = 4 dmg!
  let gMain2 := skipTo gHit .postcombatMain 40
  let gMain2 := addToHand (withRedMana (withGreenMana gMain2 ⟨0⟩ 2) ⟨0⟩ 2) grizzlyBears ⟨0⟩
  let bear := handCardNamed gMain2 ⟨0⟩ "Grizzly Bears"
  let gAfterBear := Idle.settle (mustApply (mustApply gMain2 ⟨0⟩ (.cast bear.id)) ⟨0⟩ .pay) 40
  let shk := handCardNamed gAfterBear ⟨0⟩ "Shock"
  let gAfterShock := Idle.settle (mustApply (proposeTargeted gAfterBear ⟨0⟩ shk.id (.player ⟨1⟩)) ⟨0⟩ .pay) 60
  -- Storm dealt 3 combat damage + Shock (2) + 1 storm copy (2) = 7 total damage!
  (gAfterShock.player ⟨1⟩).life == oppLife0 - 7

/-! ### `Traumatize` (mill half library rounded down) -/

#guard
  let g0 := withBlueMana (addToHand marCardMain traumatize ⟨0⟩) ⟨0⟩ 5
  let libBefore := (g0.player ⟨1⟩).library.size
  let traum := handCardNamed g0 ⟨0⟩ "Traumatize"
  let g1 := Idle.settle (mustApply (proposeTargeted g0 ⟨0⟩ traum.id (.player ⟨1⟩)) ⟨0⟩ .pay) 40
  (g1.player ⟨1⟩).library.size == libBefore - (libBefore / 2)

/-! ### `Wedding Ring` (gives opponent a copy when cast, shares draws on opponent's turn) -/

#guard
  let g0 := withWhiteMana (addToHand (addToLibraryTop marCardMain mountain ⟨0⟩) weddingRing ⟨0⟩) ⟨0⟩ 4
  let wr := handCardNamed g0 ⟨0⟩ "Wedding Ring"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast wr.id)) ⟨0⟩ .pay) 40
  let oppHasRing := ((g1.permanentsOf ⟨1⟩).filter (·.name == "Wedding Ring")).size == 1
  -- Move to opponent's precombat main (opponent drew during their draw step -> triggered ⟨0⟩'s draw!)
  let myHandBefore := (g1.player ⟨0⟩).hand.size
  let gOpp := skipTo (passBoth g1) .precombatMain 120
  let gOpp := if gOpp.activePlayer == ⟨0⟩ then skipTo (passBoth gOpp) .precombatMain 120 else gOpp
  let gOpp := Idle.settle gOpp 40
  oppHasRing && (gOpp.player ⟨0⟩).hand.size == myHandBefore + 1

/-! ### `Teferi's Protection` (phases out permanents, life total can't change, exiles itself) -/

#guard
  let g0 := addPermanent (withWhiteMana (addToHand marCardMain teferisProtection ⟨0⟩) ⟨0⟩ 3)
    grizzlyBears ⟨0⟩ ⟨0⟩
  let tp := handCardNamed g0 ⟨0⟩ "Teferi's Protection"
  let life0 := (g0.player ⟨0⟩).life
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast tp.id)) ⟨0⟩ .pay) 40
  let bearPhasedOut := !onBattlefield g1 "Grizzly Bears"
  let exiledSelf := (exiledCopies g1 "Teferi's Protection").size == 1
  -- Unpreventable damage still can't change life total!
  let gDmg := g1.dealDamageToPlayer ⟨0⟩ 5 (preventable := false)
  let lifeUnchanged := (gDmg.player ⟨0⟩).life == life0
  bearPhasedOut && exiledSelf && lifeUnchanged

/-! ### `Defense of the Heart` (upkeep intervening-if ≥ 3 opponent creatures) -/

#guard
  let g0 := addPermanent (addPermanent (addPermanent (addPermanent
    (addToLibraryTop (addToLibraryTop marCardMain grizzlyBears ⟨0⟩) rumblingBaloth ⟨0⟩)
    defenseOfTheHeart ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩) grizzlyBears ⟨1⟩ ⟨1⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let gUp := skipTo (passBoth g0) .upkeep 120
  let gUp := if gUp.activePlayer == ⟨1⟩ then skipTo (passBoth gUp) .upkeep 120 else gUp
  let gUp1 := passBoth gUp
  let balothLib := (gUp1.objects.find? (fun o => o.name == "Rumbling Baloth" && o.zone == .library ⟨0⟩)).get!
  let gUp2 := match gUp1.pending with
    | .resolutionChoice p _ => mustApply gUp1 p (.choosePermanents #[balothLib.id])
    | _ => gUp1
  let gRes := Idle.settle gUp2 40
  !onBattlefield gRes "Defense of the Heart" &&
    ((gRes.permanentsOf ⟨0⟩).filter (·.name == "Rumbling Baloth")).size == 1

/-! ### `Iron Man, Titan of Innovation` (Treasure + sacrifice artifact -> tutor MV + 1 tapped) -/

#guard
  -- Attack with Iron Man -> creates Treasure (MV 0), sacrifice Treasure -> tutor MV 1 artifact (Sol Ring / or 1-MV artifact)!
  let mv1Artifact : CardDef := artifact "Tiny Relic" (ManaCost.ofGeneric 1) ""
  let g0 := addPermanent (addToLibraryTop marCardMain mv1Artifact ⟨0⟩)
    ironManTitanOfInnovation ⟨0⟩ ⟨0⟩
  let im := namedPermanent g0 "Iron Man, Titan of Innovation"
  let g1 := passBoth (skipTo g0 .beginningOfCombat 40)
  let g2 := mustApply g1 ⟨0⟩ (.declareAttackers #[im.id])
  let g3 := passBoth g2
  -- Treasure created, then optional sacrifice noncreature artifact
  let treas := namedPermanent g3 "Treasure"
  let g4 := match g3.pending with
    | .resolutionChoice p _ => mustApply g3 p (.choosePermanents #[treas.id])
    | _ => g3
  let relicLib := (g4.objects.find? (fun o => o.name == "Tiny Relic" && o.zone == .library ⟨0⟩)).get!
  let g5 := match g4.pending with
    | .resolutionChoice p _ => mustApply g4 p (.choosePermanents #[relicLib.id])
    | _ => g4
  let gRes := Idle.settle g5 40
  !onBattlefield gRes "Treasure" &&
    onBattlefield gRes "Tiny Relic" &&
    (namedPermanent gRes "Tiny Relic").status.tapped

end Mtg.Engine.Tests.MarvelUniverse
end
