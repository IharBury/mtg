import Mtg.Engine.Catalog.Hobbit
import Mtg.Engine.Catalog.HobbitEternal
import Mtg.Engine.Tests.Common

/-!
# Shared `#guard`-free scenario fixtures

Reusable game-state and card-definition fixtures extracted from `#guard`-bearing
test suites (`Turns`, `Auras`, `Elves`, `Equipment`, `Pathmaker`, `Combat`,
`Removal`, `Mulligans`, `Adventures`, `Effects`, `AttackTriggers`, and
`Helpers`) so those suites and downstream ruling/demo check modules elaborate in
parallel instead of forming serial fixture chains.
-/

namespace Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

/-! ### Turns & Bolt / Combat Fixtures -/

def atEndStep : Game := skipTo started .end 80

/-- CR 514.3: after both players pass in the end step, cleanup does not grant
priority, so the next player's upkeep begins immediately. -/
def afterSilentCleanup : Game := passBoth atEndStep

/-- CR 601.2: a player may begin casting without mana in their pool, then
announce a target (601.2c), activate mana abilities (601.2g), then pay. -/
def boltSetup : Game :=
  addToHand (addUntappedLand started mountain) lightningBolt ⟨0⟩

def boltInHand : GameObject :=
  handCardNamed boltSetup ⟨0⟩ "Lightning Bolt"

def boltMountain : GameObject :=
  lastPermanent boltSetup

def proposedBolt : Game :=
  mustApply boltSetup ⟨0⟩ (.cast boltInHand.id)

def targetedBolt : Game :=
  mustApply proposedBolt ⟨0⟩ (.target (Target.player ⟨1⟩))

def tappedForBolt : Game :=
  mustApply targetedBolt ⟨0⟩ (.tapForMana boltMountain.id (.colored .red))

def paidBolt : Game :=
  mustApply tappedForBolt ⟨0⟩ .pay

/-- Chandra's Gray Ogre attacks; Nissa has Grizzly Bears to block. -/
def ogreVsBears : Game :=
  addPermanent (addPermanent started grayOgre ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩

def ogreDeclaredAttacker : Game :=
  let g := passBoth (skipTo ogreVsBears .beginningOfCombat 80)
  mustApply g ⟨0⟩ (.declareAttackers #[(namedPermanent g "Gray Ogre").id])

def readyToDeclareBlockers : Game :=
  passBoth ogreDeclaredAttacker

def bearsBlockOgre : Game :=
  let g := readyToDeclareBlockers
  mustApply g ⟨1⟩ (.declareBlockers #[(
    (namedPermanent g "Grizzly Bears").id,
    (namedPermanent g "Gray Ogre").id)])

/-! ### Aura Fixtures -/

/-- Gift of Strands in hand, Grizzly Bears on the battlefield, enough mana. -/
def giftSetup : Game :=
  let g := addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩
  withGreenMana (addToHand g giftOfStrands ⟨0⟩) ⟨0⟩

def proposedGift : Game :=
  proposeTargeted giftSetup ⟨0⟩
    (handCardNamed giftSetup ⟨0⟩ "Gift of Strands").id
    (Target.permanent (namedPermanent giftSetup "Grizzly Bears").id)

def paidGift : Game := mustApply proposedGift ⟨0⟩ .pay

/-- The Aura enters attached and the creature is immediately +3/+3; scry waits on the stack. -/
def giftEntered : Game := passBoth paidGift

/-! ### Elf Fixtures -/

/-- Celeborn on the battlefield, ready to attack. -/
def celebornReady : Game :=
  addPermanent started celebornTheWise ⟨0⟩ ⟨0⟩

def celebornAttackDeclared : Game :=
  let g := passBoth (skipTo celebornReady .beginningOfCombat 80)
  mustApply g ⟨0⟩ (.declareAttackers #[(namedPermanent g "Celeborn the Wise").id])

/-- Resolving the attack trigger starts scry 1. -/
def celebornScrying : Game := passBoth celebornAttackDeclared

/-- After the scry, the pump trigger uses the number of cards looked at. -/
def celebornScried : Game := keepScry celebornScrying

def weavemasterReady : Game :=
  addPermanent afterDraw woodlandWeavemaster ⟨0⟩ ⟨0⟩

/-! ### Equipment & Pathmaker Fixtures -/

/-- Grizzly Bears and Ragged Short Spear in play; a land already played so the
agent does not play a land before activating equip. -/
def spearReadyToEquip : Game :=
  let g := addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩
  let g := addPermanent g raggedShortSpear ⟨0⟩ ⟨0⟩
  let g := g.recordLandPlayed ⟨0⟩
  withRedMana g ⟨0⟩ 3

def proposedEquip : Game :=
  mustApply spearReadyToEquip ⟨0⟩
    (.activate (namedPermanent spearReadyToEquip "Ragged Short Spear").id 0)

/-- Hospitality and Grizzly Bears in play; a Forest in hand. -/
def hospitalityLandfallSetup : Game :=
  let g := addPermanent afterDraw beornsHospitality ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩
  addToHand g forest ⟨0⟩

def hospitalityLandPlayed : Game :=
  mustApply hospitalityLandfallSetup ⟨0⟩
    (.playLand (handCardNamed hospitalityLandfallSetup ⟨0⟩ "Forest").id)

/-- Pathmaker's printed setting ability uses lands you control. -/
def pathmakerWithLands : Game :=
  let g := addForests afterDraw ⟨0⟩ 2
  addPermanent g mirkwoodPathmaker ⟨0⟩ ⟨0⟩

/-- The CDA functions in hand, graveyard, and on the stack (CR 604.3). -/
def pathmakerInHand : Game :=
  addToHand (addForests afterDraw ⟨0⟩ 2) mirkwoodPathmaker ⟨0⟩

def pathmakerInGraveyard : Game :=
  addToGraveyard (addForests afterDraw ⟨0⟩ 3) mirkwoodPathmaker ⟨0⟩

/-! ### Combat & Removal Fixtures -/

def hexproofFlyer : CardDef :=
  creature "Hexproof Flyer" ManaCost.empty #[] 1 1
    (keywords := #[Keyword.flying, Keyword.hexproof])

def indestructibleBeast : CardDef :=
  creature "Indestructible Beast" ManaCost.empty #[] 2 2
    (keywords := #[Keyword.indestructible])

def smiteOn (card : CardDef) : Game :=
  let g := addPermanent afterDraw card ⟨1⟩ ⟨1⟩
  withRedMana (addToHand g smiteTheDeathless ⟨0⟩) ⟨0⟩ 2

def smiteSetup : Game := smiteOn grizzlyBears

def proposedSmite : Game :=
  mustApply smiteSetup ⟨0⟩ (.cast (handCardNamed smiteSetup ⟨0⟩ "Smite the Deathless").id)

/-- How many waiting copies of `ab` are pending. -/
def countWaitingAbility (g : Game) (ab : TriggeredAbility) : Nat :=
  g.waitingTriggers.filter (fun wt => wt.ability == ab) |>.size

/-- Mark `name` with lethal damage so the next SBA check will try to make it die. -/
def withLethal (g : Game) (name : String) : Game :=
  let o := namedPermanent g name
  setMarkedDamage g o.id 20

/-- Head of the Hunt replaces an opposing death: the die event never happens,
so Great Fierce Bee does not trigger, and no creature death is recorded. -/
def headExilesPreyBeeSilent : Game :=
  let g := addPermanent afterDraw greatFierceBee ⟨0⟩ ⟨0⟩
  let g := addPermanent g headOfTheHunt ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨1⟩ ⟨1⟩
  (withLethal g "Grizzly Bears").checkSBA

/-! ### Three-Player Mulligan Fixtures -/

/-- Three constructed seats so CR 100.1b treats the game as multiplayer. -/
def testThreeConfig : StartConfig := {
  seats := #[
    { name := "Chandra", deck := testRedDeck },
    { name := "Nissa", deck := testGreenDeck },
    { name := "Liliana", deck := testRedDeck }
  ]
  format := .constructed
  seed := 1
  startingPlayer := some 0
}

def threeDrawnHands : Game :=
  match Start.start testThreeConfig with
  | .ok g => g
  | .error e => panic! e

/-- Three-player game after opening hands, ready for Chandra's first turn. -/
def threeStarted : Game := keepOpeningHands threeDrawnHands 16

/-! ### Adventure Fixtures -/

/-- Smaug in hand, an opposing creature, and enough mana for either face. -/
def smaugSetup : Game :=
  let g := addPermanent afterDraw grizzlyBears ⟨1⟩ ⟨1⟩
  withRedMana (addToHand g smaugTheGreatCalamity ⟨0⟩) ⟨0⟩ 7

def proposedSpewFlame : Game :=
  mustApply smaugSetup ⟨0⟩
    (.castAdventure (handCardNamed smaugSetup ⟨0⟩ "Smaug, the Great Calamity").id)

def targetedSpewFlame : Game :=
  mustApply proposedSpewFlame ⟨0⟩
    (.target (Target.permanent (namedPermanent proposedSpewFlame "Grizzly Bears").id))

def paidSpewFlame : Game := mustApply targetedSpewFlame ⟨0⟩ .pay

def resolvedSpewFlame : Game := passBoth paidSpewFlame

def exiledSmaug (g : Game) : GameObject :=
  match g.objects.find? (fun o => o.zone == .exile && o.name == "Smaug, the Great Calamity") with
  | some o => o
  | none => panic! "expected Smaug, the Great Calamity in exile"

/-! ### Effects Fixtures -/

/-- Recruit draws, then a nonland discard creates a Human Soldier token. -/
def instructorEntered : Game :=
  (addToHand started lightningBolt ⟨0⟩).beginRecruit ⟨0⟩

def instructorRecruited : Game :=
  mustApply instructorEntered ⟨0⟩
    (.discard (handCardNamed instructorEntered ⟨0⟩ "Lightning Bolt").id)

/-! ### Attack-Trigger Fixtures -/

def galionAndElves : Game :=
  addPermanent (addPermanent started galionElvenkingsButler ⟨0⟩ ⟨0⟩) llanowarElves ⟨0⟩ ⟨0⟩

def galionAttackDeclared : Game :=
  let g := passBoth (skipTo galionAndElves .beginningOfCombat 80)
  mustApply g ⟨0⟩ (.declareAttackers #[(namedPermanent g "Galion, Elvenking's Butler").id])

def galionTargeted : Game :=
  mustApply galionAttackDeclared ⟨0⟩
    (.target (Target.permanent (namedPermanent galionAttackDeclared "Llanowar Elves").id))

def galionResolved : Game := passBoth galionTargeted

/-- Counters on the target apply after the new base (CR 613.4c–d). -/
def galionOnCounteredElves : Game :=
  let g := galionAndElves
  let elves := namedPermanent g "Llanowar Elves"
  let g := g.recordPutCounters elves.id .plusOnePlusOne 1
  let g := passBoth (skipTo g .beginningOfCombat 80)
  let g := mustApply g ⟨0⟩
    (.declareAttackers #[(namedPermanent g "Galion, Elvenking's Butler").id])
  let g := mustApply g ⟨0⟩
    (.target (Target.permanent (namedPermanent g "Llanowar Elves").id))
  passBoth g

/-- Uses Galion's actual P/T at resolution, including pumps (CR 613.4b ruling). -/
def galionPumpedResolved : Game :=
  let g := galionAndElves
  let g := g.applyEffect ⟨0⟩ (Effect.pump 2 2)
    #[Target.permanent (namedPermanent g "Galion, Elvenking's Butler").id]
  let g := passBoth (skipTo g .beginningOfCombat 80)
  let g := mustApply g ⟨0⟩
    (.declareAttackers #[(namedPermanent g "Galion, Elvenking's Butler").id])
  let g := mustApply g ⟨0⟩
    (.target (Target.permanent (namedPermanent g "Llanowar Elves").id))
  passBoth g

/-- Later changes to Galion do not update the other creature. -/
def galionPumpedAfterResolve : Game :=
  galionResolved.applyEffect ⟨0⟩ (Effect.pump 3 0)
    #[Target.permanent (namedPermanent galionResolved "Galion, Elvenking's Butler").id]

/-! ### Helper Fixtures -/

def withWarg : Game := addPermanent started raveningWarg ⟨0⟩ ⟨0⟩
def withGollum : Game := addPermanent started gollumSilentSlinker ⟨0⟩ ⟨0⟩

end Mtg.Engine.Tests
