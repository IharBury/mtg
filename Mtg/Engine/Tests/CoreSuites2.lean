import Mtg.Engine.Agent
import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.Hobbit
import Mtg.Engine.Catalog.HobbitEternal
import Mtg.Engine.Game
import Mtg.Engine.Tests.Builders
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.SharedFixtures
import Mtg.Engine.Catalog.MarvelSuperHeroes
import Mtg.Engine.Tests.RulingFixtures
import Mtg.Engine.Fixture

/-! ## Consolidated from `Elves.lean` -/

section
/-!
# Elf lords, scry pumps, and restricted-mana abilities.
-/

namespace Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

/- Elvish Archdruid: other Elves get +1/+1, and `{T}: Add {G}` per Elf. -/

def archAndElves : Game :=
  addPermanent (addPermanent started elvishArchdruid ⟨0⟩ ⟨0⟩) llanowarElves ⟨0⟩ ⟨0⟩

def archAndBears : Game :=
  addPermanent (addPermanent started elvishArchdruid ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩

def archAndOppElves : Game :=
  addPermanent (addPermanent started elvishArchdruid ⟨0⟩ ⟨0⟩) llanowarElves ⟨1⟩ ⟨1⟩

def archAlone : Game := addPermanent started elvishArchdruid ⟨0⟩ ⟨0⟩

#guard archAndElves.power (namedPermanent archAndElves "Llanowar Elves") == 2
#guard archAndElves.toughness (namedPermanent archAndElves "Llanowar Elves") == 2
#guard archAndElves.snapshotPower (namedPermanent archAndElves "Llanowar Elves") == 2
#guard archAndElves.snapshotToughness (namedPermanent archAndElves "Llanowar Elves") == 2
#guard archAndElves.power (namedPermanent archAndElves "Elvish Archdruid") == 2
#guard archAndElves.toughness (namedPermanent archAndElves "Elvish Archdruid") == 2
#guard (archAndElves.pumpOf (namedPermanent archAndElves "Llanowar Elves")).1 == 0
#guard archAndBears.power (namedPermanent archAndBears "Grizzly Bears") == 2
#guard archAndOppElves.power (namedPermanent archAndOppElves "Llanowar Elves") == 1
#guard archAlone.power (namedPermanent archAlone "Elvish Archdruid") == 2
#guard archAndElves.countSubtype ⟨0⟩ .elf == 2
#guard archAndElves.countCreaturesControlledBy ⟨0⟩ == 2
#guard archAndOppElves.countCreaturesControlledBy ⟨0⟩ == 1
#guard (archAndElves.pickTeamworkCreatures ⟨0⟩ 2).size == 1
#guard (archAndElves.pickTeamworkCreatures ⟨0⟩ 3).size == 2
#guard (archAndElves.availableMana ⟨0⟩).green == 3
#guard (archAlone.availableMana ⟨0⟩).green == 1
#guard (archAndOppElves.availableMana ⟨0⟩).green == 1
#guard (archAndBears.availableMana ⟨0⟩).green == 1

/-- Two Archdruids pump each other (CR 604.2). -/
def twoArchdruids : Game :=
  addPermanent (addPermanent started elvishArchdruid ⟨0⟩ ⟨0⟩) elvishArchdruid ⟨0⟩ ⟨0⟩

#guard
  let elves := twoArchdruids.battlefield.filter (fun o => o.name == "Elvish Archdruid")
  elves.size == 2 &&
    elves.all (fun o => twoArchdruids.power o == 3 && twoArchdruids.toughness o == 3)
#guard (twoArchdruids.availableMana ⟨0⟩).green == 4

/-- The +1/+1 is a continuous effect, so it does not wear off in cleanup. -/
def afterArchCleanup : Game := passBoth (skipTo archAndElves .end 80)

#guard afterArchCleanup.power (namedPermanent afterArchCleanup "Llanowar Elves") == 2
#guard (afterArchCleanup.pumpOf (namedPermanent afterArchCleanup "Llanowar Elves")).1 == 0

/-- A 0/0 Elf survives while Archdruid is in play, and dies when it leaves. -/
def zeroElf : CardDef :=
  creature "Zero Elf" ManaCost.empty #[.elf] 0 0

def zeroElfWithArch : Game :=
  addPermanent (addPermanent started elvishArchdruid ⟨0⟩ ⟨0⟩) zeroElf ⟨0⟩ ⟨0⟩

#guard zeroElfWithArch.power (namedPermanent zeroElfWithArch "Zero Elf") == 1
#guard zeroElfWithArch.toughness (namedPermanent zeroElfWithArch "Zero Elf") == 1
#guard (zeroElfWithArch.checkSBA).battlefield.any (fun o => o.name == "Zero Elf")

def zeroElfArchLeaves : Game :=
  let id := (namedPermanent zeroElfWithArch "Elvish Archdruid").id
  let (g, _) := zeroElfWithArch.move id (.graveyard ⟨0⟩) none
  g.checkSBA

#guard !(zeroElfArchLeaves.battlefield.any (fun o => o.name == "Zero Elf"))
#guard zeroElfArchLeaves.log.any (fun s => mentions s "dies (toughness 0)")

/-- Combat uses the lord's pumped power. -/
def afterArchdruidCombat : Game :=
  let g := passBoth (skipTo archAndElves .beginningOfCombat 80)
  let g := mustApply g ⟨0⟩ (.declareAttackers #[(namedPermanent g "Llanowar Elves").id])
  let g := passBoth g
  let g := mustApply g ⟨1⟩ (.declareBlockers #[])
  passBoth g

#guard afterArchdruidCombat.log.any (fun s =>
  mentions s "Llanowar Elves deals 2 combat damage to Nissa")
#guard (afterArchdruidCombat.player ⟨1⟩).life == 18

/-- Tapping Archdruid alone adds {G} for itself. -/
def tappedArchAlone : Game :=
  mustApply archAlone ⟨0⟩
    (.tapForMana (namedPermanent archAlone "Elvish Archdruid").id (.colored .green))

#guard (tappedArchAlone.player ⟨0⟩).manaPool.green == 1
#guard (namedPermanent tappedArchAlone "Elvish Archdruid").status.tapped
#guard tappedArchAlone.log.any (fun s => mentions s "taps Elvish Archdruid for green")
#guard !(tappedArchAlone.log.any (fun s => mentions s "green ×"))

/-- Tapping Archdruid with another Elf adds {G}{G}. -/
def tappedArchAndElves : Game :=
  mustApply archAndElves ⟨0⟩
    (.tapForMana (namedPermanent archAndElves "Elvish Archdruid").id (.colored .green))

#guard (tappedArchAndElves.player ⟨0⟩).manaPool.green == 2
#guard (namedPermanent tappedArchAndElves "Elvish Archdruid").status.tapped
#guard !(namedPermanent tappedArchAndElves "Llanowar Elves").status.tapped
#guard tappedArchAndElves.log.any (fun s => mentions s "taps Elvish Archdruid for green ×2")
#guard (tappedArchAndElves.manaSources ⟨0⟩).size == 1
#guard (tappedArchAndElves.availableMana ⟨0⟩).green == 3

/-- Opponent Elves do not count toward the mana ability. -/
def tappedArchAndOppElves : Game :=
  mustApply archAndOppElves ⟨0⟩
    (.tapForMana (namedPermanent archAndOppElves "Elvish Archdruid").id (.colored .green))

#guard (tappedArchAndOppElves.player ⟨0⟩).manaPool.green == 1

-- Summoning sickness still stops the mana ability (CR 302.6).
#guard
  let g := addSickPermanent afterDraw elvishArchdruid ⟨0⟩ ⟨0⟩
  let o := namedPermanent g "Elvish Archdruid"
  match g.tapForMana ⟨0⟩ o.id (.colored .green) with
  | .error msg => mentions msg "summoning sickness"
  | .ok _ => false

/-- Available mana from Archdruid plus Elves pays {2}{G}; the agent casts it. -/
def agentArchdruidMana : Game :=
  let g := clearHandPlayedLand afterDraw ⟨0⟩
  let g := addPermanent g elvishArchdruid ⟨0⟩ ⟨0⟩
  let g := addPermanent g llanowarElves ⟨0⟩ ⟨0⟩
  addToHand g centaurCourser ⟨0⟩

#guard (agentArchdruidMana.availableMana ⟨0⟩).canPay centaurCourser.manaCost
#guard
  let g := clearHandPlayedLand afterDraw ⟨0⟩
  let g := addPermanent g llanowarElves ⟨0⟩ ⟨0⟩
  let g := addPermanent g elvishMystic ⟨0⟩ ⟨0⟩
  let g := addToHand g centaurCourser ⟨0⟩
  !((g.availableMana ⟨0⟩).canPay centaurCourser.manaCost)
#guard
  match Agent.choose agentArchdruidMana ⟨0⟩ with
  | some (.cast id) => (agentArchdruidMana.object! id).name == "Centaur Courser"
  | _ => false

/- Mirkwood Elk: trample and enters-or-attacks return an Elf from the graveyard
(CR 603.6a / 508.3a / 119.3). -/

#guard mirkwoodElk.triggeredAbilities == #[.onEnterOrAttackReturnElfGainLife]
#guard KeywordAbility.hasTrample mirkwoodElk.keywords
#guard mirkwoodElk.power == some (.fixed 6)
#guard mirkwoodElk.toughness == some (.fixed 6)

/-- Mirkwood Elk in hand, an Elf in the graveyard, and enough mana to cast it. -/
def elkSetup : Game :=
  let g := addToGraveyard afterDraw llanowarElves ⟨0⟩
  withGreenMana (addToHand g mirkwoodElk ⟨0⟩) ⟨0⟩ 6

#guard elkSetup.canCast ⟨0⟩ (handCardNamed elkSetup ⟨0⟩ "Mirkwood Elk")
#guard elkSetup.asSorcery? ⟨0⟩
#guard mirkwoodElk.hasSorcerySpeed
#guard elkSetup.hasSubtype (namedGraveyardCard elkSetup ⟨0⟩ "Llanowar Elves") .elf
#guard (elkSetup.legalTriggerTargets ⟨0⟩ .onEnterOrAttackReturnElfGainLife).contains
  (Target.card (namedGraveyardCard elkSetup ⟨0⟩ "Llanowar Elves").id)

def proposedElk : Game :=
  mustApply elkSetup ⟨0⟩ (.cast (handCardNamed elkSetup ⟨0⟩ "Mirkwood Elk").id)

#guard proposedElk.pending == .activateManaAbilities ⟨0⟩
#guard proposedElk.log.any (fun s => mentions s "begins casting Mirkwood Elk")

def paidElk : Game := mustApply proposedElk ⟨0⟩ .pay

#guard paidElk.stack.size == 1
#guard paidElk.hasPriority ⟨0⟩
#guard paidElk.log.any (fun s => mentions s "casts Mirkwood Elk")

/-- The creature enters; the trigger waits for a graveyard Elf (CR 603.3d). -/
def elkEntered : Game := passBoth paidElk

#guard (namedPermanent elkEntered "Mirkwood Elk").printed.power == some (.fixed 6)
#guard elkEntered.power (namedPermanent elkEntered "Mirkwood Elk") == 6
#guard elkEntered.toughness (namedPermanent elkEntered "Mirkwood Elk") == 6
#guard KeywordAbility.hasTrample (namedPermanent elkEntered "Mirkwood Elk").printed.keywords
#guard elkEntered.stack.size == 1
#guard (elkEntered.object! elkEntered.stack.back!.objectId).triggeredAbility ==
  some .onEnterOrAttackReturnElfGainLife
#guard (elkEntered.object! elkEntered.stack.back!.objectId).sourceId ==
  some (namedPermanent elkEntered "Mirkwood Elk").id
#guard elkEntered.stack.back!.targets.isEmpty
#guard elkEntered.pending == .chooseTargets ⟨0⟩
#guard elkEntered.actor == some ⟨0⟩
#guard !elkEntered.hasPriority ⟨0⟩
#guard elkEntered.log.any (fun s => mentions s "enters the battlefield")
#guard elkEntered.log.any (fun s => mentions s "enters trigger is put on the stack")
#guard elkEntered.log.any (fun s => mentions s "must choose a target (CR 603.3d")

-- The trigger cannot target a player, a battlefield creature, or a permanent id
-- of the graveyard card.
#guard
  match elkEntered.apply ⟨0⟩ (.target (Target.player ⟨1⟩)) with
  | .error msg => mentions msg "Illegal target"
  | .ok _ => false
#guard
  match elkEntered.apply ⟨0⟩
      (.target (Target.permanent (namedPermanent elkEntered "Mirkwood Elk").id)) with
  | .error msg => mentions msg "Illegal target"
  | .ok _ => false
#guard
  match elkEntered.apply ⟨0⟩
      (.target (Target.permanent (namedGraveyardCard elkEntered ⟨0⟩ "Llanowar Elves").id)) with
  | .error msg => mentions msg "Illegal target"
  | .ok _ => false

-- The heuristic returns the Elf from the graveyard.
#guard
  match Agent.choose elkEntered ⟨0⟩ with
  | some (.target (Target.card tid)) =>
    (elkEntered.object! tid).name == "Llanowar Elves"
  | _ => false

def elkTargeted : Game :=
  mustApply elkEntered ⟨0⟩
    (.target (Target.card (namedGraveyardCard elkEntered ⟨0⟩ "Llanowar Elves").id))

#guard elkTargeted.pending == .none
#guard elkTargeted.hasPriority ⟨0⟩
#guard elkTargeted.stack.back!.targets ==
  #[Target.card (namedGraveyardCard elkTargeted ⟨0⟩ "Llanowar Elves").id]
#guard elkTargeted.log.any (fun s =>
  mentions s "chooses Llanowar Elves as a target (CR 601.2c)")

def elkResolved : Game := passBoth elkTargeted

#guard elkResolved.stack.isEmpty
#guard (elkResolved.player ⟨0⟩).life == 21
#guard (elkResolved.handObjects ⟨0⟩).any (fun o => o.name == "Llanowar Elves")
#guard !(elkResolved.objects.any (fun o =>
  o.name == "Llanowar Elves" && o.zone == .graveyard ⟨0⟩))
#guard elkResolved.log.any (fun s => mentions s "Llanowar Elves is returned to Chandra's hand")
#guard elkResolved.log.any (fun s => mentions s "Chandra gains 1 life (21 life)")
#guard elkResolved.battlefield.any (fun o => o.name == "Mirkwood Elk")

-- The trigger still returns the Elf if Mirkwood Elk has left (CR 113.7a).
def elkLeftBeforeTrigger : Game :=
  let id := (namedPermanent elkTargeted "Mirkwood Elk").id
  let (g, _) := elkTargeted.move id (.graveyard ⟨0⟩) none
  passBoth g

#guard (elkLeftBeforeTrigger.player ⟨0⟩).life == 21
#guard (elkLeftBeforeTrigger.handObjects ⟨0⟩).any (fun o => o.name == "Llanowar Elves")
#guard !(elkLeftBeforeTrigger.battlefield.any (fun o => o.name == "Mirkwood Elk"))

-- If the targeted card leaves the graveyard, nothing happens (CR 608.2b).
def elkTargetLeft : Game :=
  let id := (namedGraveyardCard elkTargeted ⟨0⟩ "Llanowar Elves").id
  let (g, _) := elkTargeted.move id .exile none
  passBoth g

#guard (elkTargetLeft.player ⟨0⟩).life == 20
#guard !(elkTargetLeft.handObjects ⟨0⟩).any (fun o => o.name == "Llanowar Elves")
#guard elkTargetLeft.log.any (fun s => mentions s "no longer in the graveyard")
#guard elkTargetLeft.objects.any (fun o => o.name == "Llanowar Elves" && o.zone == .exile)

/-- No Elf in the graveyard: the trigger is removed (CR 603.3d). -/
def elkNoTargetEntered : Game :=
  let g := withGreenMana (addToHand afterDraw mirkwoodElk ⟨0⟩) ⟨0⟩ 6
  let g := mustApply g ⟨0⟩ (.cast (handCardNamed g ⟨0⟩ "Mirkwood Elk").id)
  let g := mustApply g ⟨0⟩ .pay
  passBoth g

#guard elkNoTargetEntered.stack.isEmpty
#guard elkNoTargetEntered.pending == .none
#guard elkNoTargetEntered.battlefield.any (fun o => o.name == "Mirkwood Elk")
#guard elkNoTargetEntered.log.any (fun s =>
  mentions s "enters trigger is removed from the stack (no legal target)")
#guard (elkNoTargetEntered.player ⟨0⟩).life == 20

-- A non-Elf in the graveyard is not a legal target.
#guard
  let g := addToGraveyard afterDraw grizzlyBears ⟨0⟩
  let g := withGreenMana (addToHand g mirkwoodElk ⟨0⟩) ⟨0⟩ 6
  let g := mustApply g ⟨0⟩ (.cast (handCardNamed g ⟨0⟩ "Mirkwood Elk").id)
  let g := mustApply g ⟨0⟩ .pay
  let g := passBoth g
  g.stack.isEmpty &&
    g.log.any (fun s => mentions s "no legal target") &&
    !(g.legalTriggerTargets ⟨0⟩ .onEnterOrAttackReturnElfGainLife).contains
      (Target.card (namedGraveyardCard (addToGraveyard afterDraw grizzlyBears ⟨0⟩)
        ⟨0⟩ "Grizzly Bears").id)

-- An Elf in an opponent's graveyard is not a legal target.
#guard
  let g := addToGraveyard afterDraw llanowarElves ⟨1⟩
  (g.legalTriggerTargets ⟨0⟩ .onEnterOrAttackReturnElfGainLife).isEmpty

/-- Two Elves: life equals the chosen card's power; the heuristic picks the last. -/
def elkTwoElvesEntered : Game :=
  let g := addToGraveyard afterDraw llanowarElves ⟨0⟩
  let g := addToGraveyard g galadhrimGuide ⟨0⟩
  let g := withGreenMana (addToHand g mirkwoodElk ⟨0⟩) ⟨0⟩ 6
  let g := mustApply g ⟨0⟩ (.cast (handCardNamed g ⟨0⟩ "Mirkwood Elk").id)
  let g := mustApply g ⟨0⟩ .pay
  passBoth g

#guard elkTwoElvesEntered.pending == .chooseTargets ⟨0⟩
#guard (elkTwoElvesEntered.legalTriggerTargets ⟨0⟩ .onEnterOrAttackReturnElfGainLife).size == 2
#guard
  match Agent.choose elkTwoElvesEntered ⟨0⟩ with
  | some (.target (Target.card tid)) =>
    (elkTwoElvesEntered.object! tid).name == "Galadhrim Guide"
  | _ => false

def elkGuideResolved : Game :=
  let g := mustApply elkTwoElvesEntered ⟨0⟩
    (.target (Target.card (namedGraveyardCard elkTwoElvesEntered ⟨0⟩ "Galadhrim Guide").id))
  passBoth g

#guard (elkGuideResolved.player ⟨0⟩).life == 23
#guard (elkGuideResolved.handObjects ⟨0⟩).any (fun o => o.name == "Galadhrim Guide")
#guard (elkGuideResolved.objects.any (fun o =>
  o.name == "Llanowar Elves" && o.zone == .graveyard ⟨0⟩))
#guard elkGuideResolved.log.any (fun s => mentions s "Chandra gains 3 life (23 life)")

def elkElvesResolved : Game :=
  let g := mustApply elkTwoElvesEntered ⟨0⟩
    (.target (Target.card (namedGraveyardCard elkTwoElvesEntered ⟨0⟩ "Llanowar Elves").id))
  passBoth g

#guard (elkElvesResolved.player ⟨0⟩).life == 21
#guard (elkElvesResolved.handObjects ⟨0⟩).any (fun o => o.name == "Llanowar Elves")
#guard (elkElvesResolved.objects.any (fun o =>
  o.name == "Galadhrim Guide" && o.zone == .graveyard ⟨0⟩))

/-- Mirkwood Elk already in play so it can attack (no ETB from `addPermanent`). -/
def elkOnBattlefield : Game :=
  addToGraveyard (addPermanent started mirkwoodElk ⟨0⟩ ⟨0⟩) llanowarElves ⟨0⟩

def elkAttackDeclared : Game :=
  let g := passBoth (skipTo elkOnBattlefield .beginningOfCombat 80)
  mustApply g ⟨0⟩ (.declareAttackers #[(namedPermanent g "Mirkwood Elk").id])

#guard elkAttackDeclared.pending == .chooseTargets ⟨0⟩
#guard elkAttackDeclared.stack.size == 1
#guard (elkAttackDeclared.object! elkAttackDeclared.stack.back!.objectId).triggeredAbility ==
  some .onEnterOrAttackReturnElfGainLife
#guard (elkAttackDeclared.object! elkAttackDeclared.stack.back!.objectId).sourceId ==
  some (namedPermanent elkAttackDeclared "Mirkwood Elk").id
#guard elkAttackDeclared.stack.back!.targets.isEmpty
#guard elkAttackDeclared.log.any (fun s => mentions s "attack trigger is put on the stack")
#guard elkAttackDeclared.log.any (fun s => mentions s "must choose a target (CR 603.3d")
#guard !elkAttackDeclared.hasPriority ⟨0⟩
#guard elkAttackDeclared.actor == some ⟨0⟩
#guard (namedPermanent elkAttackDeclared "Mirkwood Elk").status.attacking

#guard
  match Agent.choose elkAttackDeclared ⟨0⟩ with
  | some (.target (Target.card tid)) =>
    (elkAttackDeclared.object! tid).name == "Llanowar Elves"
  | _ => false

def elkAttackResolved : Game :=
  let g := mustApply elkAttackDeclared ⟨0⟩
    (.target (Target.card (namedGraveyardCard elkAttackDeclared ⟨0⟩ "Llanowar Elves").id))
  passBoth g

#guard elkAttackResolved.stack.isEmpty
#guard (elkAttackResolved.player ⟨0⟩).life == 21
#guard (elkAttackResolved.handObjects ⟨0⟩).any (fun o => o.name == "Llanowar Elves")
#guard elkAttackResolved.log.any (fun s => mentions s "Chandra gains 1 life")
#guard (namedPermanent elkAttackResolved "Mirkwood Elk").status.attacking

/-- Attack with no Elf in the graveyard removes the trigger (CR 603.3d). -/
def elkAttackNoTarget : Game :=
  let g := addPermanent started mirkwoodElk ⟨0⟩ ⟨0⟩
  let g := passBoth (skipTo g .beginningOfCombat 80)
  mustApply g ⟨0⟩ (.declareAttackers #[(namedPermanent g "Mirkwood Elk").id])

#guard elkAttackNoTarget.stack.isEmpty
#guard elkAttackNoTarget.pending == .none
#guard elkAttackNoTarget.hasPriority ⟨0⟩
#guard elkAttackNoTarget.log.any (fun s =>
  mentions s "attack trigger is removed from the stack (no legal target)")
#guard (namedPermanent elkAttackNoTarget "Mirkwood Elk").status.attacking

/-- Printed trample assigns leftover combat damage (6/6 vs 2/2 Bears). -/
def afterElkTrampleCombat : Game :=
  let g := addPermanent (addPermanent started mirkwoodElk ⟨0⟩ ⟨0⟩)
    grizzlyBears ⟨1⟩ ⟨1⟩
  let g := passBoth (skipTo g .beginningOfCombat 80)
  let g := mustApply g ⟨0⟩ (.declareAttackers #[(namedPermanent g "Mirkwood Elk").id])
  let g := passBoth g
  let g := mustApply g ⟨1⟩ (.declareBlockers #[(
    (namedPermanent g "Grizzly Bears").id,
    (namedPermanent g "Mirkwood Elk").id)])
  passBoth g

#guard afterElkTrampleCombat.log.any (fun s =>
  mentions s "Mirkwood Elk deals 2 combat damage to Grizzly Bears")
#guard afterElkTrampleCombat.log.any (fun s =>
  mentions s "Mirkwood Elk tramples for 4 to Nissa")
#guard (afterElkTrampleCombat.player ⟨1⟩).life == 16
#guard !(afterElkTrampleCombat.battlefield.any (fun o => o.name == "Grizzly Bears"))

-- The agent casts Mirkwood Elk when that is the playable spell.
def agentElkOnly : Game :=
  let g := clearHandPlayedLand afterDraw ⟨0⟩
  let g := addToGraveyard g llanowarElves ⟨0⟩
  withGreenMana (addToHand g mirkwoodElk ⟨0⟩) ⟨0⟩ 6

#guard
  match Agent.choose agentElkOnly ⟨0⟩ with
  | some (.cast id) => (agentElkOnly.object! id).name == "Mirkwood Elk"
  | _ => false

/- Celeborn the Wise: attack with Elves to scry 1; whenever you scry, +1/+1
per card looked at. -/

#guard celebornTheWise.triggeredAbilities ==
  #[.onAttackWithElvesScry 1, .onScryPumpSelfForEachLookedAt]
#guard celebornTheWise.subtypes.any (· == "Elf")

#guard celebornAttackDeclared.stack.size == 1
#guard (celebornAttackDeclared.object! celebornAttackDeclared.stack.back!.objectId).triggeredAbility ==
  some (.onAttackWithElvesScry 1)
#guard (celebornAttackDeclared.object! celebornAttackDeclared.stack.back!.objectId).sourceId ==
  some (namedPermanent celebornAttackDeclared "Celeborn the Wise").id
#guard celebornAttackDeclared.log.any (fun s => mentions s "attack trigger is put on the stack")
#guard celebornAttackDeclared.hasPriority ⟨0⟩
#guard celebornAttackDeclared.power (namedPermanent celebornAttackDeclared "Celeborn the Wise") == 3

#guard
  match celebornScrying.pending with
  | .scry ⟨0⟩ 1 _ => true
  | _ => false
#guard celebornScrying.stack.size == 1
#guard celebornScrying.log.any (fun s => mentions s "scries 1")
#guard !celebornScrying.hasPriority ⟨0⟩

#guard celebornScried.pending == .none
#guard celebornScried.stack.size == 1
#guard (celebornScried.object! celebornScried.stack.back!.objectId).triggeredAbility ==
  some .onScryPumpSelfForEachLookedAt
#guard celebornScried.lastKnownPowerOf? celebornScried.stack.back!.objectId == some 1
#guard celebornScried.log.any (fun s => mentions s "scry trigger is put on the stack")
#guard celebornScried.hasPriority ⟨0⟩
#guard celebornScried.power (namedPermanent celebornScried "Celeborn the Wise") == 3

def celebornPumped : Game := passBoth celebornScried

#guard celebornPumped.stack.isEmpty
#guard celebornPumped.power (namedPermanent celebornPumped "Celeborn the Wise") == 4
#guard celebornPumped.toughness (namedPermanent celebornPumped "Celeborn the Wise") == 4
#guard (celebornPumped.pumpOf (namedPermanent celebornPumped "Celeborn the Wise")).1 == 1
#guard (celebornPumped.pumpOf (namedPermanent celebornPumped "Celeborn the Wise")).2 == 1
#guard celebornPumped.log.any (fun s => mentions s "gets +1/+1 until end of turn")

/-- Two Elves attacking still put only one scry trigger on the stack. -/
def celebornTwoElvesDeclared : Game :=
  let g := addPermanent celebornReady llanowarElves ⟨0⟩ ⟨0⟩
  let g := passBoth (skipTo g .beginningOfCombat 80)
  mustApply g ⟨0⟩ (.declareAttackers #[
    (namedPermanent g "Celeborn the Wise").id,
    (namedPermanent g "Llanowar Elves").id])

#guard celebornTwoElvesDeclared.stack.size == 1
#guard (celebornTwoElvesDeclared.object! celebornTwoElvesDeclared.stack.back!.objectId).triggeredAbility ==
  some (.onAttackWithElvesScry 1)

/-- An Elf attacking while Celeborn stays back still triggers. -/
def celebornElvesAttackAlone : Game :=
  let g := addPermanent celebornReady llanowarElves ⟨0⟩ ⟨0⟩
  let g := passBoth (skipTo g .beginningOfCombat 80)
  mustApply g ⟨0⟩ (.declareAttackers #[(namedPermanent g "Llanowar Elves").id])

#guard celebornElvesAttackAlone.stack.size == 1
#guard (celebornElvesAttackAlone.object! celebornElvesAttackAlone.stack.back!.objectId).sourceId ==
  some (namedPermanent celebornElvesAttackAlone "Celeborn the Wise").id

/-- Attacking with only a non-Elf does not trigger. -/
def celebornBearsAttack : Game :=
  let g := addPermanent celebornReady grizzlyBears ⟨0⟩ ⟨0⟩
  let g := passBoth (skipTo g .beginningOfCombat 80)
  mustApply g ⟨0⟩ (.declareAttackers #[(namedPermanent g "Grizzly Bears").id])

#guard celebornBearsAttack.stack.isEmpty
#guard !celebornBearsAttack.log.any (fun s => mentions s "Celeborn the Wise's attack trigger")

/-- Gift of Strands scries 2; Celeborn gets +2/+2. -/
def celebornGiftEntered : Game :=
  addPermanent giftEntered celebornTheWise ⟨0⟩ ⟨0⟩

def celebornGiftScrying : Game := passBoth celebornGiftEntered

#guard
  match celebornGiftScrying.pending with
  | .scry ⟨0⟩ 2 _ => true
  | _ => false

def celebornGiftScried : Game := keepScry celebornGiftScrying

#guard celebornGiftScried.stack.size == 1
#guard (celebornGiftScried.object! celebornGiftScried.stack.back!.objectId).triggeredAbility ==
  some .onScryPumpSelfForEachLookedAt
#guard celebornGiftScried.lastKnownPowerOf? celebornGiftScried.stack.back!.objectId == some 2

def celebornGiftPumped : Game := passBoth celebornGiftScried

#guard celebornGiftPumped.power (namedPermanent celebornGiftPumped "Celeborn the Wise") == 5
#guard celebornGiftPumped.toughness (namedPermanent celebornGiftPumped "Celeborn the Wise") == 5
#guard celebornGiftPumped.log.any (fun s => mentions s "gets +2/+2 until end of turn")

/-- Scry 2 with one card in the library looks at one card, so +1/+1. -/
def celebornScryOneOfTwo : Game :=
  let g := addPermanent giftEntered celebornTheWise ⟨0⟩ ⟨0⟩
  let lib := (g.player ⟨0⟩).library
  let g := retainLibrary g ⟨0⟩ (lib.extract (lib.size - 1) lib.size)
  keepScry (passBoth g)

#guard celebornScryOneOfTwo.stack.size == 1
#guard celebornScryOneOfTwo.lastKnownPowerOf? celebornScryOneOfTwo.stack.back!.objectId ==
  some 1

def celebornScryOneOfTwoPumped : Game := passBoth celebornScryOneOfTwo

#guard celebornScryOneOfTwoPumped.power
  (namedPermanent celebornScryOneOfTwoPumped "Celeborn the Wise") == 4

/-- An empty library still scries; Celeborn gets +0/+0. -/
def celebornEmptyScry : Game :=
  let g := addPermanent giftEntered celebornTheWise ⟨0⟩ ⟨0⟩
  let g := emptyLibrary g ⟨0⟩
  passBoth g

#guard celebornEmptyScry.pending == .none
#guard celebornEmptyScry.stack.size == 1
#guard (celebornEmptyScry.object! celebornEmptyScry.stack.back!.objectId).triggeredAbility ==
  some .onScryPumpSelfForEachLookedAt
#guard celebornEmptyScry.lastKnownPowerOf? celebornEmptyScry.stack.back!.objectId == some 0
#guard celebornEmptyScry.log.any (fun s => mentions s "no cards to look at")

def celebornEmptyPumped : Game := passBoth celebornEmptyScry

#guard celebornEmptyPumped.power (namedPermanent celebornEmptyPumped "Celeborn the Wise") == 3
#guard celebornEmptyPumped.log.any (fun s => mentions s "gets +0/+0 until end of turn")

/-- If Celeborn leaves before the pump resolves, he is not pumped. -/
def celebornPumpSourceGone : Game :=
  let id := (namedPermanent celebornScried "Celeborn the Wise").id
  let (g, _) := celebornScried.move id (.graveyard ⟨0⟩) none
  passBoth g

#guard celebornPumpSourceGone.stack.isEmpty
#guard !(celebornPumpSourceGone.battlefield.any (fun o => o.name == "Celeborn the Wise"))
#guard celebornPumpSourceGone.log.any (fun s => mentions s "source is no longer in play")

/-- If Celeborn leaves before the attack trigger resolves, you still scry, but
he is not on the battlefield to trigger from that scry. -/
def celebornGoneBeforeScry : Game :=
  let id := (namedPermanent celebornAttackDeclared "Celeborn the Wise").id
  let (g, _) := celebornAttackDeclared.move id (.graveyard ⟨0⟩) none
  passBoth g

#guard
  match celebornGoneBeforeScry.pending with
  | .scry ⟨0⟩ 1 _ => true
  | _ => false
#guard celebornGoneBeforeScry.waitingTriggers.isEmpty

def celebornGoneAfterScry : Game := keepScry celebornGoneBeforeScry

#guard celebornGoneAfterScry.stack.isEmpty
#guard celebornGoneAfterScry.pending == .none

/-- An opponent's scry does not pump your Celeborn. -/
def opponentScriesCeleborn : Game :=
  let g := addPermanent afterDraw celebornTheWise ⟨0⟩ ⟨0⟩
  keepScry (g.beginScry ⟨1⟩ 1)

#guard opponentScriesCeleborn.stack.isEmpty
#guard opponentScriesCeleborn.power (namedPermanent opponentScriesCeleborn "Celeborn the Wise") == 3
#guard (opponentScriesCeleborn.pumpOf (namedPermanent opponentScriesCeleborn "Celeborn the Wise")).1 == 0

/-- The +1/+1 wears off in cleanup. -/
def afterCelebornCleanup : Game := passBoth (skipTo celebornPumped .end 80)

#guard afterCelebornCleanup.power (namedPermanent afterCelebornCleanup "Celeborn the Wise") == 3
#guard (afterCelebornCleanup.pumpOf (namedPermanent afterCelebornCleanup "Celeborn the Wise")).1 == 0
#guard (afterCelebornCleanup.pumpOf (namedPermanent afterCelebornCleanup "Celeborn the Wise")).2 == 0

/- Woodland Weavemaster: vigilance, another-Elf-enters +1/+1, and restricted
any-color mana equal to power. -/

#guard KeywordAbility.hasVigilance woodlandWeavemaster.keywords
#guard woodlandWeavemaster.triggeredAbilities == #[.onAnotherElfYouControlEntersGets1]
#guard woodlandWeavemaster.activatedAbilities.any fun ab =>
  ab.manaProduction?.any fun mp => mp.spec == .oneOf .anyColor (.objectStat .power .this)
#guard woodlandWeavemaster.manaAbilities.contains (.colored .green)
#guard woodlandWeavemaster.manaAbilities.contains (.colored .white)
#guard !woodlandWeavemaster.manaAbilities.contains .colorless

#guard KeywordAbility.hasVigilance (weavemasterReady.effectiveKeywords
  (namedPermanent weavemasterReady "Woodland Weavemaster"))
#guard weavemasterReady.hasVigilance
  (namedPermanent weavemasterReady "Woodland Weavemaster")
#guard weavemasterReady.power (namedPermanent weavemasterReady "Woodland Weavemaster") == 1
#guard weavemasterReady.manaFromTap
  (namedPermanent weavemasterReady "Woodland Weavemaster") (.colored .green) == 1
#guard (weavemasterReady.availableMana ⟨0⟩).green == 1
#guard (weavemasterReady.availableMana ⟨0⟩).elfGreen == 1
#guard (weavemasterReady.availableMana ⟨0⟩).canPay (ManaCost.ofColor .green) (ManaSpend.forSpell (subtypes := #[.elf]))
#guard !(weavemasterReady.availableMana ⟨0⟩).canPay (ManaCost.ofColor .green)

/-- Casting another Elf you control pumps Weavemaster (CR 603.6a). -/
def weavemasterElfSetup : Game :=
  withGreenMana (addToHand weavemasterReady llanowarElves ⟨0⟩) ⟨0⟩

def proposedWeavemasterElf : Game :=
  mustApply weavemasterElfSetup ⟨0⟩
    (.cast (handCardNamed weavemasterElfSetup ⟨0⟩ "Llanowar Elves").id)

def paidWeavemasterElf : Game := mustApply proposedWeavemasterElf ⟨0⟩ .pay

def weavemasterElfEntered : Game := passBoth paidWeavemasterElf

#guard weavemasterElfEntered.stack.size == 1
#guard (weavemasterElfEntered.object! weavemasterElfEntered.stack.back!.objectId).triggeredAbility ==
  some .onAnotherElfYouControlEntersGets1
#guard (weavemasterElfEntered.object! weavemasterElfEntered.stack.back!.objectId).sourceId ==
  some (namedPermanent weavemasterElfEntered "Woodland Weavemaster").id
#guard weavemasterElfEntered.log.any (fun s => mentions s "Llanowar Elves enters the battlefield")
#guard weavemasterElfEntered.log.any (fun s => mentions s "Elf-enters trigger is put on the stack")
#guard weavemasterElfEntered.power
  (namedPermanent weavemasterElfEntered "Woodland Weavemaster") == 1

def weavemasterElfPumped : Game := passBoth weavemasterElfEntered

#guard weavemasterElfPumped.stack.isEmpty
#guard weavemasterElfPumped.power
  (namedPermanent weavemasterElfPumped "Woodland Weavemaster") == 2
#guard weavemasterElfPumped.toughness
  (namedPermanent weavemasterElfPumped "Woodland Weavemaster") == 3
#guard weavemasterElfPumped.log.any (fun s =>
  mentions s "Woodland Weavemaster gets +1/+1 until end of turn")
#guard weavemasterElfPumped.manaFromTap
  (namedPermanent weavemasterElfPumped "Woodland Weavemaster") (.colored .green) == 2

/-- Weavemaster entering alone does not pump itself. -/
def weavemasterEntersAlone : Game :=
  let g := withGreenMana (addToHand afterDraw woodlandWeavemaster ⟨0⟩) ⟨0⟩ 2
  let g := mustApply g ⟨0⟩ (.cast (handCardNamed g ⟨0⟩ "Woodland Weavemaster").id)
  let g := mustApply g ⟨0⟩ .pay
  passBoth g

#guard weavemasterEntersAlone.battlefield.any (fun o => o.name == "Woodland Weavemaster")
#guard weavemasterEntersAlone.stack.isEmpty
#guard weavemasterEntersAlone.power
  (namedPermanent weavemasterEntersAlone "Woodland Weavemaster") == 1
#guard !weavemasterEntersAlone.log.any (fun s => mentions s "Elf-enters trigger")

/-- A non-Elf you control does not trigger the pump. -/
def weavemasterBearsEntered : Game :=
  let g := withGreenMana (addToHand weavemasterReady grizzlyBears ⟨0⟩) ⟨0⟩
  let g := mustApply g ⟨0⟩ (.cast (handCardNamed g ⟨0⟩ "Grizzly Bears").id)
  let g := mustApply g ⟨0⟩ .pay
  passBoth g

#guard weavemasterBearsEntered.stack.isEmpty
#guard weavemasterBearsEntered.power
  (namedPermanent weavemasterBearsEntered "Woodland Weavemaster") == 1

/-- An opponent's Elf does not trigger the pump. -/
def weavemasterOppElf : Game :=
  let (g, elf) := weavemasterReady.allocObject llanowarElves ⟨1⟩ (.outside ⟨1⟩) none
  let (g, _) := g.putOntoBattlefield elf.id ⟨1⟩ (summoningSick := false)
  g.receivePriority ⟨0⟩

#guard weavemasterOppElf.stack.isEmpty

/-- Two Weavemasters: the first triggers when the second enters. -/
def twoWeavemastersEntered : Game :=
  let g := addPermanent afterDraw woodlandWeavemaster ⟨0⟩ ⟨0⟩
  let g := withGreenMana (addToHand g woodlandWeavemaster ⟨0⟩) ⟨0⟩ 2
  let g := mustApply g ⟨0⟩ (.cast (handCardNamed g ⟨0⟩ "Woodland Weavemaster").id)
  let g := mustApply g ⟨0⟩ .pay
  passBoth g

#guard twoWeavemastersEntered.stack.size == 1
#guard (twoWeavemastersEntered.object! twoWeavemastersEntered.stack.back!.objectId).triggeredAbility ==
  some .onAnotherElfYouControlEntersGets1

def twoWeavemastersPumped : Game := passBoth twoWeavemastersEntered

#guard
  let weavers := twoWeavemastersPumped.battlefield.filter
    (fun o => o.name == "Woodland Weavemaster")
  weavers.size == 2 &&
    (weavers.filter (fun o => twoWeavemastersPumped.power o == 2)).size == 1 &&
    (weavers.filter (fun o => twoWeavemastersPumped.power o == 1)).size == 1

/-- If Weavemaster leaves before the trigger resolves, it is not pumped. -/
def weavemasterPumpSourceGone : Game :=
  let id := (namedPermanent weavemasterElfEntered "Woodland Weavemaster").id
  let (g, _) := weavemasterElfEntered.move id (.graveyard ⟨0⟩) none
  passBoth g

#guard weavemasterPumpSourceGone.stack.isEmpty
#guard !(weavemasterPumpSourceGone.battlefield.any (fun o => o.name == "Woodland Weavemaster"))
#guard weavemasterPumpSourceGone.log.any (fun s => mentions s "source is no longer in play")

/-- The +1/+1 wears off in cleanup. -/
def afterWeavemasterCleanup : Game := passBoth (skipTo weavemasterElfPumped .end 80)

#guard afterWeavemasterCleanup.power
  (namedPermanent afterWeavemasterCleanup "Woodland Weavemaster") == 1
#guard (afterWeavemasterCleanup.pumpOf (namedPermanent afterWeavemasterCleanup "Woodland Weavemaster")).1 == 0

/-- Tapping adds power of the chosen color as Elf-restricted mana. -/
def tappedWeavemasterGreen : Game :=
  mustApply weavemasterReady ⟨0⟩
    (.tapForMana (namedPermanent weavemasterReady "Woodland Weavemaster").id
      (.colored .green))

#guard (namedPermanent tappedWeavemasterGreen "Woodland Weavemaster").status.tapped
#guard (tappedWeavemasterGreen.player ⟨0⟩).manaPool.green == 1
#guard (tappedWeavemasterGreen.player ⟨0⟩).manaPool.elfGreen == 1
#guard (tappedWeavemasterGreen.player ⟨0⟩).manaPool.canPay (ManaCost.ofColor .green) (ManaSpend.forSpell (subtypes := #[.elf]))
#guard !(tappedWeavemasterGreen.player ⟨0⟩).manaPool.canPay (ManaCost.ofColor .green)
#guard !(tappedWeavemasterGreen.player ⟨0⟩).manaPool.canPay (ManaCost.ofColor .red) (ManaSpend.forSpell (subtypes := #[.elf]))
#guard tappedWeavemasterGreen.log.any (fun s =>
  mentions s "taps Woodland Weavemaster for green (Elf spells and abilities)")

def tappedWeavemasterWhite : Game :=
  mustApply weavemasterReady ⟨0⟩
    (.tapForMana (namedPermanent weavemasterReady "Woodland Weavemaster").id
      (.colored .white))

#guard (tappedWeavemasterWhite.player ⟨0⟩).manaPool.white == 1
#guard (tappedWeavemasterWhite.player ⟨0⟩).manaPool.elfWhite == 1

#guard
  match weavemasterReady.tapForMana ⟨0⟩
      (namedPermanent weavemasterReady "Woodland Weavemaster").id .colorless with
  | .error msg => mentions msg "cannot produce"
  | .ok _ => false

/-- Pumped power produces that much mana. -/
def tappedWeavemasterPumped : Game :=
  let g := weavemasterElfPumped.emptyManaPools
  mustApply g ⟨0⟩
    (.tapForMana (namedPermanent g "Woodland Weavemaster").id
      (.colored .green))

#guard (tappedWeavemasterPumped.player ⟨0⟩).manaPool.green == 2
#guard (tappedWeavemasterPumped.player ⟨0⟩).manaPool.elfGreen == 2
#guard tappedWeavemasterPumped.log.any (fun s =>
  mentions s "taps Woodland Weavemaster for green ×2 (Elf spells and abilities)")

/-- Restricted mana can pay for an Elf spell. -/
def weavemasterPaysElf : Game :=
  let g := addToHand tappedWeavemasterGreen llanowarElves ⟨0⟩
  let g := mustApply g ⟨0⟩ (.cast (handCardNamed g ⟨0⟩ "Llanowar Elves").id)
  mustApply g ⟨0⟩ .pay

#guard weavemasterPaysElf.log.any (fun s => mentions s "casts Llanowar Elves")
#guard (weavemasterPaysElf.player ⟨0⟩).manaPool.isEmpty
#guard weavemasterPaysElf.stack.size == 1

/-- Restricted mana cannot pay for a non-Elf spell (CR 106.6). -/
def weavemasterPaysGrowth : Game :=
  let g := addToHand tappedWeavemasterGreen giantGrowth ⟨0⟩
  let g := proposeTargeted g ⟨0⟩ (handCardNamed g ⟨0⟩ "Giant Growth").id
    (Target.permanent (namedPermanent g "Woodland Weavemaster").id)
  mustApply g ⟨0⟩ .pay

#guard weavemasterPaysGrowth.log.any (fun s => mentions s "cannot pay")
#guard weavemasterPaysGrowth.log.any (fun s => mentions s "casting is reversed")
#guard weavemasterPaysGrowth.stack.isEmpty
#guard (weavemasterPaysGrowth.handObjects ⟨0⟩).any (fun o => o.name == "Giant Growth")
#guard (namedPermanent weavemasterPaysGrowth "Woodland Weavemaster").status.tapped
#guard (weavemasterPaysGrowth.player ⟨0⟩).manaPool.elfGreen == 1

/-- Summoning sickness still stops the mana ability (CR 302.6). -/
def weavemasterSick : Game :=
  addSickPermanent afterDraw woodlandWeavemaster ⟨0⟩ ⟨0⟩

#guard
  match weavemasterSick.tapForMana ⟨0⟩
      (namedPermanent weavemasterSick "Woodland Weavemaster").id (.colored .green) with
  | .error msg => mentions msg "summoning sickness"
  | .ok _ => false

/-- Attacking with vigilance does not tap the creature (CR 702.20). -/
def weavemasterVsGoblin : Game :=
  addPermanent (addPermanent started woodlandWeavemaster ⟨0⟩ ⟨0⟩) ragingGoblin ⟨1⟩ ⟨1⟩

def weavemasterAttackDeclared : Game :=
  let g := passBoth (skipTo weavemasterVsGoblin .beginningOfCombat 80)
  mustApply g ⟨0⟩
    (.declareAttackers #[(namedPermanent g "Woodland Weavemaster").id])

#guard (namedPermanent weavemasterAttackDeclared "Woodland Weavemaster").status.attacking
#guard !(namedPermanent weavemasterAttackDeclared "Woodland Weavemaster").status.tapped
#guard weavemasterAttackDeclared.log.any (fun s =>
  mentions s "attacks Nissa with Woodland Weavemaster")

/-- After attacking, Weavemaster can still block on the opponent's turn. -/
def nissaAttacksAfterVigilance : Game :=
  let g := passBoth (skipTo weavemasterAttackDeclared .beginningOfCombat 80)
  mustApply g ⟨1⟩ (.declareAttackers #[(namedPermanent g "Raging Goblin").id])

#guard !(namedPermanent nissaAttacksAfterVigilance "Woodland Weavemaster").status.tapped
#guard nissaAttacksAfterVigilance.canBlock
  (namedPermanent nissaAttacksAfterVigilance "Woodland Weavemaster")
  (namedPermanent nissaAttacksAfterVigilance "Raging Goblin")

def weavemasterBlocksAfterAttack : Game :=
  let g := passBoth nissaAttacksAfterVigilance
  mustApply g ⟨0⟩ (.declareBlockers #[(
    (namedPermanent g "Woodland Weavemaster").id,
    (namedPermanent g "Raging Goblin").id)])

#guard (namedPermanent weavemasterBlocksAfterAttack "Woodland Weavemaster").status.blocking.size == 1
#guard weavemasterBlocksAfterAttack.log.any (fun s =>
  mentions s "Woodland Weavemaster blocks Raging Goblin")

/-- The agent casts an Elf using Weavemaster's restricted mana. -/
def agentWeavemasterElf : Game :=
  let g := clearHandPlayedLand afterDraw ⟨0⟩
  let g := addPermanent g woodlandWeavemaster ⟨0⟩ ⟨0⟩
  addToHand g llanowarElves ⟨0⟩

#guard
  match Agent.choose agentWeavemasterElf ⟨0⟩ with
  | some (.cast id) => (agentWeavemasterElf.object! id).name == "Llanowar Elves"
  | _ => false

def agentWeavemasterPaying : Game :=
  mustApply agentWeavemasterElf ⟨0⟩
    (.cast (handCardNamed agentWeavemasterElf ⟨0⟩ "Llanowar Elves").id)

#guard
  match Agent.choose agentWeavemasterPaying ⟨0⟩ with
  | some (.tapForMana id (.colored .green)) =>
    (agentWeavemasterPaying.object! id).name == "Woodland Weavemaster"
  | _ => false

/-- The agent will not try to cast a non-Elf with only restricted mana. -/
def agentWeavemasterGrowth : Game :=
  let g := clearHandPlayedLand afterDraw ⟨0⟩
  let g := addPermanent g woodlandWeavemaster ⟨0⟩ ⟨0⟩
  addToHand g giantGrowth ⟨0⟩

#guard
  match Agent.choose agentWeavemasterGrowth ⟨0⟩ with
  | some (.cast id) => (agentWeavemasterGrowth.object! id).name != "Giant Growth"
  | _ => true

end Mtg.Engine.Tests
end

/-! ## Consolidated from `Combat.lean` -/

section
/-!
# Modal activation, combat damage assignment, and Warg Tactics.
-/

namespace Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

/-- Goblin Cratermaker plus an opposing 2/2 and a Mountain; a land drop is already
used so the agent will activate rather than play another land. -/
def cratermakerReady : Game :=
  let g := skipTo started .precombatMain 80
  let g := addUntappedLand g mountain
  let g := addPermanent g goblinCratermaker ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨1⟩ ⟨1⟩
  g.recordLandPlayed ⟨0⟩

def cratermakerSource (g : Game) : GameObject :=
  namedPermanent g "Goblin Cratermaker"

def cratermakerAbility : ActivatedAbility :=
  goblinCratermaker.activatedAbilities[0]!

#guard cratermakerAbility.isModal
#guard cratermakerAbility.cost.sacrificeSource
#guard cratermakerAbility.allModes ==
  #[Effect.dealDamageToTargetCreature 2, Effect.destroyTargetColorlessNonland]
#guard cratermakerReady.canActivate ⟨0⟩ (cratermakerSource cratermakerReady) cratermakerAbility
#guard !(cratermakerReady.canActivate ⟨1⟩ (cratermakerSource cratermakerReady)
  cratermakerAbility)
#guard cratermakerReady.isColorlessNonland (namedPermanent cratermakerReady "Grizzly Bears") == false
#guard (cratermakerSource cratermakerReady).printed.colors.contains .red

-- The heuristic begins activating Cratermaker when {1} is available.
#guard
  match Agent.choose cratermakerReady ⟨0⟩ with
  | some (.activate id 0) => id == (cratermakerSource cratermakerReady).id
  | _ => false

def proposedCratermaker : Game :=
  mustApply cratermakerReady ⟨0⟩ (.activate (cratermakerSource cratermakerReady).id 0)

#guard
  match proposedCratermaker.pending with
  | .chooseMode ⟨0⟩ => true
  | _ => false
#guard proposedCratermaker.proposedSpell.isSome
#guard proposedCratermaker.stack.size == 1
#guard (proposedCratermaker.object! proposedCratermaker.stack.back!.objectId).abilityEffect.isNone
#guard (namedPermanent proposedCratermaker "Goblin Cratermaker").isOnBattlefield
#guard proposedCratermaker.log.any (fun s => mentions s "begins activating Goblin Cratermaker")
#guard proposedCratermaker.log.any (fun s => mentions s "must choose a mode (CR 601.2b)")

-- Opponent cannot choose Chandra's mode.
#guard
  match proposedCratermaker.apply ⟨1⟩ (.chooseMode 0) with
  | .error msg => mentions msg "Only Chandra"
  | .ok _ => false

-- Mode index out of range.
#guard
  match proposedCratermaker.apply ⟨0⟩ (.chooseMode 2) with
  | .error msg => mentions msg "No such mode"
  | .ok _ => false

-- Targeting is not chosen at `activate`; it comes after the mode.
#guard
  match proposedCratermaker.apply ⟨0⟩
      (.target (Target.permanent (namedPermanent proposedCratermaker "Grizzly Bears").id)) with
  | .error msg => mentions msg "Not time to choose targets"
  | .ok _ => false

-- The heuristic picks the damage mode when the opponent has a creature.
#guard
  match Agent.choose proposedCratermaker ⟨0⟩ with
  | some (.chooseMode 0) => true
  | _ => false

def cratermakerModeChosen : Game :=
  mustApply proposedCratermaker ⟨0⟩ (.chooseMode 0)

#guard cratermakerModeChosen.pending == .chooseTargets ⟨0⟩
#guard (cratermakerModeChosen.object! cratermakerModeChosen.stack.back!.objectId).abilityEffect ==
  some (Effect.dealDamageToTargetCreature 2)
#guard cratermakerModeChosen.log.any (fun s =>
  mentions s "chooses a mode: this permanent deals 2 damage")
#guard cratermakerModeChosen.log.any (fun s => mentions s "must choose a target (CR 601.2c)")

-- A player is not a legal target for the damage mode.
#guard
  match cratermakerModeChosen.apply ⟨0⟩ (.target (Target.player ⟨1⟩)) with
  | .error msg => mentions msg "Illegal target"
  | .ok _ => false

-- The heuristic targets Nissa's creature.
#guard
  match Agent.choose cratermakerModeChosen ⟨0⟩ with
  | some (.target (Target.permanent id)) =>
    (cratermakerModeChosen.object! id).name == "Grizzly Bears"
  | _ => false

def cratermakerTargeted : Game :=
  mustApply cratermakerModeChosen ⟨0⟩
    (.target (Target.permanent (namedPermanent cratermakerModeChosen "Grizzly Bears").id))

#guard cratermakerTargeted.pending == .activateManaAbilities ⟨0⟩
#guard cratermakerTargeted.stack.back!.targets ==
  #[Target.permanent (namedPermanent cratermakerTargeted "Grizzly Bears").id]
#guard cratermakerTargeted.log.any (fun s =>
  mentions s "chooses Grizzly Bears as a target (CR 601.2c)")
#guard cratermakerTargeted.log.any (fun s => mentions s "may activate mana abilities (CR 601.2g)")

-- Paying without mana reverses the activation (CR 602.2 / 734.1).
def reversedCratermaker : Game :=
  mustApply cratermakerTargeted ⟨0⟩ .pay

#guard reversedCratermaker.pending == .none
#guard reversedCratermaker.stack.isEmpty
#guard (namedPermanent reversedCratermaker "Goblin Cratermaker").isOnBattlefield
#guard reversedCratermaker.log.any (fun s => mentions s "the activation is reversed")

def paidCratermaker : Game :=
  mustApply (tapNextMana cratermakerTargeted ⟨0⟩) ⟨0⟩ .pay

#guard paidCratermaker.pending == .none
#guard paidCratermaker.proposedSpell.isNone
#guard paidCratermaker.hasPriority ⟨0⟩
#guard paidCratermaker.stack.size == 1
#guard (paidCratermaker.player ⟨0⟩).graveyard.any (fun id =>
  (paidCratermaker.object! id).name == "Goblin Cratermaker")
#guard !(paidCratermaker.battlefield.any (fun o => o.name == "Goblin Cratermaker"))
#guard paidCratermaker.log.any (fun s => mentions s "sacrifices Goblin Cratermaker")
#guard paidCratermaker.log.any (fun s => mentions s "activates Goblin Cratermaker")

def resolvedCratermaker : Game := passBoth paidCratermaker

#guard resolvedCratermaker.stack.isEmpty
#guard resolvedCratermaker.log.any (fun s => mentions s "Goblin Cratermaker deals 2 damage to Grizzly Bears")
#guard resolvedCratermaker.log.any (fun s => mentions s "Grizzly Bears dies from lethal damage")
#guard !(resolvedCratermaker.battlefield.any (fun o => o.name == "Grizzly Bears"))
#guard resolvedCratermaker.objects.any (fun o =>
  o.name == "Grizzly Bears" && o.zone == .graveyard ⟨1⟩)

/-- 2 damage is not lethal to a 3-toughness creature. -/
def cratermakerVsGiant : Game :=
  let g := skipTo started .precombatMain 80
  let g := addUntappedLand g mountain
  let g := addPermanent g goblinCratermaker ⟨0⟩ ⟨0⟩
  addPermanent g hillGiant ⟨1⟩ ⟨1⟩

def resolvedCratermakerVsGiant : Game :=
  let g := mustApply cratermakerVsGiant ⟨0⟩
    (.activate (cratermakerSource cratermakerVsGiant).id 0)
  let g := mustApply g ⟨0⟩ (.chooseMode 0)
  let g := mustApply g ⟨0⟩
    (.target (Target.permanent (namedPermanent g "Hill Giant").id))
  let g := mustApply (tapNextMana g ⟨0⟩) ⟨0⟩ .pay
  passBoth g

#guard (namedPermanent resolvedCratermakerVsGiant "Hill Giant").status.damage == 2
#guard resolvedCratermakerVsGiant.battlefield.any (fun o => o.name == "Hill Giant")
#guard resolvedCratermakerVsGiant.log.any (fun s => mentions s "Goblin Cratermaker deals 2 damage to Hill Giant")
#guard !resolvedCratermakerVsGiant.log.any (fun s => mentions s "Hill Giant dies")

/-- Targeting the Cratermaker itself: it is sacrificed as a cost, so the ability
does nothing on resolution. -/
def cratermakerSelfTarget : Game :=
  let g := skipTo started .precombatMain 80
  let g := addUntappedLand g mountain
  addPermanent g goblinCratermaker ⟨0⟩ ⟨0⟩

def resolvedCratermakerSelf : Game :=
  let g := mustApply cratermakerSelfTarget ⟨0⟩
    (.activate (cratermakerSource cratermakerSelfTarget).id 0)
  let g := mustApply g ⟨0⟩ (.chooseMode 0)
  let g := mustApply g ⟨0⟩
    (.target (Target.permanent (cratermakerSource g).id))
  let g := mustApply (tapNextMana g ⟨0⟩) ⟨0⟩ .pay
  passBoth g

#guard resolvedCratermakerSelf.stack.isEmpty
#guard !(resolvedCratermakerSelf.battlefield.any (fun o => o.name == "Goblin Cratermaker"))
#guard resolvedCratermakerSelf.log.any (fun s => mentions s "The target is no longer in play")

/-- Destroy mode: Wayfarer's Bauble is a colorless nonland permanent. -/
def cratermakerDestroyReady : Game :=
  let g := skipTo started .precombatMain 80
  let g := addUntappedLand g mountain
  let g := addPermanent g goblinCratermaker ⟨0⟩ ⟨0⟩
  let g := addPermanent g wayfarersBauble ⟨1⟩ ⟨1⟩
  g.recordLandPlayed ⟨0⟩

#guard cratermakerDestroyReady.isColorlessNonland (namedPermanent cratermakerDestroyReady "Wayfarer's Bauble")
#guard !cratermakerDestroyReady.isColorlessNonland (namedPermanent cratermakerDestroyReady "Goblin Cratermaker")

-- No opposing creature: the heuristic prefers the destroy mode.
#guard
  let g := mustApply cratermakerDestroyReady ⟨0⟩
    (.activate (cratermakerSource cratermakerDestroyReady).id 0)
  match Agent.choose g ⟨0⟩ with
  | some (.chooseMode 1) => true
  | _ => false

-- A Mountain is a land, so it is not a legal destroy target.
#guard
  let g := mustApply cratermakerDestroyReady ⟨0⟩
    (.activate (cratermakerSource cratermakerDestroyReady).id 0)
  let g := mustApply g ⟨0⟩ (.chooseMode 1)
  match (g.permanentsOf ⟨0⟩).find? (·.printed.isLand) with
  | none => false
  | some land =>
    match g.apply ⟨0⟩ (.target (Target.permanent land.id)) with
    | .error msg => mentions msg "Illegal target"
    | .ok _ => false

-- A colored creature is not a legal destroy target.
#guard
  let g := addPermanent cratermakerDestroyReady grizzlyBears ⟨1⟩ ⟨1⟩
  let g := mustApply g ⟨0⟩ (.activate (cratermakerSource g).id 0)
  let g := mustApply g ⟨0⟩ (.chooseMode 1)
  match g.apply ⟨0⟩ (.target (Target.permanent (namedPermanent g "Grizzly Bears").id)) with
  | .error msg => mentions msg "Illegal target"
  | .ok _ => false

def resolvedCratermakerDestroy : Game :=
  let g := mustApply cratermakerDestroyReady ⟨0⟩
    (.activate (cratermakerSource cratermakerDestroyReady).id 0)
  let g := mustApply g ⟨0⟩ (.chooseMode 1)
  let g := mustApply g ⟨0⟩
    (.target (Target.permanent (namedPermanent g "Wayfarer's Bauble").id))
  let g := mustApply (tapNextMana g ⟨0⟩) ⟨0⟩ .pay
  passBoth g

#guard resolvedCratermakerDestroy.stack.isEmpty
#guard resolvedCratermakerDestroy.log.any (fun s => mentions s "Wayfarer's Bauble is destroyed")
#guard !(resolvedCratermakerDestroy.battlefield.any (fun o => o.name == "Wayfarer's Bauble"))
#guard resolvedCratermakerDestroy.objects.any (fun o =>
  o.name == "Wayfarer's Bauble" && o.zone == .graveyard ⟨1⟩)
#guard !(resolvedCratermakerDestroy.battlefield.any (fun o => o.name == "Goblin Cratermaker"))

-- Destroy mode cannot be chosen when there is no colorless nonland.
#guard
  match proposedCratermaker.apply ⟨0⟩ (.chooseMode 1) with
  | .error msg => mentions msg "requires a target"
  | .ok _ => false

-- Instant-speed: Cratermaker can activate during the end step.
def cratermakerAtEndStep : Game := skipTo cratermakerReady .end 80

#guard cratermakerAtEndStep.step == .end
#guard cratermakerAtEndStep.canActivate ⟨0⟩ (cratermakerSource cratermakerAtEndStep)
  cratermakerAbility

/-- Hill Giant (3/3) blocked by two Llanowar Elves (1/1): CR 510.1c lets the
attacker assign all 3 damage to one blocker. -/
def giantVsTwoElves : Game :=
  let g := addPermanent started hillGiant ⟨0⟩ ⟨0⟩
  let g := addPermanent g llanowarElves ⟨1⟩ ⟨1⟩
  addPermanent g llanowarElves ⟨1⟩ ⟨1⟩

def giantBlockedByTwoElves : Game :=
  let g := passBoth (skipTo giantVsTwoElves .beginningOfCombat 80)
  let giant := namedPermanent g "Hill Giant"
  let elves := g.battlefield.filter (fun o => o.name == "Llanowar Elves")
  let g := mustApply g ⟨0⟩ (.declareAttackers #[giant.id])
  let g := passBoth g
  mustApply g ⟨1⟩ (.declareBlockers #[(elves[0]!.id, giant.id), (elves[1]!.id, giant.id)])

def giantReadyToAssign : Game := passBoth giantBlockedByTwoElves

#guard giantReadyToAssign.step == .combatDamage
#guard giantReadyToAssign.pending == .assignCombatDamage ⟨0⟩ true
#guard giantReadyToAssign.actor == some ⟨0⟩
#guard giantReadyToAssign.needsCombatDamageChoice true
#guard !giantReadyToAssign.needsCombatDamageChoice false
#guard
  let g := giantReadyToAssign
  let giant := namedPermanent g "Hill Giant"
  g.combatDamageToAssign giant true == 3 &&
    (g.legalCombatDamageRecipients giant true).size == 2 &&
    !g.canAssignCombatDamageToDefendingPlayer giant true
#guard
  let g := giantReadyToAssign
  let giant := namedPermanent g "Hill Giant"
  let g := g.createEffect (.keywordsUntilEot giant.id #[Keyword.trample])
  let giant := namedPermanent g "Hill Giant"
  g.hasTrample giant && g.canAssignCombatDamageToDefendingPlayer giant true &&
    g.combatDamageToAssign giant true == 3

def giantAllDamageOnFirst : Game :=
  let g := giantReadyToAssign
  let giant := namedPermanent g "Hill Giant"
  let elves := g.battlefield.filter (fun o => o.name == "Llanowar Elves")
  mustApply g ⟨0⟩ (.assignCombatDamage #[{
    source := giant.id
    toCreatures := #[(elves[0]!.id, 3), (elves[1]!.id, 0)]
  }])

#guard giantAllDamageOnFirst.log.any (fun s =>
  mentions s "Hill Giant deals 3 combat damage to Llanowar Elves")
#guard (giantAllDamageOnFirst.log.filter (fun s =>
  mentions s "Hill Giant deals" && mentions s "combat damage to Llanowar Elves")).size == 1
#guard (giantAllDamageOnFirst.player ⟨1⟩).life == 20
#guard (giantAllDamageOnFirst.battlefield.filter (fun o =>
  o.name == "Llanowar Elves")).size == 1
#guard giantAllDamageOnFirst.battlefield.any (fun o => o.name == "Hill Giant")
#guard (namedPermanent giantAllDamageOnFirst "Hill Giant").status.damage == 2

/-- The same total can be split 1 and 2; both Elves then take lethal damage. -/
def giantSplitDamage : Game :=
  let g := giantReadyToAssign
  let giant := namedPermanent g "Hill Giant"
  let elves := g.battlefield.filter (fun o => o.name == "Llanowar Elves")
  mustApply g ⟨0⟩ (.assignCombatDamage #[{
    source := giant.id
    toCreatures := #[(elves[0]!.id, 1), (elves[1]!.id, 2)]
  }])

#guard giantSplitDamage.log.any (fun s =>
  mentions s "Hill Giant deals 1 combat damage to Llanowar Elves")
#guard giantSplitDamage.log.any (fun s =>
  mentions s "Hill Giant deals 2 combat damage to Llanowar Elves")
#guard (giantSplitDamage.battlefield.filter (fun o =>
  o.name == "Llanowar Elves")).isEmpty
#guard giantSplitDamage.battlefield.any (fun o => o.name == "Hill Giant")

/-- Assigning less than power, or to a creature that is not blocking, is illegal. -/
def giantTooLittleDamage : Bool :=
  let g := giantReadyToAssign
  let giant := namedPermanent g "Hill Giant"
  let elves := g.battlefield.filter (fun o => o.name == "Llanowar Elves")
  match g.apply ⟨0⟩ (.assignCombatDamage #[{
    source := giant.id
    toCreatures := #[(elves[0]!.id, 2)]
  }]) with
  | .error msg => mentions msg "equal to its power"
  | .ok _ => false

#guard giantTooLittleDamage

def giantAssignsToItself : Bool :=
  let g := giantReadyToAssign
  let giant := namedPermanent g "Hill Giant"
  match g.apply ⟨0⟩ (.assignCombatDamage #[{
    source := giant.id
    toCreatures := #[(giant.id, 3)]
  }]) with
  | .error msg => mentions msg "creatures blocking it"
  | .ok _ => false

#guard giantAssignsToItself

/-- An empty assignment uses the default (all damage to the first blocker). -/
def giantDefaultAssign : Game :=
  mustApply giantReadyToAssign ⟨0⟩ (.assignCombatDamage #[])

#guard giantDefaultAssign.log.any (fun s =>
  mentions s "Hill Giant deals 3 combat damage to Llanowar Elves")
#guard (giantDefaultAssign.battlefield.filter (fun o =>
  o.name == "Llanowar Elves")).size == 1

/-- CR 510.1d: a blocker whose attacker has left combat assigns no damage. -/
def twoOgresOneBears : Game :=
  let g := addPermanent started grayOgre ⟨0⟩ ⟨0⟩
  let g := addPermanent g grayOgre ⟨0⟩ ⟨0⟩
  addPermanent g grizzlyBears ⟨1⟩ ⟨1⟩

def blockerWhoseAttackerLeft : Game :=
  let g := passBoth (skipTo twoOgresOneBears .beginningOfCombat 80)
  let ogres := g.battlefield.filter (fun o => o.name == "Gray Ogre")
  let bears := namedPermanent g "Grizzly Bears"
  let g := mustApply g ⟨0⟩ (.declareAttackers (ogres.map (·.id)))
  let g := passBoth g
  let g := mustApply g ⟨1⟩ (.declareBlockers #[(bears.id, ogres[0]!.id)])
  let (g, _) := g.move ogres[0]!.id (.graveyard ⟨0⟩) none
  passBoth g

#guard blockerWhoseAttackerLeft.log.any (fun s =>
  mentions s "not blocking any creatures and assigns no combat damage")
#guard blockerWhoseAttackerLeft.log.any (fun s =>
  mentions s "Gray Ogre deals 2 combat damage to Nissa")
#guard (namedPermanent blockerWhoseAttackerLeft "Grizzly Bears").status.damage == 0
#guard (blockerWhoseAttackerLeft.player ⟨1⟩).life == 18

/-- CR 510.1d: a creature blocking two attackers divides its damage as chosen. -/
def bearsBlockingTwoOgresReady : Game :=
  let g := passBoth (skipTo twoOgresOneBears .beginningOfCombat 80)
  let ogres := g.battlefield.filter (fun o => o.name == "Gray Ogre")
  let g := mustApply g ⟨0⟩ (.declareAttackers (ogres.map (·.id)))
  let g := passBoth g
  let g := mustApply g ⟨1⟩ (.declareBlockers #[])
  let bears := namedPermanent g "Grizzly Bears"
  let g := g.markBlocking bears.id (ogres.map (·.id))
  let g := Id.run do
    let mut g := g
    for o in ogres do
      g := g.markBlocked o.id #[bears.id]
    return g
  passBoth g

#guard bearsBlockingTwoOgresReady.step == .combatDamage
#guard bearsBlockingTwoOgresReady.pending == .assignCombatDamage ⟨1⟩ false
#guard bearsBlockingTwoOgresReady.actor == some ⟨1⟩
#guard bearsBlockingTwoOgresReady.needsCombatDamageChoice false
#guard bearsBlockingTwoOgresReady.needsCombatDamageChoice true == false
#guard
  let g := bearsBlockingTwoOgresReady
  let bears := namedPermanent g "Grizzly Bears"
  g.combatDamageToAssign bears false == 2 &&
    (g.legalCombatDamageRecipients bears false).size == 2 &&
    !g.canAssignCombatDamageToDefendingPlayer bears false

def bearsAssignAllToFirstOgre : Game :=
  let g := bearsBlockingTwoOgresReady
  let bears := namedPermanent g "Grizzly Bears"
  let ogres := g.battlefield.filter (fun o => o.name == "Gray Ogre")
  mustApply g ⟨1⟩ (.assignCombatDamage #[{
    source := bears.id
    toCreatures := #[(ogres[0]!.id, 2), (ogres[1]!.id, 0)]
  }])

#guard bearsAssignAllToFirstOgre.log.any (fun s =>
  mentions s "Grizzly Bears deals 2 combat damage to Gray Ogre")
#guard (bearsAssignAllToFirstOgre.log.filter (fun s =>
  mentions s "Grizzly Bears deals" && mentions s "combat damage to Gray Ogre")).size == 1
#guard (bearsAssignAllToFirstOgre.battlefield.filter (fun o =>
  o.name == "Gray Ogre")).size == 1
#guard !(bearsAssignAllToFirstOgre.battlefield.any (fun o => o.name == "Grizzly Bears"))

def bearsAssignsToItself : Bool :=
  let g := bearsBlockingTwoOgresReady
  let bears := namedPermanent g "Grizzly Bears"
  match g.apply ⟨1⟩ (.assignCombatDamage #[{
    source := bears.id
    toCreatures := #[(bears.id, 2)]
  }]) with
  | .error msg => mentions msg "creatures it's blocking"
  | .ok _ => false

#guard bearsAssignsToItself

/-- Propose a modal spell, choose a 0-based mode, then announce its target. -/
def proposeModal (g : Game) (p : PlayerId) (id : ObjectId) (mode : Nat) (t : Target) : Game :=
  mustApply (mustApply (mustApply g p (.cast id)) p (.chooseMode mode)) p (.target t)

/-- Warg Tactics in hand, Grizzly Bears you control, an opposing flyer, enough mana. -/
def wargSetup : Game :=
  let g := addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩
  let g := addPermanent g velvetwingButterflies ⟨1⟩ ⟨1⟩
  withGreenMana (addToHand g wargTactics ⟨0⟩) ⟨0⟩ 2

#guard wargSetup.canCast ⟨0⟩ (handCardNamed wargSetup ⟨0⟩ "Warg Tactics")
#guard wargTactics.isModal
#guard wargTactics.requiresTarget
#guard (wargSetup.legalModes ⟨0⟩ (handCardNamed wargSetup ⟨0⟩ "Warg Tactics")).size == 2

-- Cannot cast with no legal mode (no flyer and no creature you control).
#guard
  let g := withGreenMana (addToHand afterDraw wargTactics ⟨0⟩) ⟨0⟩ 2
  !g.canCast ⟨0⟩ (handCardNamed g ⟨0⟩ "Warg Tactics")
#guard
  let g := addPermanent afterDraw grizzlyBears ⟨1⟩ ⟨1⟩
  let g := withGreenMana (addToHand g wargTactics ⟨0⟩) ⟨0⟩ 2
  !g.canCast ⟨0⟩ (handCardNamed g ⟨0⟩ "Warg Tactics")
#guard
  let g := withGreenMana (addToHand afterDraw wargTactics ⟨0⟩) ⟨0⟩ 2
  match g.apply ⟨0⟩ (.cast (handCardNamed g ⟨0⟩ "Warg Tactics").id) with
  | .error msg => mentions msg "requires a target"
  | .ok _ => false

-- Own creature alone enables only the +1/+1 mode; an opposing flyer alone enables destroy.
#guard
  let g := addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩
  let g := withGreenMana (addToHand g wargTactics ⟨0⟩) ⟨0⟩ 2
  g.canCast ⟨0⟩ (handCardNamed g ⟨0⟩ "Warg Tactics") &&
    g.legalModes ⟨0⟩ (handCardNamed g ⟨0⟩ "Warg Tactics") == #[1]
#guard
  let g := addPermanent afterDraw velvetwingButterflies ⟨1⟩ ⟨1⟩
  let g := withGreenMana (addToHand g wargTactics ⟨0⟩) ⟨0⟩ 2
  g.canCast ⟨0⟩ (handCardNamed g ⟨0⟩ "Warg Tactics") &&
    g.legalModes ⟨0⟩ (handCardNamed g ⟨0⟩ "Warg Tactics") == #[0]

-- An opposing hexproof flyer cannot be chosen for destroy (CR 702.11b).
#guard
  let g := addPermanent afterDraw hexproofFlyer ⟨1⟩ ⟨1⟩
  let g := withGreenMana (addToHand g wargTactics ⟨0⟩) ⟨0⟩ 2
  !g.canCast ⟨0⟩ (handCardNamed g ⟨0⟩ "Warg Tactics")
#guard
  let g := addPermanent afterDraw hexproofFlyer ⟨1⟩ ⟨1⟩
  let g := addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩
  let g := withGreenMana (addToHand g wargTactics ⟨0⟩) ⟨0⟩ 2
  g.legalModes ⟨0⟩ (handCardNamed g ⟨0⟩ "Warg Tactics") == #[1]

-- Casting a modal spell asks for a mode before a target (CR 601.2b).
def proposedWarg : Game :=
  mustApply wargSetup ⟨0⟩ (.cast (handCardNamed wargSetup ⟨0⟩ "Warg Tactics").id)

#guard
  match proposedWarg.pending with
  | .chooseMode ⟨0⟩ => true
  | _ => false
#guard proposedWarg.proposedSpell.isSome
#guard !proposedWarg.stack.isEmpty
#guard proposedWarg.stack.back!.chosenMode.isNone
#guard proposedWarg.stack.back!.targets.isEmpty
#guard proposedWarg.actor == some ⟨0⟩
#guard proposedWarg.log.any (fun s => mentions s "begins casting Warg Tactics")
#guard proposedWarg.log.any (fun s => mentions s "must choose a mode (CR 601.2b")

#guard
  match proposedWarg.apply ⟨0⟩ .pay with
  | .error msg => mentions msg "Choose a mode first"
  | .ok _ => false
#guard
  match proposedWarg.apply ⟨0⟩ (.target (Target.permanent
    (namedPermanent proposedWarg "Velvetwing Butterflies").id)) with
  | .error msg => mentions msg "Not time to choose targets"
  | .ok _ => false
#guard
  match proposedWarg.apply ⟨0⟩ (.chooseMode 2) with
  | .error msg => mentions msg "No such mode"
  | .ok _ => false
#guard
  match proposedWarg.apply ⟨1⟩ (.chooseMode 0) with
  | .error msg => mentions msg "may choose a mode"
  | .ok _ => false

-- The agent prefers destroying an opponent's flyer when that mode is legal.
#guard
  match Agent.choose proposedWarg ⟨0⟩ with
  | some (.chooseMode 0) => true
  | _ => false
#guard
  let g := addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩
  let g := withGreenMana (addToHand g wargTactics ⟨0⟩) ⟨0⟩ 2
  let g := mustApply g ⟨0⟩ (.cast (handCardNamed g ⟨0⟩ "Warg Tactics").id)
  match Agent.choose g ⟨0⟩ with
  | some (.chooseMode 1) => true
  | _ => false

def wargModeDestroy : Game :=
  mustApply proposedWarg ⟨0⟩ (.chooseMode 0)

#guard wargModeDestroy.pending == .chooseTargets ⟨0⟩
#guard wargModeDestroy.stack.back!.chosenMode == some 0
#guard wargModeDestroy.log.any (fun s => mentions s "chooses mode 1")
#guard wargModeDestroy.log.any (fun s => mentions s "destroy target creature with flying")
#guard wargModeDestroy.log.any (fun s => mentions s "must choose a target (CR 601.2c)")

-- Mode 1 cannot target a creature without flying or a player.
#guard
  match wargModeDestroy.apply ⟨0⟩ (.target (Target.permanent
    (namedPermanent wargModeDestroy "Grizzly Bears").id)) with
  | .error msg => mentions msg "Illegal target"
  | .ok _ => false
#guard
  match wargModeDestroy.apply ⟨0⟩ (.target (Target.player ⟨1⟩)) with
  | .error msg => mentions msg "Illegal target"
  | .ok _ => false

#guard
  match Agent.choose wargModeDestroy ⟨0⟩ with
  | some (.target (Target.permanent tid)) =>
    (wargModeDestroy.object! tid).name == "Velvetwing Butterflies"
  | _ => false

def targetedWargDestroy : Game :=
  mustApply wargModeDestroy ⟨0⟩
    (.target (Target.permanent (namedPermanent wargModeDestroy "Velvetwing Butterflies").id))

#guard targetedWargDestroy.pending == .activateManaAbilities ⟨0⟩
#guard targetedWargDestroy.stack.back!.targets ==
  #[Target.permanent (namedPermanent targetedWargDestroy "Velvetwing Butterflies").id]

def paidWargDestroy : Game :=
  mustApply targetedWargDestroy ⟨0⟩ .pay

#guard paidWargDestroy.hasPriority ⟨0⟩
#guard paidWargDestroy.stack.size == 1
#guard paidWargDestroy.log.any (fun s => mentions s "casts Warg Tactics")

def resolvedWargDestroy : Game := passBoth paidWargDestroy

#guard resolvedWargDestroy.stack.isEmpty
#guard !(resolvedWargDestroy.battlefield.any (fun o => o.name == "Velvetwing Butterflies"))
#guard resolvedWargDestroy.objects.any (fun o =>
  o.name == "Velvetwing Butterflies" && o.zone == .graveyard ⟨1⟩)
#guard resolvedWargDestroy.log.any (fun s => mentions s "Velvetwing Butterflies is destroyed")
#guard (resolvedWargDestroy.player ⟨0⟩).graveyard.any (fun id =>
  (resolvedWargDestroy.object! id).name == "Warg Tactics")

-- If the flyer leaves before resolution, the spell does nothing (CR 608.2b).
def wargDestroyTargetGone : Game :=
  let id := (namedPermanent paidWargDestroy "Velvetwing Butterflies").id
  let (g, _) := paidWargDestroy.move id (.graveyard ⟨1⟩) none
  passBoth g

#guard wargDestroyTargetGone.log.any (fun s => mentions s "no longer in play")
#guard !(wargDestroyTargetGone.battlefield.any (fun o => o.name == "Velvetwing Butterflies"))

def wargModePump : Game :=
  mustApply proposedWarg ⟨0⟩ (.chooseMode 1)

#guard wargModePump.pending == .chooseTargets ⟨0⟩
#guard wargModePump.stack.back!.chosenMode == some 1
#guard wargModePump.log.any (fun s => mentions s "chooses mode 2")

-- Mode 2 cannot target an opponent's creature.
#guard
  match wargModePump.apply ⟨0⟩ (.target (Target.permanent
    (namedPermanent wargModePump "Velvetwing Butterflies").id)) with
  | .error msg => mentions msg "Illegal target"
  | .ok _ => false

def paidWargPump : Game :=
  let g := mustApply wargModePump ⟨0⟩
    (.target (Target.permanent (namedPermanent wargModePump "Grizzly Bears").id))
  mustApply g ⟨0⟩ .pay

def resolvedWargPump : Game := passBoth paidWargPump

#guard resolvedWargPump.stack.isEmpty
#guard (namedPermanent resolvedWargPump "Grizzly Bears").status.plusOnePlusOne == 1
#guard resolvedWargPump.power (namedPermanent resolvedWargPump "Grizzly Bears") == 3
#guard resolvedWargPump.toughness (namedPermanent resolvedWargPump "Grizzly Bears") == 3
#guard resolvedWargPump.hasTrample (namedPermanent resolvedWargPump "Grizzly Bears")
#guard resolvedWargPump.hasHexproof (namedPermanent resolvedWargPump "Grizzly Bears")
#guard KeywordAbility.hasHexproof (resolvedWargPump.effectiveKeywords
  (namedPermanent resolvedWargPump "Grizzly Bears"))
#guard resolvedWargPump.log.any (fun s => mentions s "gets a +1/+1 counter")
#guard resolvedWargPump.log.any (fun s =>
  mentions s "gains" && mentions s "trample" && mentions s "hexproof")

/-- A 0/0 survives after receiving a +1/+1 counter. -/
def zeroWithCounter : Game :=
  let g := addPermanent started zeroZero ⟨0⟩ ⟨0⟩
  let id := (namedPermanent g "Zero/Zero").id
  g.applyEffect ⟨0⟩ (Effect.plusOnePlusOneTrampleHexproof) #[Target.permanent id]

#guard zeroWithCounter.power (namedPermanent zeroWithCounter "Zero/Zero") == 1
#guard zeroWithCounter.toughness (namedPermanent zeroWithCounter "Zero/Zero") == 1
#guard (zeroWithCounter.checkSBA).battlefield.any (fun o => o.name == "Zero/Zero")

/-- Hexproof wears off in cleanup; the counter does not. -/
def afterWargPumpCleanup : Game := passBoth (skipTo resolvedWargPump .end 80)

#guard (namedPermanent afterWargPumpCleanup "Grizzly Bears").status.plusOnePlusOne == 1
#guard afterWargPumpCleanup.power (namedPermanent afterWargPumpCleanup "Grizzly Bears") == 3
#guard !afterWargPumpCleanup.hasHexproof (namedPermanent afterWargPumpCleanup "Grizzly Bears")
#guard !afterWargPumpCleanup.hasTrample (namedPermanent afterWargPumpCleanup "Grizzly Bears")
#guard afterWargPumpCleanup.turnNumber == 2

/-- Granted trample assigns leftover combat damage. -/
def afterWargTrampleCombat : Game :=
  let g := addPermanent started grizzlyBears ⟨0⟩ ⟨0⟩
  let g := addPermanent g llanowarElves ⟨1⟩ ⟨1⟩
  let g := g.applyEffect ⟨0⟩ (Effect.plusOnePlusOneTrampleHexproof)
    #[Target.permanent (namedPermanent g "Grizzly Bears").id]
  let g := passBoth (skipTo g .beginningOfCombat 80)
  let g := mustApply g ⟨0⟩ (.declareAttackers #[(namedPermanent g "Grizzly Bears").id])
  let g := passBoth g
  let g := mustApply g ⟨1⟩ (.declareBlockers #[(
    (namedPermanent g "Llanowar Elves").id,
    (namedPermanent g "Grizzly Bears").id)])
  passBoth g

#guard afterWargTrampleCombat.log.any (fun s =>
  mentions s "Grizzly Bears deals 1 combat damage to Llanowar Elves")
#guard afterWargTrampleCombat.log.any (fun s =>
  mentions s "Grizzly Bears tramples for 2 to Nissa")
#guard (afterWargTrampleCombat.player ⟨1⟩).life == 18

/-- Nissa has Lightning Bolt while Chandra's pumped Grizzly Bears has hexproof. -/
def nissaBoltVsHexproof : Game :=
  let g := addPermanent resolvedWargPump mountain ⟨1⟩ ⟨1⟩
  let g := addToHand g lightningBolt ⟨1⟩
  mustApply g ⟨0⟩ .pass

#guard nissaBoltVsHexproof.hasPriority ⟨1⟩
#guard nissaBoltVsHexproof.canCast ⟨1⟩ (handCardNamed nissaBoltVsHexproof ⟨1⟩ "Lightning Bolt")

def proposedNissaBolt : Game :=
  mustApply nissaBoltVsHexproof ⟨1⟩
    (.cast (handCardNamed nissaBoltVsHexproof ⟨1⟩ "Lightning Bolt").id)

#guard
  match proposedNissaBolt.apply ⟨1⟩ (.target (Target.permanent
    (namedPermanent proposedNissaBolt "Grizzly Bears").id)) with
  | .error msg => mentions msg "Illegal target"
  | .ok _ => false

def paidNissaBoltPlayer : Game :=
  let g := mustApply proposedNissaBolt ⟨1⟩ (.target (Target.player ⟨0⟩))
  let g := tapNextMana g ⟨1⟩
  mustApply g ⟨1⟩ .pay

def resolvedNissaBoltPlayer : Game := passBoth paidNissaBoltPlayer

#guard (resolvedNissaBoltPlayer.player ⟨0⟩).life == 17
#guard resolvedNissaBoltPlayer.battlefield.any (fun o => o.name == "Grizzly Bears")

-- After hexproof wears off, the same creature is a legal Lightning Bolt target.
#guard
  (afterWargPumpCleanup.legalTargets ⟨1⟩ (Effect.dealDamage 3)).contains
    (Target.permanent (namedPermanent afterWargPumpCleanup "Grizzly Bears").id)

/-- The agent casts Warg Tactics to destroy a flyer when that is the playable spell. -/
def agentWargDestroyOnly : Game :=
  let g := addPermanent afterDraw velvetwingButterflies ⟨1⟩ ⟨1⟩
  let g := clearHandPlayedLand g ⟨0⟩
  withGreenMana (addToHand g wargTactics ⟨0⟩) ⟨0⟩ 2

#guard
  match Agent.choose agentWargDestroyOnly ⟨0⟩ with
  | some (.cast id) => (agentWargDestroyOnly.object! id).name == "Warg Tactics"
  | _ => false

/-- The agent casts Warg Tactics as a pump when no flyer is available. -/
def agentWargPumpOnly : Game :=
  let g := addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩
  let g := clearHandPlayedLand g ⟨0⟩
  withGreenMana (addToHand g wargTactics ⟨0⟩) ⟨0⟩ 2

#guard
  match Agent.choose agentWargPumpOnly ⟨0⟩ with
  | some (.cast id) => (agentWargPumpOnly.object! id).name == "Warg Tactics"
  | _ => false

/- CR 109.2 / 205.3j / 508.1d: `cantAttackJace` scopes to Jace subtype planeswalkers controlled by `jaceController`. -/
#guard
  let jaceCard : CardDef := { name := "Test Jace", types := #[.planeswalker], subtypes := #[.jace], loyalty := some 3 }
  let nonJaceNamedJace : CardDef := { name := "Jace Imitator", types := #[.planeswalker], subtypes := #[.chandra], loyalty := some 3 }
  let g0 :=
    insertObject
      (insertObject afterDraw jaceCard ⟨1⟩ .battlefield (some ⟨1⟩) { summoningSick := false, counters := #[(.loyalty, 3)] })
      nonJaceNamedJace ⟨1⟩ .battlefield (some ⟨1⟩) { summoningSick := false, counters := #[(.loyalty, 3)] }
  let jObj := namedPermanent g0 "Test Jace"
  let fakeObj := namedPermanent g0 "Jace Imitator"
  let gRestricted := g0.createEffect (.cantAttackJacesThisTurn ⟨0⟩ ⟨1⟩)
  let gOtherCtrl := g0.createEffect (.cantAttackJacesThisTurn ⟨0⟩ ⟨0⟩)
  gRestricted.cantAttackJace ⟨0⟩ jObj &&
    !gRestricted.cantAttackJace ⟨0⟩ fakeObj &&
    !gOtherCtrl.cantAttackJace ⟨0⟩ jObj

end Mtg.Engine.Tests
end

/-! ## Consolidated from `Marvel.lean` -/

section
/-!
# MSH connive, teamwork, Power-up, wards, and remaining catalog interactions.
-/

namespace Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests.Idle

/-! ## Marvel Super Heroes (MSH) -/

#guard statureSizeShifter.staticAbilities == #[StaticAbility.cantBeBlockedIfPowerAtMost 1]
#guard statureSizeShifter.activatedAbilities[0]!.effect == Effect.plusOneX
#guard statureSizeShifter.activatedAbilities[0]!.isPowerUp
#guard statureSizeShifter.activatedAbilities[0]!.cost.mana ==
  ({ symbols := #[.x, .colored .blue, .colored .blue] } : ManaCost)

/-- Power-up costs are reduced by the creature's mana cost if it entered this turn
(CR 702.193b). `{4}{W}` minus Brave Brawler's `{1}{W}` is `{3}`. -/
def brawlerEntered : Game := mshEnter afterDraw braveBrawler

#guard brawlerEntered.loggedEntered (namedPermanent brawlerEntered "Brave Brawler").id
#guard
  let o := namedPermanent brawlerEntered "Brave Brawler"
  let ab := o.printed.activatedAbilities[0]!
  ab.isPowerUp &&
    brawlerEntered.activationManaCost ⟨0⟩ ab (some o) ==
      ({ symbols := #[.generic 3] } : ManaCost)

/-- Without the enters-this-turn flag the power-up cost is printed. -/
def brawlerNoEnterFlag : Game := addPermanent afterDraw braveBrawler ⟨0⟩ ⟨0⟩

#guard !brawlerNoEnterFlag.loggedEntered (namedPermanent brawlerNoEnterFlag "Brave Brawler").id
#guard
  let o := namedPermanent brawlerNoEnterFlag "Brave Brawler"
  let ab := o.printed.activatedAbilities[0]!
  brawlerNoEnterFlag.activationManaCost ⟨0⟩ ab (some o) ==
    ({ symbols := #[.generic 4, .colored .white] } : ManaCost)

/-- Captain America enters with a shield counter (CR 122.1 / 702.193-adjacent). -/
def capEntered : Game := mshEnter afterDraw captainAmericaSuperSoldier

#guard (namedPermanent capEntered "Captain America, Super-Soldier").status.shield == 1
#guard capEntered.log.any (fun s => mentions s "shield counter")

/-- Advance by idle actions until Baron Strucker's optional connive is pending. -/
def skipToMayHaveVillainConnive (g : Game) : Nat → Game
  | 0 => panic! "skipToMayHaveVillainConnive fuel exhausted"
  | n + 1 =>
    match g.pending with
    | .resolutionChoice _ (.chooseBool _ _ _ _ _ _ { optionalOnceSource? := some _, .. }) => g
    | _ =>
      if g.over then panic! "game over while waiting for Baron Strucker"
      else skipToMayHaveVillainConnive (applyIdle g) n

/-- Baron Strucker asks whether the entering Villain connives (MSH 422). -/
def struckerMayConnive : Game :=
  let g := addToHand afterDraw lightningBolt ⟨0⟩
  let g := addPermanent g baronStruckerHYDRAOverlord ⟨0⟩ ⟨0⟩
  let g := mshEnter g redGuardianSuperSoldier
  skipToMayHaveVillainConnive g 24

#guard
  match struckerMayConnive.pending with
  | .resolutionChoice ⟨0⟩ (.chooseBool _ _ _ _ _ (some src) { optionalOnceSource? := some _, .. }) =>
    src == (namedPermanent struckerMayConnive "Baron Strucker, HYDRA Overlord").id &&
      struckerMayConnive.topInterp?.any (fun st =>
        st.ctx.triggerSubjectId == some (namedPermanent struckerMayConnive "Red Guardian, Super-Soldier").id)
  | _ => false
#guard struckerMayConnive.actor == some ⟨0⟩
#guard !struckerMayConnive.hasPriority ⟨0⟩
#guard struckerMayConnive.log.any (fun s => mentions s "may have Red Guardian")
#guard
  match Agent.choose struckerMayConnive ⟨0⟩ with
  | some .accept => true
  | _ => false

def struckerConnived : Game :=
  mustApply struckerMayConnive ⟨0⟩ .accept

#guard struckerConnived.optionalOnceUsedThisTurn (namedPermanent struckerConnived "Baron Strucker, HYDRA Overlord").id
#guard (struckerConnived.player ⟨0⟩).hand.size ==
  (struckerMayConnive.player ⟨0⟩).hand.size + 1
#guard struckerConnived.log.any (fun s => mentions s "connives")

def struckerDeclinedConnive : Game :=
  mustApply struckerMayConnive ⟨0⟩ .decline

#guard !struckerDeclinedConnive.optionalOnceUsedThisTurn (namedPermanent struckerDeclinedConnive "Baron Strucker, HYDRA Overlord").id
#guard (struckerDeclinedConnive.player ⟨0⟩).hand.size ==
  (struckerMayConnive.player ⟨0⟩).hand.size
#guard struckerDeclinedConnive.log.any (fun s => mentions s "declines to have the Villain connive")

/-- A.I.M. Scientists connives on enter: draw, then discard. -/
def scientistsConnive : Game := settle (mshEnter afterDraw aIMScientists) 24

#guard scientistsConnive.log.any (fun s => mentions s "draws")
#guard (scientistsConnive.player ⟨0⟩).hand.size == 7

/-- Agent 13 investigates when a creature you control attacks alone. -/
def agentAttacksAlone : Game :=
  let g := mshEnter afterDraw agent13SharonCarter
  let g := addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩
  let g := passBoth (skipTo g .beginningOfCombat 80)
  let g := mustApply g ⟨0⟩
    (.declareAttackers #[(namedPermanent g "Grizzly Bears").id])
  settle (passBoth g) 40

#guard agentAttacksAlone.battlefield.any (fun o => o.name == "Clue")
#guard agentAttacksAlone.log.any (fun s => mentions s "investigates")

/-- Claim the Kingdom puts a plan counter when a land enters. -/
def planFromLandfall : Game :=
  let g := mshEnter afterDraw claimTheKingdom
  let g := addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩
  settle (mshEnter g forest) 24

#guard (namedPermanent planFromLandfall "Claim the Kingdom").status.plan == 1
#guard (namedPermanent planFromLandfall "Grizzly Bears").status.plusOnePlusOne == 1

/-- Helicarrier Strike announces teamwork (CR 601.2b) and taps the creature at CR 601.2h. -/
def teamworkAnnouncedStrike : Game :=
  let g := addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩
  let g := insertObject g grayOgre ⟨1⟩ .battlefield (some ⟨1⟩)
    { attackingTarget := some (.player ⟨0⟩), summoningSick := false }
  let g := addToHand g helicarrierStrike ⟨0⟩
  let g := withMana g ⟨0⟩ .white 1
  let g := mustApply g ⟨0⟩ (.cast (handCardNamed g ⟨0⟩ "Helicarrier Strike").id)
  let g := mustApply g ⟨0⟩ (.announceTeamwork true)
  mustApply g ⟨0⟩ (.choosePermanents #[(namedPermanent g "Grizzly Bears").id])

#guard !(namedPermanent teamworkAnnouncedStrike "Grizzly Bears").status.tapped
#guard teamworkAnnouncedStrike.log.any (fun s => mentions s "announces teamwork")

def teamworkPaidStrike : Game :=
  let g := mustApply teamworkAnnouncedStrike ⟨0⟩
    (.target (.permanent (namedPermanent teamworkAnnouncedStrike "Gray Ogre").id))
  mustApply g ⟨0⟩ .pay

#guard (namedPermanent teamworkPaidStrike "Grizzly Bears").status.tapped
#guard teamworkPaidStrike.log.any (fun s => mentions s "pays a teamwork cost")
#guard
  let g := addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩
  let g := addPermanent g treasureToken ⟨1⟩ ⟨1⟩
  g.countOpponentArtifacts ⟨0⟩ == 1 &&
    g.countArtifactsControlledBy ⟨1⟩ == 1 &&
    (g.pickTeamworkCreatures ⟨0⟩ 2) == #[(namedPermanent g "Grizzly Bears").id]

/-- Okoye creates two 1/1 white Soldier tokens on enter. -/
def okoyeSoldiers : Game := settle (mshEnter afterDraw okoyeDoraMilajeLeader) 24

#guard
  (okoyeSoldiers.battlefield.filter (fun o =>
    o.name == "Soldier" && o.printed.isToken)).size == 2

/-- Black Panther draws when he deals combat damage. -/
def pantherCombatDraw : Game :=
  let g := addPermanent afterDraw blackPantherHopeEnduring ⟨0⟩ ⟨0⟩
  let o := namedPermanent g "Black Panther, Hope Enduring"
  let g := g.markAttacking o.id
  settle g.combatDamage 24

#guard (pantherCombatDraw.player ⟨0⟩).hand.size ≥ 8
#guard pantherCombatDraw.log.any (fun s => mentions s "draws")

-- Daredevil looks at the library top; modeled as a stratified static ability.
#guard daredevilManWithoutFear.staticAbilities.contains .mayLookAtTopAnytime

-- Hidden Lair's second ability is {T}: Add {U} or {B} when it entered
-- this turn or you control a basic land.
#guard hiddenLair.enteredOrBasicAddMana ==
  #[.colored .blue, .colored .black]
#guard hiddenLair.requiresEnteredOrBasicAdd
#guard hiddenLair.manaAbilities.contains (.colored .blue)

def hiddenLairEntered : Game := mshEnter afterDraw hiddenLair

#guard hiddenLairEntered.loggedEntered (namedPermanent hiddenLairEntered "Hidden Lair").id
#guard
  hiddenLairEntered.manaAbilitiesOf (namedPermanent hiddenLairEntered "Hidden Lair") ==
    #[.colorless, .colored .blue, .colored .black]

def hiddenLairTappedBlue : Game :=
  mustApply hiddenLairEntered ⟨0⟩
    (.tapForMana (namedPermanent hiddenLairEntered "Hidden Lair").id (.colored .blue))

#guard (namedPermanent hiddenLairTappedBlue "Hidden Lair").status.tapped
#guard (hiddenLairTappedBlue.player ⟨0⟩).manaPool.blue == 1
#guard hiddenLairTappedBlue.log.any (fun s => mentions s "blue")

/-- Without entering this turn or a basic, Hidden Lair taps only for `{C}`. -/
def hiddenLairStuck : Game := addPermanent afterDraw hiddenLair ⟨0⟩ ⟨0⟩

#guard !hiddenLairStuck.loggedEntered (namedPermanent hiddenLairStuck "Hidden Lair").id
#guard
  hiddenLairStuck.manaAbilitiesOf (namedPermanent hiddenLairStuck "Hidden Lair") ==
    #[.colorless]
#guard
  match hiddenLairStuck.tapForMana ⟨0⟩
      (namedPermanent hiddenLairStuck "Hidden Lair").id (.colored .blue) with
  | .error msg => mentions msg "entered this turn"
  | .ok _ => false

/-- A basic land you control unlocks Hidden Lair's colored mana. -/
def hiddenLairWithIsland : Game :=
  addUntappedLand (addPermanent afterDraw hiddenLair ⟨0⟩ ⟨0⟩) island

#guard hiddenLairWithIsland.controlsBasicLand ⟨0⟩
#guard
  match hiddenLairWithIsland.tapForMana ⟨0⟩
      (namedPermanent hiddenLairWithIsland "Hidden Lair").id (.colored .blue) with
  | .ok g =>
    (namedPermanent g "Hidden Lair").status.tapped &&
      (g.player ⟨0⟩).manaPool.blue == 1
  | .error _ => false

def hiddenLairWithSwamp : Game :=
  addUntappedLand (addPermanent afterDraw hiddenLair ⟨0⟩ ⟨0⟩) swamp

/-- Propose `card` from hand after putting it there. -/
def proposeFromHand (g : Game) (card : CardDef) : Game :=
  let g := addToHand g card ⟨0⟩
  mustApply g ⟨0⟩ (.cast (handCardNamed g ⟨0⟩ card.name).id)

/-- Hidden Lair entered this turn; `{U}` must come from its colored ability. -/
def hiddenLairPayingDoombot : Game :=
  proposeFromHand hiddenLairEntered aerialDoombot

#guard
  match hiddenLairPayingDoombot.pending with
  | .activateManaAbilities ⟨0⟩ => true
  | _ => false

#guard
  match Agent.chooseManaPayment hiddenLairPayingDoombot ⟨0⟩ with
  | some (.tapForMana id (.colored .blue)) =>
    (hiddenLairPayingDoombot.object! id).name == "Hidden Lair"
  | _ => false

/-- Hidden Lair entered this turn; `{B}` must come from its colored ability. -/
def hiddenLairPayingDeathlok : Game :=
  proposeFromHand hiddenLairEntered projectDeathlokSoldier

#guard
  match Agent.chooseManaPayment hiddenLairPayingDeathlok ⟨0⟩ with
  | some (.tapForMana id (.colored .black)) =>
    (hiddenLairPayingDeathlok.object! id).name == "Hidden Lair"
  | _ => false

/-- Without the colored ability, Hidden Lair cannot pay `{U}`. -/
def hiddenLairStuckPayingDoombot : Game :=
  proposeFromHand hiddenLairStuck aerialDoombot

#guard
  match Agent.chooseManaPayment hiddenLairStuckPayingDoombot ⟨0⟩ with
  | some .pay =>
    !(namedPermanent hiddenLairStuckPayingDoombot "Hidden Lair").status.tapped
  | _ => false

/-- Island already makes `{U}`; Hidden Lair must tap for `{B}` so `{U}{B}`
is still payable. -/
def hiddenLairScientistWithIsland : Game :=
  proposeFromHand hiddenLairWithIsland scientistSupremeOfAIM

#guard
  match hiddenLairScientistWithIsland.proposedSpell with
  | some prop =>
    let lair := namedPermanent hiddenLairScientistWithIsland "Hidden Lair"
    let isl := namedPermanent hiddenLairScientistWithIsland "Island"
    hiddenLairScientistWithIsland.preferredManaType ⟨0⟩ lair
      (hiddenLairScientistWithIsland.manaAbilitiesOf lair) prop.cost
      [(isl, hiddenLairScientistWithIsland.manaAbilitiesOf isl)] ==
        some (.colored .black)
  | none => false

#guard
  match Agent.chooseManaPayment hiddenLairScientistWithIsland ⟨0⟩ with
  | some (.tapForMana id (.colored .black)) =>
    (hiddenLairScientistWithIsland.object! id).name == "Hidden Lair"
  | _ => false

/-- Swamp already makes `{B}`; Hidden Lair must tap for `{U}`. -/
def hiddenLairScientistWithSwamp : Game :=
  proposeFromHand hiddenLairWithSwamp scientistSupremeOfAIM

#guard
  match Agent.chooseManaPayment hiddenLairScientistWithSwamp ⟨0⟩ with
  | some (.tapForMana id (.colored .blue)) =>
    (hiddenLairScientistWithSwamp.object! id).name == "Hidden Lair"
  | _ => false

/- Stature, Size Shifter: unblockable at power ≤ 1; power-up puts X +1/+1. -/

def statureInPlay : Game :=
  addPermanent afterDraw statureSizeShifter ⟨0⟩ ⟨0⟩

#guard (namedPermanent statureInPlay "Stature, Size Shifter").printed.power == some (.fixed 1)
#guard statureInPlay.power (namedPermanent statureInPlay "Stature, Size Shifter") == 1
#guard statureInPlay.hasCantBeBlocked (namedPermanent statureInPlay "Stature, Size Shifter")

/-- Stature attacks at 1 power; Bears cannot block. -/
def statureAttacking : Game :=
  let g := addPermanent afterDraw statureSizeShifter ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨1⟩ ⟨1⟩
  let g := passBoth (skipTo g .beginningOfCombat 80)
  mustApply g ⟨0⟩ (.declareAttackers #[(namedPermanent g "Stature, Size Shifter").id])

def statureReadyToBlock : Game := passBoth statureAttacking

#guard statureReadyToBlock.pending == .declareBlockers
#guard !statureReadyToBlock.canBlock
  (namedPermanent statureReadyToBlock "Grizzly Bears")
  (namedPermanent statureReadyToBlock "Stature, Size Shifter")
#guard
  match statureReadyToBlock.apply ⟨1⟩ (.declareBlockers #[(
    (namedPermanent statureReadyToBlock "Grizzly Bears").id,
    (namedPermanent statureReadyToBlock "Stature, Size Shifter").id)]) with
  | .error msg => mentions msg "cannot block"
  | .ok _ => false

/-- After power-up counters, Stature is 4/4 and can be blocked. -/
def staturePumpedInCombat : Game :=
  let g := addPermanent afterDraw statureSizeShifter ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨1⟩ ⟨1⟩
  let o := namedPermanent g "Stature, Size Shifter"
  let g := g.recordPutCounters o.id .plusOnePlusOne 3
  let g := passBoth (skipTo g .beginningOfCombat 80)
  let g := mustApply g ⟨0⟩
    (.declareAttackers #[(namedPermanent g "Stature, Size Shifter").id])
  passBoth g

#guard staturePumpedInCombat.power
  (namedPermanent staturePumpedInCombat "Stature, Size Shifter") == 4
#guard !staturePumpedInCombat.hasCantBeBlocked
  (namedPermanent staturePumpedInCombat "Stature, Size Shifter")
#guard staturePumpedInCombat.canBlock
  (namedPermanent staturePumpedInCombat "Grizzly Bears")
  (namedPermanent staturePumpedInCombat "Stature, Size Shifter")

/-- Stature in play with enough blue to activate `{X}{U}{U}` at X = 3. -/
def statureReady : Game :=
  let g := addPermanent afterDraw statureSizeShifter ⟨0⟩ ⟨0⟩
  withBlueMana (g.recordLandPlayed ⟨0⟩) ⟨0⟩ 5

def proposedStature : Game :=
  mustApply statureReady ⟨0⟩ (.activate (namedPermanent statureReady "Stature, Size Shifter").id 0)

#guard proposedStature.pending == .chooseX ⟨0⟩
#guard proposedStature.proposedSpell.isSome
#guard (proposedStature.object! proposedStature.stack.back!.objectId).abilityEffect ==
  some (Effect.plusOneX)
#guard proposedStature.log.any (fun s => mentions s "begins activating Stature")
#guard proposedStature.log.any (fun s => mentions s "must choose a value for X")

def statureXChosen : Game :=
  mustApply proposedStature ⟨0⟩ (.chooseX 3)

#guard statureXChosen.pending == .activateManaAbilities ⟨0⟩
#guard (statureXChosen.object! statureXChosen.stack.back!.objectId).chosenX == some 3
#guard
  match statureXChosen.proposedSpell with
  | some prop =>
    prop.cost == ({ symbols := #[.generic 3, .colored .blue, .colored .blue] } : ManaCost)
  | none => false
#guard statureXChosen.log.any (fun s => mentions s "chooses X = 3")

def paidStature : Game := mustApply statureXChosen ⟨0⟩ .pay

#guard paidStature.hasPriority ⟨0⟩
#guard paidStature.stack.size == 1
#guard (namedPermanent paidStature "Stature, Size Shifter").status.plusOnePlusOne == 0
#guard paidStature.powerUpUsed (namedPermanent paidStature "Stature, Size Shifter").id
#guard paidStature.powerUpActivations (namedPermanent paidStature "Stature, Size Shifter").id == 1

def staturePowerUpResolved : Game := passBoth paidStature

#guard staturePowerUpResolved.stack.isEmpty
#guard (namedPermanent staturePowerUpResolved "Stature, Size Shifter").status.plusOnePlusOne == 3
#guard staturePowerUpResolved.power
  (namedPermanent staturePowerUpResolved "Stature, Size Shifter") == 4
#guard staturePowerUpResolved.toughness
  (namedPermanent staturePowerUpResolved "Stature, Size Shifter") == 4
#guard !staturePowerUpResolved.hasCantBeBlocked
  (namedPermanent staturePowerUpResolved "Stature, Size Shifter")
#guard staturePowerUpResolved.log.any (fun s =>
  mentions s "Stature, Size Shifter gets 3 +1/+1 counters")

/-- Entered this turn, `{X}{U}{U}` minus `{U}` is `{X}{U}`. -/
def statureEntered : Game := mshEnter afterDraw statureSizeShifter

#guard statureEntered.loggedEntered (namedPermanent statureEntered "Stature, Size Shifter").id
#guard
  let o := namedPermanent statureEntered "Stature, Size Shifter"
  let ab := o.printed.activatedAbilities[0]!
  statureEntered.activationManaCost ⟨0⟩ ab (some o) ==
    ({ symbols := #[.x, .colored .blue] } : ManaCost)
#guard
  let o := namedPermanent statureEntered "Stature, Size Shifter"
  let ab := o.printed.activatedAbilities[0]!
  let cost :=
    statureEntered.activationManaCost ⟨0⟩ ab (source := some o) (chosenX := some 2)
  cost == ({ symbols := #[.generic 2, .colored .blue] } : ManaCost)

/-- Power-up is used after activation even if X is 0. -/
def statureXZeroUsed : Game :=
  let g := mustApply proposedStature ⟨0⟩ (.chooseX 0)
  mustApply g ⟨0⟩ .pay

#guard statureXZeroUsed.powerUpUsed (namedPermanent statureXZeroUsed "Stature, Size Shifter").id
#guard
  let o := namedPermanent statureXZeroUsed "Stature, Size Shifter"
  !statureXZeroUsed.canActivate ⟨0⟩ o o.printed.activatedAbilities[0]!

/- Empty-spec statics and unused `cantBeBlockedByPowerAtLeast` actually apply. -/

/-- Attach `eqName` to `hostName`. -/
def attachNamed (g : Game) (eqName hostName : String) : Game :=
  g.attachSourceTo (namedPermanent g eqName) (namedPermanent g hostName)

/-- Thranduil the Strategist: other Elves have `{T}: Add {G} or {U}`. -/
def thranduilGrantsElfMana : Game :=
  addPermanent (addPermanent afterDraw thranduilTheStrategist ⟨0⟩ ⟨0⟩)
    llanowarElves ⟨0⟩ ⟨0⟩

#guard
  let elf := namedPermanent thranduilGrantsElfMana "Llanowar Elves"
  (thranduilGrantsElfMana.manaAbilitiesOf elf).contains (.colored .green) &&
    (thranduilGrantsElfMana.manaAbilitiesOf elf).contains (.colored .blue)
#guard
  let th := namedPermanent thranduilGrantsElfMana "Thranduil the Strategist"
  !(thranduilGrantsElfMana.manaAbilitiesOf th).contains (.colored .blue)

def thranduilElfTappedBlue : Game :=
  mustApply thranduilGrantsElfMana ⟨0⟩
    (.tapForMana (namedPermanent thranduilGrantsElfMana "Llanowar Elves").id
      (.colored .blue))

#guard (namedPermanent thranduilElfTappedBlue "Llanowar Elves").status.tapped
#guard (thranduilElfTappedBlue.player ⟨0⟩).manaPool.blue == 1

/-- Thorin: other Dwarves get +1/+0 per artifact token. -/
def thorinWithMauler : Game :=
  let g := addPermanent afterDraw thorinKingOfDurinsFolk ⟨0⟩ ⟨0⟩
  let g := addPermanent g dwarvenMauler ⟨0⟩ ⟨0⟩
  g.createTreasureTokens ⟨0⟩ 2

#guard thorinWithMauler.power (namedPermanent thorinWithMauler "Dwarven Mauler") == 4
#guard thorinWithMauler.toughness (namedPermanent thorinWithMauler "Dwarven Mauler") == 1
#guard thorinWithMauler.power
  (namedPermanent thorinWithMauler "Thorin, King of Durin's Folk") == 4

/-- Bilbo can't be blocked by power 3 or greater. -/
def bilboReadyToBlock : Game :=
  let g := addPermanent afterDraw bilboUnexpectedAdventurer ⟨0⟩ ⟨0⟩
  let g := addPermanent g hillGiant ⟨1⟩ ⟨1⟩
  let g := addPermanent g grizzlyBears ⟨1⟩ ⟨1⟩
  let g := passBoth (skipTo g .beginningOfCombat 80)
  let g := mustApply g ⟨0⟩
    (.declareAttackers #[(namedPermanent g "Bilbo, Unexpected Adventurer").id])
  passBoth g

#guard !bilboReadyToBlock.canBlock
  (namedPermanent bilboReadyToBlock "Hill Giant")
  (namedPermanent bilboReadyToBlock "Bilbo, Unexpected Adventurer")
#guard bilboReadyToBlock.canBlock
  (namedPermanent bilboReadyToBlock "Grizzly Bears")
  (namedPermanent bilboReadyToBlock "Bilbo, Unexpected Adventurer")
#guard
  match bilboReadyToBlock.apply ⟨1⟩ (.declareBlockers #[(
    (namedPermanent bilboReadyToBlock "Hill Giant").id,
    (namedPermanent bilboReadyToBlock "Bilbo, Unexpected Adventurer").id)]) with
  | .error msg => mentions msg "cannot block"
  | .ok _ => false

/-- Enchanted River's Grasp: loses abilities and doesn't untap. -/
def riverGraspOnGoblin : Game :=
  let g := addPermanent afterDraw enchantedRiverSGrasp ⟨0⟩ ⟨0⟩
  let g := addPermanent g ragingGoblin ⟨1⟩ ⟨1⟩
  attachNamed g "Enchanted River's Grasp" "Raging Goblin"

#guard !riverGraspOnGoblin.hasHaste
  (namedPermanent riverGraspOnGoblin "Raging Goblin")
#guard riverGraspOnGoblin.hostSkipsUntapStep
  (namedPermanent riverGraspOnGoblin "Raging Goblin")
#guard !riverGraspOnGoblin.hostCantBecomeUntapped
  (namedPermanent riverGraspOnGoblin "Raging Goblin")

def riverGraspOnElf : Game :=
  let g := addPermanent afterDraw enchantedRiverSGrasp ⟨0⟩ ⟨0⟩
  let g := addPermanent g llanowarElves ⟨1⟩ ⟨1⟩
  attachNamed g "Enchanted River's Grasp" "Llanowar Elves"

#guard (riverGraspOnElf.manaAbilitiesOf
  (namedPermanent riverGraspOnElf "Llanowar Elves")).isEmpty

/-- Bilbo's Ring: hexproof and unblockable during your turn only. -/
def bilboRingEquipped : Game :=
  let g := addPermanent afterDraw bilboSRing ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩
  attachNamed g "Bilbo's Ring" "Grizzly Bears"

#guard bilboRingEquipped.hasHexproof
  (namedPermanent bilboRingEquipped "Grizzly Bears")
#guard bilboRingEquipped.hasCantBeBlocked
  (namedPermanent bilboRingEquipped "Grizzly Bears")
#guard !bilboRingEquipped.canBeTargetedBy ⟨1⟩
  (namedPermanent bilboRingEquipped "Grizzly Bears")

def bilboRingOnNissaTurn : Game :=
  bilboRingEquipped.record (GameEvent.turnBegan (bilboRingEquipped.turnNumber + 1) ⟨1⟩)

#guard !bilboRingOnNissaTurn.hasHexproof
  (namedPermanent bilboRingOnNissaTurn "Grizzly Bears")
#guard !bilboRingOnNissaTurn.hasCantBeBlocked
  (namedPermanent bilboRingOnNissaTurn "Grizzly Bears")
#guard bilboRingOnNissaTurn.canBeTargetedBy ⟨1⟩
  (namedPermanent bilboRingOnNissaTurn "Grizzly Bears")

/-- Glamdring: first strike and +1/+0 per instant/sorcery in your graveyard. -/
def glamdringEquipped : Game :=
  let g := addPermanent afterDraw glamdring ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩
  let g := addToGraveyard g lightningBolt ⟨0⟩
  let g := addToGraveyard g shock ⟨0⟩
  attachNamed g "Glamdring" "Grizzly Bears"

#guard glamdringEquipped.hasFirstStrike
  (namedPermanent glamdringEquipped "Grizzly Bears")
#guard glamdringEquipped.power (namedPermanent glamdringEquipped "Grizzly Bears") == 4
#guard glamdringEquipped.toughness (namedPermanent glamdringEquipped "Grizzly Bears") == 2

/-- My Precious: equipped creature has hexproof and can't be blocked. -/
def myPreciousEquipped : Game :=
  let g := addPermanent afterDraw myPrecious ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩
  attachNamed g "My Precious" "Grizzly Bears"

#guard myPreciousEquipped.hasHexproof
  (namedPermanent myPreciousEquipped "Grizzly Bears")
#guard myPreciousEquipped.hasCantBeBlocked
  (namedPermanent myPreciousEquipped "Grizzly Bears")

/-- Black Panther prevents all damage that would be dealt to him. -/
def pantherDamagePrevented : Game :=
  let g := addPermanent afterDraw blackPantherHopeEnduring ⟨0⟩ ⟨0⟩
  let p := namedPermanent g "Black Panther, Hope Enduring"
  g.dealDamageToPermanent p 3 (source := some (g.snapshot p))

#guard (namedPermanent pantherDamagePrevented "Black Panther, Hope Enduring").status.damage == 0
#guard pantherDamagePrevented.log.any (fun s => mentions s "prevented")

/-- Cast Lightning Bolt at an opponent's permanent, lock in the cost, and
advance until its Ward ability resolves on the stack (CR 702.21a). -/
def boltAt (g : Game) (name : String) : Game :=
  let g := addToHand g lightningBolt ⟨0⟩
  let g := withRedMana g ⟨0⟩ 1
  let g := proposeTargeted g ⟨0⟩ (handCardNamed g ⟨0⟩ "Lightning Bolt").id
    (Target.permanent (namedPermanent g name).id)
  let g := mustApply g ⟨0⟩ .pay
  (List.range 8).foldl (fun g _ =>
    match g.pending with
    | .payWard .. => g
    | .chooseTriggerToStack p => mustApply g p (.stackTriggers (g.defaultTriggerSourceIds p))
    | .none => mustApply g g.priority .pass
    | _ => g) g

/-- Saruman ward: discard an enchantment, instant, or sorcery or the spell
is countered. -/
def sarumanWardPending : Game :=
  boltAt (addPermanent afterDraw sarumanOfManyColors ⟨1⟩ ⟨1⟩)
    "Saruman of Many Colors"

#guard
  match sarumanWardPending.pending with
  | .payWard p _ cost _ => (p == ⟨0⟩) && cost == CostSpec.discardEnchantmentInstantOrSorcery
  | _ => false

def sarumanWardDeclined : Game :=
  mustApply sarumanWardPending ⟨0⟩ .decline

#guard sarumanWardDeclined.stack.isEmpty
#guard sarumanWardDeclined.log.any (fun s => mentions s "countered")

def sarumanWardPaid : Game :=
  let g := addToHand sarumanWardPending shock ⟨0⟩
  mustApply g ⟨0⟩ (.discard (handCardNamed g ⟨0⟩ "Shock").id)

#guard sarumanWardPaid.stack.any (fun e =>
  (sarumanWardPaid.object! e.objectId).name == "Lightning Bolt")
#guard sarumanWardPaid.log.any (fun s => mentions s "discards Shock")

/-- Sauron ward: sacrifice a legendary artifact or creature. -/
def sauronWardPending : Game :=
  let g := addPermanent afterDraw sauronTheDarkLord ⟨1⟩ ⟨1⟩
  let g := addPermanent g gandalfWanderingWizard ⟨0⟩ ⟨0⟩
  boltAt g "Sauron, the Dark Lord"

#guard
  match sauronWardPending.pending with
  | .payWard p _ cost _ => (p == ⟨0⟩) && cost == CostSpec.sacrificeLegendaryArtifactOrCreature
  | _ => false

def sauronWardPaid : Game :=
  mustApply sauronWardPending ⟨0⟩
    (.sacrifice (namedPermanent sauronWardPending "Gandalf, Wandering Wizard").id)

#guard !sauronWardPaid.battlefield.any (fun o => o.name == "Gandalf, Wandering Wizard")
#guard sauronWardPaid.stack.any (fun e =>
  (sauronWardPaid.object! e.objectId).name == "Lightning Bolt")

/-- Printed `ward {3}` on Gandalf. -/
def gandalfWardPending : Game :=
  boltAt (addPermanent afterDraw gandalfWanderingWizard ⟨1⟩ ⟨1⟩)
    "Gandalf, Wandering Wizard"

#guard
  match gandalfWardPending.pending with
  | .payWard p _ cost _ => (p == ⟨0⟩) && cost.soleGenericMana? == some 3
  | _ => false

def gandalfWardPaid : Game :=
  let g := gandalfWardPending.emptyManaPools.addMana ⟨0⟩ .colorless 3
  mustApply g ⟨0⟩ .payGeneric

#guard gandalfWardPaid.stack.any (fun e =>
  (gandalfWardPaid.object! e.objectId).name == "Lightning Bolt")
#guard gandalfWardPaid.log.any (fun s => mentions s "pays {3}")

/-- Equipped creature has ward {1} (Dwarven Mattock). -/
def mattockWardPending : Game :=
  let g := addPermanent afterDraw dwarvenMattock ⟨1⟩ ⟨1⟩
  let g := addPermanent g dwarvenMauler ⟨1⟩ ⟨1⟩
  let g := attachNamed g "Dwarven Mattock" "Dwarven Mauler"
  boltAt g "Dwarven Mauler"

#guard
  match mattockWardPending.pending with
  | .payWard p _ cost _ => (p == ⟨0⟩) && cost.soleGenericMana? == some 1
  | _ => false

/-- Titania: ward — discard a card or pay {2}. -/
def titaniaWardPending : Game :=
  boltAt (addPermanent afterDraw titaniaRuggedRumbler ⟨1⟩ ⟨1⟩)
    "Titania, Rugged Rumbler"

#guard
  match titaniaWardPending.pending with
  | .payWard p _ cost _ => (p == ⟨0⟩) && cost == CostSpec.discardCardOrPayGeneric 2
  | _ => false

def titaniaWardDiscarded : Game :=
  let g := addToHand titaniaWardPending forest ⟨0⟩
  mustApply g ⟨0⟩ (.discard (handCardNamed g ⟨0⟩ "Forest").id)

#guard titaniaWardDiscarded.stack.any (fun e =>
  (titaniaWardDiscarded.object! e.objectId).name == "Lightning Bolt")

/-- Titania: additional cost is discard a card or pay {2} (CR 601.2b). -/
def titaniaReady : Game :=
  let g := readyMain (emptyHand afterDraw ⟨0⟩)
  withBlackMana (addToHand (addToHand g titaniaRuggedRumbler ⟨0⟩) forest ⟨0⟩) ⟨0⟩ 4

#guard titaniaReady.canCast ⟨0⟩ (handCardNamed titaniaReady ⟨0⟩ "Titania, Rugged Rumbler")
#guard titaniaRuggedRumbler.announcesAdditionalCost
#guard titaniaRuggedRumbler.additionalCosts == #[AdditionalCostSpec.mandatory (CostSpec.discardCardOrPayGeneric 2)]

def proposedTitania : Game :=
  mustApply titaniaReady ⟨0⟩
    (.cast (handCardNamed titaniaReady ⟨0⟩ "Titania, Rugged Rumbler").id)

#guard
  match proposedTitania.pending with
  | .chooseAdditionalCost ⟨0⟩ => true
  | _ => false
#guard proposedTitania.log.any (fun s =>
  mentions s "must choose an additional cost (CR 601.2b)")
#guard
  match proposedTitania.apply ⟨0⟩ .pay with
  | .error msg => mentions msg "Choose an additional cost first (CR 601.2b)"
  | .ok _ => false
#guard
  match Agent.choose proposedTitania ⟨0⟩ with
  | some (.chooseAdditionalCost false) => true
  | _ => false

def titaniaDiscardChosen : Game :=
  mustApply proposedTitania ⟨0⟩ (.chooseAdditionalCost false)

#guard
  match titaniaDiscardChosen.proposedSpell with
  | some prop => prop.needsDiscardCard && !prop.needsSacrificeOther &&
      prop.cost.manaValue == titaniaRuggedRumbler.manaValue
  | none => false
#guard titaniaDiscardChosen.pending == .activateManaAbilities ⟨0⟩
#guard titaniaDiscardChosen.log.any (fun s =>
  mentions s "chooses to discard a card as an additional cost (CR 601.2b)")

def titaniaPaidDiscard : Game := mustApply titaniaDiscardChosen ⟨0⟩ .pay

#guard
  match titaniaPaidDiscard.pending with
  | .resolutionChoice ⟨0⟩ (.payProposalCost _ .discardCard) => true
  | _ => false
#guard titaniaPaidDiscard.proposedSpell.isSome
#guard !(titaniaPaidDiscard.log.any (fun s => mentions s "casts Titania"))
#guard titaniaPaidDiscard.log.any (fun s => mentions s "must discard a card")

def titaniaCastViaDiscard : Game :=
  mustApply titaniaPaidDiscard ⟨0⟩
    (.discard (handCardNamed titaniaPaidDiscard ⟨0⟩ "Forest").id)

#guard titaniaCastViaDiscard.log.any (fun s => mentions s "casts Titania")
#guard (titaniaCastViaDiscard.handObjects ⟨0⟩).isEmpty
#guard (namedGraveyardCard titaniaCastViaDiscard ⟨0⟩ "Forest").name == "Forest"
#guard titaniaCastViaDiscard.stack.any (fun e =>
  (titaniaCastViaDiscard.object! e.objectId).name == "Titania, Rugged Rumbler")

def titaniaResolvedViaDiscard : Game := passBoth titaniaCastViaDiscard

#guard titaniaResolvedViaDiscard.battlefield.any (fun o =>
  o.name == "Titania, Rugged Rumbler")

def titaniaPayGenericReady : Game :=
  let g := readyMain (emptyHand afterDraw ⟨0⟩)
  withBlackMana (addToHand g titaniaRuggedRumbler ⟨0⟩) ⟨0⟩ 6

#guard
  match titaniaPayGenericReady.apply ⟨0⟩
      (.cast (handCardNamed titaniaPayGenericReady ⟨0⟩ "Titania, Rugged Rumbler").id) with
  | .ok g =>
    (match Agent.choose g ⟨0⟩ with
     | some (.chooseAdditionalCost true) => true
     | _ => false) &&
      (match g.apply ⟨0⟩ (.chooseAdditionalCost false) with
       | .error msg => mentions msg "requires discarding a card"
       | .ok _ => false)
  | .error _ => false

def titaniaPayGenericChosen : Game :=
  let g := mustApply titaniaPayGenericReady ⟨0⟩
    (.cast (handCardNamed titaniaPayGenericReady ⟨0⟩ "Titania, Rugged Rumbler").id)
  mustApply g ⟨0⟩ (.chooseAdditionalCost true)

#guard
  match titaniaPayGenericChosen.proposedSpell with
  | some prop =>
    !prop.needsDiscardCard && !prop.needsSacrificeOther &&
      prop.cost.manaValue == titaniaRuggedRumbler.manaValue + 2
  | none => false
#guard titaniaPayGenericChosen.pending == .activateManaAbilities ⟨0⟩
#guard titaniaPayGenericChosen.log.any (fun s =>
  mentions s "chooses to pay {2} as an additional cost (CR 601.2b)")

def titaniaCastViaPay : Game := mustApply titaniaPayGenericChosen ⟨0⟩ .pay

#guard titaniaCastViaPay.log.any (fun s => mentions s "casts Titania")
#guard titaniaCastViaPay.pending == .none

/-- Ruling 582: casting Titania without paying its mana cost still requires
the mandatory additional cost. -/
def titaniaFreeCastReady : Game :=
  let g := readyMain (emptyHand afterDraw ⟨0⟩)
  let g := addToHand (addToHand g titaniaRuggedRumbler ⟨0⟩) forest ⟨0⟩
  let card := handCardNamed g ⟨0⟩ "Titania, Rugged Rumbler"
  g.createEffect (.playPermission card.id {
    player := ⟨0⟩, withoutManaCost := true } 1)

def titaniaFreeCastViaDiscard : Game :=
  let g := mustApply titaniaFreeCastReady ⟨0⟩
    (.cast (handCardNamed titaniaFreeCastReady ⟨0⟩ "Titania, Rugged Rumbler").id)
  let g := mustApply g ⟨0⟩ (.chooseAdditionalCost false)
  let g := mustApply g ⟨0⟩ .pay
  mustApply g ⟨0⟩ (.discard (handCardNamed g ⟨0⟩ "Forest").id)

#guard
  match (mustApply titaniaFreeCastReady ⟨0⟩
      (.cast (handCardNamed titaniaFreeCastReady ⟨0⟩
        "Titania, Rugged Rumbler").id)).pending with
  | .chooseAdditionalCost ⟨0⟩ => true
  | _ => false
#guard !(titaniaFreeCastReady.playManaCost
  (handCardNamed titaniaFreeCastReady ⟨0⟩ "Titania, Rugged Rumbler")
  titaniaRuggedRumbler).includesManaPayment
#guard titaniaFreeCastViaDiscard.log.any (fun s => mentions s "casts Titania")
#guard (namedGraveyardCard titaniaFreeCastViaDiscard ⟨0⟩ "Forest").name == "Forest"

/-- The Serpent Society: ward — get five poison counters. -/
def serpentWardPending : Game :=
  boltAt (addPermanent afterDraw theSerpentSociety ⟨1⟩ ⟨1⟩)
    "The Serpent Society"

#guard
  match serpentWardPending.pending with
  | .payWard p _ cost _ => (p == ⟨0⟩) && cost.solePoisonCounters? == some 5
  | _ => false

def serpentWardPaid : Game :=
  mustApply serpentWardPending ⟨0⟩ .pay

#guard (serpentWardPaid.player ⟨0⟩).poison == 5
#guard serpentWardPaid.stack.any (fun e =>
  (serpentWardPaid.object! e.objectId).name == "Lightning Bolt")

/-- Elven Chorus grants `{T}: Add one mana of any color` to creatures. -/
def chorusGrantsAnyColor : Game :=
  addPermanent (addPermanent afterDraw elvenChorus ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩

#guard
  (chorusGrantsAnyColor.manaAbilitiesOf
    (namedPermanent chorusGrantsAnyColor "Grizzly Bears")).contains (.colored .red)

/-- `applyTriggeredAbility` resolves unified `Instruction` bodies directly.
A `.onEnterDraw 1` trigger draws a card via the unified interpreter. -/
def applyTriggeredAbilityDrawsViaUnified : Game :=
  afterDraw.applyTriggeredAbility ⟨0⟩ (.onEnterDraw 1) none

#guard (applyTriggeredAbilityDrawsViaUnified.player ⟨0⟩).hand.size ==
  (afterDraw.player ⟨0⟩).hand.size + 1

/-- Colleen Wing: +1/+1 and scry via unified `Instruction` resolution. -/
def colleenWingPlusOneScry : Game :=
  let g := addPermanent afterDraw colleenWingStreetSamurai ⟨0⟩ ⟨0⟩
  let src := namedPermanent g "Colleen Wing, Street Samurai"
  g.applyTriggeredAbility ⟨0⟩ (.onCasting Effect.castingPlusOneScry) (some src.id)

#guard (namedPermanent colleenWingPlusOneScry "Colleen Wing, Street Samurai").status.plusOnePlusOne == 1
#guard
  match colleenWingPlusOneScry.pending with
  | .scry p 1 _ => p == ⟨0⟩
  | _ => false

/-- Super Intelligence draws for the enchanted creature's controller. -/
def enchantedControllerDrawsForHost : Game :=
  let g := addPermanent afterDraw grizzlyBears ⟨1⟩ ⟨1⟩
  let g := addPermanent g superIntelligence ⟨0⟩ ⟨0⟩
  let host := namedPermanent g "Grizzly Bears"
  let aura := namedPermanent g "Super Intelligence"
  let g := g.attachSourceTo aura host
  g.applyTriggeredAbility ⟨0⟩ (.onStep Effect.stepEnchantedControllerDraws)
    (some (namedPermanent g "Super Intelligence").id)

#guard (enchantedControllerDrawsForHost.player ⟨1⟩).hand.size ==
  (afterDraw.player ⟨1⟩).hand.size + 1
#guard (enchantedControllerDrawsForHost.player ⟨0⟩).hand.size ==
  (afterDraw.player ⟨0⟩).hand.size

/-- Luke Cage's attack trigger pumps and grants indestructible. -/
def lukeCageAttacksAlone : Game :=
  let g := addPermanent afterDraw lukeCagePowerMan ⟨0⟩ ⟨0⟩
  let src := namedPermanent g "Luke Cage, Power Man"
  g.applyTriggeredAbility ⟨0⟩ (.onThisAttack Effect.thisAttackAttacksAlonePlus2Indestructible)
    (some src.id)

#guard lukeCageAttacksAlone.pumpOf (namedPermanent lukeCageAttacksAlone "Luke Cage, Power Man") == (2, 0)
#guard KeywordAbility.hasIndestructible (lukeCageAttacksAlone.currentKeywords (namedPermanent lukeCageAttacksAlone "Luke Cage, Power Man"))

/-- Mockingbird's cast trigger puts a +1/+1 counter on the source. -/
def mockingbirdPlusOneThis : Game :=
  let g := addPermanent afterDraw mockingbirdAceAgent ⟨0⟩ ⟨0⟩
  let src := namedPermanent g "Mockingbird, Ace Agent"
  g.applyTriggeredAbility ⟨0⟩ (.onCasting Effect.castingPlusOneThis) (some src.id)

#guard (namedPermanent mockingbirdPlusOneThis "Mockingbird, Ace Agent").status.plusOnePlusOne == 1

/-- Nontoken-Hero modal trigger: soldier mode vs team pump. -/
def nontokenHeroModalSoldier : Game :=
  let g := afterDraw.change (.pushContinuationFrame { resolvingModes := some #[0] })
  g.applyTriggeredAbility ⟨0⟩ (.onWatch Effect.watchNontokenHeroModal) none

def nontokenHeroModalPump : Game :=
  let g := addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩
  let g := g.change (.pushContinuationFrame { resolvingModes := some #[1] })
  g.applyTriggeredAbility ⟨0⟩ (.onWatch Effect.watchNontokenHeroModal) none

#guard (nontokenHeroModalSoldier.battlefield.filter (fun o =>
  o.printed.isToken && o.printed.hasSubtype .soldier)).size == 1
#guard nontokenHeroModalPump.pumpOf (namedPermanent nontokenHeroModalPump "Grizzly Bears") == (1, 1)

/-- Second-draw drain trigger: each opponent loses 1 and you gain 1. -/
def secondDrawDrain : Game :=
  afterDraw.applyTriggeredAbility ⟨0⟩ (.onResource Effect.resourceSecondDrawDrain) none

#guard (secondDrawDrain.player ⟨0⟩).life == (afterDraw.player ⟨0⟩).life + 1
#guard (secondDrawDrain.player ⟨1⟩).life == (afterDraw.player ⟨1⟩).life - 1

/-- Hellcat's death trigger returns her with a +1/+1, no printed
abilities, and haste. -/
def hellcatReturns : Game :=
  let g := addPermanent afterDraw hellcatUndyingVigilante ⟨0⟩ ⟨0⟩
  let src := namedPermanent g "Hellcat, Undying Vigilante"
  let (g, gyId) := g.move src.id (.graveyard ⟨0⟩) none
  g.applyTriggeredAbility ⟨0⟩ (.onDeath Effect.deathHellcatReturn) (some gyId)

#guard (namedPermanent hellcatReturns "Hellcat, Undying Vigilante").isOnBattlefield
#guard (namedPermanent hellcatReturns "Hellcat, Undying Vigilante").status.plusOnePlusOne == 1
#guard (hellcatReturns.triggeredAbilities (namedPermanent hellcatReturns "Hellcat, Undying Vigilante")).isEmpty
#guard hellcatReturns.hasHaste (namedPermanent hellcatReturns "Hellcat, Undying Vigilante")

/- Hawkeye's Bow: +1/+0 and reach, tap damage, Equip {1}. -/

/-- Attach Hawkeye's Bow to Grizzly Bears. -/
def hawkeyeBowEquipped : Game :=
  let g := addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩
  addAttachedAura g hawkeyeSBow (namedPermanent g "Grizzly Bears") ⟨0⟩ ⟨0⟩

#guard hawkeyeBowEquipped.power (namedPermanent hawkeyeBowEquipped "Grizzly Bears") == 3
#guard hawkeyeBowEquipped.toughness (namedPermanent hawkeyeBowEquipped "Grizzly Bears") == 2
#guard hawkeyeBowEquipped.hasReach
  (namedPermanent hawkeyeBowEquipped "Grizzly Bears")
#guard (namedPermanent hawkeyeBowEquipped "Hawkeye's Bow").attachedTo ==
  some (namedPermanent hawkeyeBowEquipped "Grizzly Bears").id

/-- Reach from the Bow lets a ground creature block a flyer. -/
def flyerVsHawkeyeBow : Game :=
  let g := addPermanent started smaugTheGreatCalamity ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨1⟩ ⟨1⟩
  let g := addAttachedAura g hawkeyeSBow (namedPermanent g "Grizzly Bears") ⟨1⟩ ⟨1⟩
  let smaug := namedPermanent g "Smaug, the Great Calamity"
  g.markAttacking smaug.id

#guard flyerVsHawkeyeBow.canBlock
  (namedPermanent flyerVsHawkeyeBow "Grizzly Bears")
  (namedPermanent flyerVsHawkeyeBow "Smaug, the Great Calamity")
#guard
  let g := addPermanent started smaugTheGreatCalamity ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨1⟩ ⟨1⟩
  let smaug := namedPermanent g "Smaug, the Great Calamity"
  let g := g.markAttacking smaug.id
  !g.canBlock (namedPermanent g "Grizzly Bears")
    (namedPermanent g "Smaug, the Great Calamity")

/-- Tapping the equipped creature queues the Bow and deals 1 to each opponent. -/
def hawkeyeBowTapped : Game :=
  let host := namedPermanent hawkeyeBowEquipped "Grizzly Bears"
  hawkeyeBowEquipped.becomeTapped host

#guard (namedPermanent hawkeyeBowTapped "Grizzly Bears").status.tapped
#guard hawkeyeBowTapped.waitingTriggers.any (fun t =>
  t.source.name == "Hawkeye's Bow")
#guard hawkeyeBowTapped.log.any (fun s => mentions s "Grizzly Bears becomes tapped")

def hawkeyeBowTapResolved : Game :=
  let bow := namedPermanent hawkeyeBowTapped "Hawkeye's Bow"
  let g := hawkeyeBowTapped.applyTriggeredAbility ⟨0⟩
    (.onWatch Effect.watchEquippedTappedDamage) (some bow.id)
  g

#guard (hawkeyeBowTapResolved.player ⟨1⟩).life ==
  (hawkeyeBowEquipped.player ⟨1⟩).life - 1
#guard hawkeyeBowTapResolved.log.any (fun s => mentions s "is dealt 1 damage")

-- An unattached Bow does not trigger when a creature becomes tapped.
#guard
  let g := addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩
  let g := addPermanent g hawkeyeSBow ⟨0⟩ ⟨0⟩
  let host := namedPermanent g "Grizzly Bears"
  let g := g.becomeTapped host
  !g.waitingTriggers.any (fun t => t.source.name == "Hawkeye's Bow")

-- Tapping an already-tapped equipped creature does not trigger the Bow.
#guard
  let host := namedPermanent hawkeyeBowTapped "Grizzly Bears"
  let g := hawkeyeBowTapped.becomeTapped host
  g.waitingTriggers.size == hawkeyeBowTapped.waitingTriggers.size &&
    g.log.any (fun s => mentions s "already tapped")

/-- Attacking with the equipped creature taps it and the Bow deals 1. -/
def hawkeyeBowAttacked : Game :=
  let g := addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩
  let g := addAttachedAura g hawkeyeSBow (namedPermanent g "Grizzly Bears") ⟨0⟩ ⟨0⟩
  let g := passBoth (skipTo g .beginningOfCombat 80)
  mustApply g ⟨0⟩ (.declareAttackers #[(namedPermanent g "Grizzly Bears").id])

#guard (namedPermanent hawkeyeBowAttacked "Grizzly Bears").status.tapped
#guard (namedPermanent hawkeyeBowAttacked "Grizzly Bears").status.attacking
#guard hawkeyeBowAttacked.log.any (fun s =>
  mentions s "Hawkeye's Bow's equipped-tapped trigger")
#guard
  hawkeyeBowAttacked.stack.any (fun e =>
    mentions (hawkeyeBowAttacked.object! e.objectId).name "Hawkeye's Bow") ||
    hawkeyeBowAttacked.waitingTriggers.any (fun t =>
      t.source.name == "Hawkeye's Bow")

def hawkeyeBowAttackResolved : Game :=
  let g :=
    if hawkeyeBowAttacked.waitingTriggers.any (fun t =>
        t.source.name == "Hawkeye's Bow") then
      hawkeyeBowAttacked.receivePriority ⟨0⟩
    else hawkeyeBowAttacked
  passBoth g

#guard (hawkeyeBowAttackResolved.player ⟨1⟩).life ==
  (afterDraw.player ⟨1⟩).life - 1

/-- Tapping an equipped mana creature for mana also fires the Bow. -/
def hawkeyeBowManaTap : Game :=
  let g := addPermanent afterDraw llanowarElves ⟨0⟩ ⟨0⟩
  let g := addAttachedAura g hawkeyeSBow (namedPermanent g "Llanowar Elves") ⟨0⟩ ⟨0⟩
  let elf := namedPermanent g "Llanowar Elves"
  match g.tapForMana ⟨0⟩ elf.id (.colored .green) with
  | .ok g => g
  | .error e => panic! e

#guard (namedPermanent hawkeyeBowManaTap "Llanowar Elves").status.tapped
#guard (hawkeyeBowManaTap.player ⟨0⟩).manaPool.green == 1
#guard hawkeyeBowManaTap.stack.any (fun e =>
  mentions (hawkeyeBowManaTap.object! e.objectId).name "Hawkeye's Bow")

-- Vigilance means attacking does not tap, so the Bow does not trigger.
#guard
  let g := addPermanent afterDraw captainAmericaLivingLegend ⟨0⟩ ⟨0⟩
  let g := addAttachedAura g hawkeyeSBow
    (namedPermanent g "Captain America, Living Legend") ⟨0⟩ ⟨0⟩
  let g := passBoth (skipTo g .beginningOfCombat 80)
  let g := mustApply g ⟨0⟩
    (.declareAttackers #[(namedPermanent g "Captain America, Living Legend").id])
  !(namedPermanent g "Captain America, Living Legend").status.tapped &&
    !g.waitingTriggers.any (fun t => t.source.name == "Hawkeye's Bow") &&
    !g.stack.any (fun e => mentions (g.object! e.objectId).name "Hawkeye's Bow") &&
    !g.log.any (fun s => mentions s "Hawkeye's Bow's equipped-tapped trigger")

/-- Equip {1} attaches the Bow as a sorcery. -/
def hawkeyeBowReadyToEquip : Game :=
  let g := addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩
  let g := addPermanent g hawkeyeSBow ⟨0⟩ ⟨0⟩
  let g := g.recordLandPlayed ⟨0⟩
  withRedMana g ⟨0⟩ 1

def hawkeyeBowEquippedViaEquip : Game :=
  let g := mustApply hawkeyeBowReadyToEquip ⟨0⟩
    (.activate (namedPermanent hawkeyeBowReadyToEquip "Hawkeye's Bow").id 0)
  let g := mustApply g ⟨0⟩
    (.target (Target.permanent (namedPermanent g "Grizzly Bears").id))
  let g := mustApply g ⟨0⟩ .pay
  passBoth g

#guard (namedPermanent hawkeyeBowEquippedViaEquip "Hawkeye's Bow").attachedTo ==
  some (namedPermanent hawkeyeBowEquippedViaEquip "Grizzly Bears").id
#guard hawkeyeBowEquippedViaEquip.power
  (namedPermanent hawkeyeBowEquippedViaEquip "Grizzly Bears") == 3
#guard hawkeyeBowEquippedViaEquip.hasReach
  (namedPermanent hawkeyeBowEquippedViaEquip "Grizzly Bears")
#guard hawkeyeBowReadyToEquip.canActivate ⟨0⟩
  (namedPermanent hawkeyeBowReadyToEquip "Hawkeye's Bow")
  hawkeyeSBow.allActivatedAbilities[0]!

-- Equip is sorcery-speed only (CR 702.6a).
#guard
  let g := applyIdle (passBoth (skipTo afterDraw .end 80))
  let g := addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩
  let g := addPermanent g hawkeyeSBow ⟨0⟩ ⟨0⟩
  let g := withRedMana g ⟨0⟩ 1
  !g.asSorcery? ⟨0⟩ &&
    !g.canActivate ⟨0⟩ (namedPermanent g "Hawkeye's Bow")
      hawkeyeSBow.allActivatedAbilities[0]!

end Mtg.Engine.Tests
end

/-! ## Consolidated from `Cycling.lean` -/

section
/-!
# Typecycling, menace, cost reductions, and linked exile.
-/

namespace Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

/- Typecycling: Oliphaunt Mountaincycling and Troll of Khazad-dûm Swampcycling
(CR 702.29). -/

def trollCycleAbility : ActivatedAbility :=
  trollOfKhazadDum.allActivatedAbilities[0]!

/-- Nonbasic land with the Mountain type; Mountaincycling can find it (CR 305.7). -/
def stompingGround : CardDef :=
  land "Stomping Ground" "" (subtypes := #[.mountain, .forest])

#guard isLandTypeCard stompingGround .mountain
#guard !isBasicLandCard stompingGround

#guard oliphauntCycleReady.canActivate ⟨0⟩
  (handCardNamed oliphauntCycleReady ⟨0⟩ "Oliphaunt") oliphauntCycleAbility
#guard !(oliphauntCycleReady.availableMana ⟨0⟩).canPay oliphaunt.manaCost
#guard
  let g := addPermanent afterDraw oliphaunt ⟨0⟩ ⟨0⟩
  !(g.canActivate ⟨0⟩ (namedPermanent g "Oliphaunt") oliphauntCycleAbility)
#guard
  let g := readyMain (addToGraveyard afterDraw oliphaunt ⟨0⟩)
  let g := withRedMana g ⟨0⟩ 1
  !(g.canActivate ⟨0⟩ (namedGraveyardCard g ⟨0⟩ "Oliphaunt") oliphauntCycleAbility)
#guard
  let g := addToHand afterDraw oliphaunt ⟨1⟩
  !(g.canActivate ⟨0⟩ (handCardNamed g ⟨1⟩ "Oliphaunt") oliphauntCycleAbility)

#guard (oliphauntCycled.handObjects ⟨0⟩).any (fun o => o.name == "Mountain")
#guard (oliphauntCycled.player ⟨0⟩).graveyard.any (fun id =>
  (oliphauntCycled.object! id).name == "Oliphaunt")
#guard !(oliphauntCycled.handObjects ⟨0⟩).any (fun o => o.name == "Oliphaunt")
#guard oliphauntCycled.log.any (fun s => mentions s "discards Oliphaunt")
#guard oliphauntCycled.log.any (fun s =>
  mentions s "reveals Mountain and puts it into their hand")
#guard oliphauntCycled.log.any (fun s => mentions s "shuffles their library")
#guard oliphauntCycled.stack.isEmpty

#guard
  match Agent.choose oliphauntCycleReady ⟨0⟩ with
  | some (.activate id 0) =>
    (oliphauntCycleReady.object! id).name == "Oliphaunt"
  | _ => false

/-- Enough mana to cast Oliphaunt: the heuristic casts instead of cycling. -/
def oliphauntCastReady : Game :=
  let g := readyMain (emptyHand afterDraw ⟨0⟩)
  withRedMana (addToHand g oliphaunt ⟨0⟩) ⟨0⟩ 6

#guard oliphauntCastReady.canCast ⟨0⟩
  (handCardNamed oliphauntCastReady ⟨0⟩ "Oliphaunt")
#guard
  match Agent.choose oliphauntCastReady ⟨0⟩ with
  | some (.cast id) => (oliphauntCastReady.object! id).name == "Oliphaunt"
  | _ => false

/-- No Mountain in the library: pauses to look at the entire library (CR 701.23a),
then declining still discards and shuffles. -/
def oliphauntCycleMissPending : Game :=
  let g := readyMain (emptyHand afterDraw ⟨0⟩)
  let g := withOnlyLibrary g ⟨0⟩ #[forest]
  let g := withRedMana (addToHand g oliphaunt ⟨0⟩) ⟨0⟩ 1
  let src := handCardNamed g ⟨0⟩ "Oliphaunt"
  let g := mustApply g ⟨0⟩ (.activate src.id 0)
  passBoth (mustApply g ⟨0⟩ .pay)

def oliphauntCycleMiss : Game := applyIdle oliphauntCycleMissPending

#guard match oliphauntCycleMissPending.pending with
  | .resolutionChoice _ (.chooseObjects { candidates := eligible, action := .finishSearch .., .. }) => eligible.isEmpty
  | _ => false
#guard oliphauntCycleMiss.log.any (fun s => mentions s "finds no Mountain card")
#guard oliphauntCycleMiss.log.any (fun s => mentions s "shuffles their library")
#guard (oliphauntCycleMiss.player ⟨0⟩).graveyard.any (fun id =>
  (oliphauntCycleMiss.object! id).name == "Oliphaunt")
#guard !(oliphauntCycleMiss.handObjects ⟨0⟩).any (fun o => o.name == "Mountain")

/-- A nonbasic Mountain is a legal find (CR 305.7). -/
def oliphauntCycleNonbasic : Game :=
  let g := readyMain (emptyHand afterDraw ⟨0⟩)
  let g := withOnlyLibrary g ⟨0⟩ #[stompingGround]
  let g := withRedMana (addToHand g oliphaunt ⟨0⟩) ⟨0⟩ 1
  let src := handCardNamed g ⟨0⟩ "Oliphaunt"
  let g := mustApply g ⟨0⟩ (.activate src.id 0)
  applyIdle (passBoth (mustApply g ⟨0⟩ .pay))

#guard (oliphauntCycleNonbasic.handObjects ⟨0⟩).any (fun o =>
  o.name == "Stomping Ground")
#guard oliphauntCycleNonbasic.log.any (fun s =>
  mentions s "reveals Stomping Ground and puts it into their hand")

#guard !oliphauntCycleAtEnd.asSorcery? ⟨0⟩
#guard oliphauntCycleAtEnd.canActivate ⟨0⟩
  (handCardNamed oliphauntCycleAtEnd ⟨0⟩ "Oliphaunt") oliphauntCycleAbility
#guard !oliphauntCycleAtEnd.canCast ⟨0⟩
  (handCardNamed oliphauntCycleAtEnd ⟨0⟩ "Oliphaunt")

def trollCycleReady : Game :=
  let g := readyMain (emptyHand afterDraw ⟨0⟩)
  let g := withOnlyLibrary g ⟨0⟩ #[swamp]
  withBlackMana (addToHand g trollOfKhazadDum ⟨0⟩) ⟨0⟩ 1

#guard trollCycleReady.canActivate ⟨0⟩
  (handCardNamed trollCycleReady ⟨0⟩ "Troll of Khazad-dûm") trollCycleAbility
#guard !(trollCycleReady.availableMana ⟨0⟩).canPay trollOfKhazadDum.manaCost
#guard
  let g := addPermanent afterDraw trollOfKhazadDum ⟨0⟩ ⟨0⟩
  !(g.canActivate ⟨0⟩ (namedPermanent g "Troll of Khazad-dûm") trollCycleAbility)

def trollCycled : Game :=
  let g := trollCycleReady
  let src := handCardNamed g ⟨0⟩ "Troll of Khazad-dûm"
  let g := mustApply g ⟨0⟩ (.activate src.id 0)
  applyIdle (passBoth (mustApply g ⟨0⟩ .pay))

#guard (trollCycled.handObjects ⟨0⟩).any (fun o => o.name == "Swamp")
#guard (trollCycled.player ⟨0⟩).graveyard.any (fun id =>
  (trollCycled.object! id).name == "Troll of Khazad-dûm")
#guard trollCycled.log.any (fun s => mentions s "discards Troll of Khazad-dûm")
#guard trollCycled.log.any (fun s =>
  mentions s "reveals Swamp and puts it into their hand")
#guard trollCycled.log.any (fun s => mentions s "shuffles their library")
#guard
  match Agent.choose trollCycleReady ⟨0⟩ with
  | some (.activate id 0) =>
    (trollCycleReady.object! id).name == "Troll of Khazad-dûm"
  | _ => false

/- Gollum, Silent Slinker: menace (CR 702.111 / 509.1b). -/

#guard KeywordAbility.hasMenace gollumSilentSlinker.keywords
#guard gollumSilentSlinker.power == some (.fixed 4)
#guard gollumSilentSlinker.toughness == some (.fixed 3)
#guard withGollum.hasMenace (namedPermanent withGollum "Gollum, Silent Slinker")
#guard KeywordAbility.hasMenace (withGollum.effectiveKeywords (namedPermanent withGollum "Gollum, Silent Slinker"))
#guard withGollum.legalBlockerCount
  (namedPermanent withGollum "Gollum, Silent Slinker") 0
#guard !withGollum.legalBlockerCount
  (namedPermanent withGollum "Gollum, Silent Slinker") 1
#guard withGollum.legalBlockerCount
  (namedPermanent withGollum "Gollum, Silent Slinker") 2
#guard withGollum.legalBlockerCount
  (namedPermanent withGollum "Gollum, Silent Slinker") 3

/-- Chandra's Gollum attacks; Nissa has one Grizzly Bears. Pairwise blocking
is legal, but a one-blocker declaration is not. -/
def gollumVsOneBear : Game :=
  addPermanent (addPermanent started gollumSilentSlinker ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩

def gollumVsOneBearReadyToBlock : Game :=
  let g := passBoth (skipTo gollumVsOneBear .beginningOfCombat 80)
  let g := mustApply g ⟨0⟩ (.declareAttackers #[(namedPermanent g "Gollum, Silent Slinker").id])
  passBoth g

#guard gollumVsOneBearReadyToBlock.pending == .declareBlockers
#guard
  let g := gollumVsOneBearReadyToBlock
  g.canBlock (namedPermanent g "Grizzly Bears")
    (namedPermanent g "Gollum, Silent Slinker")
#guard
  match gollumVsOneBearReadyToBlock.apply ⟨1⟩ (.declareBlockers #[(
    (namedPermanent gollumVsOneBearReadyToBlock "Grizzly Bears").id,
    (namedPermanent gollumVsOneBearReadyToBlock "Gollum, Silent Slinker").id)]) with
  | .error msg => mentions msg "can't be blocked except by two or more creatures"
  | .ok _ => false

def gollumUnblockedDamage : Game :=
  passBoth (mustApply gollumVsOneBearReadyToBlock ⟨1⟩ (.declareBlockers #[]))

#guard (gollumUnblockedDamage.player ⟨1⟩).life == 16
#guard gollumUnblockedDamage.log.any (fun s =>
  mentions s "Gollum, Silent Slinker deals 4 combat damage to Nissa")
#guard !gollumUnblockedDamage.log.any (fun s =>
  mentions s "Grizzly Bears blocks Gollum, Silent Slinker")

/-- Two Bears can block Gollum. -/
def gollumVsTwoBears : Game :=
  addPermanent gollumVsOneBear grizzlyBears ⟨1⟩ ⟨1⟩

def gollumVsTwoBearsReadyToBlock : Game :=
  let g := passBoth (skipTo gollumVsTwoBears .beginningOfCombat 80)
  let g := mustApply g ⟨0⟩ (.declareAttackers #[(namedPermanent g "Gollum, Silent Slinker").id])
  passBoth g

#guard
  let g := gollumVsTwoBearsReadyToBlock
  let bears := g.battlefield.filter (fun o => o.name == "Grizzly Bears")
  g.canBlock bears[0]! (namedPermanent g "Gollum, Silent Slinker") &&
    g.canBlock bears[1]! (namedPermanent g "Gollum, Silent Slinker")

def twoBearsBlockGollum : Game :=
  let g := gollumVsTwoBearsReadyToBlock
  let gollum := namedPermanent g "Gollum, Silent Slinker"
  let bears := g.battlefield.filter (fun o => o.name == "Grizzly Bears")
  mustApply g ⟨1⟩ (.declareBlockers #[(bears[0]!.id, gollum.id), (bears[1]!.id, gollum.id)])

#guard (namedPermanent twoBearsBlockGollum "Gollum, Silent Slinker").status.blocked
#guard (twoBearsBlockGollum.battlefield.filter (fun o =>
  o.name == "Grizzly Bears" && o.status.blocking ==
    #[(namedPermanent twoBearsBlockGollum "Gollum, Silent Slinker").id])).size == 2
#guard twoBearsBlockGollum.log.any (fun s =>
  mentions s "Grizzly Bears blocks Gollum, Silent Slinker")
#guard twoBearsBlockGollum.legalBlockerCount
  (namedPermanent twoBearsBlockGollum "Gollum, Silent Slinker")
  (twoBearsBlockGollum.blockersOf
    (namedPermanent twoBearsBlockGollum "Gollum, Silent Slinker").id).size

/-- Combat damage goes to the blockers, not the defending player. -/
def afterGollumBlockedDamage : Game :=
  let g := passBoth twoBearsBlockGollum
  mustApply g ⟨0⟩ (.assignCombatDamage #[])

#guard (afterGollumBlockedDamage.player ⟨1⟩).life == 20
#guard afterGollumBlockedDamage.log.any (fun s =>
  mentions s "Gollum, Silent Slinker deals 4 combat damage to Grizzly Bears")
#guard !afterGollumBlockedDamage.log.any (fun s =>
  mentions s "deals 4 combat damage to Nissa")

/-- Gollum and Gray Ogre attack; one Bear blocks the Ogre rather than
illegally solo-blocking Gollum. -/
def gollumAndOgreVsOneBear : Game :=
  addPermanent gollumVsOneBear grayOgre ⟨0⟩ ⟨0⟩

def gollumAndOgreVsOneBearReadyToBlock : Game :=
  let g := passBoth (skipTo gollumAndOgreVsOneBear .beginningOfCombat 80)
  let gollum := namedPermanent g "Gollum, Silent Slinker"
  let ogre := namedPermanent g "Gray Ogre"
  let g := mustApply g ⟨0⟩ (.declareAttackers #[gollum.id, ogre.id])
  passBoth g

/-- Until-end-of-turn menace uses the same declaration restriction. -/
def ogreGrantedMenaceReadyToBlock : Game :=
  let g := readyToDeclareBlockers
  let ogre := namedPermanent g "Gray Ogre"
  g.createEffect (.keywordsUntilEot ogre.id #[Keyword.menace])

#guard ogreGrantedMenaceReadyToBlock.hasMenace
  (namedPermanent ogreGrantedMenaceReadyToBlock "Gray Ogre")
#guard
  match ogreGrantedMenaceReadyToBlock.apply ⟨1⟩ (.declareBlockers #[(
    (namedPermanent ogreGrantedMenaceReadyToBlock "Grizzly Bears").id,
    (namedPermanent ogreGrantedMenaceReadyToBlock "Gray Ogre").id)]) with
  | .error msg => mentions msg "can't be blocked except by two or more creatures"
  | .ok _ => false

/- Bilbo's Deadly Slice: destroy target creature (CR 701.8 / 608.2b). -/

#guard bilbosDeadlySlice.isInstant
#guard !bilbosDeadlySlice.hasSorcerySpeed
#guard bilbosDeadlySlice.hasInstantSpeed
#guard bilbosDeadlySlice.spellEffect == some (Effect.destroyCreature)
#guard bilbosDeadlySlice.hasCastKind .destroyCreature
#guard bilbosDeadlySlice.requiresTarget
#guard mentions bilbosDeadlySlice.summary "Destroy target creature."

/-- Bilbo's Deadly Slice in hand, an opposing Grizzly Bears, enough mana. -/
def bilbosDeadlySliceSetup : Game :=
  let g := addPermanent afterDraw grizzlyBears ⟨1⟩ ⟨1⟩
  withBlackMana (addToHand g bilbosDeadlySlice ⟨0⟩) ⟨0⟩ 3

#guard bilbosDeadlySliceSetup.canCast ⟨0⟩
  (handCardNamed bilbosDeadlySliceSetup ⟨0⟩ "Bilbo's Deadly Slice")
#guard
  (bilbosDeadlySliceSetup.legalTargets ⟨0⟩ (Effect.destroyCreature)).contains
    (Target.permanent (namedPermanent bilbosDeadlySliceSetup "Grizzly Bears").id)

-- Cannot cast with no creature.
#guard
  let g := withBlackMana (addToHand afterDraw bilbosDeadlySlice ⟨0⟩) ⟨0⟩ 3
  !g.canCast ⟨0⟩ (handCardNamed g ⟨0⟩ "Bilbo's Deadly Slice")
#guard
  let g := addPermanent afterDraw forest ⟨1⟩ ⟨1⟩
  let g := withBlackMana (addToHand g bilbosDeadlySlice ⟨0⟩) ⟨0⟩ 3
  !g.canCast ⟨0⟩ (handCardNamed g ⟨0⟩ "Bilbo's Deadly Slice")
#guard
  let g := withBlackMana (addToHand afterDraw bilbosDeadlySlice ⟨0⟩) ⟨0⟩ 3
  match g.apply ⟨0⟩ (.cast (handCardNamed g ⟨0⟩ "Bilbo's Deadly Slice").id) with
  | .error msg => mentions msg "requires a target"
  | .ok _ => false

-- Own creatures and non-flying creatures are legal; hexproof on an opponent's
-- creature is not (CR 702.11b).
#guard
  let g := addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩
  let g := withBlackMana (addToHand g bilbosDeadlySlice ⟨0⟩) ⟨0⟩ 3
  g.canCast ⟨0⟩ (handCardNamed g ⟨0⟩ "Bilbo's Deadly Slice") &&
    (g.legalTargets ⟨0⟩ (Effect.destroyCreature)).contains
      (Target.permanent (namedPermanent g "Grizzly Bears").id)
#guard
  let g := addPermanent afterDraw velvetwingButterflies ⟨1⟩ ⟨1⟩
  let g := withBlackMana (addToHand g bilbosDeadlySlice ⟨0⟩) ⟨0⟩ 3
  (g.legalTargets ⟨0⟩ (Effect.destroyCreature)).contains
    (Target.permanent (namedPermanent g "Velvetwing Butterflies").id)
#guard
  let g := addPermanent afterDraw hexproofFlyer ⟨1⟩ ⟨1⟩
  let g := withBlackMana (addToHand g bilbosDeadlySlice ⟨0⟩) ⟨0⟩ 3
  !g.canCast ⟨0⟩ (handCardNamed g ⟨0⟩ "Bilbo's Deadly Slice")

def proposedBilbosDeadlySlice : Game :=
  mustApply bilbosDeadlySliceSetup ⟨0⟩
    (.cast (handCardNamed bilbosDeadlySliceSetup ⟨0⟩ "Bilbo's Deadly Slice").id)

#guard proposedBilbosDeadlySlice.pending == .chooseTargets ⟨0⟩
#guard proposedBilbosDeadlySlice.log.any (fun s =>
  mentions s "begins casting Bilbo's Deadly Slice")
#guard proposedBilbosDeadlySlice.log.any (fun s =>
  mentions s "must choose a target (CR 601.2c)")

-- Cannot target a player or a land.
#guard
  match proposedBilbosDeadlySlice.apply ⟨0⟩ (.target (Target.player ⟨1⟩)) with
  | .error msg => mentions msg "Illegal target"
  | .ok _ => false
#guard
  let g := addPermanent bilbosDeadlySliceSetup forest ⟨1⟩ ⟨1⟩
  let g := mustApply g ⟨0⟩
    (.cast (handCardNamed g ⟨0⟩ "Bilbo's Deadly Slice").id)
  match g.apply ⟨0⟩ (.target (Target.permanent (namedPermanent g "Forest").id)) with
  | .error msg => mentions msg "Illegal target"
  | .ok _ => false

def targetedBilbosDeadlySlice : Game :=
  mustApply proposedBilbosDeadlySlice ⟨0⟩
    (.target (Target.permanent (namedPermanent proposedBilbosDeadlySlice
      "Grizzly Bears").id))

#guard targetedBilbosDeadlySlice.pending == .activateManaAbilities ⟨0⟩
#guard targetedBilbosDeadlySlice.stack.back!.targets ==
  #[Target.permanent (namedPermanent targetedBilbosDeadlySlice "Grizzly Bears").id]

#guard
  match Agent.choose proposedBilbosDeadlySlice ⟨0⟩ with
  | some (.target (Target.permanent tid)) =>
    (proposedBilbosDeadlySlice.object! tid).name == "Grizzly Bears"
  | _ => false

-- Prefer an opposing creature over your own (CR 601.2c heuristic).
#guard
  let g := addPermanent bilbosDeadlySliceSetup grayOgre ⟨0⟩ ⟨0⟩
  let g := mustApply g ⟨0⟩ (.cast (handCardNamed g ⟨0⟩ "Bilbo's Deadly Slice").id)
  match Agent.choose g ⟨0⟩ with
  | some (.target (Target.permanent tid)) =>
    (g.object! tid).name == "Grizzly Bears"
  | _ => false

def paidBilbosDeadlySlice : Game := mustApply targetedBilbosDeadlySlice ⟨0⟩ .pay

#guard paidBilbosDeadlySlice.hasPriority ⟨0⟩
#guard paidBilbosDeadlySlice.stack.size == 1
#guard paidBilbosDeadlySlice.log.any (fun s => mentions s "casts Bilbo's Deadly Slice")

def resolvedBilbosDeadlySlice : Game := passBoth paidBilbosDeadlySlice

#guard resolvedBilbosDeadlySlice.stack.isEmpty
#guard !(resolvedBilbosDeadlySlice.battlefield.any (fun o => o.name == "Grizzly Bears"))
#guard resolvedBilbosDeadlySlice.objects.any (fun o =>
  o.name == "Grizzly Bears" && o.zone == .graveyard ⟨1⟩)
#guard resolvedBilbosDeadlySlice.log.any (fun s =>
  mentions s "Grizzly Bears is destroyed")
#guard (resolvedBilbosDeadlySlice.player ⟨0⟩).graveyard.any (fun id =>
  (resolvedBilbosDeadlySlice.object! id).name == "Bilbo's Deadly Slice")

-- If the target leaves before resolution, the spell does nothing (CR 608.2b).
def bilbosDeadlySliceTargetGone : Game :=
  let id := (namedPermanent paidBilbosDeadlySlice "Grizzly Bears").id
  let (g, _) := paidBilbosDeadlySlice.move id (.graveyard ⟨1⟩) none
  passBoth g

#guard bilbosDeadlySliceTargetGone.log.any (fun s => mentions s "no longer in play")
#guard !(bilbosDeadlySliceTargetGone.battlefield.any (fun o =>
  o.name == "Grizzly Bears"))

-- Destroy does nothing to an indestructible creature (CR 702.12b).
#guard
  let g := addPermanent afterDraw indestructibleBeast ⟨1⟩ ⟨1⟩
  let g := g.applyEffect ⟨0⟩ (Effect.destroyCreature)
    #[Target.permanent (namedPermanent g "Indestructible Beast").id]
  g.battlefield.any (fun o => o.name == "Indestructible Beast") &&
    g.log.any (fun s => mentions s "is indestructible and isn't destroyed")

/-- The agent casts Bilbo's Deadly Slice when that is the playable spell. -/
def agentBilbosDeadlySliceOnly : Game :=
  let g := addPermanent afterDraw grizzlyBears ⟨1⟩ ⟨1⟩
  let g := clearHandPlayedLand g ⟨0⟩
  withBlackMana (addToHand g bilbosDeadlySlice ⟨0⟩) ⟨0⟩ 3

#guard
  match Agent.choose agentBilbosDeadlySliceOnly ⟨0⟩ with
  | some (.cast id) =>
    (agentBilbosDeadlySliceOnly.object! id).name == "Bilbo's Deadly Slice"
  | _ => false

/-- Magnificent End costs {3} less when it targets a tapped creature. -/
def magnificentEndSetup (tapped : Bool) : Game :=
  let g := addPermanent afterDraw grizzlyBears ⟨1⟩ ⟨1⟩
  let g :=
    if tapped then
      let o := namedPermanent g "Grizzly Bears"
      setTapped g o.id true
    else g
  let g := readyMain (emptyHand g ⟨0⟩)
  withWhiteMana (addToHand g magnificentEnd ⟨0⟩) ⟨0⟩ 5

def magnificentEndFull : Game := magnificentEndSetup false
def magnificentEndCheap : Game := magnificentEndSetup true

#guard magnificentEnd.staticAbilities.contains (.costReductionIfTargetTapped 3)
#guard
  match magnificentEndFull.apply ⟨0⟩
      (.cast (handCardNamed magnificentEndFull ⟨0⟩ "Magnificent End").id) with
  | .ok g' =>
    match g'.proposedSpell with
    | some prop => prop.cost.manaValue == 5
    | none => false
  | .error _ => false

def magnificentEndCheapLocked : Game :=
  let g := mustApply magnificentEndCheap ⟨0⟩
    (.cast (handCardNamed magnificentEndCheap ⟨0⟩ "Magnificent End").id)
  mustApply g ⟨0⟩
    (.target (Target.permanent (namedPermanent g "Grizzly Bears").id))

#guard
  match magnificentEndCheapLocked.proposedSpell with
  | some prop => prop.cost.manaValue == 2
  | none => false

/-- Fiend Hunter exiles another creature until it leaves (CR 610.3). -/
def fiendHunterLinked : Game :=
  let g := addPermanent afterDraw fiendHunter ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨1⟩ ⟨1⟩
  let hunter := namedPermanent g "Fiend Hunter"
  let bears := namedPermanent g "Grizzly Bears"
  g.exileUntilSourceLeaves (some hunter.id) bears

#guard !(fiendHunterLinked.battlefield.any (fun o => o.name == "Grizzly Bears"))
#guard fiendHunterLinked.objects.any (fun o => o.name == "Grizzly Bears" && o.zone == .exile)
#guard (namedPermanent fiendHunterLinked "Fiend Hunter").linkedExile.size == 1

def fiendHunterReturned : Game :=
  let hunter := namedPermanent fiendHunterLinked "Fiend Hunter"
  (fiendHunterLinked.move hunter.id (.graveyard ⟨0⟩) none).1

#guard fiendHunterReturned.battlefield.any (fun o => o.name == "Grizzly Bears")
#guard fiendHunterReturned.log.any (fun s => mentions s "returns to the battlefield")

/-- Mentor of the Meek: another small creature entering offers {1} to draw. -/
def mentorSmallEnters : Game :=
  let g := addPermanent afterDraw mentorOfTheMeek ⟨0⟩ ⟨0⟩
  let (g, elvesObj) := g.allocObject llanowarElves ⟨0⟩ (.outside ⟨0⟩) none
  let (g, _) := g.putOntoBattlefield elvesObj.id ⟨0⟩ (summoningSick := false)
  g.receivePriority ⟨0⟩

#guard mentorSmallEnters.stack.size == 1
#guard (mentorSmallEnters.object! mentorSmallEnters.stack.back!.objectId).triggeredAbility ==
  some (.onAnotherCreatureYouControlPowerAtMostEntersMayPayDraw 2 1)

def mentorMayPay : Game := passBoth mentorSmallEnters

#guard
  match mentorMayPay.pending with
  | .resolutionChoice ⟨0⟩ (.chooseBool _ (some cs) ..) => cs.mana == ManaCost.ofGeneric 1
  | _ => false

#guard
  let g := addPermanent afterDraw mentorOfTheMeek ⟨0⟩ ⟨0⟩
  let (g, giantObj) := g.allocObject hillGiant ⟨0⟩ (.outside ⟨0⟩) none
  let (g, _) := g.putOntoBattlefield giantObj.id ⟨0⟩ (summoningSick := false)
  let g := g.receivePriority ⟨0⟩
  g.stack.isEmpty

/-- Dawn of a New Age enters with a hope counter per creature you control. -/
def dawnWithCreature : Game :=
  let g := addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩
  let (g, obj) := g.allocObject dawnOfANewAge ⟨0⟩ (.outside ⟨0⟩) none
  let (g, newId) := g.putOntoBattlefield obj.id ⟨0⟩ (summoningSick := false)
  g.afterPermanentEnters (g.object! newId)

#guard (namedPermanent dawnWithCreature "Dawn of a New Age").status.hope == 1
#guard dawnWithCreature.log.any (fun s => mentions s "hope counter")

def dawnEndStep : Game :=
  let g := dawnWithCreature.record (GameEvent.stepBegan dawnWithCreature.turnNumber .end ⟨0⟩)
  passBoth (g.receivePriority ⟨0⟩)

#guard !(dawnEndStep.battlefield.any (fun o => o.name == "Dawn of a New Age"))
#guard (dawnEndStep.player ⟨0⟩).life == 24
#guard dawnEndStep.log.any (fun s => mentions s "is sacrificed")

/-- Islandwalk: the defending player cannot block if they control an Island. -/
def islandwalkBlocked : Bool :=
  let g := addPermanent afterDraw colossalWhale ⟨0⟩ ⟨0⟩
  let g := addPermanent g island ⟨1⟩ ⟨1⟩
  let g := addPermanent g grizzlyBears ⟨1⟩ ⟨1⟩
  let whale := namedPermanent g "Colossal Whale"
  let g := g.markAttacking whale.id
  !g.canBlock (namedPermanent g "Grizzly Bears") (g.object! whale.id)

def islandwalkOpen : Bool :=
  let g := addPermanent afterDraw colossalWhale ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨1⟩ ⟨1⟩
  let whale := namedPermanent g "Colossal Whale"
  let g := g.markAttacking whale.id
  g.canBlock (namedPermanent g "Grizzly Bears") (g.object! whale.id)

#guard islandwalkBlocked
#guard islandwalkOpen

/-- Fog on the Barrow-Downs: enchanted creature cannot attack. -/
def fogCantAttack : Bool :=
  let g := addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩
  let g := addPermanent g fogOnTheBarrowDowns ⟨1⟩ ⟨1⟩
  let bears := namedPermanent g "Grizzly Bears"
  let fog := namedPermanent g "Fog on the Barrow-Downs"
  let g := g.record (GameEvent.attached g.turnNumber (g.snapshot fog) bears.id (cause := .gameRule .staticAbility))
  !g.canAttack (namedPermanent g "Grizzly Bears")

#guard fogCantAttack

-- Fog overwrites creature types (CR 205.3m): only a Spirit, not a Bear.
#guard
  let g := addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩
  let g := addPermanent g fogOnTheBarrowDowns ⟨1⟩ ⟨1⟩
  let bears := namedPermanent g "Grizzly Bears"
  let fog := namedPermanent g "Fog on the Barrow-Downs"
  let g := g.record (GameEvent.attached g.turnNumber (g.snapshot fog) bears.id (cause := .gameRule .staticAbility))
  let host := namedPermanent g "Grizzly Bears"
  g.hasSubtype host .spirit && !g.hasSubtype host .bear

-- Gaze in Wonder (Velvetwing adventure) taps one or two creatures.
def gazeSetup : Game :=
  let g := addPermanent afterDraw grizzlyBears ⟨1⟩ ⟨1⟩
  let g := addPermanent g grayOgre ⟨1⟩ ⟨1⟩
  let g := readyMain (emptyHand g ⟨0⟩)
  withWhiteMana (addToHand g velvetwingButterflies ⟨0⟩) ⟨0⟩ 2

#guard Effect.tapOneOrTwoCreatures.maxTargetCount == 2
#guard
  match velvetwingButterflies.adventure with
  | some adv => adv.spellEffect == some (Effect.tapOneOrTwoCreatures)
  | none => false

def gazeProposed : Game :=
  mustApply gazeSetup ⟨0⟩
    (.castAdventure (handCardNamed gazeSetup ⟨0⟩ "Velvetwing Butterflies").id)

#guard gazeProposed.pending == .chooseTargets ⟨0⟩

def gazeOneTarget : Game :=
  mustApply gazeProposed ⟨0⟩
    (.target (Target.permanent (namedPermanent gazeProposed "Grizzly Bears").id))

#guard gazeOneTarget.pending == .activateManaAbilities ⟨0⟩
#guard gazeOneTarget.stack.back!.targets ==
  #[Target.permanent (namedPermanent gazeOneTarget "Grizzly Bears").id]
#guard !gazeOneTarget.canFinishOptionalTargets (gazeOneTarget.object! gazeOneTarget.stack.back!.objectId)
#guard gazeProposed.announcingSameWordMultiTargets

-- A second `target` after choosing one creature is not a later announcement.
#guard
  match gazeOneTarget.apply ⟨0⟩
      (.target (Target.permanent (namedPermanent gazeOneTarget "Gray Ogre").id)) with
  | .error msg => mentions msg "Not time to choose targets"
  | .ok _ => false

-- Both creatures of this instance are announced together.
def gazeTwoTargets : Game :=
  mustApply gazeProposed ⟨0⟩
    (.targets #[
      Target.permanent (namedPermanent gazeProposed "Grizzly Bears").id,
      Target.permanent (namedPermanent gazeProposed "Gray Ogre").id])

#guard gazeTwoTargets.pending == .activateManaAbilities ⟨0⟩
#guard gazeTwoTargets.stack.back!.targets ==
  #[Target.permanent (namedPermanent gazeTwoTargets "Grizzly Bears").id,
    Target.permanent (namedPermanent gazeTwoTargets "Gray Ogre").id]

-- Sequential one-then-another announcement of the same instance is illegal.
#guard
  match gazeProposed.announceTargetChoices ⟨0⟩
      #[(Target.permanent (namedPermanent gazeProposed "Grizzly Bears").id, none)] with
  | .ok g =>
    match g.announceTargetChoices ⟨0⟩
        #[(Target.permanent (namedPermanent g "Gray Ogre").id, none)] with
    | .error msg => mentions msg "Not time to choose targets"
    | .ok _ => false
  | .error _ => false

-- Three creatures exceed “one or two”.
#guard
  let g := addPermanent gazeProposed ragingGoblin ⟨0⟩ ⟨0⟩
  match g.apply ⟨0⟩
      (.targets #[
        Target.permanent (namedPermanent g "Grizzly Bears").id,
        Target.permanent (namedPermanent g "Gray Ogre").id,
        Target.permanent (namedPermanent g "Raging Goblin").id]) with
  | .error msg => mentions msg "Cannot choose more than 2 targets"
  | .ok _ => false

def gazeResolvedTwo : Game :=
  passBoth (mustApply gazeTwoTargets ⟨0⟩ .pay)

#guard (namedPermanent gazeResolvedTwo "Grizzly Bears").status.tapped
#guard (namedPermanent gazeResolvedTwo "Gray Ogre").status.tapped

def gazeResolvedOne : Game :=
  passBoth (mustApply gazeOneTarget ⟨0⟩ .pay)

#guard (namedPermanent gazeResolvedOne "Grizzly Bears").status.tapped
#guard !(namedPermanent gazeResolvedOne "Gray Ogre").status.tapped

-- Finishing one creature does not use `decline`.
#guard
  match gazeOneTarget.apply ⟨0⟩ .decline with
  | .error msg => mentions msg "Not time to decline"
  | .ok _ => false

end Mtg.Engine.Tests
end

/-! ## Consolidated from `Helpers.lean` -/

section
/-!
# Shared fixtures, start-of-game setup, and idle-action helpers.

The reused opening games live in `Mtg.Engine.Fixture`, which is compiled once.
-/

namespace Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

#guard testRedDeck.size == 60
#guard testGreenDeck.size == 60
#guard isLegalDeck .constructed testRedDeck
#guard isLegalDeck .constructed testGreenDeck
#guard !isLegalDeck .constructed (copies 5 lightningBolt)

#guard drawnHands.pending == .declareMulligan ⟨0⟩
#guard drawnHands.actor == some ⟨0⟩
#guard drawnHands.openingHandsPending
#guard !drawnHands.hasPriority ⟨0⟩
#guard (drawnHands.player ⟨0⟩).hand.size == 7
#guard (drawnHands.player ⟨1⟩).hand.size == 7
#guard !(drawnHands.player ⟨0⟩).keptOpeningHand

#guard started.players.size == 2
#guard (started.player ⟨0⟩).life == 20
#guard (started.player ⟨1⟩).life == 20
#guard (started.player ⟨0⟩).hand.size == 7
#guard (started.player ⟨1⟩).hand.size == 7
#guard (started.player ⟨0⟩).library.size == 53
#guard started.startingPlayer == ⟨0⟩
#guard started.isFirstTurn
#guard started.step == .upkeep

#guard nissaStarts.startingPlayer == ⟨1⟩
#guard nissaStarts.activePlayer == ⟨1⟩
#guard nissaStarts.pending == .declareMulligan ⟨1⟩
#guard nissaStarts.actor == some ⟨1⟩
#guard nissaStarts.log.any (· == "Starting player: Nissa")

#guard (norandomOpening.player ⟨0⟩).hand.isEmpty
#guard (norandomOpening.player ⟨1⟩).hand.isEmpty
#guard
  match norandomOpening.pendingRandom? with
  | some (.shuffleLibrary p) => p == ⟨0⟩
  | _ => false

#guard
  match norandomOpening.apply ⟨0⟩ (.supplyOrder #[⟨99⟩]) with
  | .error msg =>
    msg == "Shuffle must list each library card once (bottom first), or omit the ids to keep the current order"
  | .ok _ => false

#guard
  match norandomAfterFirstShuffle.pendingRandom? with
  | some (.shuffleLibrary p) => p == ⟨1⟩
  | _ => false
#guard (norandomAfterFirstShuffle.player ⟨0⟩).hand.isEmpty

#guard norandomDrawnHands.pending == .declareMulligan ⟨0⟩
#guard (norandomDrawnHands.player ⟨0⟩).hand.size == 7
#guard (norandomDrawnHands.player ⟨1⟩).hand.size == 7
#guard (norandomDrawnHands.player ⟨0⟩).library.size == 53

/- Without `--norandom`, `Start.start` still shuffles from the seed. -/
#guard drawnHands.pendingRandom?.isNone

#guard
  match Start.start { testConfig 1 with norandom := true, startingPlayer := none } with
  | .ok g =>
    match g.pendingRandom? with
    | some (.chooseIndex n) => n == 2 && g.startingPlayer == ⟨0⟩
    | _ => false
  | .error _ => false

#guard
  match Start.start { testConfig 1 with norandom := true, startingPlayer := none } with
  | .ok g =>
    match g.apply ⟨0⟩ (.supplyIndex 1) with
    | .ok g' =>
      g'.startingPlayer == ⟨1⟩ &&
        (match g'.pendingRandom? with
         | some (.shuffleLibrary p) => p == ⟨0⟩
         | _ => false) &&
        g'.log.any (· == "Starting player: Nissa")
    | .error _ => false
  | .error _ => false

#guard nissaStarted.startingPlayer == ⟨1⟩
#guard nissaStarted.activePlayer == ⟨1⟩
#guard nissaStarted.skipsFirstDraw
#guard nissaStarted.log.any (· == "Nissa takes the first turn")

#guard nissaAfterDraw.step == .precombatMain
#guard (nissaAfterDraw.player ⟨1⟩).hand.size == 7
#guard nissaAfterDraw.hasPriority ⟨1⟩
#guard nissaAfterDraw.log.any (· == "Nissa skips their first draw step (CR 103.8a)")

#guard started.skipsFirstDraw
#guard afterDraw.step == .precombatMain
#guard (afterDraw.player ⟨0⟩).hand.size == 7
#guard (afterDraw.player ⟨0⟩).library.size == 53
#guard afterDraw.hasPriority ⟨0⟩
#guard afterDraw.asSorcery? ⟨0⟩
#guard afterDraw.canPlayLand ⟨0⟩
#guard !afterDraw.hasPriority ⟨1⟩
#guard afterDraw.actor == some ⟨0⟩
#guard afterDraw.log.any (· == "Chandra skips their first draw step (CR 103.8a)")
#guard (started.beginStep .draw).step == .precombatMain
#guard ((started.beginStep .draw).player ⟨0⟩).hand.size == 7

def played : Game :=
  Agent.play started 80

#guard played.log.size > 10
#guard played.turnNumber ≥ 1
-- The heuristic still plays, and it announces targets then activates mana abilities.
#guard played.log.any (fun s => mentions s "may activate mana abilities (CR 601.2g)")
#guard played.log.any (fun s => mentions s "must choose a target (CR 601.2c)")
#guard played.log.any (fun s => mentions s "begins casting")
#guard started.stack.isEmpty

#guard (drawnOnce.player ⟨0⟩).hand.size == 8
#guard (drawnOnce.player ⟨0⟩).library.size == 52
#guard (drawnOnce.player ⟨1⟩).hand.size == 7

-- Occupants are unchanged, but the land is now tapped (CR 110.5 / 605.3a).
#guard withMountain.battlefield.map (·.id) == tappedMountain.battlefield.map (·.id)
#guard tappedMountain.battlefield.any (·.status.tapped)
#guard !(withMountain.battlefield.any (·.status.tapped))
#guard (tappedMountain.player ⟨0⟩).manaPool != (withMountain.player ⟨0⟩).manaPool

#guard tappedMountain.battlefield.map (·.id) == afterUntapStep.battlefield.map (·.id)
#guard afterUntapStep.step == .untap
#guard !(afterUntapStep.battlefield.any (·.status.tapped))
#guard afterUntapStep.log.any (fun s => mentions s "untaps Mountain")

#guard (stolenMountain.permanentsOf ⟨1⟩).any (·.id == (lastPermanent stolenMountain).id)
#guard !(stolenMountain.permanentsOf ⟨0⟩).any (·.id == (lastPermanent stolenMountain).id)
#guard (lastPermanent stolenMountain).owner == ⟨0⟩
#guard (lastPermanent stolenMountain).controller == some ⟨1⟩

#guard withMountain.battlefield.map (·.id) == afterControlChange.battlefield.map (·.id)
#guard afterControlChange.controllerOf (lastPermanent afterControlChange) == some ⟨1⟩
#guard (lastPermanent afterControlChange).owner == ⟨0⟩

#guard (mixedControllers.permanentsOf ⟨0⟩)[0]!.name == "Forest"
#guard (mixedControllers.permanentsOf ⟨1⟩)[0]!.name == "Mountain"

#guard (lastPermanent uncontrolledPermanent).controller.isNone
#guard (lastPermanent uncontrolledPermanent).owner == ⟨0⟩

def withAttercop : Game := addPermanent started attercop ⟨0⟩ ⟨0⟩
def withCrusher : Game := addPermanent started ologHaiCrusher ⟨0⟩ ⟨0⟩

end Mtg.Engine.Tests
end
