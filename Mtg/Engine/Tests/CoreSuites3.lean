import Mtg.Engine.Agent
import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.Hobbit
import Mtg.Engine.Catalog.HobbitEternal
import Mtg.Engine.Game
import Mtg.Engine.Tests.Builders
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.SharedFixtures

/-! ## Consolidated from `Equipment.lean` -/

section
/-!
# Equipment, attach choices, and Beorn's Hospitality.
-/

namespace Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

/-- Ragged Short Spear in hand, Grizzly Bears on the battlefield, enough mana. -/
def spearSetup : Game :=
  let g := addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩
  withRedMana (addToHand g raggedShortSpear ⟨0⟩) ⟨0⟩ 2

#guard spearSetup.canCast ⟨0⟩ (handCardNamed spearSetup ⟨0⟩ "Ragged Short Spear")
#guard spearSetup.asSorcery? ⟨0⟩
#guard !raggedShortSpear.requiresTarget
#guard raggedShortSpear.isEquipment

/-- Equipment is cast without announcing a creature (CR 301.5b). -/
def proposedSpear : Game :=
  mustApply spearSetup ⟨0⟩ (.cast (handCardNamed spearSetup ⟨0⟩ "Ragged Short Spear").id)

#guard proposedSpear.pending == .activateManaAbilities ⟨0⟩
#guard proposedSpear.stack.back!.targets.isEmpty
#guard proposedSpear.log.any (fun s => mentions s "begins casting Ragged Short Spear")

def paidSpear : Game := mustApply proposedSpear ⟨0⟩ .pay

#guard paidSpear.stack.size == 1
#guard paidSpear.hasPriority ⟨0⟩

/-- The Equipment enters unattached; the discard trigger waits on the stack. -/
def spearEntered : Game := passBoth paidSpear

#guard (namedPermanent spearEntered "Ragged Short Spear").attachedTo.isNone
#guard spearEntered.power (namedPermanent spearEntered "Grizzly Bears") == 2
#guard spearEntered.stack.size == 1
#guard spearEntered.log.any (fun s => mentions s "enters the battlefield")
#guard spearEntered.log.any (fun s => mentions s "enters trigger is put on the stack")

def spearMayDiscard : Game := passBoth spearEntered

#guard
  match spearMayDiscard.pending with
  | .resolutionChoice ⟨0⟩ (.chooseObjects { action := .discardChain _ false 2 _, .. }) => true
  | _ => false
#guard spearMayDiscard.actor == some ⟨0⟩
#guard !spearMayDiscard.hasPriority ⟨0⟩
#guard spearMayDiscard.log.any (fun s => mentions s "may discard a card")
#guard spearMayDiscard.stack.size == 1

/-- Declining the optional discard draws nothing. -/
def spearDeclined : Game := mustApply spearMayDiscard ⟨0⟩ .decline

#guard spearDeclined.pending == .none
#guard spearDeclined.stack.isEmpty
#guard spearDeclined.hasPriority ⟨0⟩
#guard spearDeclined.log.any (fun s => mentions s "declines to discard")
#guard (spearDeclined.player ⟨0⟩).hand.size == (spearMayDiscard.player ⟨0⟩).hand.size
#guard (spearDeclined.player ⟨0⟩).library.size == (spearMayDiscard.player ⟨0⟩).library.size

-- The opponent cannot discard or decline for Chandra.
#guard
  match spearMayDiscard.apply ⟨1⟩ .decline with
  | .error msg => mentions msg "Only Chandra"
  | .ok _ => false
#guard
  match spearMayDiscard.apply ⟨1⟩
      (.discard (spearMayDiscard.player ⟨0⟩).hand.back!) with
  | .error msg => mentions msg "Only Chandra"
  | .ok _ => false

-- Discarding a card that is not in hand is illegal.
#guard
  match spearMayDiscard.apply ⟨0⟩
      (.discard (namedPermanent spearMayDiscard "Grizzly Bears").id) with
  | .error msg => mentions msg "not in your hand"
  | .ok _ => false

/-- Discard a known extra card, then draw the two known library tops. -/
def spearKnownLib : Game :=
  let g := addToHand spearEntered forest ⟨0⟩
  addToLibraryTop (addToLibraryTop g forest ⟨0⟩) llanowarElves ⟨0⟩

def spearKnownMayDiscard : Game := passBoth spearKnownLib

def spearDiscardedForest : Game :=
  mustApply spearKnownMayDiscard ⟨0⟩
    (.discard (handCardNamed spearKnownMayDiscard ⟨0⟩ "Forest").id)

#guard spearDiscardedForest.pending == .none
#guard spearDiscardedForest.hasPriority ⟨0⟩
#guard spearDiscardedForest.log.any (fun s => mentions s "discards Forest")
#guard spearDiscardedForest.log.any (fun s => mentions s "draws Llanowar Elves")
#guard spearDiscardedForest.log.any (fun s => mentions s "draws Forest")
#guard (spearDiscardedForest.handObjects ⟨0⟩).any (fun o => o.name == "Llanowar Elves")
#guard (spearDiscardedForest.handObjects ⟨0⟩).any (fun o => o.name == "Forest")
#guard (spearDiscardedForest.player ⟨0⟩).graveyard.any (fun id =>
  (spearDiscardedForest.object! id).name == "Forest")
#guard (spearDiscardedForest.player ⟨0⟩).hand.size ==
  (spearKnownMayDiscard.player ⟨0⟩).hand.size + 1

-- The heuristic discards the last card in hand.
#guard
  match Agent.choose spearKnownMayDiscard ⟨0⟩ with
  | some (.discard id) => id == (spearKnownMayDiscard.player ⟨0⟩).hand.back!
  | _ => false

/-- An empty hand skips the optional discard; no draw. -/
def spearEmptyHand : Game :=
  let g := spearEntered.stack.foldl (fun g e => g.change (.removeStackEntry e.objectId))
    (spearEntered.change (.pending .none))
  let g := emptyHand g ⟨0⟩
  g.beginMayDiscardDraw ⟨0⟩ 2

#guard spearEmptyHand.pending == .none
#guard spearEmptyHand.log.any (fun s => mentions s "has no card to discard")

def spearEquipAbility : ActivatedAbility :=
  raggedShortSpear.allActivatedAbilities[0]!

#guard spearReadyToEquip.canActivate ⟨0⟩
  (namedPermanent spearReadyToEquip "Ragged Short Spear") spearEquipAbility
#guard !(spearReadyToEquip.canActivate ⟨1⟩
  (namedPermanent spearReadyToEquip "Ragged Short Spear") spearEquipAbility)
#guard spearEquipAbility.timing == .sorcery
#guard spearEquipAbility.effect.requiresTarget

-- Cannot Equip with no creature you control.
#guard
  let g := addPermanent afterDraw raggedShortSpear ⟨0⟩ ⟨0⟩
  let g := withRedMana g ⟨0⟩ 3
  !g.canActivate ⟨0⟩ (namedPermanent g "Ragged Short Spear") spearEquipAbility

-- Cannot Equip an opponent's creature: Equip needs a creature you control.
#guard
  let g := addPermanent afterDraw grizzlyBears ⟨1⟩ ⟨1⟩
  let g := addPermanent g raggedShortSpear ⟨0⟩ ⟨0⟩
  let g := withRedMana g ⟨0⟩ 3
  !g.canActivate ⟨0⟩ (namedPermanent g "Ragged Short Spear") spearEquipAbility
#guard
  let g := addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩
  let g := addPermanent g grayOgre ⟨1⟩ ⟨1⟩
  let g := addPermanent g raggedShortSpear ⟨0⟩ ⟨0⟩
  let g := withRedMana g ⟨0⟩ 3
  let g := mustApply g ⟨0⟩ (.activate (namedPermanent g "Ragged Short Spear").id 0)
  match g.apply ⟨0⟩ (.target (Target.permanent (namedPermanent g "Gray Ogre").id)) with
  | .error msg => mentions msg "Illegal target"
  | .ok _ => false

-- Equip is sorcery-speed only (CR 702.6a).
#guard
  let g := applyIdle (passBoth (skipTo afterDraw .end 80))
  let g := addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩
  let g := addPermanent g raggedShortSpear ⟨0⟩ ⟨0⟩
  let g := withRedMana g ⟨0⟩ 3
  !g.asSorcery? ⟨0⟩ &&
    !g.canActivate ⟨0⟩ (namedPermanent g "Ragged Short Spear") spearEquipAbility

-- The heuristic Equips when {3} is available and a creature is controlled.
#guard
  match Agent.choose spearReadyToEquip ⟨0⟩ with
  | some (.activate id 0) =>
    (spearReadyToEquip.object! id).name == "Ragged Short Spear"
  | _ => false

#guard
  match proposedEquip.pending with
  | .chooseTargets ⟨0⟩ => true
  | _ => false
#guard proposedEquip.log.any (fun s => mentions s "begins activating Ragged Short Spear")
#guard proposedEquip.log.any (fun s => mentions s "must choose a target (CR 601.2c)")

-- The heuristic targets Chandra's creature.
#guard
  match Agent.choose proposedEquip ⟨0⟩ with
  | some (.target (Target.permanent tid)) =>
    (proposedEquip.object! tid).name == "Grizzly Bears"
  | _ => false

def targetedEquip : Game :=
  mustApply proposedEquip ⟨0⟩
    (.target (Target.permanent (namedPermanent proposedEquip "Grizzly Bears").id))

#guard targetedEquip.pending == .activateManaAbilities ⟨0⟩
#guard targetedEquip.stack.back!.targets ==
  #[Target.permanent (namedPermanent targetedEquip "Grizzly Bears").id]

def paidEquip : Game := mustApply targetedEquip ⟨0⟩ .pay

#guard paidEquip.pending == .none
#guard paidEquip.hasPriority ⟨0⟩
#guard (namedPermanent paidEquip "Ragged Short Spear").attachedTo.isNone
#guard paidEquip.log.any (fun s => mentions s "activates Ragged Short Spear")

def spearEquipped : Game := passBoth paidEquip

#guard (namedPermanent spearEquipped "Ragged Short Spear").attachedTo ==
  some (namedPermanent spearEquipped "Grizzly Bears").id
#guard spearEquipped.power (namedPermanent spearEquipped "Grizzly Bears") == 4
#guard spearEquipped.toughness (namedPermanent spearEquipped "Grizzly Bears") == 2
#guard spearEquipped.basePower (namedPermanent spearEquipped "Grizzly Bears") == 2
#guard spearEquipped.log.any (fun s => mentions s "attaches to Grizzly Bears")

-- The heuristic does not re-equip a creature that is already equipped.
#guard
  let g := withRedMana spearEquipped ⟨0⟩ 3
  match Agent.choose g ⟨0⟩ with
  | some (.activate id 0) => (g.object! id).name != "Ragged Short Spear"
  | some .pass => true
  | some (.cast _) => true
  | _ => true

/-- The +2/+0 is a continuous effect, so it does not wear off in cleanup. -/
def afterSpearCleanup : Game := passBoth (skipTo spearEquipped .end 80)

#guard afterSpearCleanup.power (namedPermanent afterSpearCleanup "Grizzly Bears") == 4
#guard (afterSpearCleanup.pumpOf (namedPermanent afterSpearCleanup "Grizzly Bears")).1 == 0

/-- If the target leaves before Equip resolves, the ability does nothing. -/
def equipTargetGone : Game :=
  let id := (namedPermanent paidEquip "Grizzly Bears").id
  let (g, _) := paidEquip.move id (.graveyard ⟨0⟩) none
  passBoth g

#guard (namedPermanent equipTargetGone "Ragged Short Spear").attachedTo.isNone
#guard equipTargetGone.log.any (fun s => mentions s "no longer in play")

/-- If the equipped creature leaves, the Equipment becomes unattached and stays
on the battlefield (CR 301.5c / 704.5n). -/
def afterEquippedHostLeaves : Game :=
  let id := (namedPermanent spearEquipped "Grizzly Bears").id
  let (g, _) := spearEquipped.move id (.graveyard ⟨0⟩) none
  g.checkSBA

#guard afterEquippedHostLeaves.log.any (fun s => mentions s "becomes unattached")
#guard afterEquippedHostLeaves.battlefield.any (fun o => o.name == "Ragged Short Spear")
#guard (namedPermanent afterEquippedHostLeaves "Ragged Short Spear").attachedTo.isNone
#guard !(afterEquippedHostLeaves.battlefield.any (fun o => o.name == "Grizzly Bears"))
#guard !(afterEquippedHostLeaves.log.any (fun s =>
  mentions s "Ragged Short Spear is put into its owner's graveyard"))

/-- Combat uses the equipped power. -/
def afterEquippedCombat : Game :=
  let g := addPermanent started grizzlyBears ⟨0⟩ ⟨0⟩
  let g := addAttachedAura g raggedShortSpear (namedPermanent g "Grizzly Bears") ⟨0⟩ ⟨0⟩
  let g := passBoth (skipTo g .beginningOfCombat 80)
  let g := mustApply g ⟨0⟩ (.declareAttackers #[(namedPermanent g "Grizzly Bears").id])
  let g := passBoth g
  let g := mustApply g ⟨1⟩ (.declareBlockers #[])
  passBoth g

#guard afterEquippedCombat.log.any (fun s =>
  mentions s "Grizzly Bears deals 4 combat damage to Nissa")
#guard (afterEquippedCombat.player ⟨1⟩).life == 16

/-- Move Equip from one creature to another. -/
def spearTwoCreatures : Game :=
  let g := addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩
  let g := addPermanent g grayOgre ⟨0⟩ ⟨0⟩
  let g := addPermanent g raggedShortSpear ⟨0⟩ ⟨0⟩
  withRedMana g ⟨0⟩ 3

def spearMovedToOgre : Game :=
  let g := mustApply spearTwoCreatures ⟨0⟩
    (.activate (namedPermanent spearTwoCreatures "Ragged Short Spear").id 0)
  let g := mustApply g ⟨0⟩
    (.target (Target.permanent (namedPermanent g "Grizzly Bears").id))
  let g := mustApply g ⟨0⟩ .pay
  let g := passBoth g
  let g := withRedMana g ⟨0⟩ 3
  let g := mustApply g ⟨0⟩
    (.activate (namedPermanent g "Ragged Short Spear").id 0)
  let g := mustApply g ⟨0⟩
    (.target (Target.permanent (namedPermanent g "Gray Ogre").id))
  let g := mustApply g ⟨0⟩ .pay
  passBoth g

#guard spearMovedToOgre.power (namedPermanent spearMovedToOgre "Grizzly Bears") == 2
#guard spearMovedToOgre.power (namedPermanent spearMovedToOgre "Gray Ogre") == 4
#guard (namedPermanent spearMovedToOgre "Ragged Short Spear").attachedTo ==
  some (namedPermanent spearMovedToOgre "Gray Ogre").id

/-- Illegally attached Equipment becomes unattached and stays (CR 704.5n). -/
def spearOnMountain : Game :=
  let g := addPermanent started mountain ⟨0⟩ ⟨0⟩
  addAttachedAura g raggedShortSpear (namedPermanent g "Mountain") ⟨0⟩ ⟨0⟩

def spearUnattachedFromLand : Game := spearOnMountain.checkSBA

#guard spearUnattachedFromLand.log.any (fun s => mentions s "704.5n")
#guard (namedPermanent spearUnattachedFromLand "Ragged Short Spear").attachedTo.isNone
#guard spearUnattachedFromLand.battlefield.any (fun o => o.name == "Ragged Short Spear")

/-- The agent casts Ragged Short Spear when that is the playable spell. -/
def agentSpearOnly : Game :=
  let g := addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩
  let g := clearHandPlayedLand g ⟨0⟩
  withRedMana (addToHand g raggedShortSpear ⟨0⟩) ⟨0⟩ 2

#guard
  match Agent.choose agentSpearOnly ⟨0⟩ with
  | some (.cast id) => (agentSpearOnly.object! id).name == "Ragged Short Spear"
  | _ => false

/- Crude Bent Blade: target opponent sacrifices a creature; Equip +2/+1. -/

/-- Crude Bent Blade in hand, Nissa has a Grizzly Bears, enough mana. -/
def bladeSetup : Game :=
  let g := addPermanent afterDraw grizzlyBears ⟨1⟩ ⟨1⟩
  withBlackMana (addToHand g crudeBentBlade ⟨0⟩) ⟨0⟩ 3

#guard bladeSetup.canCast ⟨0⟩ (handCardNamed bladeSetup ⟨0⟩ "Crude Bent Blade")
#guard bladeSetup.asSorcery? ⟨0⟩
#guard !crudeBentBlade.requiresTarget
#guard crudeBentBlade.isEquipment
#guard crudeBentBlade.triggeredAbilities == #[.onEnterTargetOpponentSacrificesCreature]
#guard crudeBentBlade.staticAbilities == #[.equippedCreatureGets 2 1]

/-- Equipment is cast without announcing a creature (CR 301.5b). -/
def proposedBlade : Game :=
  mustApply bladeSetup ⟨0⟩ (.cast (handCardNamed bladeSetup ⟨0⟩ "Crude Bent Blade").id)

#guard proposedBlade.pending == .activateManaAbilities ⟨0⟩
#guard proposedBlade.stack.back!.targets.isEmpty
#guard proposedBlade.log.any (fun s => mentions s "begins casting Crude Bent Blade")

def paidBlade : Game := mustApply proposedBlade ⟨0⟩ .pay

#guard paidBlade.stack.size == 1
#guard paidBlade.hasPriority ⟨0⟩

/-- The Equipment enters unattached; the edict trigger waits for a target. -/
def bladeEntered : Game := passBoth paidBlade

#guard (namedPermanent bladeEntered "Crude Bent Blade").attachedTo.isNone
#guard bladeEntered.power (namedPermanent bladeEntered "Grizzly Bears") == 2
#guard bladeEntered.stack.size == 1
#guard bladeEntered.log.any (fun s => mentions s "enters the battlefield")
#guard bladeEntered.log.any (fun s => mentions s "enters trigger is put on the stack")
#guard
  match bladeEntered.pending with
  | .chooseTargets ⟨0⟩ => true
  | _ => false
#guard (bladeEntered.legalTriggerTargets ⟨0⟩ .onEnterTargetOpponentSacrificesCreature).contains
  (Target.player ⟨1⟩)
#guard !(bladeEntered.legalTriggerTargets ⟨0⟩ .onEnterTargetOpponentSacrificesCreature).contains
  (Target.player ⟨0⟩)
#guard (bladeEntered.object! bladeEntered.stack.back!.objectId).triggeredAbility ==
  some .onEnterTargetOpponentSacrificesCreature

-- Cannot target yourself or a creature; the trigger targets an opponent.
#guard
  match bladeEntered.apply ⟨0⟩ (.target (Target.player ⟨0⟩)) with
  | .error msg => mentions msg "Illegal target"
  | .ok _ => false
#guard
  match bladeEntered.apply ⟨0⟩
      (.target (Target.permanent (namedPermanent bladeEntered "Grizzly Bears").id)) with
  | .error msg => mentions msg "Illegal target"
  | .ok _ => false
#guard
  match bladeEntered.apply ⟨0⟩ .decline with
  | .error msg => mentions msg "requires a target"
  | .ok _ => false

-- The heuristic targets the opposing player.
#guard
  match Agent.choose bladeEntered ⟨0⟩ with
  | some (.target (Target.player q)) => q == ⟨1⟩
  | _ => false

def bladeTargeted : Game :=
  mustApply bladeEntered ⟨0⟩ (.target (Target.player ⟨1⟩))

#guard bladeTargeted.pending == .none
#guard bladeTargeted.stack.back!.targets == #[Target.player ⟨1⟩]
#guard bladeTargeted.log.any (fun s => mentions s "chooses Nissa")

/-- Resolving the trigger makes Nissa choose a creature to sacrifice. -/
def bladeMustSac : Game := passBoth bladeTargeted

#guard
  match bladeMustSac.pending with
  | .resolutionChoice ⟨1⟩ (.chooseObjects { action := .sacrificeOne _, .. }) => true
  | _ => false
#guard bladeMustSac.actor == some ⟨1⟩
#guard !bladeMustSac.hasPriority ⟨0⟩
#guard !bladeMustSac.hasPriority ⟨1⟩
#guard bladeMustSac.log.any (fun s => mentions s "must sacrifice a creature")
#guard bladeMustSac.stack.size == 1
#guard (bladeMustSac.sacrificeCreatureChoices ⟨1⟩).any (fun o => o.name == "Grizzly Bears")
#guard (bladeMustSac.sacrificeCreatureChoices ⟨0⟩).isEmpty

-- Chandra cannot sacrifice for Nissa, and Nissa cannot sacrifice a land or skip.
#guard
  match bladeMustSac.apply ⟨0⟩
      (.sacrifice (namedPermanent bladeMustSac "Grizzly Bears").id) with
  | .error msg => mentions msg "Only Nissa"
  | .ok _ => false
#guard
  match bladeMustSac.apply ⟨1⟩ .pass with
  | .error msg => mentions msg "required choice"
  | .ok _ => false
#guard
  match bladeMustSac.apply ⟨1⟩ .decline with
  | .error msg => mentions msg "Not time to decline"
  | .ok _ => false
#guard
  let g := addPermanent bladeMustSac mountain ⟨1⟩ ⟨1⟩
  match g.apply ⟨1⟩ (.sacrifice (namedPermanent g "Mountain").id) with
  | .error msg => mentions msg "Can't sacrifice"
  | .ok _ => false

-- The heuristic sacrifices Nissa's creature.
#guard
  match Agent.choose bladeMustSac ⟨1⟩ with
  | some (.sacrifice id) => (bladeMustSac.object! id).name == "Grizzly Bears"
  | _ => false

def bladeSacrificed : Game :=
  mustApply bladeMustSac ⟨1⟩
    (.sacrifice (namedPermanent bladeMustSac "Grizzly Bears").id)

#guard bladeSacrificed.pending == .none
#guard bladeSacrificed.hasPriority ⟨0⟩
#guard bladeSacrificed.log.any (fun s => mentions s "sacrifices Grizzly Bears")
#guard !(bladeSacrificed.battlefield.any (fun o => o.name == "Grizzly Bears"))
#guard (bladeSacrificed.player ⟨1⟩).graveyard.any (fun id =>
  (bladeSacrificed.object! id).name == "Grizzly Bears")
#guard bladeSacrificed.battlefield.any (fun o => o.name == "Crude Bent Blade")

/-- Idle actions sacrifice the required creature so skipTo can proceed. -/
def bladeIdleSacrificed : Game := applyIdle bladeMustSac

#guard bladeIdleSacrificed.pending == .none
#guard bladeIdleSacrificed.log.any (fun s => mentions s "sacrifices Grizzly Bears")

/-- With no opposing creature, the trigger still targets and then does nothing. -/
def bladeNoCreatureSetup : Game :=
  withBlackMana (addToHand afterDraw crudeBentBlade ⟨0⟩) ⟨0⟩ 3

def bladeNoCreatureEntered : Game :=
  let g := mustApply bladeNoCreatureSetup ⟨0⟩
    (.cast (handCardNamed bladeNoCreatureSetup ⟨0⟩ "Crude Bent Blade").id)
  let g := mustApply g ⟨0⟩ .pay
  passBoth g

#guard
  match bladeNoCreatureEntered.pending with
  | .chooseTargets ⟨0⟩ => true
  | _ => false
#guard (bladeNoCreatureEntered.legalTriggerTargets ⟨0⟩
  .onEnterTargetOpponentSacrificesCreature).contains (Target.player ⟨1⟩)

def bladeNoCreatureResolved : Game :=
  let g := mustApply bladeNoCreatureEntered ⟨0⟩ (.target (Target.player ⟨1⟩))
  passBoth g

#guard bladeNoCreatureResolved.pending == .none
#guard bladeNoCreatureResolved.hasPriority ⟨0⟩
#guard bladeNoCreatureResolved.log.any (fun s => mentions s "has no creature to sacrifice")
#guard bladeNoCreatureResolved.battlefield.any (fun o => o.name == "Crude Bent Blade")

-- Direct resolution with no announced target logs that the target is gone.
#guard
  (bladeNoCreatureResolved.applyTriggeredAbility ⟨0⟩
    .onEnterTargetOpponentSacrificesCreature none).log.any
    (fun s => mentions s "The target is no longer legal")

/-- Sacrificing Goblin Fireleaper still queues its dies trigger. -/
def bladeFireleaperSetup : Game :=
  let g := addPermanent afterDraw goblinFireleaper ⟨1⟩ ⟨1⟩
  let g := addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩
  withBlackMana (addToHand g crudeBentBlade ⟨0⟩) ⟨0⟩ 3

def bladeSacrificesFireleaper : Game :=
  let g := mustApply bladeFireleaperSetup ⟨0⟩
    (.cast (handCardNamed bladeFireleaperSetup ⟨0⟩ "Crude Bent Blade").id)
  let g := mustApply g ⟨0⟩ .pay
  let g := passBoth g
  let g := mustApply g ⟨0⟩ (.target (Target.player ⟨1⟩))
  let g := passBoth g
  mustApply g ⟨1⟩ (.sacrifice (namedPermanent g "Goblin Fireleaper").id)

#guard bladeSacrificesFireleaper.log.any (fun s => mentions s "sacrifices Goblin Fireleaper")
#guard
  match bladeSacrificesFireleaper.pending with
  | .chooseTargets ⟨1⟩ => true
  | _ => false
#guard (bladeSacrificesFireleaper.object!
  bladeSacrificesFireleaper.stack.back!.objectId).triggeredAbility ==
  some .onDiesDealDamageEqualToPowerToOppCreature

/-- Equip {2} with a creature you control and enough mana. -/
def bladeReadyToEquip : Game :=
  let g := addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩
  let g := addPermanent g crudeBentBlade ⟨0⟩ ⟨0⟩
  let g := g.recordLandPlayed ⟨0⟩
  withBlackMana g ⟨0⟩ 2

def bladeEquipAbility : ActivatedAbility :=
  crudeBentBlade.allActivatedAbilities[0]!

#guard bladeReadyToEquip.canActivate ⟨0⟩
  (namedPermanent bladeReadyToEquip "Crude Bent Blade") bladeEquipAbility
#guard !(bladeReadyToEquip.canActivate ⟨1⟩
  (namedPermanent bladeReadyToEquip "Crude Bent Blade") bladeEquipAbility)
#guard bladeEquipAbility.timing == .sorcery
#guard bladeEquipAbility.effect.requiresTarget
#guard bladeEquipAbility.cost.mana == ManaCost.ofGeneric 2

-- Cannot Equip with no creature you control.
#guard
  let g := addPermanent afterDraw crudeBentBlade ⟨0⟩ ⟨0⟩
  let g := withBlackMana g ⟨0⟩ 2
  !g.canActivate ⟨0⟩ (namedPermanent g "Crude Bent Blade") bladeEquipAbility

-- The heuristic Equips when {2} is available and a creature is controlled.
#guard
  match Agent.choose bladeReadyToEquip ⟨0⟩ with
  | some (.activate id 0) =>
    (bladeReadyToEquip.object! id).name == "Crude Bent Blade"
  | _ => false

def proposedBladeEquip : Game :=
  mustApply bladeReadyToEquip ⟨0⟩
    (.activate (namedPermanent bladeReadyToEquip "Crude Bent Blade").id 0)

#guard
  match proposedBladeEquip.pending with
  | .chooseTargets ⟨0⟩ => true
  | _ => false

def targetedBladeEquip : Game :=
  mustApply proposedBladeEquip ⟨0⟩
    (.target (Target.permanent (namedPermanent proposedBladeEquip "Grizzly Bears").id))

def paidBladeEquip : Game := mustApply targetedBladeEquip ⟨0⟩ .pay

def bladeEquipped : Game := passBoth paidBladeEquip

#guard (namedPermanent bladeEquipped "Crude Bent Blade").attachedTo ==
  some (namedPermanent bladeEquipped "Grizzly Bears").id
#guard bladeEquipped.power (namedPermanent bladeEquipped "Grizzly Bears") == 4
#guard bladeEquipped.toughness (namedPermanent bladeEquipped "Grizzly Bears") == 3
#guard bladeEquipped.basePower (namedPermanent bladeEquipped "Grizzly Bears") == 2
#guard bladeEquipped.baseToughness (namedPermanent bladeEquipped "Grizzly Bears") == 2
#guard bladeEquipped.log.any (fun s => mentions s "attaches to Grizzly Bears")

-- The heuristic does not re-equip a creature that is already equipped.
#guard
  let g := withBlackMana bladeEquipped ⟨0⟩ 2
  match Agent.choose g ⟨0⟩ with
  | some (.activate id 0) => (g.object! id).name != "Crude Bent Blade"
  | some .pass => true
  | some (.cast _) => true
  | _ => true

/-- Bofur (a Dwarf) and unattached Equipment; Vow to Erebor offers the attach. -/
def vowMayAttach : Game :=
  let g := addPermanent afterDraw bofurReliableGuardian ⟨0⟩ ⟨0⟩
  let g := addPermanent g raggedShortSpear ⟨0⟩ ⟨0⟩
  g.applyEffect ⟨0⟩ (Effect.untapPumpMaybeAttach 2 2)
    #[Target.permanent (namedPermanent g "Bofur, Reliable Guardian").id]

#guard
  match vowMayAttach.pending with
  | .resolutionChoice ⟨0⟩ (.chooseObjects { action := .attachEquipment id _ false, .. }) =>
    id == (namedPermanent vowMayAttach "Bofur, Reliable Guardian").id
  | _ => false
#guard vowMayAttach.actor == some ⟨0⟩
#guard !vowMayAttach.hasPriority ⟨0⟩
#guard vowMayAttach.log.any (fun s => mentions s "may attach an Equipment to Bofur")
#guard vowMayAttach.power (namedPermanent vowMayAttach "Bofur, Reliable Guardian") == 3
#guard (namedPermanent vowMayAttach "Ragged Short Spear").attachedTo.isNone

-- The heuristic attaches an Equipment it controls that is not already on the host.
#guard
  match Agent.choose vowMayAttach ⟨0⟩ with
  | some (.choosePermanents ids) =>
    ids == #[(namedPermanent vowMayAttach "Ragged Short Spear").id]
  | _ => false

def vowAttached : Game :=
  mustApply vowMayAttach ⟨0⟩
    (.choosePermanents #[(namedPermanent vowMayAttach "Ragged Short Spear").id])

#guard (namedPermanent vowAttached "Ragged Short Spear").attachedTo ==
  some (namedPermanent vowAttached "Bofur, Reliable Guardian").id
#guard vowAttached.power (namedPermanent vowAttached "Bofur, Reliable Guardian") == 5
#guard vowAttached.pending == .none
#guard vowAttached.hasPriority ⟨0⟩
#guard vowAttached.log.any (fun s => mentions s "attaches to Bofur")

#guard
  match vowMayAttach.apply ⟨1⟩
      (.choosePermanents #[(namedPermanent vowMayAttach "Ragged Short Spear").id]) with
  | .error msg => mentions msg "Only Chandra may attach Equipment"
  | .ok _ => false

#guard
  match vowMayAttach.apply ⟨0⟩
      (.choosePermanents #[(namedPermanent vowMayAttach "Bofur, Reliable Guardian").id]) with
  | .error msg => mentions msg "is not an Equipment you control"
  | .ok _ => false

def vowDeclined : Game := mustApply vowMayAttach ⟨0⟩ .decline

#guard vowDeclined.pending == .none
#guard (namedPermanent vowDeclined "Ragged Short Spear").attachedTo.isNone
#guard vowDeclined.log.any (fun s => mentions s "declines to attach Equipment")

/-- A non-Dwarf is pumped; the spell does not ask to attach Equipment. -/
def vowOnBears : Game :=
  let g := addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩
  let g := addPermanent g raggedShortSpear ⟨0⟩ ⟨0⟩
  g.applyEffect ⟨0⟩ (Effect.untapPumpMaybeAttach 2 2)
    #[Target.permanent (namedPermanent g "Grizzly Bears").id]

#guard vowOnBears.pending == .none
#guard vowOnBears.power (namedPermanent vowOnBears "Grizzly Bears") == 4
#guard (namedPermanent vowOnBears "Ragged Short Spear").attachedTo.isNone

/-- No Equipment: the player is still asked, and the heuristic declines. -/
def vowMayAttachNoGear : Game :=
  let g := addPermanent afterDraw bofurReliableGuardian ⟨0⟩ ⟨0⟩
  g.applyEffect ⟨0⟩ (Effect.untapPumpMaybeAttach 2 2)
    #[Target.permanent (namedPermanent g "Bofur, Reliable Guardian").id]

#guard
  match vowMayAttachNoGear.pending with
  | .resolutionChoice ⟨0⟩ (.chooseObjects { action := .attachEquipment _ _ false, .. }) => true
  | _ => false
#guard
  match Agent.choose vowMayAttachNoGear ⟨0⟩ with
  | some .decline => true
  | _ => false

def dunedainEquipHuman : ActivatedAbility :=
  dunedainBlade.allActivatedAbilities[0]!

def dunedainEquip : ActivatedAbility :=
  dunedainBlade.allActivatedAbilities[1]!

/-- Dúnedain Blade with a Human, a Bear, and {3} so either Equip can be paid. -/
def dunedainReady : Game :=
  let g := addPermanent afterDraw dunedainBlade ⟨0⟩ ⟨0⟩
  let g := addPermanent g esquireOfTheKing ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩
  let g := g.recordLandPlayed ⟨0⟩
  withWhiteMana g ⟨0⟩ 3

#guard dunedainBlade.allActivatedAbilities.size == 2
#guard dunedainReady.canActivate ⟨0⟩
  (namedPermanent dunedainReady "Dúnedain Blade") dunedainEquipHuman
#guard dunedainReady.canActivate ⟨0⟩
  (namedPermanent dunedainReady "Dúnedain Blade") dunedainEquip

/-- Equip Human cannot target a non-Human. -/
def dunedainHumanRejectsBear : Bool :=
  let g := mustApply dunedainReady ⟨0⟩
    (.activate (namedPermanent dunedainReady "Dúnedain Blade").id 0)
  match g.apply ⟨0⟩ (.target (Target.permanent (namedPermanent g "Grizzly Bears").id)) with
  | .error msg => mentions msg "Illegal target"
  | .ok _ => false

#guard dunedainHumanRejectsBear

/-- Equip {3} can attach to a non-Human. -/
def dunedainEquippedBear : Game :=
  let g := mustApply dunedainReady ⟨0⟩
    (.activate (namedPermanent dunedainReady "Dúnedain Blade").id 1)
  let g := mustApply g ⟨0⟩
    (.target (Target.permanent (namedPermanent g "Grizzly Bears").id))
  let g := mustApply g ⟨0⟩ .pay
  passBoth g

#guard (namedPermanent dunedainEquippedBear "Dúnedain Blade").attachedTo ==
  some (namedPermanent dunedainEquippedBear "Grizzly Bears").id
#guard dunedainEquippedBear.power (namedPermanent dunedainEquippedBear "Grizzly Bears") == 4
#guard dunedainEquippedBear.toughness (namedPermanent dunedainEquippedBear "Grizzly Bears") == 3

/-- Equip Human attaches to a Human. -/
def dunedainEquippedHuman : Game :=
  let g := mustApply dunedainReady ⟨0⟩
    (.activate (namedPermanent dunedainReady "Dúnedain Blade").id 0)
  let g := mustApply g ⟨0⟩
    (.target (Target.permanent (namedPermanent g "Esquire of the King").id))
  let g := mustApply g ⟨0⟩ .pay
  passBoth g

#guard (namedPermanent dunedainEquippedHuman "Dúnedain Blade").attachedTo ==
  some (namedPermanent dunedainEquippedHuman "Esquire of the King").id

/-- Only a Bear and {3}: the heuristic activates Equip {3}, not Equip Human. -/
def dunedainBearOnly : Game :=
  let g := addPermanent afterDraw dunedainBlade ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩
  let g := g.recordLandPlayed ⟨0⟩
  withWhiteMana g ⟨0⟩ 3

#guard !(dunedainBearOnly.canActivate ⟨0⟩
  (namedPermanent dunedainBearOnly "Dúnedain Blade") dunedainEquipHuman)
#guard dunedainBearOnly.canActivate ⟨0⟩
  (namedPermanent dunedainBearOnly "Dúnedain Blade") dunedainEquip

def dunedainHumanNeedsTarget : Bool :=
  match dunedainBearOnly.activateAbility ⟨0⟩
      (namedPermanent dunedainBearOnly "Dúnedain Blade").id 0 with
  | .error msg => mentions msg "requires a target"
  | .ok _ => false

#guard dunedainHumanNeedsTarget

def dunedainAgentChoosesEquip : Bool :=
  match Agent.choose dunedainBearOnly ⟨0⟩ with
  | some (.activate id 1) =>
    (dunedainBearOnly.object! id).name == "Dúnedain Blade"
  | _ => false

#guard dunedainAgentChoosesEquip

/-- A Human and only {1}: the heuristic activates Equip Human. -/
def dunedainHumanCheap : Game :=
  let g := addPermanent afterDraw dunedainBlade ⟨0⟩ ⟨0⟩
  let g := addPermanent g esquireOfTheKing ⟨0⟩ ⟨0⟩
  let g := g.recordLandPlayed ⟨0⟩
  withWhiteMana g ⟨0⟩ 1

def dunedainAgentChoosesEquipHuman : Bool :=
  match Agent.choose dunedainHumanCheap ⟨0⟩ with
  | some (.activate id 0) =>
    (dunedainHumanCheap.object! id).name == "Dúnedain Blade"
  | _ => false

#guard dunedainAgentChoosesEquipHuman

/-- The +2/+1 is a continuous effect, so it does not wear off in cleanup. -/
def afterBladeCleanup : Game := passBoth (skipTo bladeEquipped .end 80)

#guard afterBladeCleanup.power (namedPermanent afterBladeCleanup "Grizzly Bears") == 4
#guard afterBladeCleanup.toughness (namedPermanent afterBladeCleanup "Grizzly Bears") == 3
#guard (afterBladeCleanup.pumpOf (namedPermanent afterBladeCleanup "Grizzly Bears")).1 == 0

/-- Combat uses the equipped power and toughness. -/
def afterEquippedBladeCombat : Game :=
  let g := addPermanent started grizzlyBears ⟨0⟩ ⟨0⟩
  let g := addAttachedAura g crudeBentBlade (namedPermanent g "Grizzly Bears") ⟨0⟩ ⟨0⟩
  let g := passBoth (skipTo g .beginningOfCombat 80)
  let g := mustApply g ⟨0⟩ (.declareAttackers #[(namedPermanent g "Grizzly Bears").id])
  let g := passBoth g
  let g := mustApply g ⟨1⟩ (.declareBlockers #[])
  passBoth g

#guard afterEquippedBladeCombat.log.any (fun s =>
  mentions s "Grizzly Bears deals 4 combat damage to Nissa")
#guard (afterEquippedBladeCombat.player ⟨1⟩).life == 16

/-- The agent casts Crude Bent Blade when that is the playable spell. -/
def agentBladeOnly : Game :=
  let g := addPermanent afterDraw grizzlyBears ⟨1⟩ ⟨1⟩
  let g := clearHandPlayedLand g ⟨0⟩
  withBlackMana (addToHand g crudeBentBlade ⟨0⟩) ⟨0⟩ 3

#guard
  match Agent.choose agentBladeOnly ⟨0⟩ with
  | some (.cast id) => (agentBladeOnly.object! id).name == "Crude Bent Blade"
  | _ => false

/- Beorn's Hospitality: landfall +1/+1 and lasting Bear animation. -/

#guard hospitalityLandfallSetup.canPlayLand ⟨0⟩
#guard beornsHospitality.triggeredAbilities == #[.onLandYouControlEntersPlusOnePlusOne]
#guard beornsHospitality.activatedAbilities[0]!.effect == Effect.becomeSubtypeWithLandsPT "Bear"

#guard hospitalityLandPlayed.pending == .chooseTargets ⟨0⟩
#guard hospitalityLandPlayed.stack.size == 1
#guard (hospitalityLandPlayed.object! hospitalityLandPlayed.stack.back!.objectId).triggeredAbility ==
  some .onLandYouControlEntersPlusOnePlusOne
#guard hospitalityLandPlayed.stack.back!.targets.isEmpty
#guard hospitalityLandPlayed.log.any (fun s => mentions s "landfall trigger is put on the stack")
#guard hospitalityLandPlayed.log.any (fun s => mentions s "must choose a target (CR 603.3d")
#guard !hospitalityLandPlayed.hasPriority ⟨0⟩
#guard hospitalityLandPlayed.actor == some ⟨0⟩

-- The landfall trigger cannot target an opponent's creature or a player.
#guard
  let g := addPermanent hospitalityLandPlayed velvetwingButterflies ⟨1⟩ ⟨1⟩
  match g.apply ⟨0⟩ (.target (Target.permanent (namedPermanent g "Velvetwing Butterflies").id)) with
  | .error msg => mentions msg "Illegal target"
  | .ok _ => false
#guard
  match hospitalityLandPlayed.apply ⟨0⟩ (.target (Target.player ⟨1⟩)) with
  | .error msg => mentions msg "Illegal target"
  | .ok _ => false

-- The heuristic targets a creature you control.
#guard
  match Agent.choose hospitalityLandPlayed ⟨0⟩ with
  | some (.target (Target.permanent tid)) =>
    (hospitalityLandPlayed.object! tid).name == "Grizzly Bears"
  | _ => false

def hospitalityLandfallTargeted : Game :=
  mustApply hospitalityLandPlayed ⟨0⟩
    (.target (Target.permanent (namedPermanent hospitalityLandPlayed "Grizzly Bears").id))

#guard hospitalityLandfallTargeted.pending == .none
#guard hospitalityLandfallTargeted.hasPriority ⟨0⟩
#guard hospitalityLandfallTargeted.stack.back!.targets ==
  #[Target.permanent (namedPermanent hospitalityLandfallTargeted "Grizzly Bears").id]
#guard hospitalityLandfallTargeted.log.any (fun s =>
  mentions s "chooses Grizzly Bears as a target")

def hospitalityLandfallResolved : Game := passBoth hospitalityLandfallTargeted

#guard hospitalityLandfallResolved.stack.isEmpty
#guard (namedPermanent hospitalityLandfallResolved "Grizzly Bears").status.plusOnePlusOne == 1
#guard hospitalityLandfallResolved.power
  (namedPermanent hospitalityLandfallResolved "Grizzly Bears") == 3
#guard hospitalityLandfallResolved.log.any (fun s => mentions s "gets a +1/+1 counter")

/-- No creature you control: the landfall trigger is removed (CR 603.3d). -/
def hospitalityNoTarget : Game :=
  let g := addPermanent afterDraw beornsHospitality ⟨0⟩ ⟨0⟩
  let g := addPermanent g velvetwingButterflies ⟨1⟩ ⟨1⟩
  let g := addToHand g forest ⟨0⟩
  mustApply g ⟨0⟩ (.playLand (handCardNamed g ⟨0⟩ "Forest").id)

#guard hospitalityNoTarget.stack.isEmpty
#guard hospitalityNoTarget.hasPriority ⟨0⟩
#guard hospitalityNoTarget.log.any (fun s => mentions s "no legal target")

/-- An opponent's land does not trigger your landfall. -/
def nissaLandVsHospitality : Game :=
  let g := addPermanent afterDraw beornsHospitality ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩
  let g := passBoth (skipTo g .end 80)
  let g := skipTo g .precombatMain 80
  let g := addToHand g forest ⟨1⟩
  mustApply g ⟨1⟩ (.playLand (handCardNamed g ⟨1⟩ "Forest").id)

#guard nissaLandVsHospitality.stack.isEmpty
#guard !(nissaLandVsHospitality.log.any (fun s => mentions s "landfall"))
#guard (namedPermanent nissaLandVsHospitality "Grizzly Bears").status.plusOnePlusOne == 0

/-- If the targeted creature leaves before resolution, the trigger does nothing. -/
def hospitalityTargetGone : Game :=
  let id := (namedPermanent hospitalityLandfallTargeted "Grizzly Bears").id
  let (g, _) := hospitalityLandfallTargeted.move id (.graveyard ⟨0⟩) none
  passBoth g

#guard hospitalityTargetGone.log.any (fun s => mentions s "no longer in play")
#guard !(hospitalityTargetGone.battlefield.any (fun o => o.name == "Grizzly Bears"))

/-- Animate Beorn's Hospitality with three lands in play. -/
def hospitalityAnimateSetup : Game :=
  let g := addPermanent afterDraw beornsHospitality ⟨0⟩ ⟨0⟩
  let g := addForests g ⟨0⟩ 3
  (g.addMana ⟨0⟩ (.colored .green) 7).recordLandPlayed ⟨0⟩

#guard hospitalityAnimateSetup.canActivate ⟨0⟩
  (namedPermanent hospitalityAnimateSetup "Beorn's Hospitality")
  (beornsHospitality.activatedAbilities[0]!)
#guard !hospitalityAnimateSetup.isCreature (namedPermanent hospitalityAnimateSetup "Beorn's Hospitality")
#guard hospitalityAnimateSetup.landsYouControl ⟨0⟩ == 3

def proposedHospitalityAnimate : Game :=
  mustApply hospitalityAnimateSetup ⟨0⟩
    (.activate (namedPermanent hospitalityAnimateSetup "Beorn's Hospitality").id 0)

#guard proposedHospitalityAnimate.pending == .activateManaAbilities ⟨0⟩
#guard proposedHospitalityAnimate.log.any (fun s => mentions s "begins activating Beorn's Hospitality")

def paidHospitalityAnimate : Game :=
  mustApply proposedHospitalityAnimate ⟨0⟩ .pay

#guard paidHospitalityAnimate.hasPriority ⟨0⟩
#guard paidHospitalityAnimate.stack.size == 1
#guard paidHospitalityAnimate.log.any (fun s => mentions s "activates Beorn's Hospitality")

def animatedHospitality : Game := passBoth paidHospitalityAnimate

#guard animatedHospitality.stack.isEmpty
#guard animatedHospitality.isCreature (namedPermanent animatedHospitality "Beorn's Hospitality")
#guard animatedHospitality.hasSubtype (namedPermanent animatedHospitality "Beorn's Hospitality") .bear
#guard (namedPermanent animatedHospitality "Beorn's Hospitality").printed.isEnchantment
#guard (animatedHospitality.types (namedPermanent animatedHospitality "Beorn's Hospitality")).any (· == .creature)
#guard (animatedHospitality.types (namedPermanent animatedHospitality "Beorn's Hospitality")).any (· == .enchantment)
#guard animatedHospitality.additionalCreature (namedPermanent animatedHospitality "Beorn's Hospitality")
#guard animatedHospitality.power
  (namedPermanent animatedHospitality "Beorn's Hospitality") == 3
#guard animatedHospitality.toughness
  (namedPermanent animatedHospitality "Beorn's Hospitality") == 3
#guard animatedHospitality.log.any (fun s => mentions s "becomes a Bear creature")

/-- The animation does not wear off in cleanup. -/
def afterHospitalityCleanup : Game := passBoth (skipTo animatedHospitality .end 80)

#guard afterHospitalityCleanup.isCreature (namedPermanent afterHospitalityCleanup "Beorn's Hospitality")
#guard afterHospitalityCleanup.power
  (namedPermanent afterHospitalityCleanup "Beorn's Hospitality") == 3

/-- 0/0 animated Hospitality dies (CR 704.5f). -/
def hospitalityZeroLands : Game :=
  let g := addPermanent afterDraw beornsHospitality ⟨0⟩ ⟨0⟩
  let g := withGreenMana g ⟨0⟩ 7
  let g := mustApply g ⟨0⟩
    (.activate (namedPermanent g "Beorn's Hospitality").id 0)
  let g := mustApply g ⟨0⟩ .pay
  passBoth g

#guard !(hospitalityZeroLands.battlefield.any (fun o => o.name == "Beorn's Hospitality"))
#guard hospitalityZeroLands.log.any (fun s => mentions s "dies (toughness 0)")

#guard pathmakerWithLands.power (namedPermanent pathmakerWithLands "Mirkwood Pathmaker") == 2
#guard pathmakerWithLands.toughness
  (namedPermanent pathmakerWithLands "Mirkwood Pathmaker") == 2

/-- Landfall can target the animated Hospitality; P/T is lands plus counters. -/
def hospitalitySelfLandfall : Game :=
  let g := addPermanent afterDraw beornsHospitality ⟨0⟩ ⟨0⟩
  let g := addForests g ⟨0⟩ 3
  let o := namedPermanent g "Beorn's Hospitality"
  let g := g.createEffects #[
    .additionalCreature o.id false,
    .additionalSubtype o.id .bear,
    .grantedStatic o.id .powerToughnessEqualLandsYouControl]
  let g := addToHand g forest ⟨0⟩
  let g := mustApply g ⟨0⟩ (.playLand (handCardNamed g ⟨0⟩ "Forest").id)
  let g := mustApply g ⟨0⟩
    (.target (Target.permanent (namedPermanent g "Beorn's Hospitality").id))
  passBoth g

#guard (namedPermanent hospitalitySelfLandfall "Beorn's Hospitality").status.plusOnePlusOne == 1
#guard hospitalitySelfLandfall.power
  (namedPermanent hospitalitySelfLandfall "Beorn's Hospitality") ==
    Int.ofNat (hospitalitySelfLandfall.landsYouControl ⟨0⟩) + 1

/-- Summoning sickness: a Hospitality that entered this turn cannot attack
after it becomes a creature (CR 302.6). -/
def hospitalityEnteredThisTurn : Game :=
  let g := withGreenMana (addToHand afterDraw beornsHospitality ⟨0⟩) ⟨0⟩ 2
  let g := mustApply g ⟨0⟩ (.cast (handCardNamed g ⟨0⟩ "Beorn's Hospitality").id)
  let g := mustApply g ⟨0⟩ .pay
  let g := passBoth g
  let g := addForests g ⟨0⟩ 2
  let g := withGreenMana g ⟨0⟩ 7
  let g := mustApply g ⟨0⟩
    (.activate (namedPermanent g "Beorn's Hospitality").id 0)
  let g := mustApply g ⟨0⟩ .pay
  passBoth g

#guard hospitalityEnteredThisTurn.isCreature (namedPermanent hospitalityEnteredThisTurn "Beorn's Hospitality")
#guard !(hospitalityEnteredThisTurn.canAttack
  (namedPermanent hospitalityEnteredThisTurn "Beorn's Hospitality"))
#guard (namedPermanent hospitalityEnteredThisTurn "Beorn's Hospitality").status.summoningSick

/- The agent begins activating Hospitality when {5}{G}{G} is available. -/
#guard
  match Agent.choose hospitalityAnimateSetup ⟨0⟩ with
  | some (.activate id 0) =>
    (hospitalityAnimateSetup.object! id).name == "Beorn's Hospitality"
  | _ => false

end Mtg.Engine.Tests
end

/-! ## Consolidated from `Auras.lean` -/

section
/-!
# Mana helpers, counters, Auras, the legend rule, and enters triggers.
-/

namespace Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

/-- Nissa proposes Thranduil's Decree with Lightning Bolt on the stack. -/
def proposedDecree : Game :=
  let g := mustApply paidBolt ⟨0⟩ .pass
  let g := withBlueMana (addToHand g thranduilsDecree ⟨1⟩) ⟨1⟩ 6
  mustApply g ⟨1⟩ (.cast (handCardNamed g ⟨1⟩ "Thranduil's Decree").id)

#guard proposedDecree.pending == .chooseTargets ⟨1⟩
#guard proposedDecree.stack.size == 2
#guard (proposedDecree.object! proposedDecree.stack.back!.objectId).name ==
  "Thranduil's Decree"
#guard
  (proposedDecree.legalProposedTargets ⟨1⟩
    (proposedDecree.object! proposedDecree.stack.back!.objectId)).contains
    (Target.card paidBolt.stack.back!.objectId)

#guard
  match proposedDecree.apply ⟨1⟩ (.target (Target.card paidBolt.stack.back!.objectId)) with
  | .ok g' =>
    g'.stack.back!.targets == #[Target.card paidBolt.stack.back!.objectId] &&
      g'.log.any (fun s => mentions s "chooses Lightning Bolt as a target")
  | .error _ => false

-- A stack spell is a card target, not a permanent (CR 115.1).
#guard
  match proposedDecree.apply ⟨1⟩
      (.target (Target.permanent paidBolt.stack.back!.objectId)) with
  | .error msg => mentions msg "Illegal target"
  | .ok _ => false

-- Prefer an opposing spell over your own (CR 601.2c heuristic).
#guard
  match Agent.choose proposedDecree ⟨1⟩ with
  | some (.target (Target.card id)) =>
    (proposedDecree.object! id).name == "Lightning Bolt"
  | _ => false

/-- Chandra has her own Bolt on the stack and a counter in hand. -/
def agentOwnBoltWithDecree : Game :=
  let g := clearHandPlayedLand paidBolt ⟨0⟩
  withBlueMana (addToHand g thranduilsDecree ⟨0⟩) ⟨0⟩ 6

-- The heuristic does not counter its own spell.
#guard
  match Agent.choose agentOwnBoltWithDecree ⟨0⟩ with
  | some (.cast id) =>
    (agentOwnBoltWithDecree.object! id).name != "Thranduil's Decree"
  | _ => true

/-- Nissa has a counter in hand and Chandra's Bolt is on the stack. -/
def agentOppBoltWithDecree : Game :=
  let g := mustApply paidBolt ⟨0⟩ .pass
  let g := clearHandPlayedLand g ⟨1⟩
  withBlueMana (addToHand g thranduilsDecree ⟨1⟩) ⟨1⟩ 6

-- The heuristic does counter an opposing spell.
#guard
  match Agent.choose agentOppBoltWithDecree ⟨1⟩ with
  | some (.cast id) =>
    (agentOppBoltWithDecree.object! id).name == "Thranduil's Decree"
  | _ => false

/-- Nissa's instant is under Chandra's Bolt, then Nissa proposes a counter. -/
def proposedDecreeOverOwnSpell : Game :=
  let g := mustApply afterDraw ⟨0⟩ .pass
  let g := withBlueMana (addToHand g confusticateAndBebother ⟨1⟩) ⟨1⟩ 3
  let g := mustApply g ⟨1⟩
    (.cast (handCardNamed g ⟨1⟩ "Confusticate and Bebother").id)
  let g := mustApply g ⟨1⟩ (.chooseMode 1)
  let g := mustApply g ⟨1⟩ .pay
  let g := mustApply g ⟨1⟩ .pass
  let g := withRedMana (addToHand g lightningBolt ⟨0⟩) ⟨0⟩ 1
  let g := mustApply g ⟨0⟩ (.cast (handCardNamed g ⟨0⟩ "Lightning Bolt").id)
  let g := mustApply g ⟨0⟩ (.target (Target.player ⟨1⟩))
  let g := mustApply g ⟨0⟩ .pay
  let g := mustApply g ⟨0⟩ .pass
  let g := withBlueMana (addToHand g thranduilsDecree ⟨1⟩) ⟨1⟩ 6
  mustApply g ⟨1⟩ (.cast (handCardNamed g ⟨1⟩ "Thranduil's Decree").id)

#guard proposedDecreeOverOwnSpell.pending == .chooseTargets ⟨1⟩
#guard proposedDecreeOverOwnSpell.stack.size == 3

-- Prefer the opposing Bolt, not Nissa's Confusticate already on the stack.
#guard
  match Agent.choose proposedDecreeOverOwnSpell ⟨1⟩ with
  | some (.target (Target.card id)) =>
    (proposedDecreeOverOwnSpell.object! id).name == "Lightning Bolt"
  | _ => false

/-- Chandra proposes Confusticate with her own Bolt on the stack. -/
def proposedConfusticateOwnBolt : Game :=
  let g := withBlueMana (addToHand paidBolt confusticateAndBebother ⟨0⟩) ⟨0⟩ 3
  mustApply g ⟨0⟩ (.cast (handCardNamed g ⟨0⟩ "Confusticate and Bebother").id)

-- Draw rather than counter your own spell.
#guard
  match Agent.choose proposedConfusticateOwnBolt ⟨0⟩ with
  | some (.chooseMode 1) => true
  | _ => false
#guard
  match proposedConfusticateOwnBolt.apply ⟨0⟩ (.chooseMode 1) with
  | .ok g' => g'.log.any (fun s => mentions s "chooses mode 2")
  | .error _ => false

/-- Nissa proposes Confusticate with Chandra's Bolt on the stack. -/
def proposedConfusticateOppBolt : Game :=
  let g := mustApply paidBolt ⟨0⟩ .pass
  let g := withBlueMana (addToHand g confusticateAndBebother ⟨1⟩) ⟨1⟩ 3
  mustApply g ⟨1⟩ (.cast (handCardNamed g ⟨1⟩ "Confusticate and Bebother").id)

-- Counter an opposing spell when that mode is available.
#guard
  match Agent.choose proposedConfusticateOppBolt ⟨1⟩ with
  | some (.chooseMode 0) => true
  | _ => false

/-- Pay the proposed spell or ability, then both players pass (resolve). -/
def payAndResolve (g : Game) (p : PlayerId) : Game :=
  passBoth (mustApply g p .pay)

/-- Keep the first listed legendary permanent in a CR 704.5j choice. -/
def keepFirstLegend (g : Game) : Game :=
  match g.pending with
  | .chooseLegend p _ ids => mustApply g p (.keepLegend ids[0]!)
  | _ => panic! "expected a legend-rule choice"

#guard giftSetup.canCast ⟨0⟩ (handCardNamed giftSetup ⟨0⟩ "Gift of Strands")
#guard giftSetup.asSorcery? ⟨0⟩
#guard KeywordAbility.hasFlash giftOfStrands.keywords
#guard !giftOfStrands.hasSorcerySpeed

-- An Aura cannot be cast with no creature on the battlefield.
#guard
  let g := withGreenMana (addToHand afterDraw giftOfStrands ⟨0⟩) ⟨0⟩
  !g.canCast ⟨0⟩ (handCardNamed g ⟨0⟩ "Gift of Strands")
#guard
  let g := withGreenMana (addToHand afterDraw giftOfStrands ⟨0⟩) ⟨0⟩
  match g.apply ⟨0⟩ (.cast (handCardNamed g ⟨0⟩ "Gift of Strands").id) with
  | .error msg => mentions msg "requires a target"
  | .ok _ => false

-- Cast proposes the Aura; the target is announced as a later action (CR 601.2c).
#guard
  match giftSetup.apply ⟨0⟩ (.cast (handCardNamed giftSetup ⟨0⟩ "Gift of Strands").id) with
  | .ok g' =>
    match g'.pending with
    | .chooseTargets ⟨0⟩ => g'.stack.back!.targets.isEmpty
    | _ => false
  | .error _ => false

#guard proposedGift.pending == .activateManaAbilities ⟨0⟩
#guard proposedGift.stack.back!.targets ==
  #[Target.permanent (namedPermanent giftSetup "Grizzly Bears").id]
#guard proposedGift.log.any (fun s => mentions s "chooses Grizzly Bears as a target (CR 601.2c)")

#guard paidGift.stack.size == 1
#guard paidGift.hasPriority ⟨0⟩

#guard (namedPermanent giftEntered "Gift of Strands").attachedTo ==
  some (namedPermanent giftEntered "Grizzly Bears").id
#guard giftEntered.power (namedPermanent giftEntered "Grizzly Bears") == 5
#guard giftEntered.toughness (namedPermanent giftEntered "Grizzly Bears") == 5
#guard giftEntered.basePower (namedPermanent giftEntered "Grizzly Bears") == 2
#guard giftEntered.stack.size == 1
#guard giftEntered.log.any (fun s => mentions s "attached to Grizzly Bears")
#guard giftEntered.log.any (fun s => mentions s "enters trigger is put on the stack")

def giftScrying : Game := passBoth giftEntered

#guard
  match giftScrying.pending with
  | .scry ⟨0⟩ 2 _ => true
  | _ => false
#guard giftScrying.actor == some ⟨0⟩
#guard !giftScrying.hasPriority ⟨0⟩
#guard giftScrying.log.any (fun s => mentions s "scries 2")
#guard giftScrying.stack.size == 1

def giftScried : Game := keepScry giftScrying

#guard giftScried.pending == .none
#guard giftScried.stack.isEmpty
#guard giftScried.hasPriority ⟨0⟩
#guard giftScried.power (namedPermanent giftScried "Grizzly Bears") == 5

-- The agent keeps scried cards on top.
#guard
  match Agent.choose giftScrying ⟨0⟩ with
  | some (.scry top bottom) =>
    bottom.isEmpty && top == giftScrying.scryLookedIds ⟨0⟩ 2
  | _ => false

/-- Put the current top card on the bottom; the next stays on top. -/
def giftKnownLib : Game :=
  addToLibraryTop (addToLibraryTop giftEntered forest ⟨0⟩) llanowarElves ⟨0⟩

def giftKnownScrying : Game := passBoth giftKnownLib

def giftBottomedElves : Game :=
  let looked := giftKnownScrying.scryLookedIds ⟨0⟩ 2
  -- looked is [Forest, Llanowar Elves] with Elves on top.
  mustApply giftKnownScrying ⟨0⟩ (.scry looked.pop #[looked.back!])

#guard (giftBottomedElves.object! (giftBottomedElves.player ⟨0⟩).library.back!).name == "Forest"
#guard (giftBottomedElves.object! (giftBottomedElves.player ⟨0⟩).library[0]!).name ==
  "Llanowar Elves"
#guard giftBottomedElves.log.any (fun s =>
  mentions s "puts Llanowar Elves on the bottom of their library")

/-- The rest may be put on top in any order (CR 701.22). -/
def giftReorderedTop : Game :=
  let looked := giftKnownScrying.scryLookedIds ⟨0⟩ 2
  -- Reverse the two looked-at cards: Forest becomes the new top.
  mustApply giftKnownScrying ⟨0⟩ (.scry looked.reverse #[])

#guard (giftReorderedTop.object! (giftReorderedTop.player ⟨0⟩).library.back!).name == "Forest"
#guard
  let lib := (giftReorderedTop.player ⟨0⟩).library
  (giftReorderedTop.object! lib[lib.size - 2]!).name == "Llanowar Elves"
#guard giftReorderedTop.log.any (fun s => mentions s "puts Forest on top of their library")
#guard giftReorderedTop.log.any (fun s =>
  mentions s "puts Llanowar Elves on top of their library")
#guard !(giftReorderedTop.log.any (fun s => mentions s "on the bottom of their library"))

/-- The +3/+3 is a continuous effect, so it does not wear off in cleanup. -/
def afterGiftCleanup : Game := passBoth (skipTo giftScried .end 80)

#guard afterGiftCleanup.power (namedPermanent afterGiftCleanup "Grizzly Bears") == 5
#guard (afterGiftCleanup.pumpOf (namedPermanent afterGiftCleanup "Grizzly Bears")).1 == 0

/-- If the target leaves before the Aura resolves, the Aura goes to the graveyard (CR 608.2b / 608.3b). -/
def giftTargetGone : Game :=
  let id := (namedPermanent paidGift "Grizzly Bears").id
  let (g, _) := paidGift.move id (.graveyard ⟨0⟩) none
  passBoth g

#guard !(giftTargetGone.battlefield.any (fun o => o.name == "Gift of Strands"))
#guard giftTargetGone.log.any (fun s => mentions s "illegal Aura target")
#guard (giftTargetGone.player ⟨0⟩).graveyard.any (fun id =>
  (giftTargetGone.object! id).name == "Gift of Strands")

/-- If the enchanted creature leaves, the Aura becomes unattached and SBA 704.5m puts it
in the graveyard. -/
def afterHostLeaves : Game :=
  let id := (namedPermanent giftScried "Grizzly Bears").id
  let (g, _) := giftScried.move id (.graveyard ⟨0⟩) none
  g.checkSBA

#guard afterHostLeaves.log.any (fun s => mentions s "becomes unattached")
#guard afterHostLeaves.log.any (fun s => mentions s "704.5m")
#guard !(afterHostLeaves.battlefield.any (fun o => o.name == "Gift of Strands"))
#guard !(afterHostLeaves.battlefield.any (fun o => o.name == "Grizzly Bears"))

/- Legend rule (CR 704.5j). -/

def twoBofurs : Game :=
  addPermanent (addPermanent started bofurReliableGuardian ⟨0⟩ ⟨0⟩)
    bofurReliableGuardian ⟨0⟩ ⟨0⟩

def twoBofursSBA : Game := twoBofurs.checkSBA

#guard twoBofurs.isLegendary (namedPermanent twoBofurs "Bofur, Reliable Guardian")
#guard (twoBofurs.battlefield.filter (·.name == "Bofur, Reliable Guardian")).size == 2
#guard twoBofurs.pending == .none
#guard !(twoBofurs.legendRuleGroups).isEmpty
#guard
  match twoBofursSBA.pending with
  | .chooseLegend p name ids =>
    p == ⟨0⟩ && name == "Bofur, Reliable Guardian" && ids.size == 2
  | _ => false
#guard twoBofursSBA.actor == some ⟨0⟩
#guard twoBofursSBA.legendChoicePending?
#guard twoBofursSBA.log.any (fun s => mentions s "704.5j")
#guard (twoBofursSBA.battlefield.filter (·.name == "Bofur, Reliable Guardian")).size == 2

def keptOlderBofur : Game :=
  keepFirstLegend twoBofursSBA

#guard (keptOlderBofur.battlefield.filter (·.name == "Bofur, Reliable Guardian")).size == 1
#guard keptOlderBofur.pending == .none
#guard !keptOlderBofur.legendChoicePending?
#guard keptOlderBofur.log.any (fun s => mentions s "keeps Bofur, Reliable Guardian")
#guard keptOlderBofur.log.any (fun s =>
  mentions s "is put into its owner's graveyard (legend rule, CR 704.5j)")
#guard (keptOlderBofur.player ⟨0⟩).graveyard.any (fun id =>
  (keptOlderBofur.object! id).name == "Bofur, Reliable Guardian")
#guard keptOlderBofur.hasPriority ⟨0⟩

/-- Each player may control a copy of the same legend. -/
def eachControlsBofur : Game :=
  addPermanent (addPermanent started bofurReliableGuardian ⟨0⟩ ⟨0⟩)
    bofurReliableGuardian ⟨1⟩ ⟨1⟩

#guard (eachControlsBofur.checkSBA).pending == .none
#guard (eachControlsBofur.checkSBA.battlefield.filter
  (·.name == "Bofur, Reliable Guardian")).size == 2

/-- Different legendary names do not conflict. -/
def twoDifferentLegends : Game :=
  addPermanent (addPermanent started bofurReliableGuardian ⟨0⟩ ⟨0⟩)
    landrovalHorizonWitness ⟨0⟩ ⟨0⟩

#guard (twoDifferentLegends.checkSBA).pending == .none
#guard (twoDifferentLegends.checkSBA.battlefield.filter twoDifferentLegends.checkSBA.isLegendary).size == 2

/-- Three copies: keep one, two go to the graveyard. -/
def threeBofursSBA : Game :=
  (addPermanent twoBofurs bofurReliableGuardian ⟨0⟩ ⟨0⟩).checkSBA

def keptOneOfThree : Game :=
  match threeBofursSBA.pending with
  | .chooseLegend p _ ids => mustApply threeBofursSBA p (.keepLegend ids[1]!)
  | _ => panic! "expected a legend-rule choice"

#guard (keptOneOfThree.battlefield.filter (·.name == "Bofur, Reliable Guardian")).size == 1
#guard ((keptOneOfThree.player ⟨0⟩).graveyard.filter (fun id =>
  (keptOneOfThree.object! id).name == "Bofur, Reliable Guardian")).size == 2

/-- Indestructible does not save a legend from CR 704.5j. -/
def legendaryIndestructible : CardDef :=
  legendaryCreature "Unyielding Legend" ManaCost.empty #[] 2 2
    (keywords := #[Keyword.indestructible])

def twoIndestructibleLegends : Game :=
  let g :=
    addPermanent (addPermanent started legendaryIndestructible ⟨0⟩ ⟨0⟩)
      legendaryIndestructible ⟨0⟩ ⟨0⟩
  keepFirstLegend (g.checkSBA)

#guard (twoIndestructibleLegends.battlefield.filter
  (·.name == "Unyielding Legend")).size == 1
#guard KeywordAbility.hasIndestructible (namedPermanent twoIndestructibleLegends "Unyielding Legend").printed.keywords
#guard ((twoIndestructibleLegends.player ⟨0⟩).graveyard.filter (fun id =>
  (twoIndestructibleLegends.object! id).name == "Unyielding Legend")).size == 1

/-- The rest go to their owners' graveyards, not the controller's. -/
def nissaControlsTwoBofurs : Game :=
  addPermanent (addPermanent started bofurReliableGuardian ⟨0⟩ ⟨1⟩)
    bofurReliableGuardian ⟨1⟩ ⟨1⟩

def nissaKeepsOwnBofur : Game :=
  let g := nissaControlsTwoBofurs.checkSBA
  match g.pending with
  | .chooseLegend p _ ids => mustApply g p (.keepLegend ids[1]!)
  | _ => panic! "expected a legend-rule choice"

#guard nissaControlsTwoBofurs.checkSBA.actor == some ⟨1⟩
#guard (nissaKeepsOwnBofur.player ⟨0⟩).graveyard.any (fun id =>
  (nissaKeepsOwnBofur.object! id).name == "Bofur, Reliable Guardian")
#guard (nissaKeepsOwnBofur.battlefield.filter (·.name == "Bofur, Reliable Guardian")).size == 1
#guard (namedPermanent nissaKeepsOwnBofur "Bofur, Reliable Guardian").owner == ⟨1⟩

/-- Two legend pairs: after the first choice, the second pair is prompted. -/
def twoLegendPairs : Game :=
  addPermanent (addPermanent twoBofurs landrovalHorizonWitness ⟨0⟩ ⟨0⟩)
    landrovalHorizonWitness ⟨0⟩ ⟨0⟩

def afterFirstLegendPair : Game :=
  let g := twoLegendPairs.checkSBA
  match g.pending with
  | .chooseLegend p name ids =>
    if name == "Bofur, Reliable Guardian" then
      mustApply g p (.keepLegend ids[0]!)
    else panic! s!"expected Bofur first, got {name}"
  | _ => panic! "expected a legend-rule choice"

#guard
  match afterFirstLegendPair.pending with
  | .chooseLegend _ name ids =>
    name == "Landroval, Horizon Witness" && ids.size == 2
  | _ => false

-- The opponent cannot make the legend-rule choice.
#guard
  match twoBofursSBA.pending with
  | .chooseLegend _ _ ids =>
    match twoBofursSBA.apply ⟨1⟩ (.keepLegend ids[0]!) with
    | .error msg => mentions msg "Only Chandra"
    | .ok _ => false
  | _ => false

/-- The heuristic keeps the newest copy. -/
def agentKeptLegend : Game :=
  match Agent.step twoBofursSBA with
  | .ok g => g
  | .error e => panic! e

#guard (agentKeptLegend.battlefield.filter (·.name == "Bofur, Reliable Guardian")).size == 1
#guard agentKeptLegend.pending == .none
#guard
  match twoBofursSBA.pending with
  | .chooseLegend _ _ ids =>
    if h : 0 < ids.size then
      (namedPermanent agentKeptLegend "Bofur, Reliable Guardian").id ==
        twoBofursSBA.defaultLegendToKeep ids h
    else false
  | _ => false

/-- An Aura on the discarded legend is put into the graveyard (CR 704.5m). -/
def twoBofursWithAura : Game :=
  let host := (twoBofurs.battlefield.filter
    (·.name == "Bofur, Reliable Guardian"))[0]!
  addAttachedAura twoBofurs giftOfStrands host ⟨0⟩ ⟨0⟩

def afterLegendKillsEnchanted : Game :=
  let g := twoBofursWithAura.checkSBA
  match g.pending with
  | .chooseLegend p _ ids => mustApply g p (.keepLegend ids[1]!)
  | _ => panic! "expected a legend-rule choice"

#guard !(afterLegendKillsEnchanted.battlefield.any (fun o => o.name == "Gift of Strands"))
#guard afterLegendKillsEnchanted.log.any (fun s => mentions s "704.5m")
#guard (afterLegendKillsEnchanted.player ⟨0⟩).graveyard.any (fun id =>
  (afterLegendKillsEnchanted.object! id).name == "Gift of Strands")

-- CR 704.3: a 0-toughness creature dies in the same check, then the legend
-- rule still pauses; no player has priority until the choice is made.
def zeroAndTwoBofursSBA : Game :=
  (addPermanent twoBofurs zeroZero ⟨0⟩ ⟨0⟩).checkSBA

#guard !(zeroAndTwoBofursSBA.battlefield.any (·.name == "Zero/Zero"))
#guard
  match zeroAndTwoBofursSBA.pending with
  | .chooseLegend _ name ids =>
    name == "Bofur, Reliable Guardian" && ids.size == 2
  | _ => false
#guard !zeroAndTwoBofursSBA.hasPriority ⟨0⟩
#guard zeroAndTwoBofursSBA.actor == some ⟨0⟩

/-- Legendary creature with a dies trigger, for the CR 704.3 wait. -/
def legendaryFireleaper : CardDef :=
  legendaryCreature "Legendary Fireleaper" ManaCost.empty #[.goblin] 2 1
    (triggeredAbilities := #[.onDiesDealDamageEqualToPowerToOppCreature])

def twoFireleapersSBA : Game :=
  let g := addPermanent started legendaryFireleaper ⟨0⟩ ⟨0⟩
  let g := addPermanent g legendaryFireleaper ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨1⟩ ⟨1⟩
  g.checkSBA

-- CR 704.3: the dies trigger waits until the legend-rule SBA is finished.
#guard twoFireleapersSBA.waitingTriggers.isEmpty
#guard twoFireleapersSBA.stack.isEmpty
#guard twoFireleapersSBA.legendChoicePending?
#guard !twoFireleapersSBA.hasPriority ⟨0⟩
#guard (twoFireleapersSBA.receivePriority ⟨0⟩).legendChoicePending?
#guard (twoFireleapersSBA.receivePriority ⟨0⟩).stack.isEmpty

def afterKeepFireleaper : Game :=
  keepFirstLegend twoFireleapersSBA

#guard afterKeepFireleaper.waitingTriggers.isEmpty
#guard afterKeepFireleaper.pending == .chooseTargets ⟨0⟩
#guard afterKeepFireleaper.stack.any (fun e =>
  (afterKeepFireleaper.object! e.objectId).triggeredAbility ==
    some .onDiesDealDamageEqualToPowerToOppCreature)
#guard !afterKeepFireleaper.hasPriority ⟨0⟩
#guard afterKeepFireleaper.actor == some ⟨0⟩

/-- A 0/0 creature survives while Gift of Strands is attached. -/
def zeroEnchanted : Game :=
  let g := addPermanent started zeroZero ⟨0⟩ ⟨0⟩
  addAttachedAura g giftOfStrands (namedPermanent g "Zero/Zero") ⟨0⟩ ⟨0⟩

#guard zeroEnchanted.power (namedPermanent zeroEnchanted "Zero/Zero") == 3
#guard zeroEnchanted.toughness (namedPermanent zeroEnchanted "Zero/Zero") == 3
#guard (zeroEnchanted.checkSBA).battlefield.any (fun o => o.name == "Zero/Zero")

/-- Combat uses the enchanted power. -/
def afterEnchantedCombat : Game :=
  let g := addPermanent started grizzlyBears ⟨0⟩ ⟨0⟩
  let g := addAttachedAura g giftOfStrands (namedPermanent g "Grizzly Bears") ⟨0⟩ ⟨0⟩
  let g := passBoth (skipTo g .beginningOfCombat 80)
  let g := mustApply g ⟨0⟩ (.declareAttackers #[(namedPermanent g "Grizzly Bears").id])
  let g := passBoth g
  let g := mustApply g ⟨1⟩ (.declareBlockers #[])
  passBoth g

#guard afterEnchantedCombat.log.any (fun s =>
  mentions s "Grizzly Bears deals 5 combat damage to Nissa")
#guard (afterEnchantedCombat.player ⟨1⟩).life == 15

/-- Flash lets Gift of Strands be cast when it is not a main phase. -/
def flashWindow : Game :=
  let g := applyIdle (passBoth (skipTo afterDraw .end 80))
  let g := addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩
  withGreenMana (addToHand g giftOfStrands ⟨0⟩) ⟨0⟩

#guard flashWindow.hasPriority ⟨0⟩
#guard !flashWindow.asSorcery? ⟨0⟩
#guard flashWindow.canCast ⟨0⟩ (handCardNamed flashWindow ⟨0⟩ "Gift of Strands")
#guard
  let g := addToHand flashWindow grayOgre ⟨0⟩
  !g.canCast ⟨0⟩ (handCardNamed g ⟨0⟩ "Gray Ogre")

def paidFlashGift : Game :=
  let g := proposeTargeted flashWindow ⟨0⟩
    (handCardNamed flashWindow ⟨0⟩ "Gift of Strands").id
    (Target.permanent (namedPermanent flashWindow "Grizzly Bears").id)
  mustApply g ⟨0⟩ .pay

def flashGiftEntered : Game := passBoth paidFlashGift

#guard flashGiftEntered.step == .upkeep
#guard flashGiftEntered.activePlayer == ⟨1⟩
#guard flashGiftEntered.power (namedPermanent flashGiftEntered "Grizzly Bears") == 5

/-- You may enchant an opponent's creature. -/
def giftOnNissa : Game :=
  let g := addPermanent afterDraw grizzlyBears ⟨1⟩ ⟨1⟩
  let g := withGreenMana (addToHand g giftOfStrands ⟨0⟩) ⟨0⟩
  let g := proposeTargeted g ⟨0⟩
    (handCardNamed g ⟨0⟩ "Gift of Strands").id
    (Target.permanent (namedPermanent g "Grizzly Bears").id)
  let g := mustApply g ⟨0⟩ .pay
  keepScry (passBoth (passBoth g))

#guard giftOnNissa.power (namedPermanent giftOnNissa "Grizzly Bears") == 5
#guard (namedPermanent giftOnNissa "Grizzly Bears").controller == some ⟨1⟩
#guard (namedPermanent giftOnNissa "Gift of Strands").controller == some ⟨0⟩

/-- The agent casts Gift of Strands on its own creature when that is the
playable spell. -/
def agentGiftOnly : Game :=
  let g := addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩
  let g := clearHandPlayedLand g ⟨0⟩
  withGreenMana (addToHand g giftOfStrands ⟨0⟩) ⟨0⟩

#guard
  match Agent.choose agentGiftOnly ⟨0⟩ with
  | some (.cast id) => (agentGiftOnly.object! id).name == "Gift of Strands"
  | _ => false

#guard
  let g := mustApply agentGiftOnly ⟨0⟩
    (.cast (handCardNamed agentGiftOnly ⟨0⟩ "Gift of Strands").id)
  match Agent.choose g ⟨0⟩ with
  | some (.target (Target.permanent tid)) => (g.object! tid).name == "Grizzly Bears"
  | _ => false

/-- Scrying 2 with one card looks at that card; an empty library still scries. -/
def scryOneCard : Game :=
  let g := giftEntered.stack.foldl (fun g e => g.change (.removeStackEntry e.objectId))
    (giftEntered.change (.pending .none))
  let lib := (g.player ⟨0⟩).library
  let g := retainLibrary g ⟨0⟩ (lib.extract (lib.size - 1) lib.size)
  g.beginScry ⟨0⟩ 2

#guard
  match scryOneCard.pending with
  | .scry ⟨0⟩ 1 2 => true
  | _ => false

def scryEmpty : Game :=
  let g := giftEntered.stack.foldl (fun g e => g.change (.removeStackEntry e.objectId))
    (giftEntered.change (.pending .none))
  let g := emptyLibrary g ⟨0⟩
  g.beginScry ⟨0⟩ 2

#guard scryEmpty.pending == .none
#guard scryEmpty.log.any (fun s => mentions s "no cards to look at")

/-- Galadhrim Guide in hand with enough mana to cast it (CR 601.2). -/
def guideSetup : Game :=
  withGreenMana (addToHand afterDraw galadhrimGuide ⟨0⟩) ⟨0⟩

#guard guideSetup.canCast ⟨0⟩ (handCardNamed guideSetup ⟨0⟩ "Galadhrim Guide")
#guard guideSetup.asSorcery? ⟨0⟩
#guard !KeywordAbility.hasFlash galadhrimGuide.keywords
#guard galadhrimGuide.hasSorcerySpeed

-- A creature without flash cannot be cast when it is not a main phase.
#guard
  let g := applyIdle (passBoth (skipTo afterDraw .end 80))
  let g := withGreenMana (addToHand g galadhrimGuide ⟨0⟩) ⟨0⟩
  !g.asSorcery? ⟨0⟩ && !g.canCast ⟨0⟩ (handCardNamed g ⟨0⟩ "Galadhrim Guide")

def proposedGuide : Game :=
  mustApply guideSetup ⟨0⟩ (.cast (handCardNamed guideSetup ⟨0⟩ "Galadhrim Guide").id)

#guard proposedGuide.pending == .activateManaAbilities ⟨0⟩
#guard proposedGuide.log.any (fun s => mentions s "begins casting Galadhrim Guide")

def paidGuide : Game := mustApply proposedGuide ⟨0⟩ .pay

#guard paidGuide.stack.size == 1
#guard paidGuide.hasPriority ⟨0⟩
#guard paidGuide.log.any (fun s => mentions s "casts Galadhrim Guide")

/-- The creature enters; scry waits on the stack (CR 603.6a). -/
def guideEntered : Game := passBoth paidGuide

#guard (namedPermanent guideEntered "Galadhrim Guide").printed.power == some (.fixed 3)
#guard guideEntered.power (namedPermanent guideEntered "Galadhrim Guide") == 3
#guard guideEntered.toughness (namedPermanent guideEntered "Galadhrim Guide") == 4
#guard guideEntered.stack.size == 1
#guard (guideEntered.object! guideEntered.stack.back!.objectId).triggeredAbility ==
  some (.onEnterScry 2)
#guard (guideEntered.object! guideEntered.stack.back!.objectId).sourceId ==
  some (namedPermanent guideEntered "Galadhrim Guide").id
#guard guideEntered.log.any (fun s => mentions s "enters the battlefield")
#guard guideEntered.log.any (fun s => mentions s "enters trigger is put on the stack")

def guideScrying : Game := passBoth guideEntered

#guard
  match guideScrying.pending with
  | .scry ⟨0⟩ 2 _ => true
  | _ => false
#guard guideScrying.actor == some ⟨0⟩
#guard !guideScrying.hasPriority ⟨0⟩
#guard guideScrying.log.any (fun s => mentions s "scries 2")
#guard guideScrying.stack.size == 1
#guard guideScrying.battlefield.any (fun o => o.name == "Galadhrim Guide")

def guideScried : Game := keepScry guideScrying

#guard guideScried.pending == .none
#guard guideScried.stack.isEmpty
#guard guideScried.hasPriority ⟨0⟩
#guard guideScried.battlefield.any (fun o => o.name == "Galadhrim Guide")

-- The agent keeps scried cards on top.
#guard
  match Agent.choose guideScrying ⟨0⟩ with
  | some (.scry top bottom) =>
    bottom.isEmpty && top == guideScrying.scryLookedIds ⟨0⟩ 2
  | _ => false

/-- Known library: Forest then Elves on top; scry 2 looks at both. -/
def guideKnownLib : Game :=
  addToLibraryTop (addToLibraryTop guideEntered forest ⟨0⟩) llanowarElves ⟨0⟩

def guideKnownScrying : Game := passBoth guideKnownLib

#guard
  let looked := guideKnownScrying.scryLookedIds ⟨0⟩ 2
  looked.size == 2 &&
    (guideKnownScrying.object! looked[0]!).name == "Forest" &&
    (guideKnownScrying.object! looked.back!).name == "Llanowar Elves"

/-- The trigger still scries if Galadhrim Guide has left the battlefield (CR 113.7a). -/
def guideLeftBeforeTrigger : Game :=
  let id := (namedPermanent guideEntered "Galadhrim Guide").id
  let (g, _) := guideEntered.move id (.graveyard ⟨0⟩) none
  passBoth g

#guard
  match guideLeftBeforeTrigger.pending with
  | .scry ⟨0⟩ 2 _ => true
  | _ => false
#guard !(guideLeftBeforeTrigger.battlefield.any (fun o => o.name == "Galadhrim Guide"))
#guard (guideLeftBeforeTrigger.player ⟨0⟩).graveyard.any (fun id =>
  (guideLeftBeforeTrigger.object! id).name == "Galadhrim Guide")

/-- The agent casts Galadhrim Guide when that is the playable spell. -/
def agentGuideOnly : Game :=
  let g := clearHandPlayedLand afterDraw ⟨0⟩
  withGreenMana (addToHand g galadhrimGuide ⟨0⟩) ⟨0⟩

#guard
  match Agent.choose agentGuideOnly ⟨0⟩ with
  | some (.cast id) => (agentGuideOnly.object! id).name == "Galadhrim Guide"
  | _ => false

/-- Elvish Visionary in hand with enough mana to cast it (CR 601.2). -/
def visionarySetup : Game :=
  withGreenMana (addToHand afterDraw elvishVisionary ⟨0⟩) ⟨0⟩

#guard visionarySetup.canCast ⟨0⟩ (handCardNamed visionarySetup ⟨0⟩ "Elvish Visionary")
#guard visionarySetup.asSorcery? ⟨0⟩
#guard !KeywordAbility.hasFlash elvishVisionary.keywords
#guard elvishVisionary.hasSorcerySpeed

def proposedVisionary : Game :=
  mustApply visionarySetup ⟨0⟩ (.cast (handCardNamed visionarySetup ⟨0⟩ "Elvish Visionary").id)

#guard proposedVisionary.pending == .activateManaAbilities ⟨0⟩
#guard proposedVisionary.log.any (fun s => mentions s "begins casting Elvish Visionary")

def paidVisionary : Game := mustApply proposedVisionary ⟨0⟩ .pay

#guard paidVisionary.stack.size == 1
#guard paidVisionary.hasPriority ⟨0⟩
#guard paidVisionary.log.any (fun s => mentions s "casts Elvish Visionary")

/-- The creature enters; draw waits on the stack (CR 603.6a). -/
def visionaryEntered : Game := passBoth paidVisionary

#guard (namedPermanent visionaryEntered "Elvish Visionary").printed.power == some (.fixed 1)
#guard visionaryEntered.power (namedPermanent visionaryEntered "Elvish Visionary") == 1
#guard visionaryEntered.toughness (namedPermanent visionaryEntered "Elvish Visionary") == 1
#guard visionaryEntered.stack.size == 1
#guard (visionaryEntered.object! visionaryEntered.stack.back!.objectId).triggeredAbility ==
  some (.onEnterDraw 1)
#guard (visionaryEntered.object! visionaryEntered.stack.back!.objectId).sourceId ==
  some (namedPermanent visionaryEntered "Elvish Visionary").id
#guard visionaryEntered.log.any (fun s => mentions s "enters the battlefield")
#guard visionaryEntered.log.any (fun s => mentions s "enters trigger is put on the stack")

/-- Known library: Forest on top is drawn when the trigger resolves (CR 121). -/
def visionaryKnownLib : Game :=
  addToLibraryTop visionaryEntered forest ⟨0⟩

def visionaryDrew : Game := passBoth visionaryKnownLib

#guard visionaryDrew.pending == .none
#guard visionaryDrew.hasPriority ⟨0⟩
#guard visionaryDrew.stack.isEmpty
#guard visionaryDrew.battlefield.any (fun o => o.name == "Elvish Visionary")
#guard (visionaryDrew.player ⟨0⟩).hand.size == (visionaryKnownLib.player ⟨0⟩).hand.size + 1
#guard (visionaryDrew.handObjects ⟨0⟩).any (fun o => o.name == "Forest")
#guard visionaryDrew.log.any (fun s => mentions s "draws Forest")

-- Direct resolution of an enters-draw trigger draws that many cards (CR 121).
#guard
  let g := addToLibraryTop (addToLibraryTop afterDraw forest ⟨0⟩) llanowarElves ⟨0⟩
  let beforeHand := (g.player ⟨0⟩).hand.size
  let g := g.applyTriggeredAbility ⟨0⟩ (.onEnterDraw 2) none
  (g.player ⟨0⟩).hand.size == beforeHand + 2 &&
    g.log.any (fun s => mentions s "draws Llanowar Elves") &&
    g.log.any (fun s => mentions s "draws Forest")

/-- The trigger still draws if Elvish Visionary has left the battlefield (CR 113.7a). -/
def visionaryLeftBeforeTrigger : Game :=
  let id := (namedPermanent visionaryKnownLib "Elvish Visionary").id
  let (g, _) := visionaryKnownLib.move id (.graveyard ⟨0⟩) none
  passBoth g

#guard !(visionaryLeftBeforeTrigger.battlefield.any (fun o => o.name == "Elvish Visionary"))
#guard (visionaryLeftBeforeTrigger.player ⟨0⟩).graveyard.any (fun id =>
  (visionaryLeftBeforeTrigger.object! id).name == "Elvish Visionary")
#guard (visionaryLeftBeforeTrigger.handObjects ⟨0⟩).any (fun o => o.name == "Forest")
#guard visionaryLeftBeforeTrigger.log.any (fun s => mentions s "draws Forest")

/-- Drawing from an empty library is a state-based loss (CR 704.5b / 121.4). -/
def visionaryEmptyLib : Game :=
  let g := emptyLibrary visionaryEntered ⟨0⟩
  passBoth g

#guard visionaryEmptyLib.over
#guard visionaryEmptyLib.result == some (.won ⟨1⟩)
#guard (visionaryEmptyLib.player ⟨0⟩).lost
#guard visionaryEmptyLib.log.any (fun s => mentions s "tries to draw from an empty library")
#guard visionaryEmptyLib.log.any (fun s => mentions s "loses the game (drew from empty library)")
#guard visionaryEmptyLib.log.any (fun s => mentions s "Nissa wins the game")

/-- The agent casts Elvish Visionary when that is the playable spell. -/
def agentVisionaryOnly : Game :=
  let g := clearHandPlayedLand afterDraw ⟨0⟩
  withGreenMana (addToHand g elvishVisionary ⟨0⟩) ⟨0⟩

#guard
  match Agent.choose agentVisionaryOnly ⟨0⟩ with
  | some (.cast id) => (agentVisionaryOnly.object! id).name == "Elvish Visionary"
  | _ => false

/- Wood Elves: search for a Forest card, put it onto the battlefield, shuffle. -/

#guard isForestCard forest
#guard isBasicLandCard forest
#guard !isForestCard mountain
#guard isBasicLandCard mountain
#guard isLandTypeCard mountain .mountain
#guard isLandTypeCard swamp .swamp
#guard !isLandTypeCard mountain .swamp
#guard !isLandTypeCard swamp .mountain

/-- Nonbasic land with the Forest type; Wood Elves can find it (CR 305.7). -/
def tropicalIsland : CardDef :=
  land "Tropical Island" "" (subtypes := #[.forest, .island])

#guard isForestCard tropicalIsland
#guard !isBasicLandCard tropicalIsland
#guard !isForestCard roguesPassage

/-- Wood Elves in hand with enough mana to cast it (CR 601.2). -/
def woodElvesSetup : Game :=
  withGreenMana (addToHand afterDraw woodElves ⟨0⟩) ⟨0⟩

#guard woodElvesSetup.canCast ⟨0⟩ (handCardNamed woodElvesSetup ⟨0⟩ "Wood Elves")
#guard woodElvesSetup.asSorcery? ⟨0⟩
#guard !KeywordAbility.hasFlash woodElves.keywords
#guard woodElves.hasSorcerySpeed
#guard woodElves.power == some (.fixed 1)
#guard woodElves.toughness == some (.fixed 1)

def proposedWoodElves : Game :=
  mustApply woodElvesSetup ⟨0⟩ (.cast (handCardNamed woodElvesSetup ⟨0⟩ "Wood Elves").id)

#guard proposedWoodElves.pending == .activateManaAbilities ⟨0⟩
#guard proposedWoodElves.log.any (fun s => mentions s "begins casting Wood Elves")

def paidWoodElves : Game := mustApply proposedWoodElves ⟨0⟩ .pay

#guard paidWoodElves.stack.size == 1
#guard paidWoodElves.hasPriority ⟨0⟩
#guard paidWoodElves.log.any (fun s => mentions s "casts Wood Elves")

/-- The creature enters; the search waits on the stack (CR 603.6a). -/
def woodElvesEntered : Game := passBoth paidWoodElves

#guard (namedPermanent woodElvesEntered "Wood Elves").printed.power == some (.fixed 1)
#guard woodElvesEntered.power (namedPermanent woodElvesEntered "Wood Elves") == 1
#guard woodElvesEntered.toughness (namedPermanent woodElvesEntered "Wood Elves") == 1
#guard woodElvesEntered.stack.size == 1
#guard (woodElvesEntered.object! woodElvesEntered.stack.back!.objectId).triggeredAbility ==
  some .onEnterSearchForest
#guard (woodElvesEntered.object! woodElvesEntered.stack.back!.objectId).sourceId ==
  some (namedPermanent woodElvesEntered "Wood Elves").id
#guard woodElvesEntered.log.any (fun s => mentions s "enters the battlefield")
#guard woodElvesEntered.log.any (fun s => mentions s "enters trigger is put on the stack")

/-- Mountain on top, Forest below: search finds the Forest (CR 701.23). -/
def woodElvesKnownLib : Game :=
  addToLibraryTop (addToLibraryTop woodElvesEntered forest ⟨0⟩) mountain ⟨0⟩

def woodElvesResolved : Game := applyIdle (passBoth woodElvesKnownLib)

#guard woodElvesResolved.pending == .none
#guard woodElvesResolved.hasPriority ⟨0⟩
#guard woodElvesResolved.stack.isEmpty
#guard woodElvesResolved.battlefield.any (fun o => o.name == "Wood Elves")
#guard woodElvesResolved.battlefield.any (fun o => o.name == "Forest")
#guard !(namedPermanent woodElvesResolved "Forest").status.tapped
#guard !woodElvesResolved.hasSummoningSickness (namedPermanent woodElvesResolved "Forest")
#guard woodElvesResolved.loggedLandsPlayed ⟨0⟩ ==
  woodElvesKnownLib.loggedLandsPlayed ⟨0⟩
#guard woodElvesResolved.log.any (fun s =>
  mentions s "puts Forest onto the battlefield" && !mentions s "tapped")
#guard woodElvesResolved.log.any (fun s => mentions s "shuffles their library")

-- A Mountain on top is not chosen; the Forest type is required (CR 305.7).
#guard !(woodElvesResolved.battlefield.any (fun o =>
  o.name == "Mountain" &&
    !(woodElvesKnownLib.battlefield.any (fun p => p.id == o.id))))

-- The fetched Forest can tap for {G} immediately.
#guard
  match woodElvesResolved.tapForMana ⟨0⟩
      (namedPermanent woodElvesResolved "Forest").id (.colored .green) with
  | .ok g =>
    (g.player ⟨0⟩).manaPool.green ==
      (woodElvesResolved.player ⟨0⟩).manaPool.green + 1 &&
      (namedPermanent g "Forest").status.tapped
  | .error _ => false

-- Direct resolution of an enters-search trigger puts a Forest onto the battlefield.
#guard
  let g := addToLibraryTop afterDraw forest ⟨0⟩
  let beforeLands := g.loggedLandsPlayed ⟨0⟩
  let g := applyIdle (g.applyTriggeredAbility ⟨0⟩ .onEnterSearchForest none)
  g.battlefield.any (fun o => o.name == "Forest" && !o.status.tapped) &&
    g.loggedLandsPlayed ⟨0⟩ == beforeLands &&
    g.log.any (fun s => mentions s "puts Forest onto the battlefield") &&
    g.log.any (fun s => mentions s "shuffles their library")

/-- The trigger still searches if Wood Elves has left the battlefield (CR 113.7a). -/
def woodElvesLeftBeforeTrigger : Game :=
  let id := (namedPermanent woodElvesKnownLib "Wood Elves").id
  let (g, _) := woodElvesKnownLib.move id (.graveyard ⟨0⟩) none
  applyIdle (passBoth g)

#guard !(woodElvesLeftBeforeTrigger.battlefield.any (fun o => o.name == "Wood Elves"))
#guard (woodElvesLeftBeforeTrigger.player ⟨0⟩).graveyard.any (fun id =>
  (woodElvesLeftBeforeTrigger.object! id).name == "Wood Elves")
#guard woodElvesLeftBeforeTrigger.battlefield.any (fun o => o.name == "Forest")
#guard woodElvesLeftBeforeTrigger.log.any (fun s => mentions s "puts Forest onto the battlefield")

/-- No Forest in the library: pauses to look at the entire library (CR 701.23a),
then declining finds nothing and still shuffles. -/
def woodElvesNoForestPending : Game := passBoth woodElvesEntered
def woodElvesNoForest : Game := applyIdle woodElvesNoForestPending

#guard match woodElvesNoForestPending.pending with
  | .resolutionChoice _ (.chooseObjects { candidates := eligible, action := .finishSearch .., .. }) => eligible.isEmpty
  | _ => false
#guard woodElvesNoForest.stack.isEmpty
#guard !(woodElvesNoForest.battlefield.any (fun o => o.name == "Forest"))
#guard woodElvesNoForest.log.any (fun s => mentions s "finds no Forest card")
#guard woodElvesNoForest.log.any (fun s => mentions s "shuffles their library")

/-- A nonbasic Forest card is a legal find (CR 305.7). -/
def woodElvesNonbasic : Game :=
  let g := addToLibraryTop woodElvesEntered tropicalIsland ⟨0⟩
  applyIdle (passBoth g)

#guard woodElvesNonbasic.battlefield.any (fun o => o.name == "Tropical Island")
#guard !(namedPermanent woodElvesNonbasic "Tropical Island").status.tapped
#guard woodElvesNonbasic.log.any (fun s =>
  mentions s "puts Tropical Island onto the battlefield")

/-- Landfall triggers when the fetched Forest enters (CR 603.6a). -/
def woodElvesLandfallPending : Game :=
  let g := addPermanent woodElvesKnownLib beornsHospitality ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩
  applyIdle (passBoth g)

#guard woodElvesLandfallPending.pending == .chooseTargets ⟨0⟩
#guard woodElvesLandfallPending.battlefield.any (fun o => o.name == "Forest")
#guard (woodElvesLandfallPending.object! woodElvesLandfallPending.stack.back!.objectId).triggeredAbility ==
  some .onLandYouControlEntersPlusOnePlusOne
#guard woodElvesLandfallPending.log.any (fun s => mentions s "landfall trigger is put on the stack")

/-- The agent casts Wood Elves when that is the playable spell. -/
def agentWoodElvesOnly : Game :=
  let g := clearHandPlayedLand afterDraw ⟨0⟩
  withGreenMana (addToHand g woodElves ⟨0⟩) ⟨0⟩

#guard
  match Agent.choose agentWoodElvesOnly ⟨0⟩ with
  | some (.cast id) => (agentWoodElvesOnly.object! id).name == "Wood Elves"
  | _ => false

end Mtg.Engine.Tests
end

/-! ## Consolidated from `EffectsA.lean` -/

section
/-!
# Tokens, sequenced resolution effects, and Sagas.
-/

namespace Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests.Idle

/-- Dual lands enter tapped when played (CR 110.5b exception). -/
def hallsInHand : Game :=
  addToHand started elvenkingsHalls ⟨0⟩

def hallsReady : Game := skipTo hallsInHand .precombatMain 40

def hallsPlayed : Game :=
  mustApply hallsReady ⟨0⟩ (.playLand (handCardNamed hallsReady ⟨0⟩ "Elvenking's Halls").id)

#guard (namedPermanent hallsPlayed "Elvenking's Halls").status.tapped
#guard (namedPermanent hallsPlayed "Elvenking's Halls").printed.manaAbilities ==
  #[.colored .green, .colored .blue]

#guard match instructorEntered.pending with
  | .resolutionChoice ⟨0⟩ (.chooseObjects { action := .discardChain _ true .., .. }) => true
  | _ => false
#guard (instructorEntered.player ⟨0⟩).hand.size == (started.player ⟨0⟩).hand.size + 2

#guard instructorRecruited.pending == .none
#guard instructorRecruited.battlefield.any (fun o =>
  o.name == "Human Soldier" && o.printed.isToken)

/-- Ferocious on The Chief Warg fires when you attack with a 4-power creature. -/
def chiefAndBaloth : Game :=
  addPermanent (addPermanent started theChiefWarg ⟨0⟩ ⟨0⟩) rumblingBaloth ⟨0⟩ ⟨0⟩

#guard chiefAndBaloth.triggerConditionHolds ⟨0⟩ .onYouAttackFerociousDrawLoseLife

def chiefReady : Game :=
  passBoth (skipTo chiefAndBaloth .beginningOfCombat 80)

def chiefAttackDeclared : Game :=
  mustApply chiefReady ⟨0⟩ (.declareAttackers #[(namedPermanent chiefReady "Rumbling Baloth").id])

#guard chiefAttackDeclared.stack.any (fun e =>
  (chiefAttackDeclared.object! e.objectId).triggeredAbility ==
    some .onYouAttackFerociousDrawLoseLife)

def chiefAttackResolved : Game := passBoth chiefAttackDeclared

#guard (chiefAttackResolved.player ⟨0⟩).life == 19
#guard (chiefAttackResolved.player ⟨0⟩).hand.size ==
  (chiefAttackDeclared.player ⟨0⟩).hand.size + 1

/-- Dori creates an untapped Treasure; Long-Bodied Grey Dog creates a tapped one. -/
def doriTreasure : Game :=
  (addPermanent started doriBearerOfFriends ⟨0⟩ ⟨0⟩).applyTriggeredAbility
    ⟨0⟩ (.onEnterCreateTokens .treasure 1) none

#guard doriTreasure.battlefield.any (fun o =>
  o.name == "Treasure" && o.printed.isToken && !o.status.tapped)

def dogTreasure : Game :=
  (addPermanent started longBodiedGreyDog ⟨0⟩ ⟨0⟩).applyTriggeredAbility
    ⟨0⟩ (.onEnterCreateTokens .treasure 1 true) none

#guard dogTreasure.battlefield.any (fun o =>
  o.name == "Treasure" && o.printed.isToken && o.status.tapped)

/-- Tokens cannot block Duskwatch Hunter. -/
def hunterVsToken : Game :=
  let g := addPermanent started duskwatchHunter ⟨0⟩ ⟨0⟩
  let (g, _) := g.createToken ⟨1⟩ Catalog.humanSoldierToken
  let o := namedPermanent g "Duskwatch Hunter"
  g.markAttacking o.id

#guard
  !hunterVsToken.canBlock (namedPermanent hunterVsToken "Human Soldier")
    (namedPermanent hunterVsToken "Duskwatch Hunter")

/-- Amass Goblins creates a 0/0 Goblin Army and puts +1/+1 counters on it. -/
def flunkiesAmass : Game :=
  (addPermanent started goblinTownFlunkies ⟨0⟩ ⟨0⟩).applyTriggeredAbility
    ⟨0⟩ (.onEnterAmassGoblins 1) none

#guard
  let army := namedPermanent flunkiesAmass "Goblin Army"
  army.printed.isToken && flunkiesAmass.hasSubtype army .goblin &&
    flunkiesAmass.hasSubtype army .army &&
    army.status.plusOnePlusOne == 1

/-- A second amass puts counters on the existing Army. -/
def secondAmass : Game :=
  flunkiesAmass.applyTriggeredAbility ⟨0⟩ (.onEnterAmassGoblins 1) none

#guard
  (secondAmass.battlefield.filter (fun o => o.name == "Goblin Army")).size == 1 &&
    (namedPermanent secondAmass "Goblin Army").status.plusOnePlusOne == 2

/-- Gigantic Big Bear cannot be countered. -/
def giganticBigBearUncounterable : Game :=
  let g := addToHand (skipTo started .precombatMain 40) giganticBigBear ⟨0⟩
  let g := mustApply g ⟨0⟩ (.cast (handCardNamed g ⟨0⟩ "Gigantic Big Bear").id)
  g.counterStackSpell g.stack.back!.objectId

#guard
  (giganticBigBearUncounterable.object!
    giganticBigBearUncounterable.stack.back!.objectId).name ==
    "Gigantic Big Bear" &&
    giganticBigBearUncounterable.log.any (fun s => mentions s "can't be countered")

/-- Rage into the Valley draws, loses life, and amasses Goblins. -/
def rageAmass : Game :=
  started.applyEffect ⟨0⟩ (Effect.drawLoseLifeThenAmass 2) #[]

#guard
  (rageAmass.player ⟨0⟩).life == 19 &&
    (namedPermanent rageAmass "Goblin Army").status.plusOnePlusOne == 2

/-- `Instruction.seq` applies each step in order. -/
def sequenceDrawThenGain : Game :=
  started.applyEffect ⟨0⟩ {
    body := .seq #[Instruction.drawFixed 1, Instruction.gainLifeFixed 3] } #[]

#guard
  (sequenceDrawThenGain.player ⟨0⟩).hand.size ==
      (started.player ⟨0⟩).hand.size + 1 &&
    (sequenceDrawThenGain.player ⟨0⟩).life ==
      (started.player ⟨0⟩).life + 3

/-- Draw, then bottom a card when you control no legendary creature. -/
def riderBottoms : Game :=
  started.applyTriggeredAbility ⟨0⟩ .onEnterDrawThenBottomIfNoLegendary none

#guard
  (riderBottoms.player ⟨0⟩).hand.size == (started.player ⟨0⟩).hand.size + 1 &&
    riderBottoms.pending == .putOnBottom ⟨0⟩ 1 &&
    riderBottoms.log.any (fun s => mentions s "on the bottom of their library")

/-- A legendary creature you already control skips the bottom step. -/
def riderKeepsWithLegend : Game :=
  (addPermanent started
      (legendaryCreature "Unyielding Legend" ManaCost.empty #[] 2 2) ⟨0⟩ ⟨0⟩).applyTriggeredAbility
    ⟨0⟩ .onEnterDrawThenBottomIfNoLegendary none

#guard
  (riderKeepsWithLegend.player ⟨0⟩).hand.size == (started.player ⟨0⟩).hand.size + 1 &&
    riderKeepsWithLegend.pending == .none &&
    !(riderKeepsWithLegend.log.any (fun s => mentions s "on the bottom of their library"))

#guard errandRiderOfGondor.triggeredAbilities == #[.onEnterDrawThenBottomIfNoLegendary]

/-- The last hope counter draws, then Dawn is sacrificed and you gain 4 life. -/
def dawnLastHope : Game :=
  let g := addPermanent started dawnOfANewAge ⟨0⟩ ⟨0⟩
  let dawn := namedPermanent g "Dawn of a New Age"
  let g := g.recordPutCounters dawn.id .hope 1
  g.applyTriggeredAbility ⟨0⟩ .onYourEndStepRemoveHopeDrawSac (some dawn.id)

#guard
  (dawnLastHope.player ⟨0⟩).hand.size == (started.player ⟨0⟩).hand.size + 1 &&
    (dawnLastHope.player ⟨0⟩).life == (started.player ⟨0⟩).life + 4 &&
    !(dawnLastHope.battlefield.any (fun o => o.name == "Dawn of a New Age")) &&
    dawnLastHope.pending == .none &&
    dawnLastHope.topInterp?.isNone &&
    dawnLastHope.log.any (fun s => mentions s "is sacrificed")

/-- Hope counters still on Dawn: draw, and it stays. -/
def dawnKeepsHope : Game :=
  let g := addPermanent started dawnOfANewAge ⟨0⟩ ⟨0⟩
  let dawn := namedPermanent g "Dawn of a New Age"
  let g := g.recordPutCounters dawn.id .hope 2
  g.applyTriggeredAbility ⟨0⟩ .onYourEndStepRemoveHopeDrawSac (some dawn.id)

#guard
  (dawnKeepsHope.player ⟨0⟩).hand.size == (started.player ⟨0⟩).hand.size + 1 &&
    (dawnKeepsHope.player ⟨0⟩).life == (started.player ⟨0⟩).life &&
    (namedPermanent dawnKeepsHope "Dawn of a New Age").status.hope == 1 &&
    dawnKeepsHope.pending == .none &&
    dawnKeepsHope.topInterp?.isNone &&
    !(dawnKeepsHope.log.any (fun s => mentions s "is sacrificed"))

/-- No hope counter to remove: no draw. The sacrifice step still sees none
and gains 4 life. -/
def dawnNoHope : Game :=
  let g := addPermanent started dawnOfANewAge ⟨0⟩ ⟨0⟩
  let dawn := namedPermanent g "Dawn of a New Age"
  g.applyTriggeredAbility ⟨0⟩ .onYourEndStepRemoveHopeDrawSac (some dawn.id)

#guard
  (dawnNoHope.player ⟨0⟩).hand.size == (started.player ⟨0⟩).hand.size &&
    (dawnNoHope.player ⟨0⟩).life == (started.player ⟨0⟩).life + 4 &&
    !(dawnNoHope.battlefield.any (fun o => o.name == "Dawn of a New Age")) &&
    dawnNoHope.pending == .none &&
    dawnNoHope.topInterp?.isNone &&
    dawnNoHope.log.any (fun s => mentions s "is sacrificed")

#guard dawnOfANewAge.triggeredAbilities == #[.onYourEndStepRemoveHopeDrawSac]

/-- Tapping Humans is a choice. The draw waits until that choice finishes. -/
def garrisonAsks : Game :=
  let g := addPermanent started minasTirithGarrison ⟨0⟩ ⟨0⟩
  g.applyTriggeredAbility ⟨0⟩ .onAttackTapHumansDraw
    (some (namedPermanent g "Minas Tirith Garrison").id)

#guard
  (match garrisonAsks.pending with | .resolutionChoice ⟨0⟩ (.chooseObjects ..) => true | _ => false) &&
    (garrisonAsks.player ⟨0⟩).hand.size == (started.player ⟨0⟩).hand.size &&
    !(namedPermanent garrisonAsks "Minas Tirith Garrison").status.tapped &&
    garrisonAsks.topInterp?.isSome

/-- The Garrison may tap itself, then draw one card, before anyone gets priority. -/
def garrisonTapsItself : Game :=
  mustApply garrisonAsks ⟨0⟩
    (.choosePermanents #[(namedPermanent garrisonAsks "Minas Tirith Garrison").id])

#guard
  (namedPermanent garrisonTapsItself "Minas Tirith Garrison").status.tapped &&
    (garrisonTapsItself.player ⟨0⟩).hand.size == (started.player ⟨0⟩).hand.size + 1 &&
    garrisonTapsItself.pending == .none &&
    garrisonTapsItself.topInterp?.isNone

/-- Declining taps nothing and draws nothing. -/
def garrisonDeclines : Game :=
  mustApply garrisonAsks ⟨0⟩ .decline

#guard
  !(namedPermanent garrisonDeclines "Minas Tirith Garrison").status.tapped &&
    (garrisonDeclines.player ⟨0⟩).hand.size == (started.player ⟨0⟩).hand.size &&
    garrisonDeclines.pending == .none &&
    garrisonDeclines.log.any (fun s => mentions s "taps no Humans")

/-- Each tapped Human draws one card. A non-Human cannot be chosen. -/
def garrisonTwoHumans : Game :=
  let folk := creature "Townsfolk" (ManaCost.ofGeneric 1) #[.human] 1 1
  let g := addPermanent (addPermanent started minasTirithGarrison ⟨0⟩ ⟨0⟩) folk ⟨0⟩ ⟨0⟩
  let g := g.applyTriggeredAbility ⟨0⟩ .onAttackTapHumansDraw
    (some (namedPermanent g "Minas Tirith Garrison").id)
  mustApply g ⟨0⟩ (.choosePermanents #[
    (namedPermanent g "Minas Tirith Garrison").id,
    (namedPermanent g "Townsfolk").id])

#guard
  (namedPermanent garrisonTwoHumans "Minas Tirith Garrison").status.tapped &&
    (namedPermanent garrisonTwoHumans "Townsfolk").status.tapped &&
    (garrisonTwoHumans.player ⟨0⟩).hand.size == (started.player ⟨0⟩).hand.size + 2 &&
    garrisonTwoHumans.pending == .none

def garrisonRejectsBear : Bool :=
  let g := addPermanent garrisonAsks grizzlyBears ⟨0⟩ ⟨0⟩
  match g.apply ⟨0⟩ (.choosePermanents #[(namedPermanent g "Grizzly Bears").id]) with
  | .error e => mentions e "can't be chosen"
  | .ok _ => false

#guard garrisonRejectsBear

#guard minasTirithGarrison.triggeredAbilities == #[.onAttackTapHumansDraw]

/-- Spell and ability loot both apply as draw, then a discard choice. -/
def spellDrawThenDiscardPending : Game :=
  afterDraw.applyEffect ⟨0⟩ (Effect.drawThenDiscard 2) #[]

#guard
  (spellDrawThenDiscardPending.player ⟨0⟩).hand.size ==
      (afterDraw.player ⟨0⟩).hand.size + 2 &&
    (match spellDrawThenDiscardPending.pending with
     | .resolutionChoice ⟨0⟩ (.chooseObjects { action := .discardChain .., .. }) => true
     | _ => false)

def abilityDrawThenDiscardPending : Game :=
  afterDraw.applyAbilityEffect ⟨0⟩ (Effect.abilityDrawThenDiscard 2) #[]

#guard
  (abilityDrawThenDiscardPending.player ⟨0⟩).hand.size ==
      (afterDraw.player ⟨0⟩).hand.size + 2 &&
    (match abilityDrawThenDiscardPending.pending with
     | .resolutionChoice ⟨0⟩ (.chooseObjects { action := .discardChain .., .. }) => true
     | _ => false)

def abilityDrawThenDiscardDone : Game :=
  mustApply abilityDrawThenDiscardPending ⟨0⟩
    (.discard (abilityDrawThenDiscardPending.player ⟨0⟩).hand.back!)

#guard
  abilityDrawThenDiscardDone.pending == .none &&
    (abilityDrawThenDiscardDone.player ⟨0⟩).hand.size ==
      (afterDraw.player ⟨0⟩).hand.size + 1 &&
    (abilityDrawThenDiscardDone.player ⟨0⟩).graveyard.size ==
      (afterDraw.player ⟨0⟩).graveyard.size + 1

/-- `ownerShuffleSourceDraw` applies as shuffle the source, then draw. -/
def ownerShuffleSourceSetup : Game :=
  addPermanent afterDraw gandalfWanderingWizard ⟨0⟩ ⟨0⟩

def ownerShuffleSourceResolved : Game :=
  (ownerShuffleSourceSetup.applyAbilityEffect ⟨0⟩ (Effect.ownerShuffleSourceDraw 3) #[]
    (some (namedPermanent ownerShuffleSourceSetup "Gandalf, Wandering Wizard").id)).resolveRandom

#guard
  !ownerShuffleSourceResolved.battlefield.any (fun o =>
      o.name == "Gandalf, Wandering Wizard") &&
    (ownerShuffleSourceResolved.player ⟨0⟩).hand.size ==
      (ownerShuffleSourceSetup.player ⟨0⟩).hand.size + 3 &&
    ownerShuffleSourceResolved.objects.any (fun o =>
      o.name == "Gandalf, Wandering Wizard" &&
        (o.zone == .library ⟨0⟩ || o.zone == .hand ⟨0⟩)) &&
    ownerShuffleSourceResolved.log.any (fun s => mentions s "shuffles their library")

/-- The printed owner draws even when another player controls the source. -/
def ownerShuffleSourceStolen : Game :=
  let g := addPermanent afterDraw gandalfWanderingWizard ⟨0⟩ ⟨1⟩
  (g.applyAbilityEffect ⟨1⟩ (Effect.ownerShuffleSourceDraw 3) #[]
    (some (namedPermanent g "Gandalf, Wandering Wizard").id)).resolveRandom

#guard
  (ownerShuffleSourceStolen.player ⟨0⟩).hand.size ==
      (afterDraw.player ⟨0⟩).hand.size + 3 &&
    (ownerShuffleSourceStolen.player ⟨1⟩).hand.size ==
      (afterDraw.player ⟨1⟩).hand.size &&
    ownerShuffleSourceStolen.objects.any (fun o =>
      o.name == "Gandalf, Wandering Wizard" &&
        (o.zone == .library ⟨0⟩ || o.zone == .hand ⟨0⟩))

/-- Missing source: no shuffle or draw. -/
def ownerShuffleSourceGone : Game :=
  afterDraw.applyAbilityEffect ⟨0⟩ (Effect.ownerShuffleSourceDraw 3) #[] none

#guard
  ownerShuffleSourceGone.log.any (fun s => mentions s "no longer in play") &&
    (ownerShuffleSourceGone.player ⟨0⟩).hand.size ==
      (afterDraw.player ⟨0⟩).hand.size

/-- Shuffling pauses for a random order; the draw waits for the supplied order. -/
def ownerShuffleSourceNorandomPending : Game :=
  let g := addPermanent afterDraw gandalfWanderingWizard ⟨0⟩ ⟨0⟩
  g.applyAbilityEffect ⟨0⟩ (Effect.ownerShuffleSourceDraw 3) #[]
    (some (namedPermanent g "Gandalf, Wandering Wizard").id)

#guard
  (match ownerShuffleSourceNorandomPending.pendingRandom? with
     | some (.shuffleLibrary p) => p == ⟨0⟩
     | _ => false) &&
    (ownerShuffleSourceNorandomPending.player ⟨0⟩).hand.size ==
      (afterDraw.player ⟨0⟩).hand.size

def ownerShuffleSourceNorandomDone : Game :=
  mustApply ownerShuffleSourceNorandomPending ⟨0⟩ (.supplyOrder #[])

#guard
  ownerShuffleSourceNorandomDone.pendingRandom?.isNone &&
    (ownerShuffleSourceNorandomDone.player ⟨0⟩).hand.size ==
      (afterDraw.player ⟨0⟩).hand.size + 3

/-- `creaturesYouControlGetOppsLoseLife` applies as team pump, then opponents lose life. -/
def teamPumpThenOppsLoseSetup : Game :=
  addPermanent (addPermanent afterDraw grayOgre ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩

def teamPumpThenOppsLoseResolved : Game :=
  teamPumpThenOppsLoseSetup.applyAbilityEffect ⟨0⟩
    (Effect.creaturesYouControlGetOppsLoseLife 2 0 2) #[]

#guard
  (teamPumpThenOppsLoseResolved.pumpOf (namedPermanent teamPumpThenOppsLoseResolved "Gray Ogre")).1 == 2 &&
    (teamPumpThenOppsLoseResolved.pumpOf (namedPermanent teamPumpThenOppsLoseResolved "Grizzly Bears")).1 == 0 &&
    (teamPumpThenOppsLoseResolved.player ⟨0⟩).life == (afterDraw.player ⟨0⟩).life &&
    (teamPumpThenOppsLoseResolved.player ⟨1⟩).life == (afterDraw.player ⟨1⟩).life - 2 &&
    teamPumpThenOppsLoseResolved.log.any (fun s =>
      mentions s "Gray Ogre gets +2/+0 until end of turn") &&
    teamPumpThenOppsLoseResolved.log.any (fun s => mentions s "Nissa loses 2 life")

/-- No creatures: opponents still lose life. -/
def teamPumpThenOppsLoseNoCreatures : Game :=
  afterDraw.applyAbilityEffect ⟨0⟩ (Effect.creaturesYouControlGetOppsLoseLife 2 0 2) #[]

#guard
  (teamPumpThenOppsLoseNoCreatures.player ⟨0⟩).life == (afterDraw.player ⟨0⟩).life &&
    (teamPumpThenOppsLoseNoCreatures.player ⟨1⟩).life ==
      (afterDraw.player ⟨1⟩).life - 2 &&
    !teamPumpThenOppsLoseNoCreatures.log.any (fun s =>
      mentions s "until end of turn") &&
    teamPumpThenOppsLoseNoCreatures.log.any (fun s => mentions s "Nissa loses 2 life")

/-- `plusOneAndDraw` applies as +1/+1 on the source, then draw. -/
def plusOneAndDrawResolved : Game :=
  let g := addPermanent afterDraw grayOgre ⟨0⟩ ⟨0⟩
  g.applyAbilityEffect ⟨0⟩ (Effect.plusOneAndDraw 1 2) #[]
    (some (namedPermanent g "Gray Ogre").id)

#guard
  (namedPermanent plusOneAndDrawResolved "Gray Ogre").status.plusOnePlusOne == 1 &&
    (plusOneAndDrawResolved.player ⟨0⟩).hand.size ==
      (afterDraw.player ⟨0⟩).hand.size + 2

/-- `plusOneAndGrant` applies as +1/+1, then grant keywords. -/
def plusOneAndGrantK : Array KeywordAbility :=
  #[Keyword.vigilance, Keyword.indestructible, Keyword.haste]

def plusOneAndGrantResolved : Game :=
  let g := addPermanent afterDraw grayOgre ⟨0⟩ ⟨0⟩
  g.applyAbilityEffect ⟨0⟩ (Effect.plusOneAndGrant plusOneAndGrantK) #[]
    (some (namedPermanent g "Gray Ogre").id)

#guard
  (namedPermanent plusOneAndGrantResolved "Gray Ogre").status.plusOnePlusOne == 1 &&
    KeywordAbility.hasVigilance (plusOneAndGrantResolved.currentKeywords (namedPermanent plusOneAndGrantResolved "Gray Ogre")) &&
    KeywordAbility.hasIndestructible (plusOneAndGrantResolved.currentKeywords (namedPermanent plusOneAndGrantResolved "Gray Ogre")) &&
    KeywordAbility.hasHaste (plusOneAndGrantResolved.currentKeywords (namedPermanent plusOneAndGrantResolved "Gray Ogre"))

/-- `destroyUpToOneThenPlusOne` still plus-ones with no target. -/
def destroyUpToOneThenPlusOneNoTarget : Game :=
  let g := addPermanent afterDraw grayOgre ⟨0⟩ ⟨0⟩
  g.applyAbilityEffect ⟨0⟩ Effect.destroyUpToOneThenPlusOne #[]
    (some (namedPermanent g "Gray Ogre").id)

#guard
  (namedPermanent destroyUpToOneThenPlusOneNoTarget "Gray Ogre").status.plusOnePlusOne == 1

/-- `destroyUpToOneThenPlusOne` destroys a legal target, then plus-ones the source. -/
def destroyUpToOneThenPlusOneSetup : Game :=
  addPermanent (addPermanent afterDraw grayOgre ⟨0⟩ ⟨0⟩) foodToken ⟨1⟩ ⟨1⟩

def destroyUpToOneThenPlusOneResolved : Game :=
  destroyUpToOneThenPlusOneSetup.applyAbilityEffect ⟨0⟩
    Effect.destroyUpToOneThenPlusOne
    #[Target.permanent (namedPermanent destroyUpToOneThenPlusOneSetup "Food").id]
    (some (namedPermanent destroyUpToOneThenPlusOneSetup "Gray Ogre").id)

#guard
  (namedPermanent destroyUpToOneThenPlusOneResolved "Gray Ogre").status.plusOnePlusOne == 1 &&
    !destroyUpToOneThenPlusOneResolved.battlefield.any (fun o => o.name == "Food")

/-- `plusOneAndCreateTokens` applies as +1/+1 counters, then create. -/
def plusOneAndCreateTokensResolved : Game :=
  let g := addPermanent afterDraw grayOgre ⟨0⟩ ⟨0⟩
  g.applyAbilityEffect ⟨0⟩ (Effect.plusOneAndCreateTokens 2 .robotVillain22) #[]
    (some (namedPermanent g "Gray Ogre").id)

#guard
  (namedPermanent plusOneAndCreateTokensResolved "Gray Ogre").status.plusOnePlusOne == 2 &&
    plusOneAndCreateTokensResolved.battlefield.any (fun o =>
      o.name == "Robot Villain" && o.printed.isToken)

/-- `subtypesGainMenace` grants menace only to matching creatures you control. -/
def subtypesGainMenaceSetup : Game :=
  addPermanent
    (addPermanent
      (addPermanent afterDraw ragingGoblin ⟨0⟩ ⟨0⟩)
      orcishSiegemaster ⟨0⟩ ⟨0⟩)
    grayOgre ⟨0⟩ ⟨0⟩

def subtypesGainMenaceResolved : Game :=
  subtypesGainMenaceSetup.applyAbilityEffect ⟨0⟩
    (Effect.subtypesGainMenace #["Goblin", "Orc"]) #[]

#guard
  KeywordAbility.hasMenace (subtypesGainMenaceResolved.currentKeywords (namedPermanent subtypesGainMenaceResolved "Raging Goblin")) &&
    KeywordAbility.hasMenace (subtypesGainMenaceResolved.currentKeywords (namedPermanent subtypesGainMenaceResolved "Orcish Siegemaster")) &&
    !KeywordAbility.hasMenace (subtypesGainMenaceResolved.currentKeywords (namedPermanent subtypesGainMenaceResolved "Gray Ogre")) &&
    subtypesGainMenaceResolved.log.any (fun s => mentions s "Raging Goblin gains menace") &&
    subtypesGainMenaceResolved.log.any (fun s => mentions s "Orcish Siegemaster gains menace") &&
    !subtypesGainMenaceResolved.log.any (fun s => mentions s "Gray Ogre gains menace")

/-- The same constructor grants menace to Elves when that subtype is passed. -/
def elvesGainMenaceResolved : Game :=
  (addPermanent (addPermanent afterDraw llanowarElves ⟨0⟩ ⟨0⟩) ragingGoblin ⟨0⟩ ⟨0⟩)
    |>.applyAbilityEffect ⟨0⟩ (Effect.subtypesGainMenace #["Elf"]) #[]

#guard
  KeywordAbility.hasMenace (elvesGainMenaceResolved.currentKeywords (namedPermanent elvesGainMenaceResolved "Llanowar Elves")) &&
    !KeywordAbility.hasMenace (elvesGainMenaceResolved.currentKeywords (namedPermanent elvesGainMenaceResolved "Raging Goblin"))

/-- `teamGain` grants the given keyword to every creature you control. -/
def teamGainMenaceResolved : Game :=
  (addPermanent (addPermanent afterDraw ragingGoblin ⟨0⟩ ⟨0⟩) grayOgre ⟨0⟩ ⟨0⟩)
    |>.applyAbilityEffect ⟨0⟩ (Effect.teamGain #[Keyword.menace]) #[]

#guard
  KeywordAbility.hasMenace (teamGainMenaceResolved.currentKeywords (namedPermanent teamGainMenaceResolved "Raging Goblin")) &&
    KeywordAbility.hasMenace (teamGainMenaceResolved.currentKeywords (namedPermanent teamGainMenaceResolved "Gray Ogre"))

/-- `becomeSubtypeWithLandsPT` grants the given type, not only Bear. -/
def becomeWolfWithLandsPT : Game :=
  let g := addPermanent afterDraw forest ⟨0⟩ ⟨0⟩
  let g := addPermanent g beornsHospitality ⟨0⟩ ⟨0⟩
  let src := namedPermanent g "Beorn's Hospitality"
  g.applyAbilityEffect ⟨0⟩ (Effect.becomeSubtypeWithLandsPT "Wolf") #[] (some src.id)

#guard
  becomeWolfWithLandsPT.hasSubtype (namedPermanent becomeWolfWithLandsPT "Beorn's Hospitality") .wolf &&
    !(becomeWolfWithLandsPT.hasSubtype (namedPermanent becomeWolfWithLandsPT "Beorn's Hospitality") .bear) &&
    becomeWolfWithLandsPT.isCreature (namedPermanent becomeWolfWithLandsPT "Beorn's Hospitality")

/-- Chief Warg's Company cannot attack without two other Wolves. -/
def loneWargCompany : Game :=
  addPermanent started chiefWargsCompany ⟨0⟩ ⟨0⟩

#guard !loneWargCompany.canAttack (namedPermanent loneWargCompany "Chief Warg's Company")

/-- Dwarven Shortsword enters, makes a Dwarf, and attaches. -/
def shortswordEntered : Game :=
  let g := addPermanent started dwarvenShortsword ⟨0⟩ ⟨0⟩
  let src := namedPermanent g "Dwarven Shortsword"
  g.applyTriggeredAbility ⟨0⟩ (.onEnterCreateThenAttach .dwarf) (some src.id)

#guard
  let dwarf := namedPermanent shortswordEntered "Dwarf"
  let sword := namedPermanent shortswordEntered "Dwarven Shortsword"
  dwarf.printed.isToken && sword.attachedTo == some dwarf.id &&
    shortswordEntered.pending == .none &&
    shortswordEntered.topInterp?.isNone

/-- Old Thrush gains 2 life, then you may search a basic land to the top.
The search is the last step, so declining it ends the resolution. -/
def thrushOffers : Game :=
  let g := addPermanent (addToLibraryTop started forest ⟨0⟩) oldThrush ⟨0⟩ ⟨0⟩
  let src := namedPermanent g "Old Thrush"
  g.applyTriggeredAbility ⟨0⟩ src.printed.triggeredAbilities[0]! (some src.id)

#guard
  match oldThrush.triggeredAbilities[0]? with
  | some ab =>
    ab.effect.body == (Effect.triggerGainLifeSearchBasicOnTop 2).body
  | none => false

#guard
  (thrushOffers.player ⟨0⟩).life == (started.player ⟨0⟩).life + 2 &&
    match thrushOffers.pending with
    | .resolutionChoice _ (.chooseBool _ _ _ _ (.maySearch { action := .finishSearch .topAfterShuffle .., .. } ..) ..) => true
    | _ => false

/-- Declining Old Thrush's search does not shuffle. -/
def thrushDeclines : Game :=
  mustApply thrushOffers ⟨0⟩ .decline

#guard
  let n := thrushOffers.log.size
  thrushDeclines.pending == .none &&
    thrushDeclines.topInterp?.isNone &&
    (thrushDeclines.player ⟨0⟩).library.back?.any (fun id =>
      (thrushDeclines.object! id).name == "Forest") &&
    !(thrushDeclines.log.extract n thrushDeclines.log.size).any
      (fun s => mentions s "shuffles") &&
    thrushDeclines.log.any (fun s => mentions s "doesn't search")

/-- Accepting puts the chosen basic land on top. -/
def thrushFinds : Game :=
  let fid := (thrushOffers.player ⟨0⟩).library.back!
  mustApply (mustApply thrushOffers ⟨0⟩ .accept) ⟨0⟩ (.choosePermanents #[fid])

#guard
  thrushFinds.pending == .none &&
    thrushFinds.topInterp?.isNone &&
    (thrushFinds.player ⟨0⟩).library.back? == some ((thrushOffers.player ⟨0⟩).library.back!) &&
    thrushFinds.log.any (fun s => mentions s "on top of their library")

/-- Ori destroys each opposing artifact and enchantment, then gains 1 life
for each one that actually leaves. Yours stay. Indestructible permanents
and shield counters are not destroyed and do not count. -/
def oriClears : Game :=
  let g := addPermanent started oriPlateStacker ⟨0⟩ ⟨0⟩
  let g := addPermanent g (artifact "Opp Sword" ManaCost.empty "") ⟨1⟩ ⟨1⟩
  let g := addPermanent g (enchantment "Opp Aura" ManaCost.empty "") ⟨1⟩ ⟨1⟩
  let g := addPermanent g (artifact "My Sword" ManaCost.empty "") ⟨0⟩ ⟨0⟩
  let g := addPermanent g
    (artifact "Hardy Relic" ManaCost.empty "" (keywords := #[Keyword.indestructible])) ⟨1⟩ ⟨1⟩
  let g := addPermanent g (artifact "Shielded Relic" ManaCost.empty "") ⟨1⟩ ⟨1⟩
  let shielded := namedPermanent g "Shielded Relic"
  let g := g.recordPutCounters shielded.id .shield 1
  let g := addPermanent g (artifactCreature "Opp Construct" ManaCost.empty #[] 1 1) ⟨1⟩ ⟨1⟩
  g.applyTriggeredAbility ⟨0⟩ .onEnterDestroyOppArtifactsEnchantmentsGainLife
    (some (namedPermanent g "Ori, Plate Stacker").id)

#guard
  let left (name : String) : Bool :=
    oriClears.battlefield.any (fun o => o.name == name)
  let buried (name : String) : Bool :=
    oriClears.objects.any (fun o =>
      o.name == name &&
        match o.zone with
        | .graveyard _ => true
        | _ => false)
  !left "Opp Sword" && buried "Opp Sword" &&
    !left "Opp Aura" && buried "Opp Aura" &&
    !left "Opp Construct" && buried "Opp Construct" &&
    left "My Sword" && left "Hardy Relic" && left "Shielded Relic" &&
    (namedPermanent oriClears "Shielded Relic").status.shield == 0 &&
    (oriClears.player ⟨0⟩).life == (started.player ⟨0⟩).life + 3 &&
    oriClears.pending == .none &&
    oriClears.topInterp?.isNone &&
    oriClears.log.any (fun s => mentions s "is indestructible and isn't destroyed") &&
    oriClears.log.any (fun s => mentions s "shield counter is removed")

/-- Nothing opposing to destroy gains no life. -/
def oriNothing : Game :=
  let g := addPermanent started oriPlateStacker ⟨0⟩ ⟨0⟩
  let g := addPermanent g (artifact "My Sword" ManaCost.empty "") ⟨0⟩ ⟨0⟩
  g.applyTriggeredAbility ⟨0⟩ .onEnterDestroyOppArtifactsEnchantmentsGainLife
    (some (namedPermanent g "Ori, Plate Stacker").id)

#guard
  (oriNothing.player ⟨0⟩).life == (started.player ⟨0⟩).life &&
    oriNothing.battlefield.any (fun o => o.name == "My Sword") &&
    oriNothing.pending == .none &&
    oriNothing.topInterp?.isNone

/-- Aragorn and Arwen puts a +1/+1 counter on each other creature you control,
then gains 1 life for each of those creatures. The source, your noncreatures,
and opposing creatures are left out. -/
def wedShares : Game :=
  let g := addPermanent started aragornAndArwenWed ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩
  let g := addPermanent g llanowarElves ⟨0⟩ ⟨0⟩
  let g := addPermanent g (artifact "My Sword" ManaCost.empty "") ⟨0⟩ ⟨0⟩
  let g := addPermanent g grayOgre ⟨1⟩ ⟨1⟩
  g.applyTriggeredAbility ⟨0⟩ .onEnterOrAttackPlusOneEachOtherGainLife
    (some (namedPermanent g "Aragorn and Arwen, Wed").id)

#guard
  (namedPermanent wedShares "Grizzly Bears").status.plusOnePlusOne == 1 &&
    (namedPermanent wedShares "Llanowar Elves").status.plusOnePlusOne == 1 &&
    (namedPermanent wedShares "Aragorn and Arwen, Wed").status.plusOnePlusOne == 0 &&
    (namedPermanent wedShares "Gray Ogre").status.plusOnePlusOne == 0 &&
    (wedShares.player ⟨0⟩).life == (started.player ⟨0⟩).life + 2 &&
    wedShares.pending == .none &&
    wedShares.topInterp?.isNone &&
    wedShares.log.any (fun s => mentions s "Grizzly Bears gets") &&
    wedShares.log.any (fun s => mentions s "Llanowar Elves gets") &&
    wedShares.log.any (fun s => mentions s "gains 2 life")

/-- No other creature you control means no counters and no life. -/
def wedAlone : Game :=
  let g := addPermanent started aragornAndArwenWed ⟨0⟩ ⟨0⟩
  let g := addPermanent g (artifact "My Sword" ManaCost.empty "") ⟨0⟩ ⟨0⟩
  let g := addPermanent g grayOgre ⟨1⟩ ⟨1⟩
  g.applyTriggeredAbility ⟨0⟩ .onEnterOrAttackPlusOneEachOtherGainLife
    (some (namedPermanent g "Aragorn and Arwen, Wed").id)

#guard
  (namedPermanent wedAlone "Aragorn and Arwen, Wed").status.plusOnePlusOne == 0 &&
    (namedPermanent wedAlone "Gray Ogre").status.plusOnePlusOne == 0 &&
    (wedAlone.player ⟨0⟩).life == (started.player ⟨0⟩).life &&
    wedAlone.pending == .none &&
    wedAlone.topInterp?.isNone &&
    !(wedAlone.log.any (fun s => mentions s "gets")) &&
    !(wedAlone.log.any (fun s => mentions s "gains"))

#guard aragornAndArwenWed.triggeredAbilities == #[.onEnterOrAttackPlusOneEachOtherGainLife]

/-- The Black Arrow deals 1, then destroys the permanent only when that
damage marked a Dragon. A shield stops the damage, so the Dragon stays.
Another creature and a player are damaged and left in play. -/
def arrowWyrm : Game :=
  let g := addPermanent started theBlackArrow ⟨0⟩ ⟨0⟩
  let g := addPermanent g (creature "Wyrm" ManaCost.empty #[.dragon] 4 4) ⟨1⟩ ⟨1⟩
  let arrow := namedPermanent g "The Black Arrow"
  let wyrm := namedPermanent g "Wyrm"
  g.applyTriggeredAbility ⟨0⟩ (.onEnterDealDamageDestroyIfSubtype 1 "Dragon")
    (some arrow.id) #[Target.permanent wyrm.id]

def arrowGiant : Game :=
  let g := addPermanent started theBlackArrow ⟨0⟩ ⟨0⟩
  let g := addPermanent g hillGiant ⟨1⟩ ⟨1⟩
  let arrow := namedPermanent g "The Black Arrow"
  let giant := namedPermanent g "Hill Giant"
  g.applyTriggeredAbility ⟨0⟩ (.onEnterDealDamageDestroyIfSubtype 1 "Dragon")
    (some arrow.id) #[Target.permanent giant.id]

def arrowShielded : Game :=
  let g := addPermanent started theBlackArrow ⟨0⟩ ⟨0⟩
  let g := addPermanent g (creature "Wyrm" ManaCost.empty #[.dragon] 4 4) ⟨1⟩ ⟨1⟩
  let wyrm := namedPermanent g "Wyrm"
  let g := g.recordPutCounters wyrm.id .shield 1
  let arrow := namedPermanent g "The Black Arrow"
  let wyrm := namedPermanent g "Wyrm"
  g.applyTriggeredAbility ⟨0⟩ (.onEnterDealDamageDestroyIfSubtype 1 "Dragon")
    (some arrow.id) #[Target.permanent wyrm.id]

def arrowAdamant : Game :=
  let g := addPermanent started theBlackArrow ⟨0⟩ ⟨0⟩
  let g := addPermanent g
    (creature "Adamant Wyrm" ManaCost.empty #[.dragon] 4 4
      (keywords := #[Keyword.indestructible])) ⟨1⟩ ⟨1⟩
  let arrow := namedPermanent g "The Black Arrow"
  let wyrm := namedPermanent g "Adamant Wyrm"
  g.applyTriggeredAbility ⟨0⟩ (.onEnterDealDamageDestroyIfSubtype 1 "Dragon")
    (some arrow.id) #[Target.permanent wyrm.id]

def arrowPlayer : Game :=
  let g := addPermanent started theBlackArrow ⟨0⟩ ⟨0⟩
  let arrow := namedPermanent g "The Black Arrow"
  g.applyTriggeredAbility ⟨0⟩ (.onEnterDealDamageDestroyIfSubtype 1 "Dragon")
    (some arrow.id) #[Target.player ⟨1⟩]

def arrowNoTarget : Game :=
  let g := addPermanent started theBlackArrow ⟨0⟩ ⟨0⟩
  let g := addPermanent g (creature "Wyrm" ManaCost.empty #[.dragon] 4 4) ⟨1⟩ ⟨1⟩
  let arrow := namedPermanent g "The Black Arrow"
  g.applyTriggeredAbility ⟨0⟩ (.onEnterDealDamageDestroyIfSubtype 1 "Dragon")
    (some arrow.id)

#guard
  let buried :=
    arrowWyrm.objects.any (fun o =>
      o.name == "Wyrm" &&
        match o.zone with
        | .graveyard _ => true
        | _ => false)
  !arrowWyrm.battlefield.any (fun o => o.name == "Wyrm") && buried &&
    arrowWyrm.pending == .none &&
    arrowWyrm.topInterp?.isNone &&
    arrowWyrm.log.any (fun s => mentions s "Wyrm is destroyed")
#guard
  (namedPermanent arrowGiant "Hill Giant").isOnBattlefield &&
    (namedPermanent arrowGiant "Hill Giant").status.damage == 1 &&
    arrowGiant.pending == .none &&
    arrowGiant.topInterp?.isNone &&
    !(arrowGiant.log.any (fun s => mentions s "is destroyed"))
#guard
  (namedPermanent arrowShielded "Wyrm").isOnBattlefield &&
    (namedPermanent arrowShielded "Wyrm").status.damage == 0 &&
    (namedPermanent arrowShielded "Wyrm").status.shield == 0 &&
    arrowShielded.pending == .none &&
    arrowShielded.topInterp?.isNone &&
    arrowShielded.log.any (fun s => mentions s "shield counter is removed") &&
    !(arrowShielded.log.any (fun s => mentions s "is destroyed"))
#guard
  (namedPermanent arrowAdamant "Adamant Wyrm").isOnBattlefield &&
    (namedPermanent arrowAdamant "Adamant Wyrm").status.damage == 1 &&
    arrowAdamant.pending == .none &&
    arrowAdamant.topInterp?.isNone &&
    arrowAdamant.log.any (fun s => mentions s "is indestructible and isn't destroyed")
#guard
  (arrowPlayer.player ⟨1⟩).life == (started.player ⟨1⟩).life - 1 &&
    arrowPlayer.pending == .none &&
    arrowPlayer.topInterp?.isNone &&
    !(arrowPlayer.log.any (fun s => mentions s "is destroyed"))
#guard
  (namedPermanent arrowNoTarget "Wyrm").isOnBattlefield &&
    (namedPermanent arrowNoTarget "Wyrm").status.damage == 0 &&
    arrowNoTarget.pending == .none &&
    arrowNoTarget.topInterp?.isNone

/-- Mirkwood Nurturer returns another permanent you control, then puts a
+1/+1 counter on itself only when that return happens. Choosing nothing,
or an illegal permanent, returns nothing and adds no counter. The counter
is also skipped when the source is no longer in play. -/
def nurturerReturns : Game :=
  let g := addPermanent started mirkwoodNurturer ⟨0⟩ ⟨0⟩
  let g := addPermanent g (artifact "Nursery Relic" ManaCost.empty "") ⟨0⟩ ⟨0⟩
  let src := namedPermanent g "Mirkwood Nurturer"
  let relic := namedPermanent g "Nursery Relic"
  g.applyTriggeredAbility ⟨0⟩ .onEnterReturnOtherPlusOne (some src.id)
    #[Target.permanent relic.id]

def nurturerDeclines : Game :=
  let g := addPermanent started mirkwoodNurturer ⟨0⟩ ⟨0⟩
  let g := addPermanent g (artifact "Nursery Relic" ManaCost.empty "") ⟨0⟩ ⟨0⟩
  let src := namedPermanent g "Mirkwood Nurturer"
  g.applyTriggeredAbility ⟨0⟩ .onEnterReturnOtherPlusOne (some src.id)

def nurturerIllegal : Game :=
  let g := addPermanent started mirkwoodNurturer ⟨0⟩ ⟨0⟩
  let g := addPermanent g (artifact "Foe Relic" ManaCost.empty "") ⟨1⟩ ⟨1⟩
  let src := namedPermanent g "Mirkwood Nurturer"
  let relic := namedPermanent g "Foe Relic"
  g.applyTriggeredAbility ⟨0⟩ .onEnterReturnOtherPlusOne (some src.id)
    #[Target.permanent relic.id]

def nurturerSourceGone : Game :=
  let g := addPermanent started (artifact "Nursery Relic" ManaCost.empty "") ⟨0⟩ ⟨0⟩
  let relic := namedPermanent g "Nursery Relic"
  g.applyTriggeredAbility ⟨0⟩ .onEnterReturnOtherPlusOne none
    #[Target.permanent relic.id]

#guard
  !nurturerReturns.battlefield.any (fun o => o.name == "Nursery Relic") &&
    (nurturerReturns.player ⟨0⟩).hand.any (fun id =>
      (nurturerReturns.object! id).name == "Nursery Relic") &&
    (namedPermanent nurturerReturns "Mirkwood Nurturer").status.plusOnePlusOne == 1 &&
    nurturerReturns.pending == .none &&
    nurturerReturns.topInterp?.isNone &&
    nurturerReturns.log.any (fun s =>
      mentions s "Nursery Relic is returned to Chandra's hand") &&
    nurturerReturns.log.any (fun s =>
      mentions s "Mirkwood Nurturer gets a +1/+1 counter")
#guard
  (namedPermanent nurturerDeclines "Nursery Relic").isOnBattlefield &&
    (namedPermanent nurturerDeclines "Mirkwood Nurturer").status.plusOnePlusOne == 0 &&
    nurturerDeclines.pending == .none &&
    nurturerDeclines.topInterp?.isNone &&
    !(nurturerDeclines.log.any (fun s => mentions s "is returned")) &&
    !(nurturerDeclines.log.any (fun s => mentions s "gets a +1/+1 counter")) &&
    !(nurturerDeclines.log.any (fun s => mentions s "The target is no longer legal"))
#guard
  (namedPermanent nurturerIllegal "Foe Relic").isOnBattlefield &&
    (namedPermanent nurturerIllegal "Mirkwood Nurturer").status.plusOnePlusOne == 0 &&
    nurturerIllegal.pending == .none &&
    nurturerIllegal.topInterp?.isNone &&
    nurturerIllegal.log.any (fun s => mentions s "The target is no longer legal") &&
    !(nurturerIllegal.log.any (fun s => mentions s "is returned")) &&
    !(nurturerIllegal.log.any (fun s => mentions s "gets a +1/+1 counter"))
#guard
  !nurturerSourceGone.battlefield.any (fun o => o.name == "Nursery Relic") &&
    (nurturerSourceGone.player ⟨0⟩).hand.any (fun id =>
      (nurturerSourceGone.object! id).name == "Nursery Relic") &&
    nurturerSourceGone.pending == .none &&
    nurturerSourceGone.topInterp?.isNone &&
    nurturerSourceGone.log.any (fun s =>
      mentions s "Nursery Relic is returned to Chandra's hand") &&
    !(nurturerSourceGone.log.any (fun s => mentions s "gets a +1/+1 counter"))

/-- Bag End Banquet creates three Foods. -/
def banquetFoods : Game :=
  (addPermanent started bagEndBanquet ⟨0⟩ ⟨0⟩).applyTriggeredAbility
    ⟨0⟩ (.onEnterCreateTokens .food 3) none

#guard
  (banquetFoods.battlefield.filter (fun o => o.name == "Food")).size == 3

/-- Tidings of War from hand amasses 1; from the graveyard it would amass 3. -/
def tidingsFromHandAmass1 : Bool :=
  (started.applyEffect ⟨0⟩ (Effect.amassGoblinsOrFromGy 1 3) #[]
    (castFromGraveyard := false)).battlefield.any (fun o =>
      o.name == "Goblin Army" && o.status.plusOnePlusOne == 1)

def tidingsFromGraveyardAmass3 : Bool :=
  (started.applyEffect ⟨0⟩ (Effect.amassGoblinsOrFromGy 1 3) #[]
    (castFromGraveyard := true)).battlefield.any (fun o =>
      o.name == "Goblin Army" && o.status.plusOnePlusOne == 3)

#guard tidingsFromHandAmass1
#guard tidingsFromGraveyardAmass3

/-- Plunder the Trollshaws draws one card, or two when cast from a graveyard. -/
def plunderFromHandDraws1 : Bool :=
  let g := started.applyEffect ⟨0⟩ (Effect.drawIfFromGy 1 2) #[]
    (castFromGraveyard := false)
  (g.player ⟨0⟩).hand.size == (started.player ⟨0⟩).hand.size + 1

def plunderFromGraveyardDraws2 : Bool :=
  let g := started.applyEffect ⟨0⟩ (Effect.drawIfFromGy 1 2) #[]
    (castFromGraveyard := true)
  (g.player ⟨0⟩).hand.size == (started.player ⟨0⟩).hand.size + 2

#guard plunderFromHandDraws1
#guard plunderFromGraveyardDraws2

/- The Sackville-Bagginses: sacrificing a token targets an opponent for 1 life. -/

def sackvilleWithTreasure : Game :=
  let g := addPermanent afterDraw theSackvilleBagginses ⟨0⟩ ⟨0⟩
  (g.createToken ⟨0⟩ Game.treasureToken).1

def sackvilleTreasure (g : Game) : GameObject :=
  match g.battlefield.find? (fun o => o.name == "Treasure" && o.printed.isToken) with
  | some o => o
  | none => panic! "expected a Treasure token"

#guard
  (sackvilleWithTreasure.battlefield.filter (fun o => o.name == "Treasure")).size == 1 &&
    (namedPermanent sackvilleWithTreasure "The Sackville-Bagginses").printed.triggeredAbilities.contains
      .onYouSacrificeTokenOppLosesLife

def sackvilleAfterTreasureTap : Game :=
  match sackvilleWithTreasure.tapForMana ⟨0⟩ (sackvilleTreasure sackvilleWithTreasure).id
      (.colored .black) with
  | .ok g => g.receivePriority ⟨0⟩
  | .error e => panic! e

#guard !(sackvilleAfterTreasureTap.battlefield.any (fun o => o.name == "Treasure"))

#guard
  match sackvilleAfterTreasureTap.pending with
  | .chooseTargets ⟨0⟩ => true
  | _ => false

def sackvilleTokenTriggerOnStack : Game :=
  sackvilleAfterTreasureTap

#guard
  (sackvilleTokenTriggerOnStack.legalTriggerTargets ⟨0⟩
    .onYouSacrificeTokenOppLosesLife).contains (Target.player ⟨1⟩)

def sackvilleTokenTriggerResolved : Game :=
  passBoth (mustApply sackvilleTokenTriggerOnStack ⟨0⟩ (.target (Target.player ⟨1⟩)))

#guard
  (sackvilleTokenTriggerResolved.player ⟨1⟩).life == 19 &&
    sackvilleTokenTriggerResolved.stack.isEmpty &&
    sackvilleTokenTriggerResolved.log.any (fun s => mentions s "loses 1 life")

/-- Sacrificing a nontoken does not fire the token-sacrifice trigger. -/
def sackvilleNontokenSac : Game :=
  let g := addPermanent afterDraw theSackvilleBagginses ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩
  let bears := namedPermanent g "Grizzly Bears"
  (g.sacrificeToGraveyard bears "Chandra sacrifices Grizzly Bears").receivePriority ⟨0⟩

#guard
  !(sackvilleNontokenSac.stack.any (fun e =>
    (sackvilleNontokenSac.object! e.objectId).triggeredAbility ==
      some .onYouSacrificeTokenOppLosesLife)) &&
    !sackvilleNontokenSac.waitingTriggers.any (fun wt =>
      wt.ability == .onYouSacrificeTokenOppLosesLife)

/- Thranduil, the Elvenking copies activated abilities of Elves in the graveyard. -/

def thranduilWithGuardianGy : Game :=
  let g := addPermanent afterDraw thranduilTheElvenking ⟨0⟩ ⟨0⟩
  addToGraveyard g guardianOfTheHalls ⟨0⟩

def thranduilSource (g : Game) : GameObject :=
  namedPermanent g "Thranduil, the Elvenking"

#guard
  let o := thranduilSource thranduilWithGuardianGy
  let abs := thranduilWithGuardianGy.activatedAbilitiesOf o
  o.printed.activatedAbilities.isEmpty &&
    abs.size == 1 &&
    abs[0]!.effect == Effect.putPlusOnePlusOneOnSource 3 &&
    abs[0]!.cost.mana == ManaCost.ofGenericAndColors 5 [.green, .green]

#guard
  let g := addPermanent afterDraw thranduilTheElvenking ⟨0⟩ ⟨0⟩
  (g.activatedAbilitiesOf (namedPermanent g "Thranduil, the Elvenking")).isEmpty

def thranduilReady : Game :=
  withGreenMana
    (thranduilWithGuardianGy.recordLandPlayed ⟨0⟩)
    ⟨0⟩ 7

#guard thranduilReady.canActivate ⟨0⟩ (thranduilSource thranduilReady)
  (thranduilReady.activatedAbilitiesOf (thranduilSource thranduilReady))[0]!

#guard
  match Agent.choose thranduilReady ⟨0⟩ with
  | some (.activate id 0) => id == (thranduilSource thranduilReady).id
  | _ => false

def paidThranduilCopy : Game :=
  mustApply (mustApply thranduilReady ⟨0⟩ (.activate (thranduilSource thranduilReady).id 0))
    ⟨0⟩ .pay

def thranduilCopyResolved : Game := passBoth paidThranduilCopy

#guard
  (namedPermanent thranduilCopyResolved "Thranduil, the Elvenking").status.plusOnePlusOne == 3 &&
    thranduilCopyResolved.power (namedPermanent thranduilCopyResolved "Thranduil, the Elvenking") == 8 &&
    thranduilCopyResolved.toughness
      (namedPermanent thranduilCopyResolved "Thranduil, the Elvenking") == 9 &&
    thranduilCopyResolved.log.any (fun s =>
      mentions s "Thranduil, the Elvenking gets 3 +1/+1 counters")

/- A non-Elf in the graveyard is not copied. -/
#guard
  let g := addPermanent afterDraw thranduilTheElvenking ⟨0⟩ ⟨0⟩
  let g := addToGraveyard g ragingGoblin ⟨0⟩
  (g.activatedAbilitiesOf (namedPermanent g "Thranduil, the Elvenking")).isEmpty

end Mtg.Engine.Tests
end

/-! ## Consolidated from `Adventures.lean` -/

section
/-!
# Adventurer cards and blocking restrictions.
-/

namespace Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

/- Smaug, the Great Calamity // Spew Flame (CR 716). -/

#guard smaugTheGreatCalamity.hasAdventure
#guard KeywordAbility.hasFlying smaugTheGreatCalamity.keywords
#guard smaugSetup.canCast ⟨0⟩ (handCardNamed smaugSetup ⟨0⟩ "Smaug, the Great Calamity")
#guard smaugSetup.canCastAdventure ⟨0⟩ (handCardNamed smaugSetup ⟨0⟩ "Smaug, the Great Calamity")
#guard smaugSetup.asSorcery? ⟨0⟩

/-- Spew Flame requires a creature. -/
def smaugNoTarget : Game :=
  withRedMana (addToHand afterDraw smaugTheGreatCalamity ⟨0⟩) ⟨0⟩ 5

#guard !smaugNoTarget.canCastAdventure ⟨0⟩
  (handCardNamed smaugNoTarget ⟨0⟩ "Smaug, the Great Calamity")
#guard
  match smaugNoTarget.apply ⟨0⟩
      (.castAdventure (handCardNamed smaugNoTarget ⟨0⟩ "Smaug, the Great Calamity").id) with
  | .error msg => mentions msg "requires a target"
  | .ok _ => false

-- A card without an Adventure cannot be cast as one.
#guard
  match boltSetup.apply ⟨0⟩ (.castAdventure boltInHand.id) with
  | .error msg => mentions msg "has no Adventure"
  | .ok _ => false

#guard proposedSpewFlame.pending == .chooseTargets ⟨0⟩
#guard (proposedSpewFlame.object! proposedSpewFlame.stack.back!.objectId).name == "Spew Flame"
#guard (proposedSpewFlame.object! proposedSpewFlame.stack.back!.objectId).printed.isSorcery
#guard (proposedSpewFlame.object! proposedSpewFlame.stack.back!.objectId).isAdventureSpell
#guard proposedSpewFlame.log.any (fun s => mentions s "begins casting Spew Flame")
#guard proposedSpewFlame.log.any (fun s => mentions s "must choose a target (CR 601.2c)")

-- Spew Flame cannot target a player.
#guard
  match proposedSpewFlame.apply ⟨0⟩ (.target (Target.player ⟨1⟩)) with
  | .error msg => mentions msg "Illegal target"
  | .ok _ => false

-- The heuristic targets an opposing creature.
#guard
  match Agent.choose proposedSpewFlame ⟨0⟩ with
  | some (.target (Target.permanent tid)) =>
    (proposedSpewFlame.object! tid).name == "Grizzly Bears"
  | _ => false

#guard targetedSpewFlame.pending == .activateManaAbilities ⟨0⟩
#guard targetedSpewFlame.stack.back!.targets ==
  #[Target.permanent (namedPermanent targetedSpewFlame "Grizzly Bears").id]

#guard paidSpewFlame.hasPriority ⟨0⟩
#guard paidSpewFlame.log.any (fun s => mentions s "casts Spew Flame")
#guard (paidSpewFlame.object! paidSpewFlame.stack.back!.objectId).name == "Spew Flame"

#guard resolvedSpewFlame.stack.isEmpty
#guard !(resolvedSpewFlame.battlefield.any (fun o => o.name == "Grizzly Bears"))
#guard resolvedSpewFlame.log.any (fun s => mentions s "deals 5 damage to Grizzly Bears")
#guard resolvedSpewFlame.objects.any (fun o =>
  o.zone == .exile && o.name == "Smaug, the Great Calamity")
#guard !((resolvedSpewFlame.player ⟨0⟩).graveyard.any (fun id =>
  (resolvedSpewFlame.object! id).name == "Smaug, the Great Calamity"))
#guard resolvedSpewFlame.log.any (fun s => mentions s "is exiled")
#guard resolvedSpewFlame.log.any (fun s => mentions s "may cast it for as long as it remains exiled")

#guard resolvedSpewFlame.mayPlayFromExile ⟨0⟩ (exiledSmaug resolvedSpewFlame)
#guard !resolvedSpewFlame.canCastAdventure ⟨0⟩ (exiledSmaug resolvedSpewFlame)
#guard resolvedSpewFlame.adventureExileForbidsRecast (exiledSmaug resolvedSpewFlame)

-- The CR 716.3d permission does not allow recasting as an Adventure.
#guard
  match resolvedSpewFlame.castSpell ⟨0⟩ (exiledSmaug resolvedSpewFlame).id true with
  | .error msg => mentions msg "may not cast that card as an Adventure"
  | .ok _ => false

/-- Permission lasts past the end of the caster's next turn (CR 716.3d). -/
def smaugPermissionLater : Game :=
  let g := skipTo resolvedSpewFlame .end 80
  let g := passBoth g
  let g := skipTo g .end 80
  let g := passBoth g
  skipTo g .precombatMain 80

#guard smaugPermissionLater.activePlayer == ⟨0⟩
#guard smaugPermissionLater.mayPlayFromExile ⟨0⟩ (exiledSmaug smaugPermissionLater)
#guard !smaugPermissionLater.log.any (fun s =>
  mentions s "can no longer be played from exile")

/-- Cast Smaug from exile as the creature (CR 716.3d). -/
def smaugFromExileSetup : Game :=
  withRedMana resolvedSpewFlame ⟨0⟩ 7

#guard smaugFromExileSetup.canCast ⟨0⟩ (exiledSmaug smaugFromExileSetup)

def proposedExiledSmaug : Game :=
  mustApply smaugFromExileSetup ⟨0⟩ (.cast (exiledSmaug smaugFromExileSetup).id)

#guard proposedExiledSmaug.pending == .activateManaAbilities ⟨0⟩
#guard proposedExiledSmaug.log.any (fun s => mentions s "begins casting Smaug, the Great Calamity")
#guard (proposedExiledSmaug.object! proposedExiledSmaug.stack.back!.objectId).name ==
  "Smaug, the Great Calamity"
#guard !(proposedExiledSmaug.object! proposedExiledSmaug.stack.back!.objectId).isAdventureSpell

def resolvedExiledSmaug : Game :=
  passBoth (mustApply proposedExiledSmaug ⟨0⟩ .pay)

#guard resolvedExiledSmaug.stack.isEmpty
#guard resolvedExiledSmaug.battlefield.any (fun o => o.name == "Smaug, the Great Calamity")
#guard KeywordAbility.hasFlying (namedPermanent resolvedExiledSmaug "Smaug, the Great Calamity").printed.keywords
#guard resolvedExiledSmaug.power
  (namedPermanent resolvedExiledSmaug "Smaug, the Great Calamity") == 5
#guard resolvedExiledSmaug.toughness
  (namedPermanent resolvedExiledSmaug "Smaug, the Great Calamity") == 5
#guard resolvedExiledSmaug.log.any (fun s =>
  mentions s "Smaug, the Great Calamity enters the battlefield")
#guard !(resolvedExiledSmaug.objects.any (fun o =>
  o.zone == .exile && o.name == "Smaug, the Great Calamity"))

/-- Casting the creature from hand still works. -/
def proposedSmaugCreature : Game :=
  mustApply smaugSetup ⟨0⟩ (.cast (handCardNamed smaugSetup ⟨0⟩ "Smaug, the Great Calamity").id)

#guard proposedSmaugCreature.pending == .activateManaAbilities ⟨0⟩
#guard proposedSmaugCreature.log.any (fun s => mentions s "begins casting Smaug, the Great Calamity")
#guard (proposedSmaugCreature.object! proposedSmaugCreature.stack.back!.objectId).name ==
  "Smaug, the Great Calamity"

def resolvedSmaugCreature : Game :=
  passBoth (mustApply proposedSmaugCreature ⟨0⟩ .pay)

#guard KeywordAbility.hasFlying (namedPermanent resolvedSmaugCreature "Smaug, the Great Calamity").printed.keywords
#guard resolvedSmaugCreature.battlefield.any (fun o => o.name == "Grizzly Bears")

/-- Spew Flame is sorcery speed. -/
def smaugAtEndStep : Game := skipTo smaugSetup .end 80

#guard smaugAtEndStep.step == .end
#guard
  match smaugAtEndStep.apply ⟨0⟩
      (.castAdventure (handCardNamed smaugAtEndStep ⟨0⟩ "Smaug, the Great Calamity").id) with
  | .error msg => mentions msg "has sorcery speed"
  | .ok _ => false

/-- Reversing an unpaid Adventure returns the creature card to hand. -/
def unpaidSpewFlame : Game :=
  let g := addPermanent afterDraw grizzlyBears ⟨1⟩ ⟨1⟩
  let g := addToHand g smaugTheGreatCalamity ⟨0⟩
  let g := mustApply g ⟨0⟩
    (.castAdventure (handCardNamed g ⟨0⟩ "Smaug, the Great Calamity").id)
  mustApply g ⟨0⟩ (.target (Target.permanent (namedPermanent g "Grizzly Bears").id))

def reversedSpewFlame : Game := mustApply unpaidSpewFlame ⟨0⟩ .pay

#guard reversedSpewFlame.stack.isEmpty
#guard (reversedSpewFlame.handObjects ⟨0⟩).any (fun o => o.name == "Smaug, the Great Calamity")
#guard reversedSpewFlame.log.any (fun s => mentions s "the casting is reversed")

/-- The heuristic casts Spew Flame when that is the playable spell. -/
def agentSmaugOnly : Game :=
  let g := addPermanent afterDraw grizzlyBears ⟨1⟩ ⟨1⟩
  let g := clearHandPlayedLand g ⟨0⟩
  withRedMana (addToHand g smaugTheGreatCalamity ⟨0⟩) ⟨0⟩ 5

#guard
  match Agent.choose agentSmaugOnly ⟨0⟩ with
  | some (.castAdventure id) =>
    (agentSmaugOnly.object! id).name == "Smaug, the Great Calamity"
  | _ => false

/-- With no opposing creature, the heuristic casts Smaug as a creature. -/
def agentSmaugCreatureOnly : Game :=
  let g := clearHandPlayedLand afterDraw ⟨0⟩
  withRedMana (addToHand g smaugTheGreatCalamity ⟨0⟩) ⟨0⟩ 7

#guard
  match Agent.choose agentSmaugCreatureOnly ⟨0⟩ with
  | some (.cast id) =>
    (agentSmaugCreatureOnly.object! id).name == "Smaug, the Great Calamity"
  | _ => false

/- Beorn, Reluctant Host // Till and Tend (CR 716, 305.2b). -/

/-- Beorn in hand with enough mana for Till and Tend. -/
def beornSetup : Game :=
  withGreenMana (addToHand afterDraw beornReluctantHost ⟨0⟩) ⟨0⟩ 2

#guard beornReluctantHost.hasAdventure
#guard KeywordAbility.hasTrample beornReluctantHost.keywords
#guard beornSetup.canCast ⟨0⟩ (handCardNamed beornSetup ⟨0⟩ "Beorn, Reluctant Host")
#guard beornSetup.canCastAdventure ⟨0⟩ (handCardNamed beornSetup ⟨0⟩ "Beorn, Reluctant Host")
#guard beornSetup.asSorcery? ⟨0⟩
#guard
  match beornReluctantHost.adventure with
  | some adv => !adv.toCardDef.requiresTarget
  | none => false

-- Without extra land plays, a second land is illegal (CR 305.2).
#guard
  let g := addToHand (addToHand afterDraw forest ⟨0⟩) forest ⟨0⟩
  let g := mustApply g ⟨0⟩ (.playLand (handCardNamed g ⟨0⟩ "Forest").id)
  match g.apply ⟨0⟩ (.playLand (handCardNamed g ⟨0⟩ "Forest").id) with
  | .error msg => mentions msg "Can't play a land now"
  | .ok _ => false

-- Extra land grants stack (CR 305.2b).
#guard
  let g := afterDraw.applyEffect ⟨0⟩ (Effect.playAdditionalLandThisTurn) #[]
  let g := g.applyEffect ⟨0⟩ (Effect.playAdditionalLandThisTurn) #[]
  g.additionalLandsThisTurn ⟨0⟩ == 2 && g.landPlaysAllowed ⟨0⟩ == 3

def proposedTillAndTend : Game :=
  mustApply beornSetup ⟨0⟩
    (.castAdventure (handCardNamed beornSetup ⟨0⟩ "Beorn, Reluctant Host").id)

#guard proposedTillAndTend.pending == .activateManaAbilities ⟨0⟩
#guard (proposedTillAndTend.object! proposedTillAndTend.stack.back!.objectId).name == "Till and Tend"
#guard (proposedTillAndTend.object! proposedTillAndTend.stack.back!.objectId).printed.isSorcery
#guard (proposedTillAndTend.object! proposedTillAndTend.stack.back!.objectId).isAdventureSpell
#guard proposedTillAndTend.log.any (fun s => mentions s "begins casting Till and Tend")
#guard proposedTillAndTend.log.any (fun s => mentions s "may activate mana abilities (CR 601.2g)")

def paidTillAndTend : Game := mustApply proposedTillAndTend ⟨0⟩ .pay

#guard paidTillAndTend.hasPriority ⟨0⟩
#guard paidTillAndTend.log.any (fun s => mentions s "casts Till and Tend")
#guard (paidTillAndTend.object! paidTillAndTend.stack.back!.objectId).name == "Till and Tend"

def resolvedTillAndTend : Game := passBoth paidTillAndTend

#guard resolvedTillAndTend.stack.isEmpty
#guard resolvedTillAndTend.objects.any (fun o =>
  o.zone == .exile && o.name == "Beorn, Reluctant Host")
#guard !((resolvedTillAndTend.player ⟨0⟩).graveyard.any (fun id =>
  (resolvedTillAndTend.object! id).name == "Beorn, Reluctant Host"))
#guard resolvedTillAndTend.log.any (fun s => mentions s "is exiled")
#guard resolvedTillAndTend.log.any (fun s => mentions s "may cast it for as long as it remains exiled")
#guard resolvedTillAndTend.log.any (fun s => mentions s "may play an additional land this turn")
#guard resolvedTillAndTend.additionalLandsThisTurn ⟨0⟩ == 1
#guard resolvedTillAndTend.landPlaysAllowed ⟨0⟩ == 2
#guard resolvedTillAndTend.canPlayLand ⟨0⟩

def exiledBeorn (g : Game) : GameObject :=
  match g.objects.find? (fun o => o.zone == .exile && o.name == "Beorn, Reluctant Host") with
  | some o => o
  | none => panic! "expected Beorn, Reluctant Host in exile"

#guard resolvedTillAndTend.mayPlayFromExile ⟨0⟩ (exiledBeorn resolvedTillAndTend)
#guard !resolvedTillAndTend.canCastAdventure ⟨0⟩ (exiledBeorn resolvedTillAndTend)
#guard resolvedTillAndTend.adventureExileForbidsRecast (exiledBeorn resolvedTillAndTend)

-- The CR 716.3d permission does not allow recasting as an Adventure.
#guard
  match resolvedTillAndTend.castSpell ⟨0⟩ (exiledBeorn resolvedTillAndTend).id true with
  | .error msg => mentions msg "may not cast that card as an Adventure"
  | .ok _ => false

/-- Play a land, resolve Till and Tend, then play a second land. -/
def beornTwoLandsSetup : Game :=
  let g := addToHand afterDraw beornReluctantHost ⟨0⟩
  let g := addToHand g forest ⟨0⟩
  let g := addToHand g forest ⟨0⟩
  let g := addToHand g forest ⟨0⟩
  withGreenMana g ⟨0⟩ 2

def afterFirstForestForBeorn : Game :=
  mustApply beornTwoLandsSetup ⟨0⟩
    (.playLand (handCardNamed beornTwoLandsSetup ⟨0⟩ "Forest").id)

#guard afterFirstForestForBeorn.loggedLandsPlayed ⟨0⟩ == 1
#guard !afterFirstForestForBeorn.canPlayLand ⟨0⟩

def resolvedTillAfterLand : Game :=
  let g := mustApply afterFirstForestForBeorn ⟨0⟩
    (.castAdventure (handCardNamed afterFirstForestForBeorn ⟨0⟩ "Beorn, Reluctant Host").id)
  passBoth (mustApply g ⟨0⟩ .pay)

#guard resolvedTillAfterLand.canPlayLand ⟨0⟩
#guard resolvedTillAfterLand.additionalLandsThisTurn ⟨0⟩ == 1
#guard resolvedTillAfterLand.landPlaysAllowed ⟨0⟩ == 2

def afterSecondForestForBeorn : Game :=
  mustApply resolvedTillAfterLand ⟨0⟩
    (.playLand (handCardNamed resolvedTillAfterLand ⟨0⟩ "Forest").id)

#guard afterSecondForestForBeorn.loggedLandsPlayed ⟨0⟩ == 2
#guard !afterSecondForestForBeorn.canPlayLand ⟨0⟩
#guard (afterSecondForestForBeorn.battlefield.filter (fun o => o.name == "Forest")).size == 2
#guard
  match afterSecondForestForBeorn.apply ⟨0⟩
      (.playLand (handCardNamed afterSecondForestForBeorn ⟨0⟩ "Forest").id) with
  | .error msg => mentions msg "Can't play a land now"
  | .ok _ => false

/-- Permission lasts past the end of the caster's next turn (CR 716.3d);
the extra land play does not. -/
def beornPermissionLater : Game :=
  let g := skipTo resolvedTillAndTend .end 80
  let g := passBoth g
  let g := skipTo g .end 80
  let g := passBoth g
  skipTo g .precombatMain 80

#guard beornPermissionLater.activePlayer == ⟨0⟩
#guard beornPermissionLater.mayPlayFromExile ⟨0⟩ (exiledBeorn beornPermissionLater)
#guard beornPermissionLater.additionalLandsThisTurn ⟨0⟩ == 0
#guard beornPermissionLater.loggedLandsPlayed ⟨0⟩ == 0
#guard beornPermissionLater.landPlaysAllowed ⟨0⟩ == 1

/-- Cast Beorn from exile as the creature (CR 716.3d). -/
def beornFromExileSetup : Game :=
  withGreenMana resolvedTillAndTend ⟨0⟩ 5

#guard beornFromExileSetup.canCast ⟨0⟩ (exiledBeorn beornFromExileSetup)

def proposedExiledBeorn : Game :=
  mustApply beornFromExileSetup ⟨0⟩ (.cast (exiledBeorn beornFromExileSetup).id)

#guard proposedExiledBeorn.pending == .activateManaAbilities ⟨0⟩
#guard proposedExiledBeorn.log.any (fun s => mentions s "begins casting Beorn, Reluctant Host")
#guard (proposedExiledBeorn.object! proposedExiledBeorn.stack.back!.objectId).name ==
  "Beorn, Reluctant Host"
#guard !(proposedExiledBeorn.object! proposedExiledBeorn.stack.back!.objectId).isAdventureSpell

def resolvedExiledBeorn : Game :=
  passBoth (mustApply proposedExiledBeorn ⟨0⟩ .pay)

#guard resolvedExiledBeorn.stack.isEmpty
#guard resolvedExiledBeorn.battlefield.any (fun o => o.name == "Beorn, Reluctant Host")
#guard KeywordAbility.hasTrample (namedPermanent resolvedExiledBeorn "Beorn, Reluctant Host").printed.keywords
#guard resolvedExiledBeorn.power
  (namedPermanent resolvedExiledBeorn "Beorn, Reluctant Host") == 5
#guard resolvedExiledBeorn.toughness
  (namedPermanent resolvedExiledBeorn "Beorn, Reluctant Host") == 5
#guard resolvedExiledBeorn.log.any (fun s =>
  mentions s "Beorn, Reluctant Host enters the battlefield")
#guard !(resolvedExiledBeorn.objects.any (fun o =>
  o.zone == .exile && o.name == "Beorn, Reluctant Host"))

/-- Casting the creature from hand still works. -/
def proposedBeornCreature : Game :=
  mustApply (withGreenMana beornSetup ⟨0⟩ 5) ⟨0⟩
    (.cast (handCardNamed beornSetup ⟨0⟩ "Beorn, Reluctant Host").id)

#guard proposedBeornCreature.pending == .activateManaAbilities ⟨0⟩
#guard proposedBeornCreature.log.any (fun s => mentions s "begins casting Beorn, Reluctant Host")
#guard (proposedBeornCreature.object! proposedBeornCreature.stack.back!.objectId).name ==
  "Beorn, Reluctant Host"

def resolvedBeornCreature : Game :=
  passBoth (mustApply proposedBeornCreature ⟨0⟩ .pay)

#guard KeywordAbility.hasTrample (namedPermanent resolvedBeornCreature "Beorn, Reluctant Host").printed.keywords
#guard resolvedBeornCreature.power
  (namedPermanent resolvedBeornCreature "Beorn, Reluctant Host") == 5

/-- Till and Tend is sorcery speed. -/
def beornAtEndStep : Game := skipTo beornSetup .end 80

#guard beornAtEndStep.step == .end
#guard
  match beornAtEndStep.apply ⟨0⟩
      (.castAdventure (handCardNamed beornAtEndStep ⟨0⟩ "Beorn, Reluctant Host").id) with
  | .error msg => mentions msg "has sorcery speed"
  | .ok _ => false

/-- Reversing an unpaid Adventure returns the creature card to hand. -/
def unpaidTillAndTend : Game :=
  let g := addToHand afterDraw beornReluctantHost ⟨0⟩
  mustApply g ⟨0⟩
    (.castAdventure (handCardNamed g ⟨0⟩ "Beorn, Reluctant Host").id)

def reversedTillAndTend : Game := mustApply unpaidTillAndTend ⟨0⟩ .pay

#guard reversedTillAndTend.stack.isEmpty
#guard (reversedTillAndTend.handObjects ⟨0⟩).any (fun o => o.name == "Beorn, Reluctant Host")
#guard reversedTillAndTend.log.any (fun s => mentions s "the casting is reversed")

/-- The heuristic casts Till and Tend when that is the playable spell. -/
def agentBeornOnly : Game :=
  let g := clearHandPlayedLand afterDraw ⟨0⟩
  withGreenMana (addToHand g beornReluctantHost ⟨0⟩) ⟨0⟩ 2

#guard
  match Agent.choose agentBeornOnly ⟨0⟩ with
  | some (.castAdventure id) =>
    (agentBeornOnly.object! id).name == "Beorn, Reluctant Host"
  | _ => false

/-- With enough mana, the heuristic casts Beorn as a creature. -/
def agentBeornCreatureOnly : Game :=
  let g := clearHandPlayedLand afterDraw ⟨0⟩
  withGreenMana (addToHand g beornReluctantHost ⟨0⟩) ⟨0⟩ 5

#guard
  match Agent.choose agentBeornCreatureOnly ⟨0⟩ with
  | some (.cast id) =>
    (agentBeornCreatureOnly.object! id).name == "Beorn, Reluctant Host"
  | _ => false

/-- A sorcery Adventure is an instant-or-sorcery spell (CR 716.3b / 601.2i). -/
def paidTillWithGuttersnipe : Game :=
  let g := addPermanent beornSetup guttersnipe ⟨0⟩ ⟨0⟩
  let g := mustApply g ⟨0⟩
    (.castAdventure (handCardNamed g ⟨0⟩ "Beorn, Reluctant Host").id)
  mustApply g ⟨0⟩ .pay

#guard paidTillWithGuttersnipe.stack.size == 2
#guard (paidTillWithGuttersnipe.object! paidTillWithGuttersnipe.stack.back!.objectId).triggeredAbility ==
  some (.onCastInstantOrSorceryDealDamageToEachOpponent 2)
#guard (paidTillWithGuttersnipe.object! paidTillWithGuttersnipe.stack[0]!.objectId).name ==
  "Till and Tend"
#guard paidTillWithGuttersnipe.log.any (fun s => mentions s "casts Till and Tend")
#guard paidTillWithGuttersnipe.log.any (fun s => mentions s "cast trigger is put on the stack")

def tillWithGuttersnipeResolved : Game :=
  passBoth (passBoth paidTillWithGuttersnipe)

#guard (tillWithGuttersnipeResolved.player ⟨1⟩).life == 18
#guard tillWithGuttersnipeResolved.additionalLandsThisTurn ⟨0⟩ == 1

/-- Chandra's Gray Ogre attacks; Nissa has Olog-hai Crusher with no Goblin or Orc. -/
def ogreVsCrusher : Game :=
  addPermanent (addPermanent started grayOgre ⟨0⟩ ⟨0⟩) ologHaiCrusher ⟨1⟩ ⟨1⟩

def ogreVsCrusherReadyToBlock : Game :=
  let g := passBoth (skipTo ogreVsCrusher .beginningOfCombat 80)
  let g := mustApply g ⟨0⟩ (.declareAttackers #[(namedPermanent g "Gray Ogre").id])
  passBoth g

#guard ogreVsCrusherReadyToBlock.pending == .declareBlockers
#guard
  let g := ogreVsCrusherReadyToBlock
  !g.canBlock (namedPermanent g "Olog-hai Crusher") (namedPermanent g "Gray Ogre")
#guard
  match ogreVsCrusherReadyToBlock.apply ⟨1⟩ (.declareBlockers #[(
    (namedPermanent ogreVsCrusherReadyToBlock "Olog-hai Crusher").id,
    (namedPermanent ogreVsCrusherReadyToBlock "Gray Ogre").id)]) with
  | .error msg => mentions msg "cannot block"
  | .ok _ => false

/-- Nissa's Goblin lets Olog-hai Crusher block. The Goblin need not block. -/
def ogreVsCrusherAndGoblin : Game :=
  addPermanent ogreVsCrusher ragingGoblin ⟨1⟩ ⟨1⟩

def ogreVsCrusherAndGoblinReadyToBlock : Game :=
  let g := passBoth (skipTo ogreVsCrusherAndGoblin .beginningOfCombat 80)
  let g := mustApply g ⟨0⟩ (.declareAttackers #[(namedPermanent g "Gray Ogre").id])
  passBoth g

#guard
  let g := ogreVsCrusherAndGoblinReadyToBlock
  g.canBlock (namedPermanent g "Olog-hai Crusher") (namedPermanent g "Gray Ogre")

def crusherBlocksOgre : Game :=
  let g := ogreVsCrusherAndGoblinReadyToBlock
  mustApply g ⟨1⟩ (.declareBlockers #[(
    (namedPermanent g "Olog-hai Crusher").id,
    (namedPermanent g "Gray Ogre").id)])

#guard (namedPermanent crusherBlocksOgre "Olog-hai Crusher").status.blocking ==
  #[(namedPermanent crusherBlocksOgre "Gray Ogre").id]
#guard (namedPermanent crusherBlocksOgre "Gray Ogre").status.blocked
#guard crusherBlocksOgre.log.any (fun s => mentions s "Olog-hai Crusher blocks Gray Ogre")

/-- A tapped Goblin still enables blocking (it does not have to block). -/
def ogreVsCrusherTappedGoblinReadyToBlock : Game :=
  let g := ogreVsCrusherAndGoblinReadyToBlock
  let goblin := namedPermanent g "Raging Goblin"
  setTapped g goblin.id true

#guard
  let g := ogreVsCrusherTappedGoblinReadyToBlock
  g.canBlock (namedPermanent g "Olog-hai Crusher") (namedPermanent g "Gray Ogre")
#guard !(ogreVsCrusherTappedGoblinReadyToBlock.canBlock
  (namedPermanent ogreVsCrusherTappedGoblinReadyToBlock "Raging Goblin")
  (namedPermanent ogreVsCrusherTappedGoblinReadyToBlock "Gray Ogre"))

/-- An Orc also enables blocking. -/
def ogreVsCrusherAndOrc : Game :=
  addPermanent ogreVsCrusher orcishSiegemaster ⟨1⟩ ⟨1⟩

def ogreVsCrusherAndOrcReadyToBlock : Game :=
  let g := passBoth (skipTo ogreVsCrusherAndOrc .beginningOfCombat 80)
  let g := mustApply g ⟨0⟩ (.declareAttackers #[(namedPermanent g "Gray Ogre").id])
  passBoth g

#guard
  let g := ogreVsCrusherAndOrcReadyToBlock
  g.canBlock (namedPermanent g "Olog-hai Crusher") (namedPermanent g "Gray Ogre")

/-- An opponent's Goblin does not enable blocking. -/
def ogreVsCrusherOppGoblin : Game :=
  addPermanent ogreVsCrusher ragingGoblin ⟨0⟩ ⟨0⟩

def ogreVsCrusherOppGoblinReadyToBlock : Game :=
  let g := passBoth (skipTo ogreVsCrusherOppGoblin .beginningOfCombat 80)
  let g := mustApply g ⟨0⟩ (.declareAttackers #[(namedPermanent g "Gray Ogre").id])
  passBoth g

#guard
  let g := ogreVsCrusherOppGoblinReadyToBlock
  !g.canBlock (namedPermanent g "Olog-hai Crusher") (namedPermanent g "Gray Ogre")

/-- Whether you control a Goblin or Orc is checked only when declaring blockers. -/
def crusherStillBlockingAfterGoblinLeaves : Game :=
  let g := crusherBlocksOgre
  let goblin := namedPermanent g "Raging Goblin"
  (g.move goblin.id (.graveyard ⟨1⟩) none).1

#guard !(crusherStillBlockingAfterGoblinLeaves.battlefield.any
  (fun o => o.name == "Raging Goblin"))
#guard (namedPermanent crusherStillBlockingAfterGoblinLeaves "Olog-hai Crusher").status.blocking ==
  #[(namedPermanent crusherStillBlockingAfterGoblinLeaves "Gray Ogre").id]

/-- A Goblin still does not let Crusher block a flyer. -/
def flyerVsCrusherAndGoblinReadyToBlock : Game :=
  let g := addPermanent (addPermanent (addPermanent started greatFierceBee ⟨0⟩ ⟨0⟩)
    ologHaiCrusher ⟨1⟩ ⟨1⟩) ragingGoblin ⟨1⟩ ⟨1⟩
  let g := passBoth (skipTo g .beginningOfCombat 80)
  let g := mustApply g ⟨0⟩ (.declareAttackers #[(namedPermanent g "Great Fierce Bee").id])
  passBoth g

#guard
  let g := flyerVsCrusherAndGoblinReadyToBlock
  !g.canBlock (namedPermanent g "Olog-hai Crusher") (namedPermanent g "Great Fierce Bee")

/-- Crusher can attack without a Goblin or Orc; printed trample assigns leftover. -/
def crusherReadyToAttack : Game :=
  passBoth (skipTo (addPermanent started ologHaiCrusher ⟨0⟩ ⟨0⟩) .beginningOfCombat 80)

#guard crusherReadyToAttack.canAttack (namedPermanent crusherReadyToAttack "Olog-hai Crusher")
#guard crusherReadyToAttack.hasTrample (namedPermanent crusherReadyToAttack "Olog-hai Crusher")

def afterCrusherTrample : Game :=
  let g := addPermanent (addPermanent started ologHaiCrusher ⟨0⟩ ⟨0⟩)
    grizzlyBears ⟨1⟩ ⟨1⟩
  let g := passBoth (skipTo g .beginningOfCombat 80)
  let g := mustApply g ⟨0⟩ (.declareAttackers #[(namedPermanent g "Olog-hai Crusher").id])
  let g := passBoth g
  let g := mustApply g ⟨1⟩ (.declareBlockers #[(
    (namedPermanent g "Grizzly Bears").id,
    (namedPermanent g "Olog-hai Crusher").id)])
  passBoth g

#guard afterCrusherTrample.log.any (fun s =>
  mentions s "Olog-hai Crusher deals 2 combat damage to Grizzly Bears")
#guard afterCrusherTrample.log.any (fun s =>
  mentions s "Olog-hai Crusher tramples for 2 to Nissa")
#guard (afterCrusherTrample.player ⟨1⟩).life == 18

end Mtg.Engine.Tests
end

/-! ## Consolidated from `Targets.lean` -/

section
/-!
# Optional and sequential spell targets.
-/

namespace Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

/- Meager Meal (Gollum adventure): up to one target creature, then target
player, in that card-text order (CR 601.2c / 115.1c). -/

#guard (Effect.plusOneUpToOneAndPlayerGainsLife 2).targetSpec ==
  .upToOneCreatureThenPlayer
#guard (Effect.plusOneUpToOneAndPlayerGainsLife 2).targetCount == 2
#guard
  match gollumSilentSlinker.adventure with
  | some adv => adv.spellEffect == some (Effect.plusOneUpToOneAndPlayerGainsLife 2)
  | none => false

/-- Gollum in hand, a creature you control, an opposing creature, and {B}. -/
def meagerMealSetup : Game :=
  let g := addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩
  let g := addPermanent g grayOgre ⟨1⟩ ⟨1⟩
  let g := readyMain (emptyHand g ⟨0⟩)
  withBlackMana (addToHand g gollumSilentSlinker ⟨0⟩) ⟨0⟩ 1

#guard meagerMealSetup.canCastAdventure ⟨0⟩
  (handCardNamed meagerMealSetup ⟨0⟩ "Gollum, Silent Slinker")
#guard meagerMealSetup.asSorcery? ⟨0⟩

/-- No creatures: the first “target” word is optional, so Meager Meal is still
legal (the player target remains). -/
def meagerMealNoCreature : Game :=
  let g := readyMain (emptyHand afterDraw ⟨0⟩)
  withBlackMana (addToHand g gollumSilentSlinker ⟨0⟩) ⟨0⟩ 1

#guard meagerMealNoCreature.canCastAdventure ⟨0⟩
  (handCardNamed meagerMealNoCreature ⟨0⟩ "Gollum, Silent Slinker")

def proposedMeagerMeal : Game :=
  mustApply meagerMealSetup ⟨0⟩
    (.castAdventure (handCardNamed meagerMealSetup ⟨0⟩ "Gollum, Silent Slinker").id)

#guard proposedMeagerMeal.pending == .chooseTargets ⟨0⟩
#guard (proposedMeagerMeal.object! proposedMeagerMeal.stack.back!.objectId).name ==
  "Meager Meal"
#guard (proposedMeagerMeal.object! proposedMeagerMeal.stack.back!.objectId).isAdventureSpell
#guard proposedMeagerMeal.stack.back!.targets.isEmpty
#guard proposedMeagerMeal.currentTargetSlot
  (proposedMeagerMeal.object! proposedMeagerMeal.stack.back!.objectId) == 0
#guard proposedMeagerMeal.canSkipCurrentOptionalSlot
  (proposedMeagerMeal.object! proposedMeagerMeal.stack.back!.objectId)
#guard proposedMeagerMeal.log.any (fun s => mentions s "begins casting Meager Meal")
#guard proposedMeagerMeal.log.any (fun s => mentions s "must choose a target (CR 601.2c)")

-- The first instance is the creature, not the player (card-text order).
#guard
  match proposedMeagerMeal.apply ⟨0⟩ (.target (Target.player ⟨0⟩)) with
  | .error msg => mentions msg "Illegal target"
  | .ok _ => false
#guard
  match proposedMeagerMeal.apply ⟨0⟩ (.target (Target.player ⟨1⟩)) with
  | .error msg => mentions msg "Illegal target"
  | .ok _ => false
#guard
  match proposedMeagerMeal.announceTargetChoices ⟨0⟩
      #[(Target.permanent (namedPermanent proposedMeagerMeal "Grizzly Bears").id, none),
        (Target.player ⟨0⟩, none)] with
  | .error msg => mentions msg "separately"
  | .ok _ => false

-- Distinct instances of “target” are announced sequentially (CR 601.2c).
#guard
  match Agent.choose proposedMeagerMeal ⟨0⟩ with
  | some (.target (Target.permanent tid)) =>
    (proposedMeagerMeal.object! tid).name == "Grizzly Bears"
  | _ => false

def meagerMealCreatureChosen : Game :=
  mustApply proposedMeagerMeal ⟨0⟩
    (.target (Target.permanent (namedPermanent proposedMeagerMeal "Grizzly Bears").id))

#guard meagerMealCreatureChosen.pending == .chooseTargets ⟨0⟩
#guard meagerMealCreatureChosen.proposedSpell.isSome
#guard meagerMealCreatureChosen.stack.back!.targets ==
  #[Target.permanent (namedPermanent meagerMealCreatureChosen "Grizzly Bears").id]
#guard meagerMealCreatureChosen.currentTargetSlot
  (meagerMealCreatureChosen.object! meagerMealCreatureChosen.stack.back!.objectId) == 1
#guard !meagerMealCreatureChosen.canSkipCurrentOptionalSlot
  (meagerMealCreatureChosen.object! meagerMealCreatureChosen.stack.back!.objectId)
#guard meagerMealCreatureChosen.log.any (fun s =>
  mentions s "chooses Grizzly Bears as a target (CR 601.2c)")

-- After the creature, only a player is legal.
#guard
  match meagerMealCreatureChosen.apply ⟨0⟩
      (.target (Target.permanent
        (namedPermanent meagerMealCreatureChosen "Gray Ogre").id)) with
  | .error msg => mentions msg "Illegal target"
  | .ok _ => false
#guard
  match meagerMealCreatureChosen.apply ⟨0⟩ .decline with
  | .error msg => mentions msg "requires a target"
  | .ok _ => false
#guard
  match Agent.choose meagerMealCreatureChosen ⟨0⟩ with
  | some (.target (Target.player q)) => q == ⟨0⟩
  | _ => false

def targetedMeagerMeal : Game :=
  mustApply meagerMealCreatureChosen ⟨0⟩ (.target (Target.player ⟨0⟩))

#guard targetedMeagerMeal.pending == .activateManaAbilities ⟨0⟩
#guard targetedMeagerMeal.stack.back!.targets ==
  #[Target.permanent (namedPermanent targetedMeagerMeal "Grizzly Bears").id,
    Target.player ⟨0⟩]

def paidMeagerMeal : Game := mustApply targetedMeagerMeal ⟨0⟩ .pay

#guard paidMeagerMeal.hasPriority ⟨0⟩
#guard paidMeagerMeal.log.any (fun s => mentions s "casts Meager Meal")

def resolvedMeagerMeal : Game := passBoth paidMeagerMeal

#guard resolvedMeagerMeal.stack.isEmpty
#guard (namedPermanent resolvedMeagerMeal "Grizzly Bears").status.plusOnePlusOne == 1
#guard (namedPermanent resolvedMeagerMeal "Gray Ogre").status.plusOnePlusOne == 0
#guard (resolvedMeagerMeal.player ⟨0⟩).life == 22
#guard (resolvedMeagerMeal.player ⟨1⟩).life == 20
#guard resolvedMeagerMeal.log.any (fun s =>
  mentions s "Grizzly Bears gets a +1/+1 counter")
#guard resolvedMeagerMeal.log.any (fun s => mentions s "Chandra gains 2 life")
#guard resolvedMeagerMeal.objects.any (fun o =>
  o.name == "Gollum, Silent Slinker" && o.zone == .exile)

/-- Decline the optional creature, then announce the player. -/
def meagerMealDeclinedCreature : Game :=
  mustApply proposedMeagerMeal ⟨0⟩ .decline

#guard meagerMealDeclinedCreature.pending == .chooseTargets ⟨0⟩
#guard meagerMealDeclinedCreature.stack.back!.targets.isEmpty
#guard meagerMealDeclinedCreature.stack.back!.skippedOptionalSlots == #[0]
#guard meagerMealDeclinedCreature.currentTargetSlot
  (meagerMealDeclinedCreature.object! meagerMealDeclinedCreature.stack.back!.objectId) == 1
#guard meagerMealDeclinedCreature.log.any (fun s =>
  mentions s "chooses no target (CR 603.3d / 601.2c)")
#guard
  match meagerMealDeclinedCreature.apply ⟨0⟩
      (.target (Target.permanent
        (namedPermanent meagerMealDeclinedCreature "Grizzly Bears").id)) with
  | .error msg => mentions msg "Illegal target"
  | .ok _ => false

def targetedMeagerMealNoCreature : Game :=
  mustApply meagerMealDeclinedCreature ⟨0⟩ (.target (Target.player ⟨1⟩))

#guard targetedMeagerMealNoCreature.pending == .activateManaAbilities ⟨0⟩
#guard targetedMeagerMealNoCreature.stack.back!.targets == #[Target.player ⟨1⟩]

def resolvedMeagerMealNoCreature : Game :=
  passBoth (mustApply targetedMeagerMealNoCreature ⟨0⟩ .pay)

#guard (namedPermanent resolvedMeagerMealNoCreature "Grizzly Bears").status.plusOnePlusOne == 0
#guard (resolvedMeagerMealNoCreature.player ⟨0⟩).life == 20
#guard (resolvedMeagerMealNoCreature.player ⟨1⟩).life == 22
#guard resolvedMeagerMealNoCreature.log.any (fun s => mentions s "Nissa gains 2 life")
#guard !resolvedMeagerMealNoCreature.log.any (fun s =>
  mentions s "gets a +1/+1 counter")

/-- With no creatures, the first slot is skipped automatically by the idle
path, then the player is announced. -/
def proposedMeagerMealNoCreature : Game :=
  mustApply meagerMealNoCreature ⟨0⟩
    (.castAdventure (handCardNamed meagerMealNoCreature ⟨0⟩ "Gollum, Silent Slinker").id)

#guard proposedMeagerMealNoCreature.pending == .chooseTargets ⟨0⟩
#guard proposedMeagerMealNoCreature.canSkipCurrentOptionalSlot
  (proposedMeagerMealNoCreature.object! proposedMeagerMealNoCreature.stack.back!.objectId)
#guard (proposedMeagerMealNoCreature.legalProposedTargets ⟨0⟩
  (proposedMeagerMealNoCreature.object! proposedMeagerMealNoCreature.stack.back!.objectId)).isEmpty
#guard
  match Agent.choose proposedMeagerMealNoCreature ⟨0⟩ with
  | some .decline => true
  | _ => false

def meagerMealNoCreatureAfterSkip : Game :=
  mustApply proposedMeagerMealNoCreature ⟨0⟩ .decline

#guard meagerMealNoCreatureAfterSkip.pending == .chooseTargets ⟨0⟩
#guard
  match Agent.choose meagerMealNoCreatureAfterSkip ⟨0⟩ with
  | some (.target (Target.player q)) => q == ⟨0⟩
  | _ => false

-- A creature that leaves before resolution does not stop the life gain (CR 608.2b).
#guard
  let dest := namedPermanent paidMeagerMeal "Grizzly Bears"
  let (g, _) := paidMeagerMeal.move dest.id (.graveyard dest.owner) none
  let g := passBoth g
  !g.battlefield.any (fun o => o.name == "Grizzly Bears") &&
    (g.player ⟨0⟩).life == 22 &&
    g.log.any (fun s => mentions s "Chandra gains 2 life")

#guard KeywordAbility.hasFirstStrike #[Keyword.firstStrike]
#guard KeywordAbility.hasIslandwalk #[Keyword.islandwalk]
#guard largeBear.manaCost.manaValue == 5
#guard
  let p := ManaPool.empty.add (.colored .black) 2 |>.add .colorless 3
  (p.pay? largeBear.manaCost).isSome
#guard
  let p := ManaPool.empty.add (.colored .green) 2 |>.add .colorless 3
  (p.pay? largeBear.manaCost).isSome
#guard
  let p := ManaPool.empty.add (.colored .red) 2 |>.add .colorless 3
  (p.pay? largeBear.manaCost).isNone

-- Phase 11: `*/*` CR 604.3 / 613.4a CDA creature spells on the stack evaluate
-- their actual CDA power/toughness for `.creatureSpellPTAtMost`, and Layer 4
-- type-changing effects feed `TargetSpec` / `objectHasCardType`.
#guard
  let cdaCreatureSpell : CardDef := {
    name := "Lands Avatar"
    types := #[.creature]
    subtypes := #[.avatar]
    staticAbilities := #[.powerToughnessEqualLandsYouControl]
  }
  let landCard : CardDef := { name := "Forest", types := #[.land], subtypes := #[.forest] }
  let gTwoLands := addPermanent (addPermanent afterDraw landCard ⟨1⟩ ⟨1⟩) landCard ⟨1⟩ ⟨1⟩
  let (gTwoStack, spellTwo) := gTwoLands.allocObject cdaCreatureSpell ⟨1⟩ .stack (some ⟨1⟩)
  let gTwoStack := gTwoStack.change (.pushStack { objectId := spellTwo.id, controller := ⟨1⟩, targets := #[] })
  let gFourLands := addPermanent (addPermanent gTwoLands landCard ⟨1⟩ ⟨1⟩) landCard ⟨1⟩ ⟨1⟩
  let (gFourStack, spellFour) := gFourLands.allocObject cdaCreatureSpell ⟨1⟩ .stack (some ⟨1⟩)
  let gFourStack := gFourStack.change (.pushStack { objectId := spellFour.id, controller := ⟨1⟩, targets := #[] })
  let rockCard : CardDef := { name := "Target Rock", types := #[.artifact] }
  let gAnim0 := addPermanent afterDraw rockCard ⟨0⟩ ⟨0⟩
  let rockObj := namedPermanent gAnim0 "Target Rock"
  let gAnim := gAnim0.createEffect
    (.layered (.objects #[rockObj.id]) (.types .add #[.creature] #[.golem] #[]) .untilEndOfTurn)
  gTwoStack.snapshotPower spellTwo == 2 &&
    gTwoStack.snapshotToughness spellTwo == 2 &&
    (gTwoStack.legalTargetsForSpec ⟨0⟩ .creatureSpell none).contains (.card spellTwo.id) &&
    (gTwoStack.legalTargetsForSpec ⟨0⟩ (.creatureSpellPTAtMost 2) none).contains (.card spellTwo.id) &&
    gFourStack.snapshotPower spellFour == 4 &&
    gFourStack.snapshotToughness spellFour == 4 &&
    !(gFourStack.legalTargetsForSpec ⟨0⟩ (.creatureSpellPTAtMost 2) none).contains (.card spellFour.id) &&
    (gAnim.legalTargetsForSpec ⟨0⟩ (.creatureYouControlSubtype .golem) none).contains (.permanent rockObj.id)

-- Phase 25 Item 2:
-- 1. `.upToTwoCreaturesTotalMvAtMost n` simultaneous announcement enforces `totalMv ≤ n`
--    (rejecting two 2-MV bears against cap 3 while accepting a 2-MV + 1-MV pair).
-- 2. `.twoNonlandsSharingType` lookahead filters out slot-0 nonlands with no type-mate.
-- 3. `effectHasEnoughTargets` rejects mandatory `targetCount == 2` spells/modes when only
--    1 legal target exists while keeping `allowsZeroTargets` ("up to") spells castable.
#guard
  let p0 : PlayerId := ⟨0⟩
  let mvCapSpell : CardDef := {
    name := "Mv Cap Grab"
    types := #[.sorcery]
    spellAbility := some { effect := {
      targets := (.upToTwoCreaturesTotalMvAtMost 3)
      body := .noop
    } }
  }
  let oneDrop : CardDef := {
    name := "Tiny Cub"
    manaCost := { symbols := #[.colored .green] }
    types := #[.creature]
    power := some (.fixed 1)
    toughness := some (.fixed 1)
  }
  let gMv0 := readyMain (emptyHand afterDraw p0)
  let gMv1 := addPermanent (addPermanent (addPermanent gMv0 grizzlyBears p0 p0) grizzlyBears ⟨1⟩ ⟨1⟩) oneDrop p0 p0
  let bears := gMv1.battlefield.filter (·.name == "Grizzly Bears")
  let cub := namedPermanent gMv1 "Tiny Cub"
  let gMvHand := addToHand gMv1 mvCapSpell p0
  let gMvProp := mustApply gMvHand p0 (.cast (handCardNamed gMvHand p0 "Mv Cap Grab").id)
  let overCapRejected :=
    match gMvProp.announceTargetChoices p0
        #[(Target.permanent bears[0]!.id, none), (Target.permanent bears[1]!.id, none)] with
    | .error _ => true
    | .ok _ => false
  let withinCapAccepted :=
    (gMvProp.announceTargetChoices p0
      #[(Target.permanent bears[0]!.id, none), (Target.permanent cub.id, none)]).isOk
  let shareSpell : CardDef := {
    name := "Twin Polish"
    types := #[.sorcery]
    spellAbility := some { effect := { targets := .twoNonlandsSharingType } }
  }
  let rockA : CardDef := { name := "Polish Rock A", types := #[.artifact] }
  let rockB : CardDef := { name := "Polish Rock B", types := #[.artifact] }
  let loneEnch : CardDef := { name := "Lone Seal", types := #[.enchantment] }
  let gSh0 := readyMain (emptyHand afterDraw p0)
  let gSh1 := addPermanent (addPermanent (addPermanent gSh0 rockA p0 p0) rockB p0 p0) loneEnch p0 p0
  let rA := (namedPermanent gSh1 "Polish Rock A").id
  let rB := (namedPermanent gSh1 "Polish Rock B").id
  let enchId := (namedPermanent gSh1 "Lone Seal").id
  let gShHand := addToHand gSh1 shareSpell p0
  let gShProp := mustApply gShHand p0 (.cast (handCardNamed gShHand p0 "Twin Polish").id)
  let slot0Legal := gShProp.legalProposedTargets p0 (gShProp.object! gShProp.stack.back!.objectId)
  let lookaheadOk :=
    slot0Legal.contains (.permanent rA) &&
    slot0Legal.contains (.permanent rB) &&
    !slot0Legal.contains (.permanent enchId)
  let twoArtsSpell : CardDef := {
    name := "Dual Tinker"
    types := #[.sorcery]
    spellAbility := some { effect := { targets := .twoArtifactsYouControl } }
  }
  let gOneArt := addToHand (addPermanent (readyMain (emptyHand afterDraw p0)) rockA p0 p0) twoArtsSpell p0
  let oneArtCard := handCardNamed gOneArt p0 "Dual Tinker"
  let gTwoArt := addPermanent gOneArt rockB p0 p0
  let twoArtCard := handCardNamed gTwoArt p0 "Dual Tinker"
  let enoughTargetsOk :=
    !gOneArt.canCastFrontFace p0 oneArtCard &&
    gTwoArt.canCastFrontFace p0 twoArtCard &&
    gMvHand.canCastFrontFace p0 (handCardNamed gMvHand p0 "Mv Cap Grab")
  overCapRejected && withinCapAccepted && lookaheadOk && enoughTargetsOk

-- Phase 3 (Unified TargetSpec):
-- 1. All 5 `GroupTargetConstraint` variants in `satisfiesGroupConstraint` / `legalTargetsForSpec`:
--    - `shareCharacteristic .color` enforces CR 105.2c (two colorless objects never share a color);
--    - `shareCharacteristic .creatureType` / `.subtype`;
--    - `distinctControllers`;
--    - `distinctNames` (CR 201.2a: nameless face-down permanents have no name and never collide);
--    - `distinctCardTypes` (bipartite matching on multi-type Artifact Creature + Creature).
-- 2. CR 112.1 stack-ability vs spell separation (`TargetSpec.spell` vs `TargetDomain.stackAbility`).
-- 3. CR 108.2 / 111.6 graveyard token exclusion (`.isKind .card` rejects tokens in graveyard).
-- 4. CR 115.4 `anyTarget` vs `anyOtherTarget` (excludes `sourceId`).
-- 5. Layer-3 `HasTextChange TargetSpec` updates both legal targets and `ToOracle` rendering.
#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let redGoblin : CardDef :=
    creature "Red Goblin" { symbols := #[.colored .red] } #[.goblin] 1 1
  let redElf : CardDef :=
    creature "Red Elf" { symbols := #[.colored .red] } #[.elf] 1 1
  let colorlessRockA : CardDef := { name := "Colorless Rock A", types := #[.artifact] }
  let colorlessRockB : CardDef := { name := "Colorless Rock B", types := #[.artifact] }
  let artCreature : CardDef := {
    name := "Artifact Construct"
    types := #[.artifact, .creature]
    subtypes := #[.construct]
    power := some (.fixed 2)
    toughness := some (.fixed 2)
  }
  let g0 := readyMain (emptyHand afterDraw p0)
  let g1 :=
    addPermanent (addPermanent (addPermanent (addPermanent (addPermanent (addPermanent g0
      redGoblin p0 p0) redElf p1 p1) colorlessRockA p0 p0) colorlessRockB p1 p1) artCreature p0 p0) grizzlyBears p0 p0
  let gobId := (namedPermanent g1 "Red Goblin").id
  let elfId := (namedPermanent g1 "Red Elf").id
  let rAId := (namedPermanent g1 "Colorless Rock A").id
  let rBId := (namedPermanent g1 "Colorless Rock B").id
  let acId := (namedPermanent g1 "Artifact Construct").id
  let bearId := (namedPermanent g1 "Grizzly Bears").id
  -- 1a. `shareCharacteristic .color` (CR 105.2c: colorless never shares a color)
  let shareColorOk :=
    g1.satisfiesGroupConstraint p0 none (.shareCharacteristic .color) #[.permanent gobId, .permanent elfId] &&
    !g1.satisfiesGroupConstraint p0 none (.shareCharacteristic .color) #[.permanent rAId, .permanent rBId] &&
    !g1.satisfiesGroupConstraint p0 none (.shareCharacteristic .color) #[.permanent gobId, .permanent rAId]
  -- 1b. `shareCharacteristic .creatureType` & `.subtype`
  let redGoblin2 : CardDef :=
    creature "Red Goblin 2" { symbols := #[.colored .red] } #[.goblin] 1 1
  let gSub := addPermanent g1 redGoblin2 p0 p0
  let gob2Id := (namedPermanent gSub "Red Goblin 2").id
  let shareSubtypeOk :=
    gSub.satisfiesGroupConstraint p0 none (.shareCharacteristic .creatureType) #[.permanent gobId, .permanent gob2Id] &&
    !gSub.satisfiesGroupConstraint p0 none (.shareCharacteristic .creatureType) #[.permanent gobId, .permanent elfId] &&
    gSub.satisfiesGroupConstraint p0 none (.shareCharacteristic .subtype) #[.permanent gobId, .permanent gob2Id]
  -- 1c. `distinctControllers`
  let distinctCtrlOk :=
    g1.satisfiesGroupConstraint p0 none .distinctControllers #[.permanent gobId, .permanent elfId] &&
    !g1.satisfiesGroupConstraint p0 none .distinctControllers #[.permanent gobId, .permanent bearId]
  -- 1d. `distinctNames` (including CR 201.2a nameless face-down permanents)
  let gName := addPermanent g1 grizzlyBears p1 p1
  let allBears := gName.battlefield.filter (·.name == "Grizzly Bears")
  let gFd :=
    insertObject (insertObject g0 grizzlyBears p0 .battlefield (some p0) { faceDown := true })
      grizzlyBears p1 .battlefield (some p1) { faceDown := true }
  let fdBears := gFd.battlefield.filter (·.status.faceDown)
  let distinctNameOk :=
    gName.satisfiesGroupConstraint p0 none .distinctNames #[.permanent gobId, .permanent bearId] &&
    !gName.satisfiesGroupConstraint p0 none .distinctNames #[.permanent allBears[0]!.id, .permanent allBears[1]!.id] &&
    gFd.satisfiesGroupConstraint p0 none .distinctNames #[.permanent fdBears[0]!.id, .permanent fdBears[1]!.id]
  -- 1e. `distinctCardTypes` (bipartite matching: Artifact Creature + Creature -> Artifact/Creature)
  let distinctTypesOk :=
    g1.satisfiesGroupConstraint p0 none .distinctCardTypes #[.permanent acId, .permanent bearId] &&
    g1.satisfiesGroupConstraint p0 none .distinctCardTypes #[.permanent acId, .permanent rAId] &&
    !g1.satisfiesGroupConstraint p0 none .distinctCardTypes #[.permanent rAId, .permanent rBId] &&
    !g1.satisfiesGroupConstraint p0 none .distinctCardTypes #[.permanent gobId, .permanent bearId]
  -- 2. CR 112.1 stack ability vs spell
  let (gSt1, spellObj) := g1.allocObject lightningBolt p1 .stack (some p1)
  let gSt1 := gSt1.change (.pushStack { objectId := spellObj.id, controller := p1, targets := #[] })
  let (gSt2, abObj) := gSt1.putStackAbility (gSt1.object! gobId) p0 (abilityEffect := some (Effect.abilityDraw 1))
  let stackSpells := gSt2.legalTargetsForSpec p0 .spell none
  let stackAbs := gSt2.legalTargetsForSpec p0 (.stackAbilityFromSource .creature) none
  let stackSepOk :=
    stackSpells.contains (.card spellObj.id) &&
    !stackSpells.contains (.card abObj.id) &&
    stackAbs.contains (.card abObj.id) &&
    !stackAbs.contains (.card spellObj.id)
  -- 3. CR 108.2 / 111.6 graveyard token exclusion
  let tokDef : CardDef := { grizzlyBears with name := "Bear Token", isToken := true }
  let gGy := insertObject (insertObject g0 grizzlyBears p0 (.graveyard p0)) tokDef p0 (.graveyard p0)
  let gyCardId := (gGy.objects.find? (fun o => o.zone == .graveyard p0 && o.name == "Grizzly Bears")).get!.id
  let gyTokId := (gGy.objects.find? (fun o => o.zone == .graveyard p0 && o.name == "Bear Token")).get!.id
  let gyLegal := gGy.legalTargetsForSpec p0 .creatureCardInYourGraveyard none
  let gyTokenExcludedOk :=
    gyLegal.contains (.card gyCardId) && !gyLegal.contains (.card gyTokId)
  -- 4. CR 115.4 `anyTarget` vs `anyOtherTarget`
  let anyLegal := g1.legalTargetsForSpec p0 .anyTarget (some gobId)
  let anyOtherLegal := g1.legalTargetsForSpec p0 .anyOtherTarget (some gobId)
  let anyTargetOk :=
    anyLegal.contains (.permanent gobId) &&
    anyLegal.contains (.player p1) &&
    !anyOtherLegal.contains (.permanent gobId) &&
    anyOtherLegal.contains (.permanent bearId) &&
    anyOtherLegal.contains (.player p1)
  -- 5. Layer-3 `HasTextChange TargetSpec` updates both legal targets and `ToOracle`
  let elfSpec : TargetSpec := .creatureYouControlSubtype .elf
  let tcSpec : TargetSpec := HasTextChange.applyTextChanges #[.replaceCreatureType .elf .goblin] elfSpec
  let gL3 := addPermanent (addPermanent g0 redElf p0 p0) redGoblin p0 p0
  let l3ElfId := (namedPermanent gL3 "Red Elf").id
  let l3GobId := (namedPermanent gL3 "Red Goblin").id
  let l3Legal := gL3.legalTargetsForSpec p0 tcSpec none
  let layer3Ok :=
    tcSpec.noun == "target Goblin you control" &&
    l3Legal.contains (.permanent l3GobId) &&
    !l3Legal.contains (.permanent l3ElfId)
  shareColorOk && shareSubtypeOk && distinctCtrlOk && distinctNameOk &&
    distinctTypesOk && stackSepOk && gyTokenExcludedOk && anyTargetOk && layer3Ok

-- Phase 3 review regression: CR 115.5 stack abilities and copies cannot target themselves,
-- while still keeping `sourceId` for `"another"` permanent exclusions.
#guard
  let p0 : PlayerId := ⟨0⟩
  let echoDef : CardDef := {
    creature "Echo Test" { symbols := #[.generic 2] } #[.human] 2 2 with
    activatedAbilities := #[
      { cost := CostSpec.empty, effect := Effect.copyControlledAbility .creature },
      { cost := CostSpec.empty, effect := Effect.mkAbility .anotherCreature (Instruction.tap (.target 0)) }
    ]
  }
  let otherCreature : CardDef :=
    creature "Bear Source" { symbols := #[.generic 2] } #[.bear] 2 2
  let g0 := readyMain (emptyHand afterDraw p0)
  let g1 := addPermanent (addPermanent g0 echoDef p0 p0) otherCreature p0 p0
  let echoId := (namedPermanent g1 "Echo Test").id
  let bearId := (namedPermanent g1 "Bear Source").id
  let (g2, ab0) := g1.putStackAbility (g1.object! bearId) p0 (abilityEffect := some (Effect.abilityDraw 1))
  -- 1. Activating Echo's copy ability puts `ab1` on the stack with `sourceId = some echoId`.
  --    CR 115.5: `ab1` cannot be offered or accepted as a target of itself.
  let gAct :=
    match g2.activateAbility p0 echoId 0 with
    | .ok g' => g'
    | .error e => panic! e
  let ab1Id := gAct.proposedSpell.get!.spellId
  let ab1Obj := gAct.object! ab1Id
  let proposedLegal := gAct.legalProposedTargets p0 ab1Obj
  let selfExcludedAtAnnounce :=
    proposedLegal.contains (.card ab0.id) &&
    !proposedLegal.contains (.card ab1Id) &&
    !(gAct.announceTarget p0 (.card ab1Id)).isOk
  let gAnnounced :=
    match gAct.announceTarget p0 (.card ab0.id) with
    | .ok g' => g'
    | .error e => panic! e
  -- 2. Copying `ab1` on the stack (CR 707.10c) keeps `sourceId = some echoId`,
  --    yet the copy (`copyId`) cannot target itself via `validTargetArrayForEntry`
  --    or `answerResolutionChoice (.newTargetsForCopies #[copyId])`, while `ab0`/`ab1` are legal.
  let (gCopied, copyId?) := gAnnounced.copyStackSpellWithId (gAnnounced.object! ab1Id) p0
  let copyId := copyId?.get!
  let copyObj := gCopied.object! copyId
  let copyEntry := (gCopied.stackEntry? copyId).get!
  let copySpec := gCopied.targetSpecOf copyObj
  let copySelfExcluded :=
    !gCopied.validTargetArrayForEntry copyEntry copyObj copySpec #[.card copyId] (allowUnchangedIllegal := true) &&
    gCopied.validTargetArrayForEntry copyEntry copyObj copySpec #[.card ab0.id] (allowUnchangedIllegal := true) &&
    gCopied.validTargetArrayForEntry copyEntry copyObj copySpec #[.card ab1Id] (allowUnchangedIllegal := true)
  let gPrompt := gCopied.beginResolutionChoice p0 (.retargetStackObjects #[copyId]) "Choose new target"
  let copyRetargetChoiceOk :=
    !(gPrompt.answerResolutionChoice p0 (.objects #[copyId])).isOk &&
    (gPrompt.answerResolutionChoice p0 (.objects #[ab1Id])).isOk
  -- 3. `sourceId` is still preserved for `"another"` when activating ability 1 (`anotherCreature`).
  let gAnother :=
    match g2.activateAbility p0 echoId 1 with
    | .ok g' => g'
    | .error e => panic! e
  let abAnother := gAnother.object! gAnother.proposedSpell.get!.spellId
  let anotherLegal := gAnother.legalProposedTargets p0 abAnother
  let anotherPreserved :=
    anotherLegal.contains (.permanent bearId) &&
    !anotherLegal.contains (.permanent echoId)
  selfExcludedAtAnnounce && copySelfExcluded && copyRetargetChoiceOk && anotherPreserved

-- Phase 3 review regression: `"for each player, ... that player controls"` parses with
-- `PlayerFilter.thatPlayer` (never `.seat 0`) and expands into one concrete slot per player
-- (including the caster), checking each player's seat independently.
#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  match Parser.parseTargetSpec "for each player, up to one target creature that player controls",
        Parser.parseTargetSpec "for each player, target creature that player controls" with
  | some optSpec, some reqSpec =>
    let optEff : Effect := { targets := optSpec, body := Instruction.tap (.target 0) }
    let reqEff : Effect := { targets := reqSpec, body := Instruction.tap (.target 0) }
    let g0 := readyMain (emptyHand afterDraw p0)
    let gOnlyP0 := addPermanent g0 grizzlyBears p0 p0
    let gBoth := addPermanent gOnlyP0 grizzlyBears p1 p1
    let p0Bear := (gBoth.permanentsOf p0)[0]!.id
    let p1Bear := (gBoth.permanentsOf p1)[0]!.id
    let expOpt := gBoth.expandEachOpponentEffect p0 optEff
    let expReq := gBoth.expandEachOpponentEffect p0 reqEff
    let slotsOk :=
      expOpt.targetSpec.slots.size == 2 &&
      expReq.targetSpec.slots.size == 2 &&
      expOpt.targetSpec.slots.all (·.forEach?.isNone) &&
      gBoth.legalTargetsForSlot p0 expReq.targetSpec.slots[0]! none == #[.permanent p0Bear] &&
      gBoth.legalTargetsForSlot p0 expReq.targetSpec.slots[1]! none == #[.permanent p1Bear]
    -- Mandatory `"for each player"` requires a legal target for BOTH `p0` and `p1`.
    let enoughTargetsOk :=
      !gOnlyP0.effectHasEnoughTargets p0 reqEff none &&
      gBoth.effectHasEnoughTargets p0 reqEff none &&
      gOnlyP0.effectHasEnoughTargets p0 optEff none
    -- Casting a spell with `reqEff` prompts slot 0 (`p0`'s creature), then slot 1 (`p1`'s creature).
    let spellCard : CardDef := {
      name := "Each Player Tap", types := #[.sorcery], spellAbility := some { effect := reqEff }}
    let (gHand, spellObj) := gBoth.allocObject spellCard p0 (.hand p0)
    let gCast :=
      match gHand.castSpell p0 spellObj.id with
      | .ok g' => g'
      | .error e => panic! e
    let stackSpell := gCast.object! gCast.proposedSpell.get!.spellId
    let slot0Legal := gCast.legalProposedTargets p0 stackSpell
    let gAfterSlot0 :=
      match gCast.announceTarget p0 (.permanent p0Bear) with
      | .ok g' => g'
      | .error e => panic! e
    let slot1Legal := gAfterSlot0.legalProposedTargets p0 (gAfterSlot0.object! stackSpell.id)
    let announceFlowOk :=
      slot0Legal == #[.permanent p0Bear] &&
      slot1Legal == #[.permanent p1Bear] &&
      (gAfterSlot0.announceTarget p0 (.permanent p1Bear)).isOk
    slotsOk && enoughTargetsOk && announceFlowOk
  | _, _ => false

end Mtg.Engine.Tests
end
