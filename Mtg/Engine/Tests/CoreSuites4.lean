import Mtg.Engine.Agent
import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.Hobbit
import Mtg.Engine.Catalog.HobbitEternal
import Mtg.Engine.Game
import Mtg.Engine.Tests.Builders
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.SharedFixtures

/-! ## Consolidated from `Removal.lean` -/

section
/-!
# Unblockable, exile-instead, Ferocious, and draw-and-lose-life.
-/

namespace Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

/- Rogue's Passage: {T}: Add {C} and {4}, {T}: target creature can't be blocked. -/

def passageAbility : ActivatedAbility :=
  roguesPassage.activatedAbilities[1]!

/-- Passage, Gray Ogre, and opposing Bears; {4} in the pool; land drop used. -/
def passageReady : Game :=
  let g := addPermanent afterDraw roguesPassage ⟨0⟩ ⟨0⟩
  let g := addPermanent g grayOgre ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨1⟩ ⟨1⟩
  withRedMana (g.recordLandPlayed ⟨0⟩) ⟨0⟩ 4

def passageSource (g : Game) : GameObject :=
  namedPermanent g "Rogue's Passage"

#guard passageAbility.effect == Effect.targetCantBeBlockedThisTurn
#guard passageAbility.cost.tap
#guard passageAbility.cost.mana == ManaCost.ofGeneric 4
#guard passageAbility.effect.requiresTarget
#guard passageAbility.timing == .instant
#guard passageReady.canActivate ⟨0⟩ (passageSource passageReady) passageAbility
#guard !(passageReady.canActivate ⟨1⟩ (passageSource passageReady) passageAbility)
#guard (passageReady.player ⟨0⟩).manaPool.canPay passageAbility.cost.mana
#guard roguesPassage.manaAbilities == #[.colorless]

-- Cannot activate with no creature in play.
#guard
  let g := addPermanent afterDraw roguesPassage ⟨0⟩ ⟨0⟩
  let g := withRedMana g ⟨0⟩ 4
  !g.canActivate ⟨0⟩ (namedPermanent g "Rogue's Passage") passageAbility

-- Cannot activate while the land is tapped.
#guard
  let o := passageSource passageReady
  let g := setTapped passageReady o.id true
  !g.canActivate ⟨0⟩ (namedPermanent g "Rogue's Passage") passageAbility

-- Instant-speed: Passage can activate during the end step.
#guard
  let g := skipTo passageReady .end 80
  g.step == .end && g.canActivate ⟨0⟩ (passageSource g) passageAbility

-- The {T}: Add {C} mana ability still works when the land is untapped.
#guard
  match passageReady.tapForMana ⟨0⟩ (passageSource passageReady).id .colorless with
  | .ok g =>
    (g.player ⟨0⟩).manaPool.get .colorless >= 1 &&
      (namedPermanent g "Rogue's Passage").status.tapped
  | .error _ => false

-- The heuristic does not dump {4} in the main phase.
#guard
  match Agent.choose passageReady ⟨0⟩ with
  | some (.activate id 1) => (passageReady.object! id).name != "Rogue's Passage"
  | _ => true

def proposedPassage : Game :=
  mustApply passageReady ⟨0⟩ (.activate (passageSource passageReady).id 1)

#guard
  match proposedPassage.pending with
  | .chooseTargets ⟨0⟩ => true
  | _ => false
#guard proposedPassage.proposedSpell.isSome
#guard proposedPassage.stack.size == 1
#guard (proposedPassage.object! proposedPassage.stack.back!.objectId).abilityEffect ==
  some (Effect.targetCantBeBlockedThisTurn)
#guard (namedPermanent proposedPassage "Rogue's Passage").isOnBattlefield
#guard !(namedPermanent proposedPassage "Rogue's Passage").status.tapped
#guard proposedPassage.log.any (fun s => mentions s "begins activating Rogue's Passage")
#guard proposedPassage.log.any (fun s => mentions s "must choose a target (CR 601.2c)")

-- Opponent cannot choose Chandra's target.
#guard
  match proposedPassage.apply ⟨1⟩
      (.target (Target.permanent (namedPermanent proposedPassage "Gray Ogre").id)) with
  | .error msg => mentions msg "may choose targets"
  | .ok _ => false

-- The heuristic targets Chandra's creature, not Nissa's.
#guard
  match Agent.choose proposedPassage ⟨0⟩ with
  | some (.target (Target.permanent tid)) =>
    (proposedPassage.object! tid).name == "Gray Ogre"
  | _ => false

def targetedPassage : Game :=
  mustApply proposedPassage ⟨0⟩
    (.target (Target.permanent (namedPermanent proposedPassage "Gray Ogre").id))

#guard targetedPassage.pending == .activateManaAbilities ⟨0⟩
#guard targetedPassage.stack.back!.targets ==
  #[Target.permanent (namedPermanent targetedPassage "Gray Ogre").id]
#guard targetedPassage.log.any (fun s => mentions s "chooses Gray Ogre as a target")

-- Cannot tap Passage for mana while its {T} is part of the activation cost.
#guard
  match targetedPassage.tapForMana ⟨0⟩ (passageSource targetedPassage).id .colorless with
  | .error msg => mentions msg "needed to pay"
  | .ok _ => false

-- Opponent cannot pay Chandra's activation.
#guard
  match targetedPassage.apply ⟨1⟩ .pay with
  | .error msg => mentions msg "Only Chandra"
  | .ok _ => false

def paidPassage : Game := mustApply targetedPassage ⟨0⟩ .pay

#guard paidPassage.hasPriority ⟨0⟩
#guard paidPassage.stack.size == 1
#guard (namedPermanent paidPassage "Rogue's Passage").status.tapped
#guard !paidPassage.hasCantBeBlocked (namedPermanent paidPassage "Gray Ogre")
#guard paidPassage.log.any (fun s => mentions s "activates Rogue's Passage")

def passageResolved : Game := passBoth paidPassage

#guard passageResolved.stack.isEmpty
#guard passageResolved.hasCantBeBlocked (namedPermanent passageResolved "Gray Ogre")
#guard !passageResolved.hasCantBeBlocked (namedPermanent passageResolved "Grizzly Bears")
#guard passageResolved.log.any (fun s => mentions s "Gray Ogre can't be blocked this turn")

-- Targeting an opponent's creature is legal.
#guard
  let g := mustApply proposedPassage ⟨0⟩
    (.target (Target.permanent (namedPermanent proposedPassage "Grizzly Bears").id))
  g.stack.back!.targets ==
    #[Target.permanent (namedPermanent g "Grizzly Bears").id]

-- Hexproof makes an opposing creature an illegal target (CR 702.11b).
#guard
  let bears := namedPermanent proposedPassage "Grizzly Bears"
  let g := proposedPassage.createEffect (.keywordsUntilEot bears.id #[Keyword.hexproof])
  match g.apply ⟨0⟩
      (.target (Target.permanent (namedPermanent g "Grizzly Bears").id)) with
  | .error msg => mentions msg "Illegal target"
  | .ok _ => false

/-- If the target leaves before the ability resolves, it does nothing. -/
def passageTargetGone : Game :=
  let id := (namedPermanent paidPassage "Gray Ogre").id
  let (g, _) := paidPassage.move id (.graveyard ⟨0⟩) none
  passBoth g

#guard passageTargetGone.log.any (fun s => mentions s "no longer in play")
#guard !(passageTargetGone.battlefield.any (fun o => o.name == "Gray Ogre"))

/-- The can't-be-blocked grant wears off in cleanup. -/
def afterPassageCleanup : Game :=
  passBoth (skipTo passageResolved .end 80)

#guard !afterPassageCleanup.hasCantBeBlocked
  (namedPermanent afterPassageCleanup "Gray Ogre")

/-- Gray Ogre attacks after becoming unblockable; Bears cannot block. -/
def passageOgreAttacking : Game :=
  let g := passBoth (skipTo passageResolved .beginningOfCombat 80)
  mustApply g ⟨0⟩ (.declareAttackers #[(namedPermanent g "Gray Ogre").id])

def passageReadyToBlock : Game := passBoth passageOgreAttacking

#guard passageReadyToBlock.pending == .declareBlockers
#guard !passageReadyToBlock.canBlock
  (namedPermanent passageReadyToBlock "Grizzly Bears")
  (namedPermanent passageReadyToBlock "Gray Ogre")
#guard
  match passageReadyToBlock.apply ⟨1⟩ (.declareBlockers #[(
    (namedPermanent passageReadyToBlock "Grizzly Bears").id,
    (namedPermanent passageReadyToBlock "Gray Ogre").id)]) with
  | .error msg => mentions msg "cannot block"
  | .ok _ => false

def passageUnblockedDamage : Game :=
  passBoth (mustApply passageReadyToBlock ⟨1⟩ (.declareBlockers #[]))

#guard (passageUnblockedDamage.player ⟨1⟩).life == 18
#guard passageUnblockedDamage.log.any (fun s =>
  mentions s "Gray Ogre deals 2 combat damage to Nissa")
#guard !passageUnblockedDamage.log.any (fun s =>
  mentions s "Grizzly Bears blocks Gray Ogre")

/-- After attackers are declared, the heuristic activates Passage with {4} in the pool. -/
def passageAfterAttack : Game :=
  let g := passBoth (skipTo passageReady .beginningOfCombat 80)
  let g := mustApply g ⟨0⟩ (.declareAttackers #[(namedPermanent g "Gray Ogre").id])
  withRedMana g ⟨0⟩ 4

#guard passageAfterAttack.hasPriority ⟨0⟩
#guard (namedPermanent passageAfterAttack "Gray Ogre").status.attacking
#guard
  match Agent.choose passageAfterAttack ⟨0⟩ with
  | some (.activate id 1) => id == (passageSource passageAfterAttack).id
  | _ => false

/-- Three Mountains plus Passage is not enough {4} once Passage must stay untapped. -/
def passageThreeMountainsAttacking : Game :=
  let g := clearHandPlayedLand afterDraw ⟨0⟩
  let g := addPermanent g roguesPassage ⟨0⟩ ⟨0⟩
  let g := addPermanent g grayOgre ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨1⟩ ⟨1⟩
  let g := addUntappedLand g mountain
  let g := addUntappedLand g mountain
  let g := addUntappedLand g mountain
  let g := passBoth (skipTo g .beginningOfCombat 80)
  mustApply g ⟨0⟩ (.declareAttackers #[(namedPermanent g "Gray Ogre").id])

#guard
  (passageThreeMountainsAttacking.availableMana ⟨0⟩).canPay (ManaCost.ofGeneric 4)
#guard
  !(passageThreeMountainsAttacking.availableManaExcept ⟨0⟩
    (some (passageSource passageThreeMountainsAttacking).id)).canPay (ManaCost.ofGeneric 4)
#guard
  match Agent.choose passageThreeMountainsAttacking ⟨0⟩ with
  | some (.activate id 1) => (passageThreeMountainsAttacking.object! id).name != "Rogue's Passage"
  | _ => true

/-- Four Mountains plus Passage: the heuristic activates and taps Mountains, not Passage. -/
def passageFourMountainsAttacking : Game :=
  let g := addUntappedLand passageThreeMountainsAttacking mountain
  g

#guard
  (passageFourMountainsAttacking.availableManaExcept ⟨0⟩
    (some (passageSource passageFourMountainsAttacking).id)).canPay (ManaCost.ofGeneric 4)
#guard
  match Agent.choose passageFourMountainsAttacking ⟨0⟩ with
  | some (.activate id 1) => id == (passageSource passageFourMountainsAttacking).id
  | _ => false

def targetedPassageFromLands : Game :=
  let g := mustApply passageFourMountainsAttacking ⟨0⟩
    (.activate (passageSource passageFourMountainsAttacking).id 1)
  mustApply g ⟨0⟩
    (.target (Target.permanent (namedPermanent g "Gray Ogre").id))

#guard targetedPassageFromLands.pending == .activateManaAbilities ⟨0⟩
#guard
  match Agent.choose targetedPassageFromLands ⟨0⟩ with
  | some (.tapForMana id _) =>
    (targetedPassageFromLands.object! id).name != "Rogue's Passage"
  | _ => false

/- Smite the Deathless: 3 damage, lose indestructible until EOT, exile if it
would die this turn (CR 702.12 / 614.1 / 700.4). -/

def indestructibleFlyer : CardDef :=
  creature "Indestructible Flyer" ManaCost.empty #[] 4 4
    (keywords := #[Keyword.flying, Keyword.indestructible])

def indestructibleZero : CardDef :=
  creature "Indestructible Zero" ManaCost.empty #[] 0 0
    (keywords := #[Keyword.indestructible])

#guard smiteTheDeathless.isInstant
#guard smiteTheDeathless.requiresTarget
#guard smiteTheDeathless.spellEffect == some (Effect.dealDamageLoseIndestructibleExile 3)
#guard smiteSetup.canCast ⟨0⟩ (handCardNamed smiteSetup ⟨0⟩ "Smite the Deathless")
#guard smiteSetup.asSorcery? ⟨0⟩
#guard (smiteSetup.legalTargets ⟨0⟩ (Effect.dealDamageLoseIndestructibleExile 3)).size == 1

-- Cannot cast with no creature on the battlefield.
#guard
  let g := withRedMana (addToHand afterDraw smiteTheDeathless ⟨0⟩) ⟨0⟩ 2
  !g.canCast ⟨0⟩ (handCardNamed g ⟨0⟩ "Smite the Deathless")
#guard
  let g := withRedMana (addToHand afterDraw smiteTheDeathless ⟨0⟩) ⟨0⟩ 2
  match g.apply ⟨0⟩ (.cast (handCardNamed g ⟨0⟩ "Smite the Deathless").id) with
  | .error msg => mentions msg "requires a target"
  | .ok _ => false

#guard
  match proposedSmite.pending with
  | .chooseTargets ⟨0⟩ => true
  | _ => false
#guard proposedSmite.log.any (fun s => mentions s "begins casting Smite the Deathless")
#guard proposedSmite.log.any (fun s => mentions s "must choose a target (CR 601.2c)")

-- Smite cannot target a player.
#guard
  match proposedSmite.apply ⟨0⟩ (.target (Target.player ⟨1⟩)) with
  | .error msg => mentions msg "Illegal target"
  | .ok _ => false

-- The heuristic targets an opposing creature.
#guard
  match Agent.choose proposedSmite ⟨0⟩ with
  | some (.target (Target.permanent tid)) =>
    (proposedSmite.object! tid).name == "Grizzly Bears"
  | _ => false

def paidSmite : Game :=
  let g := mustApply proposedSmite ⟨0⟩
    (.target (Target.permanent (namedPermanent proposedSmite "Grizzly Bears").id))
  mustApply g ⟨0⟩ .pay

#guard paidSmite.hasPriority ⟨0⟩
#guard paidSmite.log.any (fun s => mentions s "casts Smite the Deathless")

def resolvedSmiteOnBears : Game := passBoth paidSmite

#guard resolvedSmiteOnBears.stack.isEmpty
#guard !(resolvedSmiteOnBears.battlefield.any (fun o => o.name == "Grizzly Bears"))
#guard resolvedSmiteOnBears.objects.any (fun o =>
  o.name == "Grizzly Bears" && o.zone == .exile)
#guard !(resolvedSmiteOnBears.objects.any (fun o =>
  o.name == "Grizzly Bears" && o.zone == .graveyard ⟨1⟩))
#guard resolvedSmiteOnBears.log.any (fun s =>
  mentions s "Smite the Deathless deals 3 damage to Grizzly Bears")
#guard resolvedSmiteOnBears.log.any (fun s =>
  mentions s "loses indestructible until end of turn")
#guard resolvedSmiteOnBears.log.any (fun s =>
  mentions s "If Grizzly Bears would die this turn, exile it instead")
#guard resolvedSmiteOnBears.log.any (fun s => mentions s "dies from lethal damage")
#guard resolvedSmiteOnBears.log.any (fun s => mentions s "is exiled instead of dying")
#guard (resolvedSmiteOnBears.player ⟨0⟩).graveyard.any (fun id =>
  (resolvedSmiteOnBears.object! id).name == "Smite the Deathless")

/-- 3 damage is not lethal to a 4-toughness creature; the replacement lasts. -/
def resolvedSmiteOnWurm : Game :=
  let g := smiteOn crawWurm
  let g := mustApply g ⟨0⟩ (.cast (handCardNamed g ⟨0⟩ "Smite the Deathless").id)
  let g := mustApply g ⟨0⟩
    (.target (Target.permanent (namedPermanent g "Craw Wurm").id))
  passBoth (mustApply g ⟨0⟩ .pay)

#guard resolvedSmiteOnWurm.battlefield.any (fun o => o.name == "Craw Wurm")
#guard (namedPermanent resolvedSmiteOnWurm "Craw Wurm").status.damage == 3
#guard resolvedSmiteOnWurm.untilEotLosesIndestructible (namedPermanent resolvedSmiteOnWurm "Craw Wurm")
#guard resolvedSmiteOnWurm.untilEotExileIfDies (namedPermanent resolvedSmiteOnWurm "Craw Wurm")
#guard !resolvedSmiteOnWurm.objects.any (fun o =>
  o.name == "Craw Wurm" && o.zone == .exile)

/-- Later this turn, 0 toughness is replaced by exile. -/
def smiteWurmThenZeroToughness : Game :=
  let o := namedPermanent resolvedSmiteOnWurm "Craw Wurm"
  let g := resolvedSmiteOnWurm.createEffect (.pump o.id 0 (-4))
  g.receivePriority ⟨0⟩

#guard !(smiteWurmThenZeroToughness.battlefield.any (fun o => o.name == "Craw Wurm"))
#guard smiteWurmThenZeroToughness.objects.any (fun o =>
  o.name == "Craw Wurm" && o.zone == .exile)
#guard smiteWurmThenZeroToughness.log.any (fun s => mentions s "dies (toughness 0)")
#guard smiteWurmThenZeroToughness.log.any (fun s => mentions s "is exiled instead of dying")

/-- The until-EOT flags and marked damage wear off in cleanup. -/
def afterSmiteWurmCleanup : Game :=
  passBoth (skipTo resolvedSmiteOnWurm .end 80)

#guard (namedPermanent afterSmiteWurmCleanup "Craw Wurm").status.damage == 0
#guard !(afterSmiteWurmCleanup.untilEotLosesIndestructible (namedPermanent afterSmiteWurmCleanup "Craw Wurm"))
#guard !(afterSmiteWurmCleanup.untilEotExileIfDies (namedPermanent afterSmiteWurmCleanup "Craw Wurm"))

/- `.replace .diesThisTurn .exile`: lethal damage exiles the creature, and
nonlethal damage leaves the replacement in place. -/

def exileIfDiesOnBears : Game :=
  let g := addPermanent afterDraw grizzlyBears ⟨1⟩ ⟨1⟩
  let g := g.applyEffect ⟨0⟩ (Effect.dealDamageToCreatureExileIfDies 3)
    #[Target.permanent (namedPermanent g "Grizzly Bears").id]
  g.receivePriority ⟨0⟩

#guard !(exileIfDiesOnBears.battlefield.any (fun o => o.name == "Grizzly Bears"))
#guard exileIfDiesOnBears.objects.any (fun o =>
  o.name == "Grizzly Bears" && o.zone == .exile)
#guard !(exileIfDiesOnBears.objects.any (fun o =>
  o.name == "Grizzly Bears" && o.zone == .graveyard ⟨1⟩))
#guard exileIfDiesOnBears.log.any (fun s => mentions s "is exiled instead of dying")

def exileIfDiesOnWurm : Game :=
  let g := addPermanent afterDraw crawWurm ⟨1⟩ ⟨1⟩
  g.applyEffect ⟨0⟩ (Effect.dealDamageToCreatureExileIfDies 3)
    #[Target.permanent (namedPermanent g "Craw Wurm").id]

#guard exileIfDiesOnWurm.battlefield.any (fun o => o.name == "Craw Wurm")
#guard (namedPermanent exileIfDiesOnWurm "Craw Wurm").status.damage == 3
#guard exileIfDiesOnWurm.untilEotExileIfDies (namedPermanent exileIfDiesOnWurm "Craw Wurm")

/-- Printed indestructible ignores lethal damage (CR 702.12b / 704.5g). -/
def indestructibleSurvivesDamage : Game :=
  let g := addPermanent afterDraw indestructibleBeast ⟨1⟩ ⟨1⟩
  let g := g.applyEffect ⟨0⟩ (Effect.dealDamage 3)
    #[Target.permanent (namedPermanent g "Indestructible Beast").id]
  g.receivePriority ⟨0⟩

#guard indestructibleSurvivesDamage.battlefield.any (fun o =>
  o.name == "Indestructible Beast")
#guard (namedPermanent indestructibleSurvivesDamage "Indestructible Beast").status.damage == 3
#guard indestructibleSurvivesDamage.hasIndestructible
  (namedPermanent indestructibleSurvivesDamage "Indestructible Beast")
#guard !indestructibleSurvivesDamage.log.any (fun s => mentions s "dies from lethal damage")

/-- Indestructible does not save a creature with 0 toughness (CR 704.5f). -/
def indestructibleZeroDies : Game :=
  let g := addPermanent afterDraw indestructibleZero ⟨1⟩ ⟨1⟩
  g.receivePriority ⟨0⟩

#guard !(indestructibleZeroDies.battlefield.any (fun o => o.name == "Indestructible Zero"))
#guard indestructibleZeroDies.objects.any (fun o =>
  o.name == "Indestructible Zero" && o.zone == .graveyard ⟨1⟩)
#guard indestructibleZeroDies.log.any (fun s => mentions s "dies (toughness 0)")
#guard !indestructibleZeroDies.log.any (fun s => mentions s "exiled instead")

/-- Destroy does nothing to an indestructible creature (CR 702.12b). -/
def destroyIndestructibleFlyer : Game :=
  let g := addPermanent afterDraw indestructibleFlyer ⟨1⟩ ⟨1⟩
  g.applyEffect ⟨0⟩ (Effect.destroyCreatureWithFlying)
    #[Target.permanent (namedPermanent g "Indestructible Flyer").id]

#guard destroyIndestructibleFlyer.battlefield.any (fun o =>
  o.name == "Indestructible Flyer")
#guard destroyIndestructibleFlyer.log.any (fun s =>
  mentions s "is indestructible and isn't destroyed")
#guard !destroyIndestructibleFlyer.log.any (fun s =>
  mentions s "Indestructible Flyer is destroyed")

/-- Smite strips indestructible from a 2/2 and exiles it to lethal damage. -/
def resolvedSmiteOnIndestructibleBeast : Game :=
  let g := smiteOn indestructibleBeast
  let g := mustApply g ⟨0⟩ (.cast (handCardNamed g ⟨0⟩ "Smite the Deathless").id)
  let g := mustApply g ⟨0⟩
    (.target (Target.permanent (namedPermanent g "Indestructible Beast").id))
  passBoth (mustApply g ⟨0⟩ .pay)

#guard !(resolvedSmiteOnIndestructibleBeast.battlefield.any (fun o =>
  o.name == "Indestructible Beast"))
#guard resolvedSmiteOnIndestructibleBeast.objects.any (fun o =>
  o.name == "Indestructible Beast" && o.zone == .exile)
#guard resolvedSmiteOnIndestructibleBeast.log.any (fun s =>
  mentions s "is exiled instead of dying")

/-- After Smite, a 4/4 flyer can be destroyed and is exiled instead of dying. -/
def resolvedSmiteOnIndestructibleFlyer : Game :=
  let g := smiteOn indestructibleFlyer
  let g := mustApply g ⟨0⟩ (.cast (handCardNamed g ⟨0⟩ "Smite the Deathless").id)
  let g := mustApply g ⟨0⟩
    (.target (Target.permanent (namedPermanent g "Indestructible Flyer").id))
  passBoth (mustApply g ⟨0⟩ .pay)

#guard resolvedSmiteOnIndestructibleFlyer.battlefield.any (fun o =>
  o.name == "Indestructible Flyer")
#guard !resolvedSmiteOnIndestructibleFlyer.hasIndestructible
  (namedPermanent resolvedSmiteOnIndestructibleFlyer "Indestructible Flyer")
#guard (namedPermanent resolvedSmiteOnIndestructibleFlyer "Indestructible Flyer").status.damage
  == 3
#guard KeywordAbility.hasFlying (resolvedSmiteOnIndestructibleFlyer.effectiveKeywords
  (namedPermanent resolvedSmiteOnIndestructibleFlyer "Indestructible Flyer"))
#guard !KeywordAbility.hasIndestructible (resolvedSmiteOnIndestructibleFlyer.effectiveKeywords
  (namedPermanent resolvedSmiteOnIndestructibleFlyer "Indestructible Flyer"))

def smiteFlyerThenDestroy : Game :=
  resolvedSmiteOnIndestructibleFlyer.applyEffect ⟨0⟩ (Effect.destroyCreatureWithFlying)
    #[Target.permanent
      (namedPermanent resolvedSmiteOnIndestructibleFlyer "Indestructible Flyer").id]

#guard !(smiteFlyerThenDestroy.battlefield.any (fun o => o.name == "Indestructible Flyer"))
#guard smiteFlyerThenDestroy.objects.any (fun o =>
  o.name == "Indestructible Flyer" && o.zone == .exile)
#guard smiteFlyerThenDestroy.log.any (fun s => mentions s "is destroyed")
#guard smiteFlyerThenDestroy.log.any (fun s => mentions s "is exiled instead of dying")

/-- Exile-instead-of-dying means dies triggers do not go on the stack
(CR 700.4 / 614.6). -/
def smiteOnFireleaper : Game :=
  let g := addPermanent afterDraw goblinFireleaper ⟨1⟩ ⟨1⟩
  let g := addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩
  withRedMana (addToHand g smiteTheDeathless ⟨0⟩) ⟨0⟩ 2

def resolvedSmiteOnFireleaper : Game :=
  let g := mustApply smiteOnFireleaper ⟨0⟩
    (.cast (handCardNamed smiteOnFireleaper ⟨0⟩ "Smite the Deathless").id)
  let g := mustApply g ⟨0⟩
    (.target (Target.permanent (namedPermanent g "Goblin Fireleaper").id))
  passBoth (mustApply g ⟨0⟩ .pay)

#guard resolvedSmiteOnFireleaper.objects.any (fun o =>
  o.name == "Goblin Fireleaper" && o.zone == .exile)
#guard resolvedSmiteOnFireleaper.stack.isEmpty
#guard !resolvedSmiteOnFireleaper.log.any (fun s => mentions s "dies trigger")
#guard resolvedSmiteOnFireleaper.battlefield.any (fun o => o.name == "Grizzly Bears")
#guard (namedPermanent resolvedSmiteOnFireleaper "Grizzly Bears").status.damage == 0

/-- How many Wolf tokens are on the battlefield. -/
def wolfCount (g : Game) : Nat :=
  g.battlefield.filter (fun o => o.name == "Wolf") |>.size

/-- Resolve Head of the Hunt's reflexive Wolf trigger, if it is waiting. -/
def wolvesAfterReflexive (g : Game) : Nat :=
  let waiting := g.waitingTriggers.any (fun w =>
    w.ability.effect.toNotation.contains "2/2 green Wolf")
  let g := if waiting then passBoth (g.receivePriority ⟨0⟩) else g
  wolfCount g

/-!
CR 614.6: if an event is replaced, it never happens. A modified event occurs
instead, which may in turn trigger abilities. Impossible instructions of that
modified event are ignored.
-/

#guard headExilesPreyBeeSilent.objects.any (fun o =>
  o.name == "Grizzly Bears" && o.zone == .exile)
#guard !(headExilesPreyBeeSilent.objects.any (fun o =>
  o.name == "Grizzly Bears" &&
    match o.zone with | .graveyard _ => true | _ => false))
#guard headExilesPreyBeeSilent.battlefield.any (fun o => o.name == "Great Fierce Bee")
#guard countWaitingAbility headExilesPreyBeeSilent
  (.onOneOrMoreOtherCreaturesDieScry 1) == 0
#guard headExilesPreyBeeSilent.loggedCreatureDeaths == 0
#guard wolfCount headExilesPreyBeeSilent == 0
#guard wolvesAfterReflexive headExilesPreyBeeSilent == 1
#guard headExilesPreyBeeSilent.log.any (fun s => mentions s "CR 614.6")

/-- Bee itself dying does not see an opposing creature that was exiled instead
of dying. The Bee did die, so a creature death is recorded. -/
def beeDiesWhileHeadExilesPrey : Game :=
  let g := addPermanent afterDraw greatFierceBee ⟨0⟩ ⟨0⟩
  let g := addPermanent g headOfTheHunt ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨1⟩ ⟨1⟩
  let g := withLethal g "Great Fierce Bee"
  (withLethal g "Grizzly Bears").checkSBA

#guard beeDiesWhileHeadExilesPrey.objects.any (fun o =>
  o.name == "Grizzly Bears" && o.zone == .exile)
#guard beeDiesWhileHeadExilesPrey.objects.any (fun o =>
  o.name == "Great Fierce Bee" &&
    match o.zone with | .graveyard _ => true | _ => false)
#guard countWaitingAbility beeDiesWhileHeadExilesPrey
  (.onOneOrMoreOtherCreaturesDieScry 1) == 0
#guard beeDiesWhileHeadExilesPrey.loggedCreatureDeaths > 0
#guard wolfCount beeDiesWhileHeadExilesPrey == 0
#guard wolvesAfterReflexive beeDiesWhileHeadExilesPrey == 1

/-- Simultaneous death of Head of the Hunt still replaces the opposing death
and creates exactly one Wolf from the snapshot source. -/
def headDiesWithPreyOneWolf : Game :=
  let g := addPermanent afterDraw headOfTheHunt ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨1⟩ ⟨1⟩
  let g := withLethal g "Head of the Hunt"
  (withLethal g "Grizzly Bears").checkSBA

#guard headDiesWithPreyOneWolf.objects.any (fun o =>
  o.name == "Grizzly Bears" && o.zone == .exile)
#guard headDiesWithPreyOneWolf.objects.any (fun o =>
  o.name == "Head of the Hunt" &&
    match o.zone with | .graveyard _ => true | _ => false)
#guard wolfCount headDiesWithPreyOneWolf == 0
#guard wolvesAfterReflexive headDiesWithPreyOneWolf == 1

/-- The modified exile/leave event still triggers leaves-the-battlefield
abilities (CR 614.6). Fiend Hunter's return is a trigger, not an immediate
one-shot. -/
def hunterExiledInsteadLeaves : Game :=
  let g := addPermanent afterDraw fiendHunter ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨1⟩ ⟨1⟩
  let hunter := namedPermanent g "Fiend Hunter"
  let g := g.exileSearchedLinkedLoop ⟨0⟩ #[(namedPermanent g "Grizzly Bears").id] (some hunter.id)
  let hunter := namedPermanent g "Fiend Hunter"
  let g := g.createEffect (.exileIfDiesUntilEot hunter.id)
  (g.move (namedPermanent g "Fiend Hunter").id (.graveyard ⟨0⟩) none).1

#guard hunterExiledInsteadLeaves.objects.any (fun o =>
  o.name == "Fiend Hunter" && o.zone == .exile)
#guard hunterExiledInsteadLeaves.objects.any (fun o =>
  o.name == "Grizzly Bears" && o.zone == .exile)
#guard countWaitingAbility hunterExiledInsteadLeaves .onLeaveReturnExiled == 1
#guard hunterExiledInsteadLeaves.loggedCreatureDeaths == 0

/-- CR 614.6: an impossible instruction of a modified event is ignored. An
Aura that cannot attach legally stays in exile. -/
def auraReturnImpossibleIgnored : Game :=
  let g := addPermanent afterDraw banishingLight ⟨0⟩ ⟨0⟩
  let g := addPermanent g fogOnTheBarrowDowns ⟨1⟩ ⟨1⟩
  let light := namedPermanent g "Banishing Light"
  let g := g.exileUntilSourceLeaves (some light.id)
    (namedPermanent g "Fog on the Barrow-Downs")
  (g.move (namedPermanent g "Banishing Light").id (.graveyard ⟨0⟩) none).1

#guard auraReturnImpossibleIgnored.objects.any (fun o =>
  o.name == "Fog on the Barrow-Downs" && o.zone == .exile)
#guard !auraReturnImpossibleIgnored.battlefield.any (fun o =>
  o.name == "Fog on the Barrow-Downs")
#guard auraReturnImpossibleIgnored.log.any (fun s => mentions s "CR 614.6")

/-- The heuristic casts Smite when it is the playable spell. -/
def agentSmite : Game :=
  let g := clearHandPlayedLand afterDraw ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨1⟩ ⟨1⟩
  withRedMana (addToHand g smiteTheDeathless ⟨0⟩) ⟨0⟩ 2

#guard
  match Agent.choose agentSmite ⟨0⟩ with
  | some (.cast id) => (agentSmite.object! id).name == "Smite the Deathless"
  | _ => false

/- Ravening Warg: deathtouch (CR 702.2 / 704.5h) and Ferocious attack-gain-life. -/

#guard KeywordAbility.hasDeathtouch raveningWarg.keywords
#guard raveningWarg.triggeredAbilities == #[.onAttackFerociousGainLife 2]
#guard raveningWarg.power == some (.fixed 2)
#guard raveningWarg.toughness == some (.fixed 2)
#guard withWarg.hasDeathtouch (namedPermanent withWarg "Ravening Warg")
#guard KeywordAbility.hasDeathtouch (withWarg.effectiveKeywords (namedPermanent withWarg "Ravening Warg"))
#guard withWarg.power (namedPermanent withWarg "Ravening Warg") == 2

/-- Alone, Ravening Warg is 2/2, so Ferocious does not trigger. -/
def wargAloneAttackDeclared : Game :=
  let g := passBoth (skipTo withWarg .beginningOfCombat 80)
  mustApply g ⟨0⟩ (.declareAttackers #[(namedPermanent g "Ravening Warg").id])

#guard wargAloneAttackDeclared.stack.isEmpty
#guard !wargAloneAttackDeclared.log.any (fun s => mentions s "attack trigger")
#guard (namedPermanent wargAloneAttackDeclared "Ravening Warg").status.attacking
#guard (wargAloneAttackDeclared.player ⟨0⟩).life == 20

/-- A 3-power creature you control is not enough for Ferocious. -/
def wargAndGiant : Game :=
  addPermanent withWarg hillGiant ⟨0⟩ ⟨0⟩

def wargAttackWithGiant : Game :=
  let g := passBoth (skipTo wargAndGiant .beginningOfCombat 80)
  mustApply g ⟨0⟩ (.declareAttackers #[(namedPermanent g "Ravening Warg").id])

#guard wargAttackWithGiant.stack.isEmpty
#guard !wargAttackWithGiant.log.any (fun s => mentions s "attack trigger")
#guard wargAndGiant.greatestPowerAmongCreatures ⟨0⟩ == 3

/-- An opponent's 4-power creature does not enable Ferocious. -/
def wargVsOppBaloth : Game :=
  addPermanent withWarg rumblingBaloth ⟨1⟩ ⟨1⟩

def wargAttackVsOppBaloth : Game :=
  let g := passBoth (skipTo wargVsOppBaloth .beginningOfCombat 80)
  mustApply g ⟨0⟩ (.declareAttackers #[(namedPermanent g "Ravening Warg").id])

#guard wargAttackVsOppBaloth.stack.isEmpty
#guard !wargAttackVsOppBaloth.log.any (fun s => mentions s "attack trigger")
#guard wargVsOppBaloth.greatestPowerAmongCreatures ⟨0⟩ == 2
#guard wargVsOppBaloth.greatestPowerAmongCreatures ⟨1⟩ == 4

/-- A 4-power creature you control makes Ferocious trigger. -/
def wargAndBaloth : Game :=
  addPermanent withWarg rumblingBaloth ⟨0⟩ ⟨0⟩

#guard wargAndBaloth.greatestPowerAmongCreatures ⟨0⟩ == 4
#guard wargAndBaloth.triggerConditionHolds ⟨0⟩ (.onAttackFerociousGainLife 2)
#guard !withWarg.triggerConditionHolds ⟨0⟩ (.onAttackFerociousGainLife 2)
#guard withWarg.triggerConditionHolds ⟨0⟩ (.onAttackScry 1)

def wargFerociousDeclared : Game :=
  let g := passBoth (skipTo wargAndBaloth .beginningOfCombat 80)
  mustApply g ⟨0⟩ (.declareAttackers #[(namedPermanent g "Ravening Warg").id])

#guard wargFerociousDeclared.stack.size == 1
#guard (wargFerociousDeclared.object! wargFerociousDeclared.stack.back!.objectId).name ==
  "Ravening Warg's ability"
#guard (wargFerociousDeclared.object! wargFerociousDeclared.stack.back!.objectId).triggeredAbility ==
  some (.onAttackFerociousGainLife 2)
#guard (wargFerociousDeclared.object! wargFerociousDeclared.stack.back!.objectId).sourceId ==
  some (namedPermanent wargFerociousDeclared "Ravening Warg").id
#guard wargFerociousDeclared.log.any (fun s => mentions s "attack trigger is put on the stack")
#guard wargFerociousDeclared.hasPriority ⟨0⟩
#guard (namedPermanent wargFerociousDeclared "Ravening Warg").status.attacking
#guard !(namedPermanent wargFerociousDeclared "Rumbling Baloth").status.attacking

def wargFerociousResolved : Game := passBoth wargFerociousDeclared

#guard wargFerociousResolved.stack.isEmpty
#guard (wargFerociousResolved.player ⟨0⟩).life == 22
#guard wargFerociousResolved.log.any (fun s => mentions s "Chandra gains 2 life (22 life)")
#guard wargFerociousResolved.battlefield.any (fun o => o.name == "Ravening Warg")

/-- The 4-power creature need not attack; another creature attacking without the
Warg does not trigger Ferocious. -/
def balothAttacksWhileWargIdle : Game :=
  let g := passBoth (skipTo wargAndBaloth .beginningOfCombat 80)
  mustApply g ⟨0⟩ (.declareAttackers #[(namedPermanent g "Rumbling Baloth").id])

#guard balothAttacksWhileWargIdle.stack.isEmpty
#guard !balothAttacksWhileWargIdle.log.any (fun s => mentions s "attack trigger")
#guard (namedPermanent balothAttacksWhileWargIdle "Rumbling Baloth").status.attacking
#guard !(namedPermanent balothAttacksWhileWargIdle "Ravening Warg").status.attacking

/-- Ferocious is not rechecked on resolution (CR 603.4). -/
def wargFerociousBalothGone : Game :=
  let id := (namedPermanent wargFerociousDeclared "Rumbling Baloth").id
  let (g, _) := wargFerociousDeclared.move id (.graveyard ⟨0⟩) none
  passBoth g

#guard (wargFerociousBalothGone.player ⟨0⟩).life == 22
#guard !(wargFerociousBalothGone.battlefield.any (fun o => o.name == "Rumbling Baloth"))
#guard wargFerociousBalothGone.log.any (fun s => mentions s "Chandra gains 2 life (22 life)")

/-- The trigger still gains life if Ravening Warg has left (CR 113.7a). -/
def wargFerociousSourceGone : Game :=
  let id := (namedPermanent wargFerociousDeclared "Ravening Warg").id
  let (g, _) := wargFerociousDeclared.move id (.graveyard ⟨0⟩) none
  passBoth g

#guard (wargFerociousSourceGone.player ⟨0⟩).life == 22
#guard !(wargFerociousSourceGone.battlefield.any (fun o => o.name == "Ravening Warg"))
#guard wargFerociousSourceGone.log.any (fun s => mentions s "Chandra gains 2 life (22 life)")

/-- Ravening Warg itself at power 4 or greater also enables Ferocious. -/
def wargPumpedToFive : Game :=
  let o := namedPermanent withWarg "Ravening Warg"
  withWarg.createEffect (.pump o.id 3 3)

#guard wargPumpedToFive.power (namedPermanent wargPumpedToFive "Ravening Warg") == 5
#guard wargPumpedToFive.triggerConditionHolds ⟨0⟩ (.onAttackFerociousGainLife 2)

def wargPumpedAttackDeclared : Game :=
  let g := passBoth (skipTo wargPumpedToFive .beginningOfCombat 80)
  mustApply g ⟨0⟩ (.declareAttackers #[(namedPermanent g "Ravening Warg").id])

#guard wargPumpedAttackDeclared.stack.size == 1
#guard (wargPumpedAttackDeclared.object! wargPumpedAttackDeclared.stack.back!.objectId).triggeredAbility ==
  some (.onAttackFerociousGainLife 2)

def wargPumpedAttackResolved : Game := passBoth wargPumpedAttackDeclared

#guard (wargPumpedAttackResolved.player ⟨0⟩).life == 22

/-- 2 deathtouch combat damage destroys a 3/3 (CR 704.5h); the Warg dies to 3. -/
def wargVsGiant : Game :=
  addPermanent withWarg hillGiant ⟨1⟩ ⟨1⟩

def wargVsGiantAfterDamage : Game :=
  let g := passBoth (skipTo wargVsGiant .beginningOfCombat 80)
  let g := mustApply g ⟨0⟩ (.declareAttackers #[(namedPermanent g "Ravening Warg").id])
  let g := passBoth g
  let g := mustApply g ⟨1⟩ (.declareBlockers #[(
    (namedPermanent g "Hill Giant").id,
    (namedPermanent g "Ravening Warg").id)])
  passBoth g

#guard !(wargVsGiantAfterDamage.battlefield.any (fun o => o.name == "Hill Giant"))
#guard !(wargVsGiantAfterDamage.battlefield.any (fun o => o.name == "Ravening Warg"))
#guard wargVsGiantAfterDamage.objects.any (fun o =>
  o.name == "Hill Giant" && o.zone == .graveyard ⟨1⟩)
#guard wargVsGiantAfterDamage.objects.any (fun o =>
  o.name == "Ravening Warg" && o.zone == .graveyard ⟨0⟩)
#guard wargVsGiantAfterDamage.log.any (fun s =>
  mentions s "Ravening Warg deals 2 combat damage to Hill Giant")
#guard wargVsGiantAfterDamage.log.any (fun s => mentions s "Hill Giant dies from deathtouch")
#guard wargVsGiantAfterDamage.log.any (fun s =>
  mentions s "Ravening Warg dies from lethal damage")

/-- Without deathtouch, 2 damage does not kill a 3/3. -/
def ogreVsGiantAfterDamage : Game :=
  let g := addPermanent (addPermanent started grayOgre ⟨0⟩ ⟨0⟩) hillGiant ⟨1⟩ ⟨1⟩
  let g := passBoth (skipTo g .beginningOfCombat 80)
  let g := mustApply g ⟨0⟩ (.declareAttackers #[(namedPermanent g "Gray Ogre").id])
  let g := passBoth g
  let g := mustApply g ⟨1⟩ (.declareBlockers #[(
    (namedPermanent g "Hill Giant").id,
    (namedPermanent g "Gray Ogre").id)])
  passBoth g

#guard ogreVsGiantAfterDamage.battlefield.any (fun o => o.name == "Hill Giant")
#guard !(ogreVsGiantAfterDamage.battlefield.any (fun o => o.name == "Gray Ogre"))
#guard (namedPermanent ogreVsGiantAfterDamage "Hill Giant").status.damage == 2
#guard !ogreVsGiantAfterDamage.log.any (fun s => mentions s "dies from deathtouch")

/-- Indestructible ignores deathtouch (CR 702.12b / 704.5h); the flag clears. -/
def wargVsIndestructibleFlyer : Game :=
  addPermanent withWarg indestructibleFlyer ⟨1⟩ ⟨1⟩

def wargVsIndestructibleAfterDamage : Game :=
  let g := passBoth (skipTo wargVsIndestructibleFlyer .beginningOfCombat 80)
  let g := mustApply g ⟨0⟩ (.declareAttackers #[(namedPermanent g "Ravening Warg").id])
  let g := passBoth g
  let g := mustApply g ⟨1⟩ (.declareBlockers #[(
    (namedPermanent g "Indestructible Flyer").id,
    (namedPermanent g "Ravening Warg").id)])
  passBoth g

#guard wargVsIndestructibleAfterDamage.battlefield.any (fun o =>
  o.name == "Indestructible Flyer")
#guard !(wargVsIndestructibleAfterDamage.battlefield.any (fun o =>
  o.name == "Ravening Warg"))
#guard (namedPermanent wargVsIndestructibleAfterDamage "Indestructible Flyer").status.damage == 2
#guard !(wargVsIndestructibleAfterDamage.deathtouchDealtSinceLastSba
  (namedPermanent wargVsIndestructibleAfterDamage "Indestructible Flyer").id)
#guard !wargVsIndestructibleAfterDamage.log.any (fun s =>
  mentions s "Indestructible Flyer dies from deathtouch")

/-- Deathtouch plus trample: 1 damage is lethal, so leftover tramples (CR 702.2c). -/
def deathtouchTrampler : CardDef :=
  creature "Deathtouch Trampler" ManaCost.empty #[] 2 2
    (keywords := #[Keyword.deathtouch, Keyword.trample])

def tramplerVsBalothAfterDamage : Game :=
  let g := addPermanent started deathtouchTrampler ⟨0⟩ ⟨0⟩
  let g := addPermanent g rumblingBaloth ⟨1⟩ ⟨1⟩
  let g := passBoth (skipTo g .beginningOfCombat 80)
  let g := mustApply g ⟨0⟩ (.declareAttackers #[(namedPermanent g "Deathtouch Trampler").id])
  let g := passBoth g
  let g := mustApply g ⟨1⟩ (.declareBlockers #[(
    (namedPermanent g "Rumbling Baloth").id,
    (namedPermanent g "Deathtouch Trampler").id)])
  passBoth g

#guard tramplerVsBalothAfterDamage.log.any (fun s =>
  mentions s "Deathtouch Trampler deals 1 combat damage to Rumbling Baloth")
#guard tramplerVsBalothAfterDamage.log.any (fun s =>
  mentions s "Deathtouch Trampler tramples for 1 to Nissa")
#guard (tramplerVsBalothAfterDamage.player ⟨1⟩).life == 19
#guard !(tramplerVsBalothAfterDamage.battlefield.any (fun o => o.name == "Rumbling Baloth"))
#guard tramplerVsBalothAfterDamage.log.any (fun s =>
  mentions s "Rumbling Baloth dies from deathtouch")

/-- Quarrel from Ravening Warg applies deathtouch to the damage it deals. -/
def quarrelWargVsGiant : Game :=
  let g := addPermanent afterDraw raveningWarg ⟨0⟩ ⟨0⟩
  let g := addPermanent g hillGiant ⟨1⟩ ⟨1⟩
  withGreenMana (addToHand g quarrel ⟨0⟩) ⟨0⟩ 2

def resolvedQuarrelWarg : Game :=
  let g := mustApply quarrelWargVsGiant ⟨0⟩
    (.cast (handCardNamed quarrelWargVsGiant ⟨0⟩ "Quarrel").id)
  let g := mustApply g ⟨0⟩
    (.target (Target.permanent (namedPermanent g "Ravening Warg").id))
  let g := mustApply g ⟨0⟩
    (.target (Target.permanent (namedPermanent g "Hill Giant").id))
  passBoth (mustApply g ⟨0⟩ .pay)

#guard resolvedQuarrelWarg.battlefield.any (fun o => o.name == "Ravening Warg")
#guard !(resolvedQuarrelWarg.battlefield.any (fun o => o.name == "Hill Giant"))
#guard resolvedQuarrelWarg.log.any (fun s =>
  mentions s "Ravening Warg deals 2 damage to Hill Giant")
#guard resolvedQuarrelWarg.log.any (fun s => mentions s "Hill Giant dies from deathtouch")

/- Night's Whisper: you draw two cards and lose 2 life (CR 121 / 119.3). -/

#guard nightsWhisper.isSorcery
#guard nightsWhisper.hasSorcerySpeed
#guard !nightsWhisper.hasInstantSpeed
#guard nightsWhisper.spellEffect == some (Effect.drawAndLoseLife 2 2)
#guard nightsWhisper.hasCastKind .draw
#guard !nightsWhisper.requiresTarget
#guard mentions nightsWhisper.summary "draw 2 cards"
#guard mentions nightsWhisper.summary "lose 2 life"

-- Direct resolution draws that many cards and loses that much life.
#guard
  let g := addToLibraryTop (addToLibraryTop afterDraw forest ⟨0⟩) swamp ⟨0⟩
  let beforeHand := (g.player ⟨0⟩).hand.size
  let g := g.applyEffect ⟨0⟩ (Effect.drawAndLoseLife 2 2) #[]
  (g.player ⟨0⟩).hand.size == beforeHand + 2 &&
    (g.player ⟨0⟩).life == 18 &&
    (g.handObjects ⟨0⟩).any (fun o => o.name == "Swamp") &&
    (g.handObjects ⟨0⟩).any (fun o => o.name == "Forest") &&
    g.log.any (fun s => mentions s "draws Swamp") &&
    g.log.any (fun s => mentions s "draws Forest") &&
    g.log.any (fun s => mentions s "loses 2 life (18 life)") &&
    !g.log.any (fun s => mentions s "is dealt 2 damage")

-- Losing 0 life does nothing (CR 119.3). Drawing 0 cards is a no-op.
#guard
  let g := afterDraw.applyEffect ⟨0⟩ (Effect.drawAndLoseLife 0 0) #[]
  (g.player ⟨0⟩).life == 20 &&
    (g.player ⟨0⟩).hand.size == (afterDraw.player ⟨0⟩).hand.size &&
    !g.log.any (fun s => mentions s "loses 0 life")

/-- Night's Whisper in hand with enough black mana. -/
def nightsWhisperSetup : Game :=
  let g := afterDraw.recordLandPlayed ⟨0⟩
  withBlackMana (addToHand g nightsWhisper ⟨0⟩) ⟨0⟩ 2

#guard nightsWhisperSetup.canCast ⟨0⟩
  (handCardNamed nightsWhisperSetup ⟨0⟩ "Night's Whisper")
#guard nightsWhisperSetup.asSorcery? ⟨0⟩

-- Sorcery speed: illegal in the end step.
#guard
  let g := afterDraw.recordLandPlayed ⟨0⟩
  let g := withBlackMana (addToHand g nightsWhisper ⟨0⟩) ⟨0⟩ 2
  let g := skipTo g .end 80
  g.step == .end && !g.canCast ⟨0⟩ (handCardNamed g ⟨0⟩ "Night's Whisper")

def proposedNightsWhisper : Game :=
  mustApply nightsWhisperSetup ⟨0⟩
    (.cast (handCardNamed nightsWhisperSetup ⟨0⟩ "Night's Whisper").id)

#guard proposedNightsWhisper.pending == .activateManaAbilities ⟨0⟩
#guard proposedNightsWhisper.log.any (fun s => mentions s "begins casting Night's Whisper")
#guard proposedNightsWhisper.log.any (fun s => mentions s "may activate mana abilities (CR 601.2g)")
#guard !proposedNightsWhisper.log.any (fun s => mentions s "must choose a target")

def paidNightsWhisper : Game := mustApply proposedNightsWhisper ⟨0⟩ .pay

#guard paidNightsWhisper.hasPriority ⟨0⟩
#guard paidNightsWhisper.stack.size == 1
#guard (paidNightsWhisper.object! paidNightsWhisper.stack.back!.objectId).name ==
  "Night's Whisper"
#guard paidNightsWhisper.log.any (fun s => mentions s "casts Night's Whisper")

/-- Known library: Swamp then Forest are drawn on resolution (CR 121). -/
def nightsWhisperKnownLib : Game :=
  addToLibraryTop (addToLibraryTop paidNightsWhisper forest ⟨0⟩) swamp ⟨0⟩

def resolvedNightsWhisper : Game := passBoth nightsWhisperKnownLib

#guard resolvedNightsWhisper.stack.isEmpty
#guard resolvedNightsWhisper.hasPriority ⟨0⟩
#guard (resolvedNightsWhisper.player ⟨0⟩).hand.size ==
  (nightsWhisperKnownLib.player ⟨0⟩).hand.size + 2
#guard (resolvedNightsWhisper.handObjects ⟨0⟩).any (fun o => o.name == "Swamp")
#guard (resolvedNightsWhisper.handObjects ⟨0⟩).any (fun o => o.name == "Forest")
#guard (resolvedNightsWhisper.player ⟨0⟩).life == 18
#guard (resolvedNightsWhisper.player ⟨0⟩).graveyard.any (fun id =>
  (resolvedNightsWhisper.object! id).name == "Night's Whisper")
#guard resolvedNightsWhisper.log.any (fun s => mentions s "draws Swamp")
#guard resolvedNightsWhisper.log.any (fun s => mentions s "draws Forest")
#guard resolvedNightsWhisper.log.any (fun s => mentions s "loses 2 life (18 life)")
#guard !resolvedNightsWhisper.log.any (fun s => mentions s "is dealt 2 damage")

/-- Drawing from an empty library is a state-based loss (CR 704.5b / 121.4). -/
def nightsWhisperEmptyLib : Game :=
  let g := emptyLibrary paidNightsWhisper ⟨0⟩
  passBoth g

#guard nightsWhisperEmptyLib.over
#guard nightsWhisperEmptyLib.result == some (.won ⟨1⟩)
#guard (nightsWhisperEmptyLib.player ⟨0⟩).lost
#guard nightsWhisperEmptyLib.log.any (fun s => mentions s "tries to draw from an empty library")
#guard nightsWhisperEmptyLib.log.any (fun s => mentions s "loses the game (drew from empty library)")

/-- Losing the last 2 life ends the game (CR 704.5a). The spell is still legal. -/
def nightsWhisperPaysLastLife : Game :=
  let g := paidNightsWhisper.setLifeTotal ⟨0⟩ 2
  passBoth g

#guard (nightsWhisperPaysLastLife.player ⟨0⟩).life == 0
#guard nightsWhisperPaysLastLife.over
#guard nightsWhisperPaysLastLife.result == some (.won ⟨1⟩)
#guard nightsWhisperPaysLastLife.log.any (fun s => mentions s "loses 2 life (0 life)")
#guard nightsWhisperPaysLastLife.log.any (fun s => mentions s "loses the game (life total 0)")

/-- The agent casts Night's Whisper when that is the playable spell. -/
def agentNightsWhisperOnly : Game :=
  let g := clearHandPlayedLand afterDraw ⟨0⟩
  withBlackMana (addToHand g nightsWhisper ⟨0⟩) ⟨0⟩ 2

#guard
  match Agent.choose agentNightsWhisperOnly ⟨0⟩ with
  | some (.cast id) => (agentNightsWhisperOnly.object! id).name == "Night's Whisper"
  | _ => false

-- The heuristic will not lose the last 2 life.
#guard
  let g := agentNightsWhisperOnly.setLifeTotal ⟨0⟩ 2
  match Agent.choose g ⟨0⟩ with
  | some (.cast _) => false
  | _ => true

-- The heuristic will not draw into an empty library.
#guard
  let g := emptyLibrary agentNightsWhisperOnly ⟨0⟩
  match Agent.choose g ⟨0⟩ with
  | some (.cast _) => false
  | _ => true

-- The heuristic still casts at 3 life (survives at 1).
#guard
  let g := agentNightsWhisperOnly.setLifeTotal ⟨0⟩ 3
  match Agent.choose g ⟨0⟩ with
  | some (.cast id) => (g.object! id).name == "Night's Whisper"
  | _ => false

-- The heuristic still attacks with Ravening Warg.
#guard
  let g := passBoth (skipTo wargAndBaloth .beginningOfCombat 80)
  match Agent.choose g ⟨0⟩ with
  | some (.declareAttackers ids _ _) =>
    ids.contains (namedPermanent g "Ravening Warg").id
  | _ => false

end Mtg.Engine.Tests
end

/-! ## Consolidated from `CastTriggers.lean` -/

section
/-!
# Cast triggers, additional costs, and activated keyword grants.
-/

namespace Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

/- Inferno Titan: {R} pump and enters-or-attacks divided damage (CR 601.2d / 508.3a). -/

def titanAbility : ActivatedAbility :=
  infernoTitan.activatedAbilities[0]!

#guard titanAbility.effect == Effect.sourceGets 1 0
#guard titanAbility.cost.mana == ManaCost.ofColor .red
#guard !titanAbility.effect.requiresTarget
#guard infernoTitan.triggeredAbilities == #[.onEnterOrAttackDealDividedDamage 3 3]

/-- Inferno Titan in hand with enough mana to cast it. -/
def titanSetup : Game :=
  withRedMana (addToHand afterDraw infernoTitan ⟨0⟩) ⟨0⟩ 6

#guard titanSetup.canCast ⟨0⟩ (handCardNamed titanSetup ⟨0⟩ "Inferno Titan")
#guard titanSetup.asSorcery? ⟨0⟩
#guard infernoTitan.hasSorcerySpeed

def proposedTitan : Game :=
  mustApply titanSetup ⟨0⟩ (.cast (handCardNamed titanSetup ⟨0⟩ "Inferno Titan").id)

#guard proposedTitan.pending == .activateManaAbilities ⟨0⟩
#guard proposedTitan.log.any (fun s => mentions s "begins casting Inferno Titan")

def paidTitan : Game := mustApply proposedTitan ⟨0⟩ .pay

#guard paidTitan.stack.size == 1
#guard paidTitan.hasPriority ⟨0⟩
#guard paidTitan.log.any (fun s => mentions s "casts Inferno Titan")

/-- The creature enters; the divided-damage trigger waits for a division (CR 601.2d). -/
def titanEntered : Game := passBoth paidTitan

#guard (namedPermanent titanEntered "Inferno Titan").printed.power == some (.fixed 6)
#guard titanEntered.power (namedPermanent titanEntered "Inferno Titan") == 6
#guard titanEntered.toughness (namedPermanent titanEntered "Inferno Titan") == 6
#guard titanEntered.stack.size == 1
#guard (titanEntered.object! titanEntered.stack.back!.objectId).triggeredAbility ==
  some (.onEnterOrAttackDealDividedDamage 3 3)
#guard (titanEntered.object! titanEntered.stack.back!.objectId).sourceId ==
  some (namedPermanent titanEntered "Inferno Titan").id
#guard titanEntered.stack.back!.targets.isEmpty
#guard titanEntered.stack.back!.dividedDamage.isEmpty
#guard titanEntered.pending == .chooseTargets ⟨0⟩
#guard titanEntered.actor == some ⟨0⟩
#guard !titanEntered.hasPriority ⟨0⟩
#guard titanEntered.log.any (fun s => mentions s "enters the battlefield")
#guard titanEntered.log.any (fun s => mentions s "enters trigger is put on the stack")
#guard titanEntered.log.any (fun s => mentions s "must divide 3 damage")
#guard titanEntered.announcingDividedDamage

-- The heuristic puts all 3 damage on the opponent.
#guard
  match Agent.choose titanEntered ⟨0⟩ with
  | some (.target (Target.player q)) => q == ⟨1⟩
  | _ => false

def titanTargetedOpponent : Game :=
  mustApply titanEntered ⟨0⟩ (.target (Target.player ⟨1⟩))

#guard titanTargetedOpponent.pending == .none
#guard titanTargetedOpponent.hasPriority ⟨0⟩
#guard titanTargetedOpponent.stack.back!.targets == #[Target.player ⟨1⟩]
#guard titanTargetedOpponent.stack.back!.dividedDamage == #[3]
#guard titanTargetedOpponent.log.any (fun s =>
  mentions s "chooses Nissa to be dealt 3 damage (CR 601.2d)")

def titanResolvedOpponent : Game := passBoth titanTargetedOpponent

#guard titanResolvedOpponent.stack.isEmpty
#guard (titanResolvedOpponent.player ⟨1⟩).life == 17
#guard (titanResolvedOpponent.player ⟨0⟩).life == 20
#guard titanResolvedOpponent.log.any (fun s => mentions s "Nissa is dealt 3 damage")
#guard titanResolvedOpponent.battlefield.any (fun o => o.name == "Inferno Titan")

/-- Split 2 to the opponent and 1 to a creature. -/
def titanSplitAnnounced : Game :=
  let g := addPermanent titanEntered grizzlyBears ⟨1⟩ ⟨1⟩
  mustApply g ⟨0⟩
    (.divideDamage #[
      (Target.player ⟨1⟩, 2),
      (Target.permanent (namedPermanent g "Grizzly Bears").id, 1)])

#guard titanSplitAnnounced.stack.back!.dividedDamage == #[2, 1]

def titanSplitResolved : Game := passBoth titanSplitAnnounced

#guard (titanSplitResolved.player ⟨1⟩).life == 18
#guard (namedPermanent titanSplitResolved "Grizzly Bears").status.damage == 1

/-- Inferno Titan already in play so it can attack (no ETB from `addPermanent`). -/
def titanOnBattlefield : Game :=
  addPermanent started infernoTitan ⟨0⟩ ⟨0⟩

def titanAttackDeclared : Game :=
  let g := passBoth (skipTo titanOnBattlefield .beginningOfCombat 80)
  mustApply g ⟨0⟩ (.declareAttackers #[(namedPermanent g "Inferno Titan").id])

#guard titanAttackDeclared.pending == .chooseTargets ⟨0⟩
#guard titanAttackDeclared.stack.size == 1
#guard (titanAttackDeclared.object! titanAttackDeclared.stack.back!.objectId).triggeredAbility ==
  some (.onEnterOrAttackDealDividedDamage 3 3)
#guard (titanAttackDeclared.object! titanAttackDeclared.stack.back!.objectId).sourceId ==
  some (namedPermanent titanAttackDeclared "Inferno Titan").id
#guard titanAttackDeclared.stack.back!.targets.isEmpty
#guard titanAttackDeclared.stack.back!.dividedDamage.isEmpty
#guard titanAttackDeclared.log.any (fun s => mentions s "attack trigger is put on the stack")
#guard titanAttackDeclared.log.any (fun s => mentions s "must divide 3 damage")
#guard titanAttackDeclared.announcingDividedDamage
#guard !titanAttackDeclared.hasPriority ⟨0⟩
#guard titanAttackDeclared.actor == some ⟨0⟩
#guard (namedPermanent titanAttackDeclared "Inferno Titan").status.attacking

-- The heuristic still dumps all 3 on the opponent on attack.
#guard
  match Agent.choose titanAttackDeclared ⟨0⟩ with
  | some (.target (Target.player q)) => q == ⟨1⟩
  | _ => false

def titanAttackResolved : Game :=
  let g := mustApply titanAttackDeclared ⟨0⟩ (.target (Target.player ⟨1⟩))
  passBoth g

#guard titanAttackResolved.stack.isEmpty
#guard (titanAttackResolved.player ⟨1⟩).life == 17
#guard titanAttackResolved.log.any (fun s => mentions s "Nissa is dealt 3 damage")
#guard (namedPermanent titanAttackResolved "Inferno Titan").status.attacking

/-- The trigger still deals damage if Inferno Titan has left (CR 113.7a). -/
def titanLeftBeforeAttackTrigger : Game :=
  let g := mustApply titanAttackDeclared ⟨0⟩ (.target (Target.player ⟨1⟩))
  let id := (namedPermanent g "Inferno Titan").id
  let (g, _) := g.move id (.graveyard ⟨0⟩) none
  passBoth g

#guard (titanLeftBeforeAttackTrigger.player ⟨1⟩).life == 17
#guard !(titanLeftBeforeAttackTrigger.battlefield.any (fun o => o.name == "Inferno Titan"))

/-- Inferno Titan in play with {R} in the pool; a land drop is already used. -/
def titanPumpReady : Game :=
  let g := addPermanent afterDraw infernoTitan ⟨0⟩ ⟨0⟩
  withRedMana (g.recordLandPlayed ⟨0⟩) ⟨0⟩ 1

def titanSource (g : Game) : GameObject :=
  namedPermanent g "Inferno Titan"

#guard titanPumpReady.canActivate ⟨0⟩ (titanSource titanPumpReady) titanAbility
#guard !(titanPumpReady.canActivate ⟨1⟩ (titanSource titanPumpReady) titanAbility)
#guard (titanPumpReady.player ⟨0⟩).manaPool.canPay titanAbility.cost.mana
#guard titanPumpReady.power (titanSource titanPumpReady) == 6

-- The heuristic pumps Inferno Titan when {R} is available.
#guard
  match Agent.choose titanPumpReady ⟨0⟩ with
  | some (.activate id 0) => id == (titanSource titanPumpReady).id
  | _ => false

def proposedTitanPump : Game :=
  mustApply titanPumpReady ⟨0⟩ (.activate (titanSource titanPumpReady).id 0)

#guard proposedTitanPump.pending == .activateManaAbilities ⟨0⟩
#guard proposedTitanPump.proposedSpell.isSome
#guard proposedTitanPump.stack.size == 1
#guard (proposedTitanPump.object! proposedTitanPump.stack.back!.objectId).abilityEffect ==
  some (Effect.sourceGets 1 0)
#guard proposedTitanPump.log.any (fun s => mentions s "begins activating Inferno Titan")

def paidTitanPump : Game :=
  mustApply proposedTitanPump ⟨0⟩ .pay

#guard paidTitanPump.hasPriority ⟨0⟩
#guard paidTitanPump.stack.size == 1
#guard paidTitanPump.log.any (fun s => mentions s "activates Inferno Titan")
#guard (paidTitanPump.pumpOf (namedPermanent paidTitanPump "Inferno Titan")).1 == 0

def pumpedTitan : Game := passBoth paidTitanPump

#guard pumpedTitan.stack.isEmpty
#guard (pumpedTitan.pumpOf (namedPermanent pumpedTitan "Inferno Titan")).1 == 1
#guard pumpedTitan.power (namedPermanent pumpedTitan "Inferno Titan") == 7
#guard pumpedTitan.log.any (fun s => mentions s "Inferno Titan gets +1/+0 until end of turn")

/-- A second activation stacks. -/
def titanPumpedTwice : Game :=
  let g := withRedMana pumpedTitan ⟨0⟩ 1
  let g := mustApply g ⟨0⟩ (.activate (titanSource g).id 0)
  passBoth (mustApply g ⟨0⟩ .pay)

#guard titanPumpedTwice.power (namedPermanent titanPumpedTwice "Inferno Titan") == 8
#guard (titanPumpedTwice.pumpOf (namedPermanent titanPumpedTwice "Inferno Titan")).1 == 2

/-- The +1/+0 wears off in cleanup. -/
def afterTitanCleanup : Game :=
  passBoth (skipTo pumpedTitan .end 80)

#guard afterTitanCleanup.power (namedPermanent afterTitanCleanup "Inferno Titan") == 6
#guard (afterTitanCleanup.pumpOf (namedPermanent afterTitanCleanup "Inferno Titan")).1 == 0

/-- If the source leaves before the pump resolves, the pump does not happen. -/
def titanPumpSourceGone : Game :=
  let id := (namedPermanent paidTitanPump "Inferno Titan").id
  let (g, _) := paidTitanPump.move id (.graveyard ⟨0⟩) none
  passBoth g

#guard titanPumpSourceGone.log.any (fun s => mentions s "source is no longer in play")
#guard titanPumpSourceGone.stack.isEmpty
#guard !(titanPumpSourceGone.battlefield.any (fun o => o.name == "Inferno Titan"))

-- Instant-speed: Inferno Titan can activate during the end step.
def titanAtEndStep : Game := skipTo titanPumpReady .end 80

#guard titanAtEndStep.step == .end
#guard titanAtEndStep.canActivate ⟨0⟩ (titanSource titanAtEndStep) titanAbility

/-- The agent casts Inferno Titan when that is the playable spell. -/
def agentTitanOnly : Game :=
  let g := clearHandPlayedLand afterDraw ⟨0⟩
  withRedMana (addToHand g infernoTitan ⟨0⟩) ⟨0⟩ 6

#guard
  match Agent.choose agentTitanOnly ⟨0⟩ with
  | some (.cast id) => (agentTitanOnly.object! id).name == "Inferno Titan"
  | _ => false

/- Guttersnipe: whenever you cast an instant or sorcery, 2 damage to each opponent. -/

#guard guttersnipe.triggeredAbilities == #[.onCastInstantOrSorceryDealDamageToEachOpponent 2]
#guard lightningBolt.isInstantOrSorcery
#guard !grayOgre.isInstantOrSorcery

/-- Guttersnipe in play with Lightning Bolt in hand and {R} in the pool. -/
def guttersnipeBoltSetup : Game :=
  let g := addPermanent afterDraw guttersnipe ⟨0⟩ ⟨0⟩
  let g := g.recordLandPlayed ⟨0⟩
  withRedMana (addToHand g lightningBolt ⟨0⟩) ⟨0⟩ 1

#guard guttersnipeBoltSetup.canCast ⟨0⟩
  (handCardNamed guttersnipeBoltSetup ⟨0⟩ "Lightning Bolt")
#guard (guttersnipeBoltSetup.player ⟨1⟩).life == 20

/-- Propose, announce Nissa, and pay. The trigger goes on the stack above the Bolt
(CR 601.2i / 603.3). -/
def paidGuttersnipeBolt : Game :=
  let g := mustApply guttersnipeBoltSetup ⟨0⟩
    (.cast (handCardNamed guttersnipeBoltSetup ⟨0⟩ "Lightning Bolt").id)
  let g := mustApply g ⟨0⟩ (.target (Target.player ⟨1⟩))
  mustApply g ⟨0⟩ .pay

#guard paidGuttersnipeBolt.hasPriority ⟨0⟩
#guard paidGuttersnipeBolt.pending == .none
#guard paidGuttersnipeBolt.stack.size == 2
#guard (paidGuttersnipeBolt.object! paidGuttersnipeBolt.stack.back!.objectId).triggeredAbility ==
  some (.onCastInstantOrSorceryDealDamageToEachOpponent 2)
#guard (paidGuttersnipeBolt.object! paidGuttersnipeBolt.stack[0]!.objectId).name == "Lightning Bolt"
#guard paidGuttersnipeBolt.log.any (fun s => mentions s "casts Lightning Bolt")
#guard paidGuttersnipeBolt.log.any (fun s => mentions s "cast trigger is put on the stack")
#guard (paidGuttersnipeBolt.player ⟨1⟩).life == 20

/-- The trigger resolves first, then the Bolt. -/
def guttersnipeTriggerResolved : Game := passBoth paidGuttersnipeBolt

#guard guttersnipeTriggerResolved.stack.size == 1
#guard (guttersnipeTriggerResolved.object! guttersnipeTriggerResolved.stack.back!.objectId).name ==
  "Lightning Bolt"
#guard (guttersnipeTriggerResolved.player ⟨1⟩).life == 18
#guard guttersnipeTriggerResolved.log.any (fun s => mentions s "Nissa is dealt 2 damage")

def guttersnipeBoltResolved : Game := passBoth guttersnipeTriggerResolved

#guard guttersnipeBoltResolved.stack.isEmpty
#guard (guttersnipeBoltResolved.player ⟨1⟩).life == 15
#guard guttersnipeBoltResolved.log.any (fun s => mentions s "Nissa is dealt 3 damage")

-- Casting a creature does not trigger Guttersnipe.
def paidOgreWithGuttersnipe : Game :=
  let g := addPermanent afterDraw guttersnipe ⟨0⟩ ⟨0⟩
  let g := g.recordLandPlayed ⟨0⟩
  let g := withRedMana (addToHand g grayOgre ⟨0⟩) ⟨0⟩ 3
  let g := mustApply g ⟨0⟩ (.cast (handCardNamed g ⟨0⟩ "Gray Ogre").id)
  mustApply g ⟨0⟩ .pay

#guard paidOgreWithGuttersnipe.stack.size == 1
#guard (paidOgreWithGuttersnipe.object! paidOgreWithGuttersnipe.stack.back!.objectId).name ==
  "Gray Ogre"
#guard !paidOgreWithGuttersnipe.log.any (fun s => mentions s "cast trigger")
#guard (paidOgreWithGuttersnipe.player ⟨1⟩).life == 20

-- An opponent's Guttersnipe does not trigger when you cast a spell.
def paidBoltOppGuttersnipe : Game :=
  let g := addPermanent afterDraw guttersnipe ⟨1⟩ ⟨1⟩
  let g := withRedMana (addToHand g lightningBolt ⟨0⟩) ⟨0⟩ 1
  let g := mustApply g ⟨0⟩ (.cast (handCardNamed g ⟨0⟩ "Lightning Bolt").id)
  let g := mustApply g ⟨0⟩ (.target (Target.player ⟨1⟩))
  mustApply g ⟨0⟩ .pay

#guard paidBoltOppGuttersnipe.stack.size == 1
#guard (paidBoltOppGuttersnipe.object! paidBoltOppGuttersnipe.stack.back!.objectId).name ==
  "Lightning Bolt"
#guard !paidBoltOppGuttersnipe.log.any (fun s => mentions s "cast trigger")

-- Two Guttersnipes both trigger; the controller chooses stack order (CR 603.3b).
def paidBoltTwoGuttersnipesPending : Game :=
  let g := addPermanent afterDraw guttersnipe ⟨0⟩ ⟨0⟩
  let g := addPermanent g guttersnipe ⟨0⟩ ⟨0⟩
  let g := withRedMana (addToHand g lightningBolt ⟨0⟩) ⟨0⟩ 1
  let g := mustApply g ⟨0⟩ (.cast (handCardNamed g ⟨0⟩ "Lightning Bolt").id)
  let g := mustApply g ⟨0⟩ (.target (Target.player ⟨1⟩))
  mustApply g ⟨0⟩ .pay

#guard paidBoltTwoGuttersnipesPending.pending == .chooseTriggerToStack ⟨0⟩
#guard paidBoltTwoGuttersnipesPending.stack.size == 1
#guard paidBoltTwoGuttersnipesPending.waitingTriggers.size == 2
#guard paidBoltTwoGuttersnipesPending.log.any (fun s => mentions s "CR 603.3b")

def paidBoltTwoGuttersnipes : Game := applyIdle paidBoltTwoGuttersnipesPending

#guard paidBoltTwoGuttersnipes.stack.size == 3
#guard (paidBoltTwoGuttersnipes.object! paidBoltTwoGuttersnipes.stack.back!.objectId).triggeredAbility ==
  some (.onCastInstantOrSorceryDealDamageToEachOpponent 2)
#guard (paidBoltTwoGuttersnipes.object!
  paidBoltTwoGuttersnipes.stack[1]!.objectId).triggeredAbility ==
  some (.onCastInstantOrSorceryDealDamageToEachOpponent 2)

def twoGuttersnipesResolved : Game :=
  passBoth (passBoth (passBoth paidBoltTwoGuttersnipes))

#guard twoGuttersnipesResolved.stack.isEmpty
#guard (twoGuttersnipesResolved.player ⟨1⟩).life == 13

/-- The trigger still deals damage if Guttersnipe leaves before it resolves
(CR 113.7 / 608.2h). -/
def guttersnipeGoneResolved : Game :=
  let id := (namedPermanent paidGuttersnipeBolt "Guttersnipe").id
  let (g, _) := paidGuttersnipeBolt.move id (.graveyard ⟨0⟩) none
  passBoth g

#guard !(guttersnipeGoneResolved.battlefield.any (fun o => o.name == "Guttersnipe"))
#guard (guttersnipeGoneResolved.player ⟨1⟩).life == 18
#guard guttersnipeGoneResolved.log.any (fun s => mentions s "Nissa is dealt 2 damage")

/-- Lethal Guttersnipe damage ends the game before the spell resolves. -/
def guttersnipeLethal : Game :=
  let g := paidGuttersnipeBolt.setLifeTotal ⟨1⟩ 2
  passBoth g

#guard guttersnipeLethal.over
#guard guttersnipeLethal.result == some (.won ⟨0⟩)
#guard (guttersnipeLethal.player ⟨1⟩).life == 0
#guard guttersnipeLethal.log.any (fun s => mentions s "Nissa loses the game")
#guard guttersnipeLethal.log.any (fun s => mentions s "Chandra wins the game")
#guard guttersnipeLethal.stack.size == 1

-- A sorcery Adventure is an instant-or-sorcery spell (CR 716.3b / 601.2i).
def paidSpewWithGuttersnipe : Game :=
  let g := addPermanent smaugSetup guttersnipe ⟨0⟩ ⟨0⟩
  let g := mustApply g ⟨0⟩
    (.castAdventure (handCardNamed g ⟨0⟩ "Smaug, the Great Calamity").id)
  let g := mustApply g ⟨0⟩
    (.target (Target.permanent (namedPermanent g "Grizzly Bears").id))
  mustApply g ⟨0⟩ .pay

#guard paidSpewWithGuttersnipe.stack.size == 2
#guard (paidSpewWithGuttersnipe.object! paidSpewWithGuttersnipe.stack.back!.objectId).triggeredAbility ==
  some (.onCastInstantOrSorceryDealDamageToEachOpponent 2)
#guard (paidSpewWithGuttersnipe.object! paidSpewWithGuttersnipe.stack[0]!.objectId).name ==
  "Spew Flame"
#guard paidSpewWithGuttersnipe.log.any (fun s => mentions s "casts Spew Flame")
#guard paidSpewWithGuttersnipe.log.any (fun s => mentions s "cast trigger is put on the stack")

def spewWithGuttersnipeResolved : Game :=
  passBoth (passBoth paidSpewWithGuttersnipe)

#guard (spewWithGuttersnipeResolved.player ⟨1⟩).life == 18
#guard !(spewWithGuttersnipeResolved.battlefield.any (fun o => o.name == "Grizzly Bears"))

-- The heuristic casts Bolt when that is the playable spell with Guttersnipe in play.
def agentGuttersnipeBoltOnly : Game :=
  let g := addPermanent afterDraw guttersnipe ⟨0⟩ ⟨0⟩
  let g := clearHandPlayedLand g ⟨0⟩
  withRedMana (addToHand g lightningBolt ⟨0⟩) ⟨0⟩ 1

#guard
  match Agent.choose agentGuttersnipeBoltOnly ⟨0⟩ with
  | some (.cast id) => (agentGuttersnipeBoltOnly.object! id).name == "Lightning Bolt"
  | _ => false

/- Improvised Club: additional cost sacrifice an artifact or creature, then 4 damage. -/

def clubReady : Game :=
  let g := addPermanent afterDraw ragingGoblin ⟨0⟩ ⟨0⟩
  let g := addUntappedLand g mountain
  let g := clearHandPlayedLand g ⟨0⟩
  withRedMana (addToHand g improvisedClub ⟨0⟩) ⟨0⟩ 2

def clubFodder (g : Game) : GameObject :=
  namedPermanent g "Raging Goblin"

def clubNoFodder : Game :=
  let g := clearHandPlayedLand afterDraw ⟨0⟩
  withRedMana (addToHand g improvisedClub ⟨0⟩) ⟨0⟩ 2

#guard clubReady.canCast ⟨0⟩ (handCardNamed clubReady ⟨0⟩ "Improvised Club")
#guard !(clubNoFodder.canCast ⟨0⟩ (handCardNamed clubNoFodder ⟨0⟩ "Improvised Club"))
#guard (clubReady.player ⟨0⟩).manaPool.canPay improvisedClub.manaCost
#guard clubReady.hasPriority ⟨0⟩

#guard
  match clubNoFodder.apply ⟨0⟩
      (.cast (handCardNamed clubNoFodder ⟨0⟩ "Improvised Club").id) with
  | .error msg => mentions msg "requires sacrificing an artifact or creature"
  | .ok _ => false

#guard
  match Agent.choose clubReady ⟨0⟩ with
  | some (.cast id) => (clubReady.object! id).name == "Improvised Club"
  | _ => false

#guard
  match Agent.choose clubNoFodder ⟨0⟩ with
  | some .pass => true
  | _ => false

def proposedClub : Game :=
  mustApply clubReady ⟨0⟩ (.cast (handCardNamed clubReady ⟨0⟩ "Improvised Club").id)

#guard
  match proposedClub.pending with
  | .chooseTargets ⟨0⟩ => true
  | _ => false
#guard proposedClub.proposedSpell.isSome
#guard proposedClub.stack.size == 1
#guard proposedClub.log.any (fun s => mentions s "begins casting Improvised Club")
#guard proposedClub.log.any (fun s => mentions s "must choose a target (CR 601.2c)")
#guard (namedPermanent proposedClub "Raging Goblin").isOnBattlefield

#guard
  match Agent.choose proposedClub ⟨0⟩ with
  | some (.target (Target.player q)) => q == ⟨1⟩
  | _ => false

def targetedClub : Game :=
  mustApply proposedClub ⟨0⟩ (.target (Target.player ⟨1⟩))

#guard targetedClub.pending == .activateManaAbilities ⟨0⟩
#guard targetedClub.stack.back!.targets == #[Target.player ⟨1⟩]
#guard targetedClub.log.any (fun s => mentions s "chooses Nissa as a target (CR 601.2c)")
#guard targetedClub.log.any (fun s => mentions s "may activate mana abilities (CR 601.2g)")
#guard
  match targetedClub.proposedSpell with
  | some prop => prop.needsSacrificeOther && prop.kind == .spell
  | none => false

#guard
  match Agent.choose targetedClub ⟨0⟩ with
  | some .pay => true
  | _ => false

def paidClub : Game :=
  mustApply targetedClub ⟨0⟩ .pay

#guard
  match paidClub.pending with
  | .resolutionChoice p (.payProposalCost sid .sacrificeArtifactOrCreature) =>
    p == ⟨0⟩ && sid == paidClub.stack[0]!.objectId
  | _ => false
#guard paidClub.proposedSpell.isSome
#guard (namedPermanent paidClub "Raging Goblin").isOnBattlefield
#guard paidClub.log.any (fun s => mentions s "must sacrifice an artifact or creature")
#guard !(paidClub.log.any (fun s => mentions s "casts Improvised Club"))
#guard paidClub.stack.size == 1

#guard
  match paidClub.apply ⟨0⟩ (.sacrifice (namedPermanent paidClub "Raging Goblin").id) with
  | .ok _ => true
  | .error _ => false

-- Cannot sacrifice a land, an opponent's creature, or skip the choice.
#guard
  match (paidClub.permanentsOf ⟨0⟩).find? (·.printed.isLand) with
  | none => false
  | some land =>
    match paidClub.apply ⟨0⟩ (.sacrifice land.id) with
    | .error msg => mentions msg "Can't sacrifice"
    | .ok _ => false

#guard
  let g := addPermanent paidClub grizzlyBears ⟨1⟩ ⟨1⟩
  match g.apply ⟨0⟩ (.sacrifice (namedPermanent g "Grizzly Bears").id) with
  | .error msg => mentions msg "Can't sacrifice"
  | .ok _ => false

#guard
  match Agent.choose paidClub ⟨0⟩ with
  | some (.sacrifice id) => id == (clubFodder paidClub).id
  | _ => false

def castClub : Game :=
  mustApply paidClub ⟨0⟩ (.sacrifice (clubFodder paidClub).id)

#guard castClub.pending == .none
#guard castClub.proposedSpell.isNone
#guard castClub.hasPriority ⟨0⟩
#guard castClub.stack.size == 1
#guard (castClub.object! castClub.stack.back!.objectId).name == "Improvised Club"
#guard !(castClub.battlefield.any (fun o => o.name == "Raging Goblin"))
#guard (castClub.player ⟨0⟩).graveyard.any (fun id =>
  (castClub.object! id).name == "Raging Goblin")
#guard castClub.log.any (fun s => mentions s "sacrifices Raging Goblin")
#guard castClub.log.any (fun s => mentions s "casts Improvised Club")
#guard (castClub.player ⟨1⟩).life == 20

def resolvedClub : Game := passBoth castClub

#guard resolvedClub.stack.isEmpty
#guard (resolvedClub.player ⟨1⟩).life == 16
#guard resolvedClub.log.any (fun s => mentions s "Nissa is dealt 4 damage")

-- An artifact is a legal additional-cost sacrifice.
def clubArtifactReady : Game :=
  let g := addPermanent afterDraw wayfarersBauble ⟨0⟩ ⟨0⟩
  let g := clearHandPlayedLand g ⟨0⟩
  withRedMana (addToHand g improvisedClub ⟨0⟩) ⟨0⟩ 2

#guard clubArtifactReady.canCast ⟨0⟩
  (handCardNamed clubArtifactReady ⟨0⟩ "Improvised Club")

def resolvedClubArtifact : Game :=
  let g := mustApply clubArtifactReady ⟨0⟩
    (.cast (handCardNamed clubArtifactReady ⟨0⟩ "Improvised Club").id)
  let g := mustApply g ⟨0⟩ (.target (Target.player ⟨1⟩))
  let g := mustApply g ⟨0⟩ .pay
  let g := mustApply g ⟨0⟩ (.sacrifice (namedPermanent g "Wayfarer's Bauble").id)
  passBoth g

#guard (resolvedClubArtifact.player ⟨1⟩).life == 16
#guard !(resolvedClubArtifact.battlefield.any (fun o => o.name == "Wayfarer's Bauble"))
#guard resolvedClubArtifact.log.any (fun s => mentions s "sacrifices Wayfarer's Bauble")

-- Targeting the creature that is then sacrificed makes the target illegal.
def resolvedClubSacTarget : Game :=
  let g := mustApply clubReady ⟨0⟩
    (.cast (handCardNamed clubReady ⟨0⟩ "Improvised Club").id)
  let g := mustApply g ⟨0⟩ (.target (Target.permanent (clubFodder g).id))
  let g := mustApply g ⟨0⟩ .pay
  let g := mustApply g ⟨0⟩ (.sacrifice (clubFodder g).id)
  passBoth g

#guard resolvedClubSacTarget.log.any (fun s => mentions s "no longer in play")
#guard (resolvedClubSacTarget.player ⟨1⟩).life == 20
#guard !(resolvedClubSacTarget.battlefield.any (fun o => o.name == "Raging Goblin"))

-- Instant speed: legal in the end step.
def clubAtEnd : Game :=
  let g := addPermanent afterDraw ragingGoblin ⟨0⟩ ⟨0⟩
  let g := clearHandPlayedLand g ⟨0⟩
  let g := addToHand g improvisedClub ⟨0⟩
  skipTo g .end 80

#guard clubAtEnd.step == .end
#guard clubAtEnd.canCast ⟨0⟩ (handCardNamed clubAtEnd ⟨0⟩ "Improvised Club")

-- Paying without enough mana reverses the cast; the fodder stays in play.
def reversedClub : Game :=
  let g := addPermanent afterDraw ragingGoblin ⟨0⟩ ⟨0⟩
  let g := addToHand g improvisedClub ⟨0⟩
  let g := mustApply g ⟨0⟩ (.cast (handCardNamed g ⟨0⟩ "Improvised Club").id)
  let g := mustApply g ⟨0⟩ (.target (Target.player ⟨1⟩))
  mustApply g ⟨0⟩ .pay

#guard reversedClub.stack.isEmpty
#guard reversedClub.hasPriority ⟨0⟩
#guard (reversedClub.handObjects ⟨0⟩).any (fun o => o.name == "Improvised Club")
#guard reversedClub.battlefield.any (fun o => o.name == "Raging Goblin")
#guard reversedClub.log.any (fun s => mentions s "the casting is reversed")

-- Guttersnipe waits until the Club is actually cast, after the additional cost.
def clubGuttersnipeReady : Game :=
  let g := addPermanent afterDraw guttersnipe ⟨0⟩ ⟨0⟩
  let g := addPermanent g ragingGoblin ⟨0⟩ ⟨0⟩
  let g := clearHandPlayedLand g ⟨0⟩
  withRedMana (addToHand g improvisedClub ⟨0⟩) ⟨0⟩ 2

def paidClubGuttersnipe : Game :=
  let g := mustApply clubGuttersnipeReady ⟨0⟩
    (.cast (handCardNamed clubGuttersnipeReady ⟨0⟩ "Improvised Club").id)
  let g := mustApply g ⟨0⟩ (.target (Target.player ⟨1⟩))
  mustApply g ⟨0⟩ .pay

#guard paidClubGuttersnipe.stack.size == 1
#guard !(paidClubGuttersnipe.log.any (fun s => mentions s "cast trigger"))
#guard (namedPermanent paidClubGuttersnipe "Raging Goblin").isOnBattlefield

def castClubGuttersnipe : Game :=
  mustApply paidClubGuttersnipe ⟨0⟩
    (.sacrifice (namedPermanent paidClubGuttersnipe "Raging Goblin").id)

#guard castClubGuttersnipe.stack.size == 2
#guard (castClubGuttersnipe.object! castClubGuttersnipe.stack.back!.objectId).triggeredAbility ==
  some (.onCastInstantOrSorceryDealDamageToEachOpponent 2)
#guard (castClubGuttersnipe.object! castClubGuttersnipe.stack[0]!.objectId).name ==
  "Improvised Club"
#guard castClubGuttersnipe.log.any (fun s => mentions s "casts Improvised Club")
#guard castClubGuttersnipe.log.any (fun s => mentions s "cast trigger is put on the stack")

def resolvedClubGuttersnipe : Game :=
  passBoth (passBoth castClubGuttersnipe)

#guard resolvedClubGuttersnipe.stack.isEmpty
#guard (resolvedClubGuttersnipe.player ⟨1⟩).life == 14
#guard resolvedClubGuttersnipe.log.any (fun s => mentions s "Nissa is dealt 2 damage")
#guard resolvedClubGuttersnipe.log.any (fun s => mentions s "Nissa is dealt 4 damage")

-- Sacrificing Fireleaper to Club puts the dies trigger above the spell.
def clubSacrificesFireleaper : Game :=
  let g := addPermanent afterDraw goblinFireleaper ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨1⟩ ⟨1⟩
  let g := clearHandPlayedLand g ⟨0⟩
  let g := withRedMana (addToHand g improvisedClub ⟨0⟩) ⟨0⟩ 2
  let g := mustApply g ⟨0⟩ (.cast (handCardNamed g ⟨0⟩ "Improvised Club").id)
  let g := mustApply g ⟨0⟩ (.target (Target.player ⟨1⟩))
  let g := mustApply g ⟨0⟩ .pay
  mustApply g ⟨0⟩ (.sacrifice (namedPermanent g "Goblin Fireleaper").id)

#guard clubSacrificesFireleaper.pending == .chooseTargets ⟨0⟩
#guard clubSacrificesFireleaper.stack.size == 2
#guard (clubSacrificesFireleaper.object! clubSacrificesFireleaper.stack.back!.objectId).triggeredAbility ==
  some .onDiesDealDamageEqualToPowerToOppCreature
#guard (clubSacrificesFireleaper.object! clubSacrificesFireleaper.stack[0]!.objectId).name ==
  "Improvised Club"
#guard clubSacrificesFireleaper.log.any (fun s => mentions s "sacrifices Goblin Fireleaper")
#guard clubSacrificesFireleaper.log.any (fun s => mentions s "dies trigger is put on the stack")
#guard clubSacrificesFireleaper.log.any (fun s => mentions s "casts Improvised Club")

/- Guardian of the Halls: trample and {5}{G}{G} for three +1/+1 counters. -/

def guardianAbility : ActivatedAbility :=
  guardianOfTheHalls.activatedAbilities[0]!

#guard guardianAbility.effect == Effect.putPlusOnePlusOneOnSource 3
#guard guardianAbility.cost.mana == ManaCost.ofGenericAndColors 5 [.green, .green]
#guard !guardianAbility.effect.requiresTarget
#guard KeywordAbility.hasTrample guardianOfTheHalls.keywords

/-- Guardian in play with {5}{G}{G} in the pool; a land drop is already used. -/
def guardianReady : Game :=
  let g := addPermanent afterDraw guardianOfTheHalls ⟨0⟩ ⟨0⟩
  withGreenMana (g.recordLandPlayed ⟨0⟩) ⟨0⟩ 7

def guardianSource (g : Game) : GameObject :=
  namedPermanent g "Guardian of the Halls"

#guard guardianReady.canActivate ⟨0⟩ (guardianSource guardianReady) guardianAbility
#guard !(guardianReady.canActivate ⟨1⟩ (guardianSource guardianReady) guardianAbility)
#guard (guardianReady.player ⟨0⟩).manaPool.canPay guardianAbility.cost.mana
#guard guardianReady.power (guardianSource guardianReady) == 2
#guard guardianReady.toughness (guardianSource guardianReady) == 2
#guard guardianReady.hasTrample (guardianSource guardianReady)
#guard (guardianSource guardianReady).status.plusOnePlusOne == 0

-- Six green cannot pay {5}{G}{G}.
#guard
  let g := addPermanent afterDraw guardianOfTheHalls ⟨0⟩ ⟨0⟩
  let g := withGreenMana
    (g.recordLandPlayed ⟨0⟩) ⟨0⟩ 6
  !(g.player ⟨0⟩).manaPool.canPay guardianAbility.cost.mana

-- The heuristic activates Guardian when {5}{G}{G} is available.
#guard
  match Agent.choose guardianReady ⟨0⟩ with
  | some (.activate id 0) => id == (guardianSource guardianReady).id
  | _ => false

def proposedGuardian : Game :=
  mustApply guardianReady ⟨0⟩ (.activate (guardianSource guardianReady).id 0)

#guard proposedGuardian.pending == .activateManaAbilities ⟨0⟩
#guard proposedGuardian.proposedSpell.isSome
#guard proposedGuardian.stack.size == 1
#guard (proposedGuardian.object! proposedGuardian.stack.back!.objectId).abilityEffect ==
  some (Effect.putPlusOnePlusOneOnSource 3)
#guard (namedPermanent proposedGuardian "Guardian of the Halls").isOnBattlefield
#guard proposedGuardian.log.any (fun s => mentions s "begins activating Guardian of the Halls")

-- Opponent cannot pay Chandra's activation.
#guard
  match proposedGuardian.apply ⟨1⟩ .pay with
  | .error msg => mentions msg "Only Chandra"
  | .ok _ => false

def paidGuardian : Game :=
  mustApply proposedGuardian ⟨0⟩ .pay

#guard paidGuardian.hasPriority ⟨0⟩
#guard paidGuardian.stack.size == 1
#guard paidGuardian.log.any (fun s => mentions s "activates Guardian of the Halls")
#guard (namedPermanent paidGuardian "Guardian of the Halls").status.plusOnePlusOne == 0

def guardianResolved : Game := passBoth paidGuardian

#guard guardianResolved.stack.isEmpty
#guard (namedPermanent guardianResolved "Guardian of the Halls").status.plusOnePlusOne == 3
#guard guardianResolved.power (namedPermanent guardianResolved "Guardian of the Halls") == 5
#guard guardianResolved.toughness (namedPermanent guardianResolved "Guardian of the Halls") == 5
#guard guardianResolved.hasTrample
  (namedPermanent guardianResolved "Guardian of the Halls")
#guard guardianResolved.log.any (fun s =>
  mentions s "Guardian of the Halls gets 3 +1/+1 counters")

/-- A second activation stacks. -/
def guardianResolvedTwice : Game :=
  let g := withGreenMana guardianResolved ⟨0⟩ 7
  let g := mustApply g ⟨0⟩ (.activate (guardianSource g).id 0)
  passBoth (mustApply g ⟨0⟩ .pay)

#guard guardianResolvedTwice.power
  (namedPermanent guardianResolvedTwice "Guardian of the Halls") == 8
#guard guardianResolvedTwice.toughness
  (namedPermanent guardianResolvedTwice "Guardian of the Halls") == 8
#guard (namedPermanent guardianResolvedTwice "Guardian of the Halls").status.plusOnePlusOne == 6

/-- Counters do not wear off in cleanup (CR 122.1 / 514.2). -/
def afterGuardianCleanup : Game :=
  passBoth (skipTo guardianResolved .end 80)

#guard afterGuardianCleanup.power
  (namedPermanent afterGuardianCleanup "Guardian of the Halls") == 5
#guard afterGuardianCleanup.toughness
  (namedPermanent afterGuardianCleanup "Guardian of the Halls") == 5
#guard (namedPermanent afterGuardianCleanup "Guardian of the Halls").status.plusOnePlusOne == 3

/-- If the source leaves before the ability resolves, the counters are not placed. -/
def guardianSourceGone : Game :=
  let id := (namedPermanent paidGuardian "Guardian of the Halls").id
  let (g, _) := paidGuardian.move id (.graveyard ⟨0⟩) none
  passBoth g

#guard guardianSourceGone.log.any (fun s => mentions s "source is no longer in play")
#guard !(guardianSourceGone.battlefield.any (fun o => o.name == "Guardian of the Halls"))

-- Instant-speed: Guardian can activate during the end step.
def guardianAtEndStep : Game := skipTo guardianReady .end 80

#guard guardianAtEndStep.step == .end
#guard guardianAtEndStep.canActivate ⟨0⟩ (guardianSource guardianAtEndStep)
  guardianAbility

/-- Two damage is lethal to the 2/2, but not after three +1/+1 counters. -/
def guardianDiesFromTwoDamage : Game :=
  let o := namedPermanent guardianReady "Guardian of the Halls"
  let g := setMarkedDamage guardianReady o.id 2
  g.receivePriority ⟨0⟩

#guard !(guardianDiesFromTwoDamage.battlefield.any (fun o =>
  o.name == "Guardian of the Halls"))
#guard guardianDiesFromTwoDamage.log.any (fun s =>
  mentions s "Guardian of the Halls dies from lethal damage")

def guardianSurvivesTwoDamage : Game :=
  let o := namedPermanent guardianResolved "Guardian of the Halls"
  let g := setMarkedDamage guardianResolved o.id 2
  g.receivePriority ⟨0⟩

#guard guardianSurvivesTwoDamage.battlefield.any (fun o =>
  o.name == "Guardian of the Halls")
#guard (namedPermanent guardianSurvivesTwoDamage "Guardian of the Halls").status.damage == 2
#guard guardianSurvivesTwoDamage.power
  (namedPermanent guardianSurvivesTwoDamage "Guardian of the Halls") == 5

/-- Printed trample assigns leftover combat damage (5/5 vs 2/2 Bears). -/
def afterGuardianTrampleCombat : Game :=
  let g := addPermanent guardianResolved grizzlyBears ⟨1⟩ ⟨1⟩
  let g := passBoth (skipTo g .beginningOfCombat 80)
  let g := mustApply g ⟨0⟩
    (.declareAttackers #[(namedPermanent g "Guardian of the Halls").id])
  let g := passBoth g
  let g := mustApply g ⟨1⟩ (.declareBlockers #[(
    (namedPermanent g "Grizzly Bears").id,
    (namedPermanent g "Guardian of the Halls").id)])
  passBoth g

#guard afterGuardianTrampleCombat.log.any (fun s =>
  mentions s "Guardian of the Halls deals 2 combat damage to Grizzly Bears")
#guard afterGuardianTrampleCombat.log.any (fun s =>
  mentions s "Guardian of the Halls tramples for 3 to Nissa")
#guard afterGuardianTrampleCombat.log.any (fun s =>
  mentions s "Grizzly Bears dies from lethal damage")
#guard (afterGuardianTrampleCombat.player ⟨1⟩).life == 17
#guard !(afterGuardianTrampleCombat.battlefield.any (fun o => o.name == "Grizzly Bears"))

end Mtg.Engine.Tests
end

/-! ## Consolidated from `AttackTriggers.lean` -/

section
/-!
# Attack triggers that copy P/T, grant trample, or scry.
-/

namespace Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

/- Galion, Elvenking's Butler: attack trigger sets another creature's base P/T. -/

#guard galionElvenkingsButler.triggeredAbilities == #[.onAttackSetOtherBasePT]
#guard galionAndElves.power (namedPermanent galionAndElves "Galion, Elvenking's Butler") == 4
#guard galionAndElves.power (namedPermanent galionAndElves "Llanowar Elves") == 1

#guard galionAttackDeclared.pending == .chooseTargets ⟨0⟩
#guard galionAttackDeclared.stack.size == 1
#guard (galionAttackDeclared.object! galionAttackDeclared.stack.back!.objectId).triggeredAbility ==
  some .onAttackSetOtherBasePT
#guard galionAttackDeclared.stack.back!.targets.isEmpty
#guard !galionAttackDeclared.stack.back!.targetsAnnounced
#guard galionAttackDeclared.log.any (fun s => mentions s "attack trigger is put on the stack")
#guard galionAttackDeclared.log.any (fun s => mentions s "must choose a target (CR 603.3d")
#guard !galionAttackDeclared.hasPriority ⟨0⟩
#guard galionAttackDeclared.actor == some ⟨0⟩

-- Cannot target Galion himself, an opponent's creature, or a player.
#guard
  match galionAttackDeclared.apply ⟨0⟩
      (.target (Target.permanent (namedPermanent galionAttackDeclared
        "Galion, Elvenking's Butler").id)) with
  | .error msg => mentions msg "Illegal target"
  | .ok _ => false
#guard
  let g := addPermanent galionAttackDeclared grizzlyBears ⟨1⟩ ⟨1⟩
  match g.apply ⟨0⟩ (.target (Target.permanent (namedPermanent g "Grizzly Bears").id)) with
  | .error msg => mentions msg "Illegal target"
  | .ok _ => false
#guard
  match galionAttackDeclared.apply ⟨0⟩ (.target (Target.player ⟨1⟩)) with
  | .error msg => mentions msg "Illegal target"
  | .ok _ => false

-- The heuristic targets the other creature you control.
#guard
  match Agent.choose galionAttackDeclared ⟨0⟩ with
  | some (.target (Target.permanent tid)) =>
    (galionAttackDeclared.object! tid).name == "Llanowar Elves"
  | _ => false

#guard galionTargeted.pending == .none
#guard galionTargeted.hasPriority ⟨0⟩
#guard galionTargeted.stack.back!.targets ==
  #[Target.permanent (namedPermanent galionTargeted "Llanowar Elves").id]
#guard galionTargeted.stack.back!.targetsAnnounced
#guard galionTargeted.log.any (fun s => mentions s "chooses Llanowar Elves as a target")

#guard galionResolved.stack.isEmpty
#guard galionResolved.basePower (namedPermanent galionResolved "Llanowar Elves") == 4
#guard galionResolved.baseToughness (namedPermanent galionResolved "Llanowar Elves") == 4
#guard galionResolved.power (namedPermanent galionResolved "Llanowar Elves") == 4
#guard galionResolved.toughness (namedPermanent galionResolved "Llanowar Elves") == 4
#guard galionResolved.log.any (fun s =>
  mentions s "base power and toughness become 4/4 until end of turn")

#guard galionOnCounteredElves.basePower (namedPermanent galionOnCounteredElves "Llanowar Elves") == 4
#guard galionOnCounteredElves.power (namedPermanent galionOnCounteredElves "Llanowar Elves") == 5
#guard (namedPermanent galionOnCounteredElves "Llanowar Elves").status.plusOnePlusOne == 1

#guard galionPumpedResolved.power
  (namedPermanent galionPumpedResolved "Galion, Elvenking's Butler") == 6
#guard galionPumpedResolved.power (namedPermanent galionPumpedResolved "Llanowar Elves") == 6
#guard galionPumpedResolved.log.any (fun s =>
  mentions s "base power and toughness become 6/6 until end of turn")

#guard galionPumpedAfterResolve.power
  (namedPermanent galionPumpedAfterResolve "Galion, Elvenking's Butler") == 7
#guard galionPumpedAfterResolve.power
  (namedPermanent galionPumpedAfterResolve "Llanowar Elves") == 4

/-- Overwrites a “P/T equal to lands you control” CDA (layer 7b over 7a). -/
def galionOnPathmaker : Game :=
  let g := addForests afterDraw ⟨0⟩ 2
  let g := addPermanent g galionElvenkingsButler ⟨0⟩ ⟨0⟩
  let g := addPermanent g mirkwoodPathmaker ⟨0⟩ ⟨0⟩
  let g := passBoth (skipTo g .beginningOfCombat 80)
  let g := mustApply g ⟨0⟩
    (.declareAttackers #[(namedPermanent g "Galion, Elvenking's Butler").id])
  let g := mustApply g ⟨0⟩
    (.target (Target.permanent (namedPermanent g "Mirkwood Pathmaker").id))
  passBoth g

#guard galionOnPathmaker.power (namedPermanent galionOnPathmaker "Mirkwood Pathmaker") == 4
#guard galionOnPathmaker.basePower (namedPermanent galionOnPathmaker "Mirkwood Pathmaker") == 4

/-- The set effect wears off in cleanup; Pathmaker returns to land-count P/T. -/
def afterGalionCleanup : Game := passBoth (skipTo galionResolved .end 80)

#guard afterGalionCleanup.power (namedPermanent afterGalionCleanup "Llanowar Elves") == 1
#guard afterGalionCleanup.basePower (namedPermanent afterGalionCleanup "Llanowar Elves") == 1
#guard (afterGalionCleanup.setBasePower (namedPermanent afterGalionCleanup "Llanowar Elves")).isNone

def afterGalionPathmakerCleanup : Game := passBoth (skipTo galionOnPathmaker .end 80)

#guard afterGalionPathmakerCleanup.power
  (namedPermanent afterGalionPathmakerCleanup "Mirkwood Pathmaker") == 2

/-- “Up to one”: declining leaves the other creature unchanged. -/
def galionDeclined : Game :=
  let g := mustApply galionAttackDeclared ⟨0⟩ .decline
  passBoth g

#guard galionDeclined.stack.isEmpty
#guard galionDeclined.power (namedPermanent galionDeclined "Llanowar Elves") == 1
#guard galionDeclined.log.any (fun s => mentions s "chooses no target")
#guard galionDeclined.log.any (fun s => mentions s "No target was chosen")

/-- No other creature you control: the trigger still goes on the stack (CR 603.3d). -/
def galionAloneDeclared : Game :=
  let g := addPermanent started galionElvenkingsButler ⟨0⟩ ⟨0⟩
  let g := passBoth (skipTo g .beginningOfCombat 80)
  mustApply g ⟨0⟩ (.declareAttackers #[(namedPermanent g "Galion, Elvenking's Butler").id])

#guard galionAloneDeclared.pending == .chooseTargets ⟨0⟩
#guard galionAloneDeclared.stack.size == 1
#guard (galionAloneDeclared.legalProposedTargets ⟨0⟩
  (galionAloneDeclared.object! galionAloneDeclared.stack.back!.objectId)).isEmpty
#guard
  match Agent.choose galionAloneDeclared ⟨0⟩ with
  | some .decline => true
  | _ => false

def galionAloneResolved : Game :=
  let g := mustApply galionAloneDeclared ⟨0⟩ .decline
  passBoth g

#guard galionAloneResolved.stack.isEmpty
#guard galionAloneResolved.log.any (fun s => mentions s "chooses no target")

/-- Last known P/T if Galion leaves before resolution (CR 113.7a). -/
def galionSourceGone : Game :=
  let g := galionTargeted
  let id := (namedPermanent g "Galion, Elvenking's Butler").id
  let (g, _) := g.move id (.graveyard (g.object! id).owner) none
  passBoth g

#guard galionSourceGone.stack.isEmpty
#guard !(galionSourceGone.battlefield.any (fun o => o.name == "Galion, Elvenking's Butler"))
#guard galionSourceGone.power (namedPermanent galionSourceGone "Llanowar Elves") == 4
#guard galionSourceGone.log.any (fun s =>
  mentions s "base power and toughness become 4/4 until end of turn")

/-- If the targeted creature leaves before resolution, the trigger does nothing. -/
def galionTargetGone : Game :=
  let id := (namedPermanent galionTargeted "Llanowar Elves").id
  let (g, _) := galionTargeted.move id (.graveyard ⟨0⟩) none
  passBoth g

#guard galionTargetGone.log.any (fun s => mentions s "no longer in play")
#guard !(galionTargetGone.battlefield.any (fun o => o.name == "Llanowar Elves"))

/- Oliphaunt: attack trigger pumps another creature you control and grants trample. -/

def oliphauntAndOgre : Game :=
  addPermanent (addPermanent started oliphaunt ⟨0⟩ ⟨0⟩) grayOgre ⟨0⟩ ⟨0⟩

#guard oliphaunt.triggeredAbilities == #[.onAttackOtherGets2AndTrample]
#guard oliphauntAndOgre.hasTrample (namedPermanent oliphauntAndOgre "Oliphaunt")
#guard !oliphauntAndOgre.hasTrample (namedPermanent oliphauntAndOgre "Gray Ogre")
#guard oliphauntAndOgre.power (namedPermanent oliphauntAndOgre "Gray Ogre") == 2

def oliphauntAttackDeclared : Game :=
  let g := passBoth (skipTo oliphauntAndOgre .beginningOfCombat 80)
  mustApply g ⟨0⟩ (.declareAttackers #[(namedPermanent g "Oliphaunt").id])

#guard oliphauntAttackDeclared.pending == .chooseTargets ⟨0⟩
#guard oliphauntAttackDeclared.stack.size == 1
#guard (oliphauntAttackDeclared.object! oliphauntAttackDeclared.stack.back!.objectId).triggeredAbility ==
  some .onAttackOtherGets2AndTrample
#guard oliphauntAttackDeclared.stack.back!.targets.isEmpty
#guard !oliphauntAttackDeclared.stack.back!.targetsAnnounced
#guard oliphauntAttackDeclared.log.any (fun s => mentions s "attack trigger is put on the stack")
#guard oliphauntAttackDeclared.log.any (fun s => mentions s "must choose a target (CR 603.3d")
#guard !oliphauntAttackDeclared.hasPriority ⟨0⟩
#guard oliphauntAttackDeclared.actor == some ⟨0⟩

-- Cannot target Oliphaunt himself, an opponent's creature, or a player.
#guard
  match oliphauntAttackDeclared.apply ⟨0⟩
      (.target (Target.permanent (namedPermanent oliphauntAttackDeclared "Oliphaunt").id)) with
  | .error msg => mentions msg "Illegal target"
  | .ok _ => false
#guard
  let g := addPermanent oliphauntAttackDeclared grizzlyBears ⟨1⟩ ⟨1⟩
  match g.apply ⟨0⟩ (.target (Target.permanent (namedPermanent g "Grizzly Bears").id)) with
  | .error msg => mentions msg "Illegal target"
  | .ok _ => false
#guard
  match oliphauntAttackDeclared.apply ⟨0⟩ (.target (Target.player ⟨1⟩)) with
  | .error msg => mentions msg "Illegal target"
  | .ok _ => false

-- The trigger is not optional: decline is illegal when a target is required.
#guard
  match oliphauntAttackDeclared.apply ⟨0⟩ .decline with
  | .error msg => mentions msg "requires a target"
  | .ok _ => false

-- The heuristic targets the other creature you control.
#guard
  match Agent.choose oliphauntAttackDeclared ⟨0⟩ with
  | some (.target (Target.permanent tid)) =>
    (oliphauntAttackDeclared.object! tid).name == "Gray Ogre"
  | _ => false

def oliphauntTargeted : Game :=
  mustApply oliphauntAttackDeclared ⟨0⟩
    (.target (Target.permanent (namedPermanent oliphauntAttackDeclared "Gray Ogre").id))

#guard oliphauntTargeted.pending == .none
#guard oliphauntTargeted.hasPriority ⟨0⟩
#guard oliphauntTargeted.stack.back!.targets ==
  #[Target.permanent (namedPermanent oliphauntTargeted "Gray Ogre").id]
#guard oliphauntTargeted.stack.back!.targetsAnnounced
#guard oliphauntTargeted.log.any (fun s => mentions s "chooses Gray Ogre as a target")

def oliphauntResolved : Game := passBoth oliphauntTargeted

#guard oliphauntResolved.stack.isEmpty
#guard oliphauntResolved.power (namedPermanent oliphauntResolved "Gray Ogre") == 4
#guard oliphauntResolved.toughness (namedPermanent oliphauntResolved "Gray Ogre") == 2
#guard oliphauntResolved.hasTrample (namedPermanent oliphauntResolved "Gray Ogre")
#guard KeywordAbility.hasTrample (oliphauntResolved.effectiveKeywords
  (namedPermanent oliphauntResolved "Gray Ogre"))
#guard oliphauntResolved.log.any (fun s =>
  mentions s "gets +2/+0 until end of turn")
#guard oliphauntResolved.log.any (fun s =>
  mentions s "gains trample until end of turn")

-- Pump stacks with printed power; Oliphaunt itself is unchanged.
#guard oliphauntResolved.power (namedPermanent oliphauntResolved "Oliphaunt") == 6
#guard oliphauntResolved.hasTrample (namedPermanent oliphauntResolved "Oliphaunt")

/-- The pump and granted trample wear off in cleanup. -/
def afterOliphauntCleanup : Game := passBoth (skipTo oliphauntResolved .end 80)

#guard afterOliphauntCleanup.power (namedPermanent afterOliphauntCleanup "Gray Ogre") == 2
#guard !afterOliphauntCleanup.hasTrample (namedPermanent afterOliphauntCleanup "Gray Ogre")
#guard afterOliphauntCleanup.hasTrample (namedPermanent afterOliphauntCleanup "Oliphaunt")

/-- Granted trample assigns leftover combat damage (4/2 Ogre vs 1/1 Elves). -/
def oliphauntBothAttackDeclared : Game :=
  let g := passBoth (skipTo oliphauntAndOgre .beginningOfCombat 80)
  mustApply g ⟨0⟩ (.declareAttackers #[
    (namedPermanent g "Oliphaunt").id,
    (namedPermanent g "Gray Ogre").id])

def oliphauntBothResolved : Game :=
  let g := mustApply oliphauntBothAttackDeclared ⟨0⟩
    (.target (Target.permanent (namedPermanent oliphauntBothAttackDeclared "Gray Ogre").id))
  passBoth g

#guard oliphauntBothResolved.power (namedPermanent oliphauntBothResolved "Gray Ogre") == 4
#guard oliphauntBothResolved.hasTrample (namedPermanent oliphauntBothResolved "Gray Ogre")
#guard (namedPermanent oliphauntBothResolved "Gray Ogre").status.attacking
#guard (namedPermanent oliphauntBothResolved "Oliphaunt").status.attacking

def afterOliphauntTrampleCombat : Game :=
  let g := addPermanent oliphauntBothResolved llanowarElves ⟨1⟩ ⟨1⟩
  let g := passBoth g
  let g := mustApply g ⟨1⟩ (.declareBlockers #[(
    (namedPermanent g "Llanowar Elves").id,
    (namedPermanent g "Gray Ogre").id)])
  passBoth g

#guard afterOliphauntTrampleCombat.log.any (fun s =>
  mentions s "Gray Ogre deals 1 combat damage to Llanowar Elves")
#guard afterOliphauntTrampleCombat.log.any (fun s =>
  mentions s "Gray Ogre tramples for 3 to Nissa")
#guard afterOliphauntTrampleCombat.log.any (fun s =>
  mentions s "Oliphaunt deals 6 combat damage to Nissa")
#guard (afterOliphauntTrampleCombat.player ⟨1⟩).life == 11

/-- Without the trigger, the same Ogre assigns all damage to the blocker. -/
def ogreOnlyVsElves : Game :=
  addPermanent (addPermanent started grayOgre ⟨0⟩ ⟨0⟩) llanowarElves ⟨1⟩ ⟨1⟩

def afterOgreNoGrantedTrample : Game :=
  let g := passBoth (skipTo ogreOnlyVsElves .beginningOfCombat 80)
  let g := mustApply g ⟨0⟩ (.declareAttackers #[(namedPermanent g "Gray Ogre").id])
  let g := passBoth g
  let g := mustApply g ⟨1⟩ (.declareBlockers #[(
    (namedPermanent g "Llanowar Elves").id,
    (namedPermanent g "Gray Ogre").id)])
  passBoth g

#guard afterOgreNoGrantedTrample.log.any (fun s =>
  mentions s "Gray Ogre deals 2 combat damage to Llanowar Elves")
#guard !afterOgreNoGrantedTrample.log.any (fun s => mentions s "tramples")
#guard (afterOgreNoGrantedTrample.player ⟨1⟩).life == 20

/-- No other creature you control: the trigger is removed (CR 603.3d). -/
def oliphauntAloneDeclared : Game :=
  let g := addPermanent started oliphaunt ⟨0⟩ ⟨0⟩
  let g := passBoth (skipTo g .beginningOfCombat 80)
  mustApply g ⟨0⟩ (.declareAttackers #[(namedPermanent g "Oliphaunt").id])

#guard oliphauntAloneDeclared.stack.isEmpty
#guard oliphauntAloneDeclared.pending == .none
#guard oliphauntAloneDeclared.hasPriority ⟨0⟩
#guard oliphauntAloneDeclared.log.any (fun s => mentions s "no legal target")

/-- The effect does not depend on Oliphaunt remaining in play. -/
def oliphauntSourceGone : Game :=
  let g := oliphauntTargeted
  let id := (namedPermanent g "Oliphaunt").id
  let (g, _) := g.move id (.graveyard (g.object! id).owner) none
  passBoth g

#guard oliphauntSourceGone.stack.isEmpty
#guard !(oliphauntSourceGone.battlefield.any (fun o => o.name == "Oliphaunt"))
#guard oliphauntSourceGone.power (namedPermanent oliphauntSourceGone "Gray Ogre") == 4
#guard oliphauntSourceGone.hasTrample (namedPermanent oliphauntSourceGone "Gray Ogre")
#guard oliphauntSourceGone.log.any (fun s =>
  mentions s "gets +2/+0 until end of turn")
#guard oliphauntSourceGone.log.any (fun s =>
  mentions s "gains trample until end of turn")

/-- If the targeted creature leaves before resolution, the trigger does nothing. -/
def oliphauntTargetGone : Game :=
  let id := (namedPermanent oliphauntTargeted "Gray Ogre").id
  let (g, _) := oliphauntTargeted.move id (.graveyard ⟨0⟩) none
  passBoth g

#guard oliphauntTargetGone.log.any (fun s => mentions s "no longer in play")
#guard !(oliphauntTargetGone.battlefield.any (fun o => o.name == "Gray Ogre"))

/- Lothlórien Lookout: attack trigger scries 1 (CR 508.3a / 701.22). -/

#guard lothlorienLookout.triggeredAbilities == #[.onAttackScry 1]
#guard lothlorienLookout.power == some (.fixed 1)
#guard lothlorienLookout.toughness == some (.fixed 3)

def lookoutOnBattlefield : Game :=
  addPermanent started lothlorienLookout ⟨0⟩ ⟨0⟩

#guard lookoutOnBattlefield.power (namedPermanent lookoutOnBattlefield "Lothlórien Lookout") == 1
#guard lookoutOnBattlefield.toughness (namedPermanent lookoutOnBattlefield "Lothlórien Lookout") == 3

def lookoutAttackDeclared : Game :=
  let g := passBoth (skipTo lookoutOnBattlefield .beginningOfCombat 80)
  mustApply g ⟨0⟩ (.declareAttackers #[(namedPermanent g "Lothlórien Lookout").id])

#guard lookoutAttackDeclared.stack.size == 1
#guard (lookoutAttackDeclared.object! lookoutAttackDeclared.stack.back!.objectId).name ==
  "Lothlórien Lookout's ability"
#guard (lookoutAttackDeclared.object! lookoutAttackDeclared.stack.back!.objectId).triggeredAbility ==
  some (.onAttackScry 1)
#guard (lookoutAttackDeclared.object! lookoutAttackDeclared.stack.back!.objectId).sourceId ==
  some (namedPermanent lookoutAttackDeclared "Lothlórien Lookout").id
#guard lookoutAttackDeclared.log.any (fun s => mentions s "attack trigger is put on the stack")
#guard lookoutAttackDeclared.step == .declareAttackers
#guard lookoutAttackDeclared.hasPriority ⟨0⟩
#guard (namedPermanent lookoutAttackDeclared "Lothlórien Lookout").status.attacking

def lookoutScrying : Game := passBoth lookoutAttackDeclared

#guard
  match lookoutScrying.pending with
  | .scry ⟨0⟩ 1 _ => true
  | _ => false
#guard lookoutScrying.actor == some ⟨0⟩
#guard !lookoutScrying.hasPriority ⟨0⟩
#guard lookoutScrying.log.any (fun s => mentions s "scries 1")
#guard lookoutScrying.stack.size == 1
#guard lookoutScrying.battlefield.any (fun o => o.name == "Lothlórien Lookout")

def lookoutScried : Game := keepScry lookoutScrying

#guard lookoutScried.pending == .none
#guard lookoutScried.stack.isEmpty
#guard lookoutScried.hasPriority ⟨0⟩
#guard lookoutScried.battlefield.any (fun o => o.name == "Lothlórien Lookout")

-- The agent keeps scried cards on top.
#guard
  match Agent.choose lookoutScrying ⟨0⟩ with
  | some (.scry top bottom) =>
    bottom.isEmpty && top == lookoutScrying.scryLookedIds ⟨0⟩ 1
  | _ => false

/-- Known library: Forest on top; scry 1 looks at that card. -/
def lookoutKnownLib : Game :=
  addToLibraryTop lookoutAttackDeclared forest ⟨0⟩

def lookoutKnownScrying : Game := passBoth lookoutKnownLib

#guard
  let looked := lookoutKnownScrying.scryLookedIds ⟨0⟩ 1
  looked.size == 1 &&
    (lookoutKnownScrying.object! looked[0]!).name == "Forest"

def lookoutForestToBottom : Game :=
  let looked := lookoutKnownScrying.scryLookedIds ⟨0⟩ 1
  mustApply lookoutKnownScrying ⟨0⟩ (.scry #[] looked)

#guard
  let lib := (lookoutForestToBottom.player ⟨0⟩).library
  lib.size == (lookoutKnownScrying.player ⟨0⟩).library.size &&
    (lookoutForestToBottom.object! lib[0]!).name == "Forest"
#guard lookoutForestToBottom.log.any (fun s =>
  mentions s "puts Forest on the bottom of their library")

/-- The trigger still scries if Lothlórien Lookout has left the battlefield (CR 113.7a). -/
def lookoutLeftBeforeTrigger : Game :=
  let id := (namedPermanent lookoutKnownLib "Lothlórien Lookout").id
  let (g, _) := lookoutKnownLib.move id (.graveyard ⟨0⟩) none
  passBoth g

#guard
  match lookoutLeftBeforeTrigger.pending with
  | .scry ⟨0⟩ 1 _ => true
  | _ => false
#guard !(lookoutLeftBeforeTrigger.battlefield.any (fun o => o.name == "Lothlórien Lookout"))
#guard (lookoutLeftBeforeTrigger.player ⟨0⟩).graveyard.any (fun id =>
  (lookoutLeftBeforeTrigger.object! id).name == "Lothlórien Lookout")
#guard
  let looked := lookoutLeftBeforeTrigger.scryLookedIds ⟨0⟩ 1
  looked.size == 1 &&
    (lookoutLeftBeforeTrigger.object! looked[0]!).name == "Forest"

/-- Another creature attacking does not trigger Lothlórien Lookout. -/
def lookoutIdleWhileBearsAttack : Game :=
  let g := addPermanent lookoutOnBattlefield grizzlyBears ⟨0⟩ ⟨0⟩
  let g := passBoth (skipTo g .beginningOfCombat 80)
  mustApply g ⟨0⟩ (.declareAttackers #[(namedPermanent g "Grizzly Bears").id])

#guard lookoutIdleWhileBearsAttack.stack.isEmpty
#guard !lookoutIdleWhileBearsAttack.log.any (fun s => mentions s "attack trigger")
#guard (namedPermanent lookoutIdleWhileBearsAttack "Grizzly Bears").status.attacking
#guard !(namedPermanent lookoutIdleWhileBearsAttack "Lothlórien Lookout").status.attacking

/-- Entering the battlefield does not scry. -/
def lookoutSetup : Game :=
  withGreenMana (addToHand afterDraw lothlorienLookout ⟨0⟩) ⟨0⟩ 2

#guard lookoutSetup.canCast ⟨0⟩ (handCardNamed lookoutSetup ⟨0⟩ "Lothlórien Lookout")
#guard lookoutSetup.asSorcery? ⟨0⟩

def lookoutEntered : Game :=
  let g := mustApply lookoutSetup ⟨0⟩
    (.cast (handCardNamed lookoutSetup ⟨0⟩ "Lothlórien Lookout").id)
  passBoth (mustApply g ⟨0⟩ .pay)

#guard lookoutEntered.stack.isEmpty
#guard lookoutEntered.pending == .none
#guard lookoutEntered.battlefield.any (fun o => o.name == "Lothlórien Lookout")
#guard !lookoutEntered.log.any (fun s => mentions s "scries")
#guard !lookoutEntered.log.any (fun s => mentions s "enters trigger")

end Mtg.Engine.Tests
end

/-! ## Consolidated from `Mulligans.lean` -/

section
/-!
# London mulligans, multiplayer combat, and Brawl.
-/

namespace Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

/-- CR 103.5: the starting player declares first; the mulligan is taken only
after every remaining player has declared. -/
def afterChandraDeclaresMulligan : Game :=
  mustApply drawnHands ⟨0⟩ .takeMulligan

#guard afterChandraDeclaresMulligan.pending == .declareMulligan ⟨1⟩
#guard afterChandraDeclaresMulligan.actor == some ⟨1⟩
#guard (afterChandraDeclaresMulligan.player ⟨0⟩).hand == (drawnHands.player ⟨0⟩).hand
#guard (afterChandraDeclaresMulligan.player ⟨0⟩).mulligansTaken == 0
#guard afterChandraDeclaresMulligan.willMulligan == #[⟨0⟩]
#guard afterChandraDeclaresMulligan.log.any (fun s => mentions s "will take a mulligan")
#guard !afterChandraDeclaresMulligan.log.any (fun s => mentions s "takes a mulligan (")

/-- Nissa keeps; then Chandra's declared mulligan is taken (CR 103.5). -/
def afterChandraMulligan : Game :=
  mustApply afterChandraDeclaresMulligan ⟨1⟩ .keep

#guard afterChandraMulligan.pending == .putOnBottom ⟨0⟩ 1
#guard afterChandraMulligan.actor == some ⟨0⟩
#guard (afterChandraMulligan.player ⟨0⟩).hand.size == 7
#guard (afterChandraMulligan.player ⟨0⟩).mulligansTaken == 1
#guard (afterChandraMulligan.player ⟨0⟩).library.size == 53
#guard (afterChandraMulligan.player ⟨1⟩).keptOpeningHand
#guard (afterChandraMulligan.player ⟨1⟩).hand == (drawnHands.player ⟨1⟩).hand
#guard afterChandraMulligan.log.any (fun s => mentions s "takes a mulligan")
#guard afterChandraMulligan.log.any (fun s => mentions s "at the same time")

def chandraBottomCard : GameObject :=
  match (afterChandraMulligan.handObjects ⟨0⟩)[0]? with
  | some o => o
  | none => panic! "expected a card to put on the bottom"

def afterChandraBottoms : Game :=
  mustApply afterChandraMulligan ⟨0⟩ (.putOnBottom #[chandraBottomCard.id])

#guard (afterChandraBottoms.player ⟨0⟩).hand.size == 6
#guard (afterChandraBottoms.player ⟨0⟩).library.size == 54
#guard afterChandraBottoms.pending == .declareMulligan ⟨0⟩
#guard (afterChandraBottoms.player ⟨1⟩).keptOpeningHand
#guard !(afterChandraBottoms.player ⟨0⟩).keptOpeningHand
#guard (afterChandraBottoms.object! (afterChandraBottoms.player ⟨0⟩).library[0]!).name ==
  chandraBottomCard.name
#guard afterChandraBottoms.log.any (fun s => mentions s "on the bottom of their library")

def afterChandraKeepsSix : Game :=
  mustApply afterChandraBottoms ⟨0⟩ .keep

#guard afterChandraKeepsSix.pending == .none
#guard afterChandraKeepsSix.step == .upkeep
#guard afterChandraKeepsSix.isFirstTurn
#guard (afterChandraKeepsSix.player ⟨0⟩).hand.size == 6
#guard (afterChandraKeepsSix.player ⟨1⟩).hand.size == 7
#guard (afterChandraKeepsSix.player ⟨0⟩).keptOpeningHand
#guard afterChandraKeepsSix.log.any (fun s => mentions s "takes the first turn")

/-- Both players declare a mulligan before either hand is shuffled (CR 103.5). -/
def afterBothDeclareMulligan : Game :=
  mustApply afterChandraDeclaresMulligan ⟨1⟩ .takeMulligan

#guard afterBothDeclareMulligan.pending == .putOnBottom ⟨0⟩ 1
#guard afterBothDeclareMulligan.actor == some ⟨0⟩
#guard (afterBothDeclareMulligan.player ⟨0⟩).mulligansTaken == 1
#guard (afterBothDeclareMulligan.player ⟨1⟩).mulligansTaken == 1
#guard (afterBothDeclareMulligan.player ⟨0⟩).hand.size == 7
#guard (afterBothDeclareMulligan.player ⟨1⟩).hand.size == 7
#guard (afterBothDeclareMulligan.player ⟨1⟩).hand != (drawnHands.player ⟨1⟩).hand
#guard afterBothDeclareMulligan.mulliganToBottom == #[⟨0⟩, ⟨1⟩]
#guard afterBothDeclareMulligan.log.any (fun s => mentions s "will take a mulligan")

def afterChandraBottomsBothMulligan : Game :=
  let id := (afterBothDeclareMulligan.player ⟨0⟩).hand[0]!
  mustApply afterBothDeclareMulligan ⟨0⟩ (.putOnBottom #[id])

#guard afterChandraBottomsBothMulligan.pending == .putOnBottom ⟨1⟩ 1
#guard afterChandraBottomsBothMulligan.actor == some ⟨1⟩
#guard (afterChandraBottomsBothMulligan.player ⟨0⟩).hand.size == 6
#guard (afterChandraBottomsBothMulligan.player ⟨1⟩).hand.size == 7

#guard started.pending == .none
#guard (started.player ⟨0⟩).keptOpeningHand
#guard (started.player ⟨1⟩).keptOpeningHand

-- Lands cannot be played before opening hands are kept.
#guard
  match drawnHands.apply ⟨0⟩ (.playLand (drawnHands.player ⟨0⟩).hand[0]!) with
  | .error _ => true
  | .ok _ => false

-- Nissa cannot declare before Chandra in the first round.
#guard
  match drawnHands.apply ⟨1⟩ .takeMulligan with
  | .error msg => mentions msg "not your turn"
  | .ok _ => false

#guard
  match started.apply ⟨0⟩ .takeMulligan with
  | .error msg => mentions msg "Not time to take a mulligan"
  | .ok _ => false

#guard
  match afterChandraMulligan.apply ⟨0⟩ (.putOnBottom #[]) with
  | .error msg => mentions msg "exactly 1"
  | .ok _ => false

#guard
  match afterChandraMulligan.apply ⟨0⟩ (.putOnBottom #[⟨99999⟩]) with
  | .error msg => msg == "no such object"
  | .ok _ => false

/-- The seventh mulligan leaves a zero-card hand; further mulligans are illegal. -/
def seventhMulligan : Game :=
  let g := drawnHands.changePlayer ⟨0⟩ (.mulligansTaken 6)
  let g := mustApply g ⟨0⟩ .takeMulligan
  mustApply g ⟨1⟩ .keep

#guard seventhMulligan.pending == .putOnBottom ⟨0⟩ 7

def afterZeroHand : Game :=
  mustApply seventhMulligan ⟨0⟩ (.putOnBottom (seventhMulligan.player ⟨0⟩).hand)

#guard (afterZeroHand.player ⟨0⟩).hand.size == 0
#guard (afterZeroHand.player ⟨0⟩).keptOpeningHand
#guard afterZeroHand.pending == .none
#guard afterZeroHand.step == .upkeep

#guard
  let g := drawnHands.changePlayer ⟨0⟩ (.mulligansTaken 7)
  match g.apply ⟨0⟩ .takeMulligan with
  | .error msg => mentions msg "zero cards"
  | .ok _ => false

#guard !drawnHands.isMultiplayer
#guard !drawnHands.freeFirstMulligan
#guard !drawnHands.brawl
#guard drawnHands.countedMulligans ⟨0⟩ == 0

#guard threeDrawnHands.isMultiplayer
#guard threeDrawnHands.freeFirstMulligan
#guard !threeDrawnHands.skipsFirstDraw
#guard threeDrawnHands.pending == .declareMulligan ⟨0⟩
#guard threeDrawnHands.players.size == 3

/-- CR 103.5c: the first multiplayer mulligan puts no cards on the bottom. -/
def afterThreeChandraDeclares : Game :=
  mustApply threeDrawnHands ⟨0⟩ .takeMulligan

#guard afterThreeChandraDeclares.pending == .declareMulligan ⟨1⟩
#guard (afterThreeChandraDeclares.player ⟨0⟩).mulligansTaken == 0

def afterThreeFirstMulligan : Game :=
  let g := mustApply afterThreeChandraDeclares ⟨1⟩ .keep
  mustApply g ⟨2⟩ .keep

#guard afterThreeFirstMulligan.pending == .declareMulligan ⟨0⟩
#guard afterThreeFirstMulligan.actor == some ⟨0⟩
#guard (afterThreeFirstMulligan.player ⟨0⟩).hand.size == 7
#guard (afterThreeFirstMulligan.player ⟨0⟩).mulligansTaken == 1
#guard afterThreeFirstMulligan.countedMulligans ⟨0⟩ == 0
#guard !(afterThreeFirstMulligan.player ⟨0⟩).keptOpeningHand
#guard (afterThreeFirstMulligan.player ⟨1⟩).keptOpeningHand
#guard (afterThreeFirstMulligan.player ⟨2⟩).keptOpeningHand
#guard afterThreeFirstMulligan.log.any (fun s => mentions s "CR 103.5c")
#guard afterThreeFirstMulligan.log.any (fun s =>
  mentions s "puts no cards on the bottom")
#guard afterThreeFirstMulligan.canTakeMulligan ⟨0⟩

/-- The second multiplayer mulligan counts as the first toward bottoming. -/
def afterThreeSecondMulligan : Game :=
  mustApply afterThreeFirstMulligan ⟨0⟩ .takeMulligan

#guard afterThreeSecondMulligan.pending == .putOnBottom ⟨0⟩ 1
#guard (afterThreeSecondMulligan.player ⟨0⟩).mulligansTaken == 2
#guard afterThreeSecondMulligan.countedMulligans ⟨0⟩ == 1
#guard (afterThreeSecondMulligan.player ⟨0⟩).hand.size == 7

/-- In multiplayer, one extra mulligan is legal before the zero-card limit. -/
def eighthMultiplayerMulligan : Game :=
  let g := threeDrawnHands.changePlayer ⟨0⟩ (.mulligansTaken 7)
  let g := mustApply g ⟨0⟩ .takeMulligan
  let g := mustApply g ⟨1⟩ .keep
  mustApply g ⟨2⟩ .keep

#guard eighthMultiplayerMulligan.pending == .putOnBottom ⟨0⟩ 7
#guard (eighthMultiplayerMulligan.player ⟨0⟩).mulligansTaken == 8
#guard eighthMultiplayerMulligan.countedMulligans ⟨0⟩ == 7

#guard threeStarted.players.size == 3
#guard threeStarted.activePlayer == ⟨0⟩

/-- Chandra has a Gray Ogre and must declare attackers. -/
def threeReadyToAttack : Game :=
  skipToPending (addPermanent threeStarted grayOgre ⟨0⟩ ⟨0⟩) .declareAttackers 200

#guard threeReadyToAttack.pending == .declareAttackers
#guard threeReadyToAttack.activePlayer == ⟨0⟩
#guard threeReadyToAttack.opponent ⟨0⟩ == ⟨1⟩

/-- Default declaration attacks the next opponent (Nissa). -/
def threeOgreAttacksNissa : Game :=
  mustApply threeReadyToAttack ⟨0⟩
    (.declareAttackers #[(namedPermanent threeReadyToAttack "Gray Ogre").id])

#guard (namedPermanent threeOgreAttacksNissa "Gray Ogre").status.attackingTarget == some (.player ⟨1⟩)
#guard threeOgreAttacksNissa.defendingPlayer == ⟨1⟩

/-- Chandra can choose to attack Liliana instead of Nissa (CR 508.1). -/
def threeOgreAttacksLiliana : Game :=
  mustApply threeReadyToAttack ⟨0⟩
    (.declareAttackers #[(namedPermanent threeReadyToAttack "Gray Ogre").id] (some ⟨2⟩))

#guard (namedPermanent threeOgreAttacksLiliana "Gray Ogre").status.attackingTarget == some (.player ⟨2⟩)
#guard threeOgreAttacksLiliana.defendingPlayer == ⟨2⟩
#guard threeOgreAttacksLiliana.log.any (fun s => mentions s "attacks Liliana with Gray Ogre")

#guard
  match threeReadyToAttack.declareAttackers ⟨0⟩
      #[(namedPermanent threeReadyToAttack "Gray Ogre").id] (some ⟨0⟩) with
  | .error msg => mentions msg "cannot attack yourself"
  | .ok _ => false

/-- Liliana, not Nissa, declares blockers when she is being attacked. -/
def threeLilianaToBlock : Game :=
  skipToPending threeOgreAttacksLiliana .declareBlockers 80

#guard threeLilianaToBlock.pending == .declareBlockers
#guard threeLilianaToBlock.actor == some ⟨2⟩
#guard threeLilianaToBlock.defendingPlayer == ⟨2⟩

/-- Unblocked combat damage goes to the chosen defending player. -/
def threeLilianaTookCombat : Game :=
  skipTo threeOgreAttacksLiliana .postcombatMain 80

#guard (threeLilianaTookCombat.player ⟨2⟩).life == 18
#guard (threeLilianaTookCombat.player ⟨1⟩).life == 20
#guard (threeLilianaTookCombat.player ⟨0⟩).life == 20

/-- Two Gray Ogres so each can attack a different opponent (CR 508.1). -/
def threeTwoOgresReady : Game :=
  skipToPending
    (addPermanent (addPermanent threeStarted grayOgre ⟨0⟩ ⟨0⟩) grayOgre ⟨0⟩ ⟨0⟩)
    .declareAttackers 200

#guard threeTwoOgresReady.pending == .declareAttackers
#guard (threeTwoOgresReady.battlefield.filter (·.name == "Gray Ogre")).size == 2

def threeSplitAttack : Game :=
  let ogres := threeTwoOgresReady.battlefield.filter (·.name == "Gray Ogre")
  mustApply threeTwoOgresReady ⟨0⟩
    (.declareAttackers #[ogres[0]!.id, ogres[1]!.id] none #[some ⟨1⟩, some ⟨2⟩])

#guard
  let ogres := threeSplitAttack.battlefield.filter (·.name == "Gray Ogre")
  ogres[0]!.status.attackingTarget == some (.player ⟨1⟩) &&
    ogres[1]!.status.attackingTarget == some (.player ⟨2⟩)
#guard threeSplitAttack.log.any (fun s => mentions s "attacks Nissa with Gray Ogre")
#guard threeSplitAttack.log.any (fun s => mentions s "attacks Liliana with Gray Ogre")

/-- Nissa declares blockers first (APNAP), then Liliana. -/
def threeSplitNissaToBlock : Game :=
  skipToPending threeSplitAttack .declareBlockers 80

#guard threeSplitNissaToBlock.pending == .declareBlockers
#guard threeSplitNissaToBlock.actor == some ⟨1⟩
#guard threeSplitNissaToBlock.defendingPlayers == #[⟨1⟩, ⟨2⟩]

def threeSplitLilianaToBlock : Game :=
  mustApply threeSplitNissaToBlock ⟨1⟩ (.declareBlockers #[])

#guard threeSplitLilianaToBlock.pending == .declareBlockers
#guard threeSplitLilianaToBlock.actor == some ⟨2⟩

/-- Each unblocked ogre deals 2 to its own defending player. -/
def threeSplitCombatDone : Game :=
  skipTo threeSplitAttack .postcombatMain 80

#guard (threeSplitCombatDone.player ⟨1⟩).life == 18
#guard (threeSplitCombatDone.player ⟨2⟩).life == 18
#guard (threeSplitCombatDone.player ⟨0⟩).life == 20

#guard
  let g := threeDrawnHands.changePlayer ⟨0⟩ (.mulligansTaken 8)
  match g.apply ⟨0⟩ .takeMulligan with
  | .error msg => mentions msg "zero cards"
  | .ok _ => false

/-- CR 103.5c / 903.12g: any Brawl game, including two-player, has a free first
mulligan. -/
def brawlDrawnHands : Game :=
  match Start.start { testConfig 1 with brawl := true } with
  | .ok g => g
  | .error e => panic! e

#guard !brawlDrawnHands.isMultiplayer
#guard brawlDrawnHands.brawl
#guard brawlDrawnHands.freeFirstMulligan
#guard brawlDrawnHands.skipsFirstDraw

def afterBrawlFirstMulligan : Game :=
  let g := mustApply brawlDrawnHands ⟨0⟩ .takeMulligan
  mustApply g ⟨1⟩ .keep

#guard afterBrawlFirstMulligan.pending == .declareMulligan ⟨0⟩
#guard (afterBrawlFirstMulligan.player ⟨0⟩).hand.size == 7
#guard (afterBrawlFirstMulligan.player ⟨0⟩).mulligansTaken == 1
#guard afterBrawlFirstMulligan.countedMulligans ⟨0⟩ == 0
#guard afterBrawlFirstMulligan.log.any (fun s => mentions s "CR 103.5c")

def afterBrawlSecondMulligan : Game :=
  mustApply afterBrawlFirstMulligan ⟨0⟩ .takeMulligan

#guard afterBrawlSecondMulligan.pending == .putOnBottom ⟨0⟩ 1
#guard (afterBrawlSecondMulligan.player ⟨0⟩).mulligansTaken == 2

-- The heuristic keeps opening hands rather than mulliganing.
#guard
  match Agent.choose drawnHands ⟨0⟩ with
  | some .keep => true
  | _ => false

def agentKeepsHands : Game := Agent.play drawnHands 10

#guard (agentKeepsHands.player ⟨0⟩).keptOpeningHand
#guard (agentKeepsHands.player ⟨1⟩).keptOpeningHand
#guard !agentKeepsHands.openingHandsPending
#guard agentKeepsHands.log.any (fun s => mentions s "takes the first turn")

end Mtg.Engine.Tests
end

/-! ## Consolidated from `Damage.lean` -/

section
/-!
# Divided damage, activated pumps, and dies triggers.
-/

namespace Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

/- Gandalf, Spark Starter: reach and divided-damage enters trigger (CR 601.2d). -/

/-- A flying attacker can be blocked by Gandalf (reach) but not by a Gray Ogre. -/
def flyerVsGandalf : Game :=
  let g := addPermanent started smaugTheGreatCalamity ⟨0⟩ ⟨0⟩
  let g := addPermanent g gandalfSparkStarter ⟨1⟩ ⟨1⟩
  let g := addPermanent g grayOgre ⟨1⟩ ⟨1⟩
  let smaug := namedPermanent g "Smaug, the Great Calamity"
  g.markAttacking smaug.id

#guard flyerVsGandalf.canBlock
  (namedPermanent flyerVsGandalf "Gandalf, Spark Starter")
  (namedPermanent flyerVsGandalf "Smaug, the Great Calamity")
#guard !flyerVsGandalf.canBlock
  (namedPermanent flyerVsGandalf "Gray Ogre")
  (namedPermanent flyerVsGandalf "Smaug, the Great Calamity")

/-- Gandalf in hand with enough mana to cast him. -/
def gandalfSetup : Game :=
  withRedMana (addToHand afterDraw gandalfSparkStarter ⟨0⟩) ⟨0⟩ 6

#guard gandalfSetup.canCast ⟨0⟩ (handCardNamed gandalfSetup ⟨0⟩ "Gandalf, Spark Starter")
#guard gandalfSetup.asSorcery? ⟨0⟩
#guard gandalfSparkStarter.hasSorcerySpeed

def proposedGandalf : Game :=
  mustApply gandalfSetup ⟨0⟩ (.cast (handCardNamed gandalfSetup ⟨0⟩ "Gandalf, Spark Starter").id)

#guard proposedGandalf.pending == .activateManaAbilities ⟨0⟩
#guard proposedGandalf.log.any (fun s => mentions s "begins casting Gandalf, Spark Starter")

def paidGandalf : Game := mustApply proposedGandalf ⟨0⟩ .pay

#guard paidGandalf.stack.size == 1
#guard paidGandalf.hasPriority ⟨0⟩
#guard paidGandalf.log.any (fun s => mentions s "casts Gandalf, Spark Starter")

/-- The creature enters; the divided-damage trigger waits for a division (CR 601.2d). -/
def gandalfEntered : Game := passBoth paidGandalf

#guard (namedPermanent gandalfEntered "Gandalf, Spark Starter").printed.power == some (.fixed 4)
#guard gandalfEntered.power (namedPermanent gandalfEntered "Gandalf, Spark Starter") == 4
#guard gandalfEntered.toughness (namedPermanent gandalfEntered "Gandalf, Spark Starter") == 3
#guard KeywordAbility.hasReach (namedPermanent gandalfEntered "Gandalf, Spark Starter").printed.keywords
#guard gandalfEntered.stack.size == 1
#guard (gandalfEntered.object! gandalfEntered.stack.back!.objectId).triggeredAbility ==
  some (.onEnterDealDividedDamage 3 3)
#guard (gandalfEntered.object! gandalfEntered.stack.back!.objectId).sourceId ==
  some (namedPermanent gandalfEntered "Gandalf, Spark Starter").id
#guard gandalfEntered.stack.back!.targets.isEmpty
#guard gandalfEntered.stack.back!.dividedDamage.isEmpty
#guard gandalfEntered.pending == .chooseTargets ⟨0⟩
#guard gandalfEntered.actor == some ⟨0⟩
#guard !gandalfEntered.hasPriority ⟨0⟩
#guard gandalfEntered.log.any (fun s => mentions s "enters the battlefield")
#guard gandalfEntered.log.any (fun s => mentions s "enters trigger is put on the stack")
#guard gandalfEntered.log.any (fun s => mentions s "must divide 3 damage")
#guard gandalfEntered.announcingDividedDamage

-- The heuristic puts all 3 damage on the opponent.
#guard
  match Agent.choose gandalfEntered ⟨0⟩ with
  | some (.target (Target.player q)) => q == ⟨1⟩
  | _ => false

-- A player is a legal target; hexproof does not apply to players.
#guard (gandalfEntered.legalProposedTargets ⟨0⟩
  (gandalfEntered.object! gandalfEntered.stack.back!.objectId)).contains
  (Target.player ⟨1⟩)

-- `target` without an amount assigns all remaining damage (CR 601.2d).
def gandalfTargetedOpponent : Game :=
  mustApply gandalfEntered ⟨0⟩ (.target (Target.player ⟨1⟩))

#guard gandalfTargetedOpponent.pending == .none
#guard gandalfTargetedOpponent.hasPriority ⟨0⟩
#guard gandalfTargetedOpponent.stack.back!.targets == #[Target.player ⟨1⟩]
#guard gandalfTargetedOpponent.stack.back!.dividedDamage == #[3]
#guard gandalfTargetedOpponent.log.any (fun s =>
  mentions s "chooses Nissa to be dealt 3 damage (CR 601.2d)")

def gandalfResolvedOpponent : Game := passBoth gandalfTargetedOpponent

#guard gandalfResolvedOpponent.stack.isEmpty
#guard (gandalfResolvedOpponent.player ⟨1⟩).life == 17
#guard (gandalfResolvedOpponent.player ⟨0⟩).life == 20
#guard gandalfResolvedOpponent.log.any (fun s => mentions s "Nissa is dealt 3 damage")
#guard gandalfResolvedOpponent.battlefield.any (fun o => o.name == "Gandalf, Spark Starter")

-- Zero damage to a target is illegal.
#guard
  match gandalfEntered.apply ⟨0⟩ (.divideDamage #[(Target.player ⟨1⟩, 0)]) with
  | .error msg => mentions msg "at least 1 damage"
  | .ok _ => false

-- More than the remaining damage is illegal.
#guard
  match gandalfEntered.apply ⟨0⟩ (.divideDamage #[(Target.player ⟨1⟩, 4)]) with
  | .error msg => mentions msg "remains to divide"
  | .ok _ => false

-- `divideDamage` is not used for ordinary targeted spells.
#guard
  match proposedBolt.apply ⟨0⟩ (.divideDamage #[(Target.player ⟨1⟩, 3)]) with
  | .error msg => mentions msg "does not divide damage"
  | .ok _ => false

/-- An opposing 2/2 is in play so damage can be split. -/
def gandalfSplitSetup : Game :=
  addPermanent gandalfEntered grizzlyBears ⟨1⟩ ⟨1⟩

-- Multiple targets of one instance of the word “target” are chosen together
-- (CR 601.2c); leftover damage after that announcement is illegal.
#guard
  match gandalfSplitSetup.apply ⟨0⟩
      (.divideDamage #[(Target.permanent (namedPermanent gandalfSplitSetup "Grizzly Bears").id, 2)]) with
  | .error msg => mentions msg "Must assign all remaining damage"
  | .ok _ => false

-- Duplicate targets of one instance are illegal (CR 115.3).
#guard
  match gandalfSplitSetup.apply ⟨0⟩
      (.divideDamage #[(Target.player ⟨1⟩, 2), (Target.player ⟨1⟩, 1)]) with
  | .error msg => mentions msg "Illegal target"
  | .ok _ => false

-- Leaving leftover damage when more targets could still be chosen is illegal;
-- every target of this instance must be announced together.
#guard
  match gandalfSplitSetup.apply ⟨0⟩
      (.divideDamage #[(Target.player ⟨0⟩, 1), (Target.player ⟨1⟩, 1)]) with
  | .error msg => mentions msg "Must assign all remaining damage"
  | .ok _ => false

def gandalfSplitAnnounced : Game :=
  mustApply gandalfSplitSetup ⟨0⟩
    (.divideDamage #[
      (Target.player ⟨1⟩, 2),
      (Target.permanent (namedPermanent gandalfSplitSetup "Grizzly Bears").id, 1)])

#guard gandalfSplitAnnounced.pending == .none
#guard gandalfSplitAnnounced.hasPriority ⟨0⟩
#guard gandalfSplitAnnounced.stack.back!.targets.size == 2
#guard gandalfSplitAnnounced.stack.back!.dividedDamage == #[2, 1]
#guard gandalfSplitAnnounced.log.any (fun s =>
  mentions s "chooses Nissa to be dealt 2 damage")
#guard gandalfSplitAnnounced.log.any (fun s =>
  mentions s "chooses Grizzly Bears to be dealt 1 damage")

def gandalfSplitResolved : Game := passBoth gandalfSplitAnnounced

#guard gandalfSplitResolved.stack.isEmpty
#guard (gandalfSplitResolved.player ⟨1⟩).life == 18
#guard (namedPermanent gandalfSplitResolved "Grizzly Bears").status.damage == 1
#guard gandalfSplitResolved.log.any (fun s => mentions s "Nissa is dealt 2 damage")
#guard gandalfSplitResolved.log.any (fun s => mentions s "deals 1 damage to Grizzly Bears")

/-- Three targets, 1 damage each. -/
def gandalfThreeAnnounced : Game :=
  let g := addPermanent gandalfEntered grizzlyBears ⟨1⟩ ⟨1⟩
  let g := addPermanent g grayOgre ⟨0⟩ ⟨0⟩
  mustApply g ⟨0⟩
    (.divideDamage #[
      (Target.player ⟨1⟩, 1),
      (Target.permanent (namedPermanent g "Grizzly Bears").id, 1),
      (Target.permanent (namedPermanent g "Gray Ogre").id, 1)])

#guard gandalfThreeAnnounced.stack.back!.dividedDamage == #[1, 1, 1]
#guard gandalfThreeAnnounced.pending == .none

def gandalfThreeResolved : Game := passBoth gandalfThreeAnnounced

#guard (gandalfThreeResolved.player ⟨1⟩).life == 19
#guard (namedPermanent gandalfThreeResolved "Grizzly Bears").status.damage == 1
#guard (namedPermanent gandalfThreeResolved "Gray Ogre").status.damage == 1

-- A fourth target of the same instance is illegal (CR 601.2d).
#guard
  let g := addPermanent gandalfEntered grizzlyBears ⟨1⟩ ⟨1⟩
  let g := addPermanent g ragingGoblin ⟨0⟩ ⟨0⟩
  let g := addPermanent g grayOgre ⟨1⟩ ⟨1⟩
  match g.apply ⟨0⟩
      (.divideDamage #[
        (Target.player ⟨1⟩, 1),
        (Target.permanent (namedPermanent g "Grizzly Bears").id, 1),
        (Target.permanent (namedPermanent g "Raging Goblin").id, 1),
        (Target.permanent (namedPermanent g "Gray Ogre").id, 1)]) with
  | .error msg => mentions msg "Cannot choose more than 3 targets"
  | .ok _ => false

-- After every target of that instance is announced, a further announcement
-- is not a targeting step.
#guard
  match gandalfThreeAnnounced.apply ⟨0⟩
      (.divideDamage #[(Target.permanent (namedPermanent gandalfThreeAnnounced "Gray Ogre").id, 1)]) with
  | .error msg => mentions msg "Not time to choose targets"
  | .ok _ => false

/-- If a targeted creature leaves before resolution, that portion is skipped. -/
def gandalfTargetGone : Game :=
  let id := (namedPermanent gandalfSplitAnnounced "Grizzly Bears").id
  let (g, _) := gandalfSplitAnnounced.move id (.graveyard ⟨1⟩) none
  passBoth g

#guard (gandalfTargetGone.player ⟨1⟩).life == 18
#guard gandalfTargetGone.log.any (fun s => mentions s "Nissa is dealt 2 damage")
#guard gandalfTargetGone.log.any (fun s => mentions s "no longer in play")
#guard !(gandalfTargetGone.battlefield.any (fun o => o.name == "Grizzly Bears"))

/-- The trigger still deals damage if Gandalf has left (CR 113.7a). -/
def gandalfLeftBeforeTrigger : Game :=
  let id := (namedPermanent gandalfTargetedOpponent "Gandalf, Spark Starter").id
  let (g, _) := gandalfTargetedOpponent.move id (.graveyard ⟨0⟩) none
  passBoth g

#guard (gandalfLeftBeforeTrigger.player ⟨1⟩).life == 17
#guard !(gandalfLeftBeforeTrigger.battlefield.any (fun o =>
  o.name == "Gandalf, Spark Starter"))
#guard (gandalfLeftBeforeTrigger.player ⟨0⟩).graveyard.any (fun id =>
  (gandalfLeftBeforeTrigger.object! id).name == "Gandalf, Spark Starter")

-- Hexproof makes an opposing creature an illegal target (CR 702.11b).
#guard
  let g := addPermanent gandalfEntered velvetwingButterflies ⟨1⟩ ⟨1⟩
  let o := namedPermanent g "Velvetwing Butterflies"
  let g := g.createEffect (.keywordsUntilEot o.id #[Keyword.hexproof])
  match g.apply ⟨0⟩
      (.divideDamage #[(Target.permanent (namedPermanent g "Velvetwing Butterflies").id, 3)]) with
  | .error msg => mentions msg "Illegal target"
  | .ok _ => false

/-- The agent casts Gandalf when that is the playable spell. -/
def agentGandalfOnly : Game :=
  let g := clearHandPlayedLand afterDraw ⟨0⟩
  withRedMana (addToHand g gandalfSparkStarter ⟨0⟩) ⟨0⟩ 6

#guard
  match Agent.choose agentGandalfOnly ⟨0⟩ with
  | some (.cast id) => (agentGandalfOnly.object! id).name == "Gandalf, Spark Starter"
  | _ => false

/- Goblin Fireleaper: {1}{R} pump and a dies trigger. -/

def fireleaperAbility : ActivatedAbility :=
  goblinFireleaper.activatedAbilities[0]!

#guard fireleaperAbility.effect == Effect.sourceGets 1 0
#guard fireleaperAbility.cost.mana == ManaCost.ofGenericAndColor 1 .red
#guard !fireleaperAbility.effect.requiresTarget
#guard goblinFireleaper.triggeredAbilities == #[.onDiesDealDamageEqualToPowerToOppCreature]

/-- Fireleaper in play with {1}{R} in the pool; a land drop is already used. -/
def fireleaperReady : Game :=
  let g := addPermanent afterDraw goblinFireleaper ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨1⟩ ⟨1⟩
  withRedMana (g.recordLandPlayed ⟨0⟩) ⟨0⟩ 2

def fireleaperSource (g : Game) : GameObject :=
  namedPermanent g "Goblin Fireleaper"

#guard fireleaperReady.canActivate ⟨0⟩ (fireleaperSource fireleaperReady) fireleaperAbility
#guard !(fireleaperReady.canActivate ⟨1⟩ (fireleaperSource fireleaperReady) fireleaperAbility)
#guard (fireleaperReady.player ⟨0⟩).manaPool.canPay fireleaperAbility.cost.mana
#guard fireleaperReady.power (fireleaperSource fireleaperReady) == 1

-- The heuristic pumps Fireleaper when {1}{R} is available.
#guard
  match Agent.choose fireleaperReady ⟨0⟩ with
  | some (.activate id 0) => id == (fireleaperSource fireleaperReady).id
  | _ => false

def proposedFireleaper : Game :=
  mustApply fireleaperReady ⟨0⟩ (.activate (fireleaperSource fireleaperReady).id 0)

#guard proposedFireleaper.pending == .activateManaAbilities ⟨0⟩
#guard proposedFireleaper.proposedSpell.isSome
#guard proposedFireleaper.stack.size == 1
#guard (proposedFireleaper.object! proposedFireleaper.stack.back!.objectId).abilityEffect ==
  some (Effect.sourceGets 1 0)
#guard (namedPermanent proposedFireleaper "Goblin Fireleaper").isOnBattlefield
#guard proposedFireleaper.log.any (fun s => mentions s "begins activating Goblin Fireleaper")

-- Opponent cannot pay Chandra's activation.
#guard
  match proposedFireleaper.apply ⟨1⟩ .pay with
  | .error msg => mentions msg "Only Chandra"
  | .ok _ => false

def paidFireleaper : Game :=
  mustApply proposedFireleaper ⟨0⟩ .pay

#guard paidFireleaper.hasPriority ⟨0⟩
#guard paidFireleaper.stack.size == 1
#guard paidFireleaper.log.any (fun s => mentions s "activates Goblin Fireleaper")
#guard (paidFireleaper.pumpOf (namedPermanent paidFireleaper "Goblin Fireleaper")).1 == 0

def pumpedFireleaper : Game := passBoth paidFireleaper

#guard pumpedFireleaper.stack.isEmpty
#guard (pumpedFireleaper.pumpOf (namedPermanent pumpedFireleaper "Goblin Fireleaper")).1 == 1
#guard pumpedFireleaper.power (namedPermanent pumpedFireleaper "Goblin Fireleaper") == 2
#guard pumpedFireleaper.log.any (fun s => mentions s "Goblin Fireleaper gets +1/+0 until end of turn")

/-- A second activation stacks. -/
def fireleaperPumpedTwice : Game :=
  let g := withRedMana pumpedFireleaper ⟨0⟩ 2
  let g := mustApply g ⟨0⟩ (.activate (fireleaperSource g).id 0)
  passBoth (mustApply g ⟨0⟩ .pay)

#guard fireleaperPumpedTwice.power (namedPermanent fireleaperPumpedTwice "Goblin Fireleaper") == 3
#guard (fireleaperPumpedTwice.pumpOf (namedPermanent fireleaperPumpedTwice "Goblin Fireleaper")).1 == 2

/-- The +1/+0 wears off in cleanup. -/
def afterFireleaperCleanup : Game :=
  passBoth (skipTo pumpedFireleaper .end 80)

#guard afterFireleaperCleanup.power
  (namedPermanent afterFireleaperCleanup "Goblin Fireleaper") == 1
#guard (afterFireleaperCleanup.pumpOf (namedPermanent afterFireleaperCleanup "Goblin Fireleaper")).1 == 0

/-- If the source leaves before the pump resolves, the pump does not happen;
the dies trigger waits until after that ability resolves (CR 603.3). -/
def fireleaperPumpSourceGone : Game :=
  let id := (namedPermanent paidFireleaper "Goblin Fireleaper").id
  let (g, _) := paidFireleaper.move id (.graveyard ⟨0⟩) none
  passBoth g

#guard fireleaperPumpSourceGone.log.any (fun s => mentions s "source is no longer in play")
#guard fireleaperPumpSourceGone.pending == .chooseTargets ⟨0⟩
#guard fireleaperPumpSourceGone.stack.size == 1
#guard (fireleaperPumpSourceGone.object! fireleaperPumpSourceGone.stack.back!.objectId).triggeredAbility ==
  some .onDiesDealDamageEqualToPowerToOppCreature

-- Instant-speed: Fireleaper can activate during the end step.
def fireleaperAtEndStep : Game := skipTo fireleaperReady .end 80

#guard fireleaperAtEndStep.step == .end
#guard fireleaperAtEndStep.canActivate ⟨0⟩ (fireleaperSource fireleaperAtEndStep)
  fireleaperAbility

/- Desolation Prowler: Pay 2 life for +2/+2, only once each turn. -/

def prowlerAbility : ActivatedAbility :=
  desolationProwler.activatedAbilities[0]!

#guard prowlerAbility.effect == Effect.sourceGets 2 2
#guard prowlerAbility.cost.payLife == 2
#guard prowlerAbility.cost.mana == ManaCost.empty
#guard !prowlerAbility.cost.tap
#guard prowlerAbility.turnLimit? == some 1
#guard !prowlerAbility.effect.requiresTarget

/-- Prowler in play; a land drop is already used so the heuristic can activate. -/
def prowlerReady : Game :=
  let g := addPermanent afterDraw desolationProwler ⟨0⟩ ⟨0⟩
  g.recordLandPlayed ⟨0⟩

def prowlerSource (g : Game) : GameObject :=
  namedPermanent g "Desolation Prowler"

#guard prowlerReady.canActivate ⟨0⟩ (prowlerSource prowlerReady) prowlerAbility
#guard !(prowlerReady.canActivate ⟨1⟩ (prowlerSource prowlerReady) prowlerAbility)
#guard prowlerReady.power (prowlerSource prowlerReady) == 2
#guard prowlerReady.toughness (prowlerSource prowlerReady) == 2
#guard (prowlerReady.player ⟨0⟩).life == 20

-- The heuristic pays 2 life to pump when it would not lose the game.
#guard
  match Agent.choose prowlerReady ⟨0⟩ with
  | some (.activate id 0) => id == (prowlerSource prowlerReady).id
  | _ => false

-- Life payment is part of activation, so the ability is on the stack immediately.
def activatedProwler : Game :=
  mustApply prowlerReady ⟨0⟩ (.activate (prowlerSource prowlerReady).id 0)

#guard activatedProwler.pending == .none
#guard activatedProwler.hasPriority ⟨0⟩
#guard activatedProwler.stack.size == 1
#guard (activatedProwler.object! activatedProwler.stack.back!.objectId).abilityEffect ==
  some (Effect.sourceGets 2 2)
#guard (activatedProwler.player ⟨0⟩).life == 18
#guard activatedProwler.log.any (fun s => mentions s "begins activating Desolation Prowler")
#guard activatedProwler.log.any (fun s => mentions s "pays 2 life (18 life)")
#guard activatedProwler.log.any (fun s => mentions s "activates Desolation Prowler")
#guard activatedProwler.activationsThisTurn (namedPermanent activatedProwler "Desolation Prowler").id == 1
#guard (activatedProwler.pumpOf (namedPermanent activatedProwler "Desolation Prowler")).1 == 0

-- Payment of life is not damage (CR 118.3b).
#guard !(activatedProwler.log.any (fun s => mentions s "is dealt"))

def pumpedProwler : Game := passBoth activatedProwler

#guard pumpedProwler.stack.isEmpty
#guard (pumpedProwler.pumpOf (namedPermanent pumpedProwler "Desolation Prowler")).1 == 2
#guard (pumpedProwler.pumpOf (namedPermanent pumpedProwler "Desolation Prowler")).2 == 2
#guard pumpedProwler.power (namedPermanent pumpedProwler "Desolation Prowler") == 4
#guard pumpedProwler.toughness (namedPermanent pumpedProwler "Desolation Prowler") == 4
#guard (pumpedProwler.player ⟨0⟩).life == 18
#guard pumpedProwler.log.any (fun s =>
  mentions s "Desolation Prowler gets +2/+2 until end of turn")

-- Only once each turn (CR 602.5b).
#guard !(pumpedProwler.canActivate ⟨0⟩ (prowlerSource pumpedProwler) prowlerAbility)
#guard
  match pumpedProwler.activateAbility ⟨0⟩ (prowlerSource pumpedProwler).id 0 with
  | .error msg => mentions msg "only once each turn"
  | .ok _ => false

/-- The +2/+2 wears off in cleanup, and the once-each-turn count resets. -/
def afterProwlerCleanup : Game :=
  passBoth (skipTo pumpedProwler .end 80)

#guard afterProwlerCleanup.power
  (namedPermanent afterProwlerCleanup "Desolation Prowler") == 2
#guard (afterProwlerCleanup.pumpOf (namedPermanent afterProwlerCleanup "Desolation Prowler")).1 == 0
#guard afterProwlerCleanup.activationsThisTurn (namedPermanent afterProwlerCleanup "Desolation Prowler").id == 0

-- Instant-speed: Prowler can activate during the end step.
def prowlerAtEndStep : Game := skipTo prowlerReady .end 80

#guard prowlerAtEndStep.step == .end
#guard prowlerAtEndStep.canActivate ⟨0⟩ (prowlerSource prowlerAtEndStep) prowlerAbility

-- A player with 1 life cannot pay 2 life (CR 119.4).
#guard
  let g := prowlerReady.setLifeTotal ⟨0⟩ 1
  !g.canActivate ⟨0⟩ (prowlerSource g) prowlerAbility
#guard
  let g := prowlerReady.setLifeTotal ⟨0⟩ 1
  match g.activateAbility ⟨0⟩ (prowlerSource g).id 0 with
  | .error msg => mentions msg "cannot pay 2 life"
  | .ok _ => false

-- Paying 2 life from 2 life is legal, then CR 704.5a ends the game.
def prowlerPaysLastLife : Game :=
  let g := prowlerReady.setLifeTotal ⟨0⟩ 2
  mustApply g ⟨0⟩ (.activate (prowlerSource g).id 0)

#guard (prowlerPaysLastLife.player ⟨0⟩).life == 0
#guard prowlerPaysLastLife.over
#guard prowlerPaysLastLife.result == some (.won ⟨1⟩)
#guard prowlerPaysLastLife.log.any (fun s => mentions s "pays 2 life (0 life)")
#guard prowlerPaysLastLife.log.any (fun s => mentions s "loses the game (life total 0)")
#guard prowlerPaysLastLife.power (namedPermanent prowlerPaysLastLife "Desolation Prowler") == 2

-- The heuristic will not pay the last 2 life.
#guard
  let g := prowlerReady.setLifeTotal ⟨0⟩ 2
  match Agent.choose g ⟨0⟩ with
  | some (.activate _ 0) => false
  | _ => true

/-- Lethal damage puts the dies trigger on the stack (CR 700.4 / 603.3d). -/
def fireleaperDied : Game :=
  let o := namedPermanent fireleaperReady "Goblin Fireleaper"
  let g := setMarkedDamage fireleaperReady o.id 1
  g.receivePriority ⟨0⟩

#guard fireleaperDied.pending == .chooseTargets ⟨0⟩
#guard fireleaperDied.stack.size == 1
#guard (fireleaperDied.object! fireleaperDied.stack.back!.objectId).triggeredAbility ==
  some .onDiesDealDamageEqualToPowerToOppCreature
#guard fireleaperDied.lastKnownPowerOf? fireleaperDied.stack.back!.objectId == some 1
#guard fireleaperDied.stack.back!.targets.isEmpty
#guard fireleaperDied.log.any (fun s => mentions s "dies from lethal damage")
#guard fireleaperDied.log.any (fun s => mentions s "dies trigger is put on the stack")
#guard fireleaperDied.log.any (fun s => mentions s "must choose a target (CR 603.3d")
#guard !(fireleaperDied.battlefield.any (fun o => o.name == "Goblin Fireleaper"))
#guard !fireleaperDied.hasPriority ⟨0⟩
#guard fireleaperDied.actor == some ⟨0⟩

-- The dies trigger cannot target a player or a creature you control.
#guard
  match fireleaperDied.apply ⟨0⟩ (.target (Target.player ⟨1⟩)) with
  | .error msg => mentions msg "Illegal target"
  | .ok _ => false
#guard
  let g := addPermanent fireleaperDied ragingGoblin ⟨0⟩ ⟨0⟩
  match g.apply ⟨0⟩ (.target (Target.permanent (namedPermanent g "Raging Goblin").id)) with
  | .error msg => mentions msg "Illegal target"
  | .ok _ => false

-- Hexproof on an opponent's creature is not a legal target (CR 702.11b).
#guard
  let bears := namedPermanent fireleaperDied "Grizzly Bears"
  let g := fireleaperDied.createEffect (.keywordsUntilEot bears.id #[Keyword.hexproof])
  match g.apply ⟨0⟩ (.target (Target.permanent bears.id)) with
  | .error msg => mentions msg "Illegal target"
  | .ok _ => false

-- The heuristic targets an opposing creature.
#guard
  match Agent.choose fireleaperDied ⟨0⟩ with
  | some (.target (Target.permanent tid)) =>
    (fireleaperDied.object! tid).name == "Grizzly Bears"
  | _ => false

def fireleaperDeathTargeted : Game :=
  mustApply fireleaperDied ⟨0⟩
    (.target (Target.permanent (namedPermanent fireleaperDied "Grizzly Bears").id))

#guard fireleaperDeathTargeted.pending == .none
#guard fireleaperDeathTargeted.hasPriority ⟨0⟩
#guard fireleaperDeathTargeted.stack.back!.targets ==
  #[Target.permanent (namedPermanent fireleaperDeathTargeted "Grizzly Bears").id]
#guard fireleaperDeathTargeted.log.any (fun s => mentions s "chooses Grizzly Bears as a target")

def fireleaperDeathResolved : Game := passBoth fireleaperDeathTargeted

#guard fireleaperDeathResolved.stack.isEmpty
#guard fireleaperDeathResolved.log.any (fun s =>
  mentions s "Goblin Fireleaper deals 1 damage to Grizzly Bears")
#guard (namedPermanent fireleaperDeathResolved "Grizzly Bears").status.damage == 1
#guard fireleaperDeathResolved.battlefield.any (fun o => o.name == "Grizzly Bears")

/-- Pumped power is last known information when the Fireleaper dies (CR 113.7a). -/
def fireleaperPumpedThenDied : Game :=
  let o := namedPermanent pumpedFireleaper "Goblin Fireleaper"
  let g := setMarkedDamage pumpedFireleaper o.id 1
  let g := g.receivePriority ⟨0⟩
  let g := mustApply g ⟨0⟩
    (.target (Target.permanent (namedPermanent g "Grizzly Bears").id))
  passBoth g

#guard fireleaperPumpedThenDied.log.any (fun s =>
  mentions s "Goblin Fireleaper deals 2 damage to Grizzly Bears")
#guard !(fireleaperPumpedThenDied.battlefield.any (fun o => o.name == "Grizzly Bears"))
#guard fireleaperPumpedThenDied.log.any (fun s => mentions s "Grizzly Bears dies from lethal damage")

/-- No opposing creature: the dies trigger is removed (CR 603.3d). -/
def fireleaperDiedAlone : Game :=
  let g := addPermanent afterDraw goblinFireleaper ⟨0⟩ ⟨0⟩
  let o := namedPermanent g "Goblin Fireleaper"
  let g := setMarkedDamage g o.id 1
  g.receivePriority ⟨0⟩

#guard fireleaperDiedAlone.stack.isEmpty
#guard fireleaperDiedAlone.hasPriority ⟨0⟩
#guard fireleaperDiedAlone.log.any (fun s => mentions s "no legal target")
#guard !(fireleaperDiedAlone.battlefield.any (fun o => o.name == "Goblin Fireleaper"))

/-- If the targeted creature leaves before resolution, the trigger does nothing. -/
def fireleaperDeathTargetGone : Game :=
  let id := (namedPermanent fireleaperDeathTargeted "Grizzly Bears").id
  let (g, _) := fireleaperDeathTargeted.move id (.graveyard ⟨1⟩) none
  passBoth g

#guard fireleaperDeathTargetGone.log.any (fun s => mentions s "no longer in play")
#guard !(fireleaperDeathTargetGone.battlefield.any (fun o => o.name == "Grizzly Bears"))

/-- Combat: 1/1 Fireleaper into 2/2 Bears. Fireleaper dies; the trigger then
kills the Bears. -/
def fireleaperVsBearsCombat : Game :=
  addPermanent (addPermanent started goblinFireleaper ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩

def fireleaperBlockedByBears : Game :=
  let g := passBoth (skipTo fireleaperVsBearsCombat .beginningOfCombat 80)
  let g := mustApply g ⟨0⟩ (.declareAttackers #[(namedPermanent g "Goblin Fireleaper").id])
  let g := passBoth g
  mustApply g ⟨1⟩ (.declareBlockers #[(
    (namedPermanent g "Grizzly Bears").id,
    (namedPermanent g "Goblin Fireleaper").id)])

#guard fireleaperBlockedByBears.stack.isEmpty
#guard fireleaperBlockedByBears.step == .declareBlockers

def fireleaperAfterCombatDamage : Game := passBoth fireleaperBlockedByBears

#guard fireleaperAfterCombatDamage.step == .combatDamage
#guard fireleaperAfterCombatDamage.pending == .chooseTargets ⟨0⟩
#guard !(fireleaperAfterCombatDamage.battlefield.any (fun o => o.name == "Goblin Fireleaper"))
#guard fireleaperAfterCombatDamage.battlefield.any (fun o => o.name == "Grizzly Bears")
#guard (namedPermanent fireleaperAfterCombatDamage "Grizzly Bears").status.damage == 1
#guard fireleaperAfterCombatDamage.log.any (fun s => mentions s "dies trigger is put on the stack")

def afterFireleaperBearsCombat : Game :=
  let g := mustApply fireleaperAfterCombatDamage ⟨0⟩
    (.target (Target.permanent (namedPermanent fireleaperAfterCombatDamage "Grizzly Bears").id))
  passBoth g

#guard afterFireleaperBearsCombat.log.any (fun s =>
  mentions s "Goblin Fireleaper deals 1 damage to Grizzly Bears")
#guard afterFireleaperBearsCombat.log.any (fun s => mentions s "Grizzly Bears dies from lethal damage")
#guard !(afterFireleaperBearsCombat.battlefield.any (fun o => o.name == "Grizzly Bears"))
#guard !(afterFireleaperBearsCombat.battlefield.any (fun o => o.name == "Goblin Fireleaper"))

/-- Both 1/1s die in combat: no remaining opposing creature, trigger removed. -/
def fireleaperVsElvesCombat : Game :=
  addPermanent (addPermanent started goblinFireleaper ⟨0⟩ ⟨0⟩) llanowarElves ⟨1⟩ ⟨1⟩

def afterFireleaperElvesCombat : Game :=
  let g := passBoth (skipTo fireleaperVsElvesCombat .beginningOfCombat 80)
  let g := mustApply g ⟨0⟩ (.declareAttackers #[(namedPermanent g "Goblin Fireleaper").id])
  let g := passBoth g
  let g := mustApply g ⟨1⟩ (.declareBlockers #[(
    (namedPermanent g "Llanowar Elves").id,
    (namedPermanent g "Goblin Fireleaper").id)])
  passBoth g

#guard afterFireleaperElvesCombat.stack.isEmpty
#guard afterFireleaperElvesCombat.pending == .none
#guard afterFireleaperElvesCombat.log.any (fun s => mentions s "no legal target")
#guard !(afterFireleaperElvesCombat.battlefield.any (fun o => o.name == "Goblin Fireleaper"))
#guard !(afterFireleaperElvesCombat.battlefield.any (fun o => o.name == "Llanowar Elves"))

/-- Sacrificing Fireleaper to Snowslope Hunter puts the dies trigger above the
activated ability. -/
def hunterSacrificesFireleaper : Game :=
  let g := addPermanent afterDraw snowslopeHunter ⟨0⟩ ⟨0⟩
  let g := addPermanent g goblinFireleaper ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨1⟩ ⟨1⟩
  let g := addUntappedLand g mountain
  let g := g.recordLandPlayed ⟨0⟩
  let g := mustApply g ⟨0⟩ (.activate (namedPermanent g "Snowslope Hunter").id 0)
  let g := mustApply g ⟨0⟩ .pay
  mustApply g ⟨0⟩ (.sacrifice (namedPermanent g "Goblin Fireleaper").id)

#guard hunterSacrificesFireleaper.pending == .chooseTargets ⟨0⟩
#guard hunterSacrificesFireleaper.stack.size == 2
#guard (hunterSacrificesFireleaper.object! hunterSacrificesFireleaper.stack.back!.objectId).triggeredAbility ==
  some .onDiesDealDamageEqualToPowerToOppCreature
#guard hunterSacrificesFireleaper.log.any (fun s => mentions s "sacrifices Goblin Fireleaper")
#guard hunterSacrificesFireleaper.log.any (fun s => mentions s "dies trigger is put on the stack")

/- CR 702.15b: `Effect.dealDamageLoseIndestructibleExile` from a source with lifelink
gains life in the same batch as the damage while creating Smite's continuous effects. -/
#guard
  let llSrc : CardDef :=
    creature "Lifelink Smiter" ManaCost.empty #[] 2 2 (keywords := #[Keyword.lifelink])
  let g0 := addPermanent (addPermanent afterDraw llSrc ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let src := namedPermanent g0 "Lifelink Smiter"
  let tgt := namedPermanent g0 "Grizzly Bears"
  let beforeLife := (g0.player ⟨0⟩).life
  let startIdx := g0.events.size
  let g1 := g0.applyEffect ⟨0⟩ (Effect.dealDamageLoseIndestructibleExile 2) #[.permanent tgt.id]
    (sourceId := some src.id)
  let newEvs := g1.events.extract startIdx g1.events.size
  let dmgBatch := newEvs.findSome? fun e =>
    match e.change with
    | .rules (.damage (.dealt _)) => e.batch
    | _ => none
  let gainBatch := newEvs.findSome? fun e =>
    match e.change with
    | .rules (.life (.gained p n)) => if p == ⟨0⟩ && n == 2 then e.batch else none
    | _ => none
  (g1.player ⟨0⟩).life == beforeLife + 2 &&
    dmgBatch.isSome && dmgBatch == gainBatch &&
    g1.untilEotLosesIndestructible (namedPermanent g1 "Grizzly Bears") &&
    g1.untilEotExileIfDies (namedPermanent g1 "Grizzly Bears")

end Mtg.Engine.Tests
end
