import Mtg.Engine.Agent
import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.Hobbit
import Mtg.Engine.Catalog.HobbitEternal
import Mtg.Engine.Game
import Mtg.Engine.Tests.Builders
import Mtg.Engine.Tests.Common
import Mtg.Engine.Catalog.MarvelSuperHeroes
import Mtg.Engine.Tests.SharedFixtures
import Mtg.Engine.Tests.RulingFixtures

/-! ## Consolidated from `Activation.lean` -/

section
/-!
# Activated abilities, exile play, granted trample, and becomes-blocked triggers.
-/

namespace Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

/-- Two untapped Mountains and a Wayfarer's Bauble; a land has already been
played this turn so the agent will activate rather than play another land. -/
def baubleReady : Game :=
  let g := skipTo started .precombatMain 80
  let g := addUntappedLand g mountain
  let g := addUntappedLand g mountain
  let g := addPermanent g wayfarersBauble ⟨0⟩ ⟨0⟩
  g.recordLandPlayed ⟨0⟩

def baubleSource (g : Game) : GameObject :=
  namedPermanent g "Wayfarer's Bauble"

#guard wayfarersBauble.activatedAbilities.size == 1
#guard wayfarersBauble.manaAbilities.isEmpty
#guard baubleReady.hasPriority ⟨0⟩
#guard baubleReady.canActivate ⟨0⟩ (baubleSource baubleReady)
  (wayfarersBauble.activatedAbilities[0]!)
#guard !(baubleReady.canActivate ⟨1⟩ (baubleSource baubleReady)
  (wayfarersBauble.activatedAbilities[0]!))

-- The heuristic activates the bauble when {2} is available.
#guard
  match Agent.choose baubleReady ⟨0⟩ with
  | some (.activate id 0) => id == (baubleSource baubleReady).id
  | _ => false

def proposedBauble : Game :=
  mustApply baubleReady ⟨0⟩ (.activate (baubleSource baubleReady).id 0)

#guard proposedBauble.pending == .activateManaAbilities ⟨0⟩
#guard proposedBauble.proposedSpell.isSome
#guard
  match proposedBauble.proposedSpell with
  | some prop => prop.kind == .activatedAbility
  | none => false
#guard proposedBauble.stack.size == 1
#guard (proposedBauble.object! proposedBauble.stack.back!.objectId).sourceId ==
  some (baubleSource proposedBauble).id
#guard (namedPermanent proposedBauble "Wayfarer's Bauble").isOnBattlefield
#guard proposedBauble.log.any (fun s => mentions s "begins activating Wayfarer's Bauble")
#guard proposedBauble.log.any (fun s => mentions s "may activate mana abilities (CR 601.2g)")

-- Opponent cannot activate Chandra's bauble.
#guard
  match baubleReady.activateAbility ⟨1⟩ (baubleSource baubleReady).id 0 with
  | .error _ => true
  | .ok _ => false

-- A basic land has only its CR 305.6 intrinsic mana ability (no non-mana
-- activated ability); activating it resolves without using the stack (CR 605.3b).
#guard
  match (baubleReady.permanentsOf ⟨0⟩).find? (·.printed.isLand) with
  | none => false
  | some land =>
    !(baubleReady.activatedAbilitiesOf land).any (!Game.isManaActivation ·) &&
      match baubleReady.activateAbility ⟨0⟩ land.id 0 with
      | .ok g' => g'.stack.isEmpty && (g'.object! land.id).status.tapped
      | .error _ => false

/-- Paying without enough mana reverses the activation (CR 602.2 / 734.1). -/
def reversedBauble : Game :=
  mustApply proposedBauble ⟨0⟩ .pay

#guard reversedBauble.pending == .none
#guard reversedBauble.proposedSpell.isNone
#guard reversedBauble.stack.isEmpty
#guard reversedBauble.hasPriority ⟨0⟩
#guard (namedPermanent reversedBauble "Wayfarer's Bauble").isOnBattlefield
#guard reversedBauble.log.any (fun s => mentions s "the activation is reversed")

def tappedOnceForBauble : Game := tapNextMana proposedBauble ⟨0⟩
def tappedTwiceForBauble : Game := tapNextMana tappedOnceForBauble ⟨0⟩

#guard (tappedTwiceForBauble.player ⟨0⟩).manaPool.canPay (ManaCost.ofGeneric 2)
#guard tappedTwiceForBauble.pending == .activateManaAbilities ⟨0⟩

def paidBauble : Game :=
  mustApply tappedTwiceForBauble ⟨0⟩ .pay

#guard paidBauble.pending == .none
#guard paidBauble.proposedSpell.isNone
#guard paidBauble.hasPriority ⟨0⟩
#guard paidBauble.stack.size == 1
#guard (paidBauble.player ⟨0⟩).manaPool.isEmpty
#guard (paidBauble.player ⟨0⟩).graveyard.any (fun id =>
  (paidBauble.object! id).name == "Wayfarer's Bauble")
#guard !(paidBauble.battlefield.any (fun o => o.name == "Wayfarer's Bauble"))
#guard paidBauble.log.any (fun s => mentions s "sacrifices Wayfarer's Bauble")
#guard paidBauble.log.any (fun s => mentions s "activates Wayfarer's Bauble")

-- The agent pays once the pool covers {2}.
#guard
  match Agent.choose tappedTwiceForBauble ⟨0⟩ with
  | some .pay => true
  | _ => false

def resolvedBauble : Game := applyIdle (passBoth paidBauble)

#guard resolvedBauble.stack.isEmpty
#guard (resolvedBauble.battlefield.filter (fun o => o.name == "Mountain")).size == 3
#guard (resolvedBauble.battlefield.filter (fun o =>
  o.name == "Mountain" && o.status.tapped)).size == 3
#guard resolvedBauble.log.any (fun s =>
  mentions s "puts Mountain onto the battlefield tapped")
#guard resolvedBauble.log.any (fun s => mentions s "shuffles their library")

-- Lands put onto the battlefield this way are not a land drop (CR 305.3).
#guard resolvedBauble.loggedLandsPlayed ⟨0⟩ == 1

/-- Snowslope Hunter plus fodder and a known library top, in the precombat main. -/
def hunterReady : Game :=
  let g := skipTo started .precombatMain 80
  let g := addPermanent g snowslopeHunter ⟨0⟩ ⟨0⟩
  let g := addPermanent g ragingGoblin ⟨0⟩ ⟨0⟩
  let g := addPermanent g grayOgre ⟨0⟩ ⟨0⟩
  let g := addUntappedLand g mountain
  let g := addToLibraryTop g lightningBolt ⟨0⟩
  g.recordLandPlayed ⟨0⟩

def hunterSource (g : Game) : GameObject :=
  namedPermanent g "Snowslope Hunter"

def hunterFodder (g : Game) : GameObject :=
  namedPermanent g "Raging Goblin"

def hunterAbility : ActivatedAbility :=
  snowslopeHunter.activatedAbilities[0]!

#guard snowslopeHunter.activatedAbilities.size == 1
#guard hunterAbility.cost.sacrificeAnotherCreatureOrArtifact
#guard hunterAbility.effect == Effect.exileTopPlayUntilEndOfNextTurn
#guard hunterAbility.condition? == some .isYourTurn
#guard hunterAbility.turnLimit? == some 1
#guard hunterAbility.timing == .instant
#guard hunterReady.canActivate ⟨0⟩ (hunterSource hunterReady) hunterAbility
#guard !(hunterReady.canActivate ⟨1⟩ (hunterSource hunterReady) hunterAbility)
#guard (hunterReady.sacrificeCreatureOrArtifactChoices ⟨0⟩
  (hunterSource hunterReady).id).any (fun o => o.name == "Raging Goblin")

-- The heuristic begins activating the hunter when another creature is available.
#guard
  match Agent.choose hunterReady ⟨0⟩ with
  | some (.activate id 0) => id == (hunterSource hunterReady).id
  | _ => false

def proposedHunter : Game :=
  mustApply hunterReady ⟨0⟩ (.activate (hunterSource hunterReady).id 0)

#guard proposedHunter.pending == .activateManaAbilities ⟨0⟩
#guard proposedHunter.proposedSpell.isSome
#guard proposedHunter.stack.size == 1
#guard (namedPermanent proposedHunter "Raging Goblin").isOnBattlefield
#guard proposedHunter.log.any (fun s => mentions s "begins activating Snowslope Hunter")
#guard proposedHunter.log.any (fun s => mentions s "may activate mana abilities (CR 601.2g)")

-- Sacrifice is not chosen at `activate`; it comes after `pay`.
#guard
  match proposedHunter.apply ⟨0⟩ (.sacrifice (hunterFodder proposedHunter).id) with
  | .error msg => mentions msg "Not time to sacrifice"
  | .ok _ => false

-- The heuristic pays the empty mana cost next.
#guard
  match Agent.choose proposedHunter ⟨0⟩ with
  | some .pay => true
  | _ => false

def paidHunter : Game :=
  mustApply proposedHunter ⟨0⟩ .pay

#guard
  match paidHunter.pending with
  | .resolutionChoice p (.payProposalCost sid .sacrificeArtifactOrCreature) =>
    p == ⟨0⟩ && sid == (hunterSource paidHunter).id
  | _ => false
#guard paidHunter.proposedSpell.isSome
#guard (namedPermanent paidHunter "Raging Goblin").isOnBattlefield
#guard paidHunter.log.any (fun s =>
  mentions s "must sacrifice another creature or artifact")

-- Cannot sacrifice the hunter itself, a land, or skip the choice.
#guard
  match paidHunter.apply ⟨0⟩ (.sacrifice (hunterSource paidHunter).id) with
  | .error msg => mentions msg "Can't sacrifice"
  | .ok _ => false

#guard
  match (paidHunter.permanentsOf ⟨0⟩).find? (·.printed.isLand) with
  | none => false
  | some land =>
    match paidHunter.apply ⟨0⟩ (.sacrifice land.id) with
    | .error msg => mentions msg "Can't sacrifice"
    | .ok _ => false

#guard
  match Agent.choose paidHunter ⟨0⟩ with
  | some (.sacrifice id) => id == (hunterFodder paidHunter).id
  | _ => false

def activatedHunter : Game :=
  mustApply paidHunter ⟨0⟩ (.sacrifice (hunterFodder paidHunter).id)

#guard activatedHunter.pending == .none
#guard activatedHunter.proposedSpell.isNone
#guard activatedHunter.hasPriority ⟨0⟩
#guard activatedHunter.stack.size == 1
#guard (activatedHunter.object! activatedHunter.stack.back!.objectId).sourceId ==
  some (hunterSource activatedHunter).id
#guard (namedPermanent activatedHunter "Snowslope Hunter").isOnBattlefield
#guard !(activatedHunter.battlefield.any (fun o => o.name == "Raging Goblin"))
#guard (activatedHunter.player ⟨0⟩).graveyard.any (fun id =>
  (activatedHunter.object! id).name == "Raging Goblin")
#guard activatedHunter.activationsThisTurn (namedPermanent activatedHunter "Snowslope Hunter").id == 1
#guard activatedHunter.log.any (fun s => mentions s "sacrifices Raging Goblin")
#guard activatedHunter.log.any (fun s => mentions s "activates Snowslope Hunter")

/-- Finish activating Snowslope Hunter by paying, then sacrificing `sacName`. -/
def completeHunterActivation (g : Game) (sacName : String) : Game :=
  let g := mustApply g ⟨0⟩ (.activate (hunterSource g).id 0)
  let g := mustApply g ⟨0⟩ .pay
  mustApply g ⟨0⟩ (.sacrifice (namedPermanent g sacName).id)

-- Only once each turn: a second fodder still cannot be spent this turn.
def hunterActivatedOnce : Game :=
  completeHunterActivation hunterReady "Raging Goblin"

#guard
  match hunterActivatedOnce.activateAbility ⟨0⟩ (hunterSource hunterActivatedOnce).id 0 with
  | .error msg => mentions msg "only once each turn"
  | .ok _ => false
#guard !(hunterActivatedOnce.canActivate ⟨0⟩ (hunterSource hunterActivatedOnce) hunterAbility)

def resolvedHunter : Game := passBoth activatedHunter

#guard resolvedHunter.stack.isEmpty
#guard resolvedHunter.objects.any (fun o => o.zone == .exile && o.name == "Lightning Bolt")
#guard resolvedHunter.log.any (fun s =>
  mentions s "exiles Lightning Bolt and may play it until the end of their next turn")

def exiledBolt (g : Game) : GameObject :=
  match g.objects.find? (fun o => o.zone == .exile && o.name == "Lightning Bolt") with
  | some o => o
  | none => panic! "expected Lightning Bolt in exile"

#guard resolvedHunter.mayPlayFromExile ⟨0⟩ (exiledBolt resolvedHunter)
#guard !(resolvedHunter.mayPlayFromExile ⟨1⟩ (exiledBolt resolvedHunter))
#guard resolvedHunter.canCast ⟨0⟩ (exiledBolt resolvedHunter)
#guard !(resolvedHunter.canCast ⟨1⟩ (exiledBolt resolvedHunter))

-- Opponent cannot play the exiled card.
#guard
  match resolvedHunter.castSpell ⟨1⟩ (exiledBolt resolvedHunter).id with
  | .error _ => true
  | .ok _ => false

-- Cast the exiled Lightning Bolt the same turn (CR 701.18).
def proposedExiledBolt : Game :=
  proposeTargeted resolvedHunter ⟨0⟩
    (exiledBolt resolvedHunter).id (Target.player ⟨1⟩)

#guard proposedExiledBolt.pending == .activateManaAbilities ⟨0⟩
#guard !(proposedExiledBolt.objects.any (fun o => o.zone == .exile && o.name == "Lightning Bolt"))
#guard proposedExiledBolt.log.any (fun s => mentions s "begins casting Lightning Bolt")

def paidExiledBolt : Game :=
  mustApply (tapNextMana proposedExiledBolt ⟨0⟩) ⟨0⟩ .pay

def resolvedExiledBolt : Game := passBoth paidExiledBolt

#guard resolvedExiledBolt.stack.isEmpty
#guard (resolvedExiledBolt.player ⟨1⟩).life == 17
#guard resolvedExiledBolt.log.any (fun s => mentions s "is dealt 3 damage")
#guard !(resolvedExiledBolt.objects.any (fun o => o.zone == .exile && o.name == "Lightning Bolt"))

-- Playing an exiled land uses the land drop.
def hunterLandReady : Game :=
  let g := skipTo started .precombatMain 80
  let g := addPermanent g snowslopeHunter ⟨0⟩ ⟨0⟩
  let g := addPermanent g ragingGoblin ⟨0⟩ ⟨0⟩
  addToLibraryTop g mountain ⟨0⟩

def resolvedHunterLand : Game :=
  passBoth (completeHunterActivation hunterLandReady "Raging Goblin")

def exiledMountain (g : Game) : GameObject :=
  match g.objects.find? (fun o => o.zone == .exile && o.name == "Mountain") with
  | some o => o
  | none => panic! "expected Mountain in exile"

#guard resolvedHunterLand.mayPlayFromExile ⟨0⟩ (exiledMountain resolvedHunterLand)
#guard resolvedHunterLand.canPlayLand ⟨0⟩

def playedExiledLand : Game :=
  mustApply resolvedHunterLand ⟨0⟩ (.playLand (exiledMountain resolvedHunterLand).id)

#guard playedExiledLand.loggedLandsPlayed ⟨0⟩ == 1
#guard playedExiledLand.battlefield.any (fun o => o.name == "Mountain")
#guard playedExiledLand.log.any (fun s => mentions s "plays Mountain")
#guard !(playedExiledLand.objects.any (fun o => o.zone == .exile && o.name == "Mountain"))

-- Activate only during your turn: Chandra has priority on Nissa's turn.
def hunterOnNissaTurn : Game :=
  let g := skipTo hunterReady .end 80
  let g := passBoth g
  let g := skipTo g .precombatMain 80
  mustApply g ⟨1⟩ .pass

#guard hunterOnNissaTurn.activePlayer == ⟨1⟩
#guard hunterOnNissaTurn.hasPriority ⟨0⟩
#guard
  match hunterOnNissaTurn.activateAbility ⟨0⟩ (hunterSource hunterOnNissaTurn).id 0 with
  | .error msg => mentions msg "only during your turn"
  | .ok _ => false

-- Instant-speed: the hunter can activate during the end step of your turn.
def hunterAtEndStep : Game := skipTo hunterReady .end 80

#guard hunterAtEndStep.step == .end
#guard hunterAtEndStep.canActivate ⟨0⟩ (hunterSource hunterAtEndStep) hunterAbility

-- Permission lasts through the next turn, then expires.
def hunterPermissionActive : Game :=
  let g := skipTo resolvedHunter .end 80
  let g := passBoth g
  skipTo g .precombatMain 80

#guard hunterPermissionActive.activePlayer == ⟨1⟩
#guard hunterPermissionActive.mayPlayFromExile ⟨0⟩ (exiledBolt hunterPermissionActive)

def hunterOnNextTurn : Game :=
  let g := skipTo hunterPermissionActive .end 80
  let g := passBoth g
  skipTo g .precombatMain 80

#guard hunterOnNextTurn.activePlayer == ⟨0⟩
#guard hunterOnNextTurn.mayPlayFromExile ⟨0⟩ (exiledBolt hunterOnNextTurn)
#guard hunterOnNextTurn.canActivate ⟨0⟩ (hunterSource hunterOnNextTurn) hunterAbility

def hunterActivatedNextTurn : Game :=
  completeHunterActivation hunterOnNextTurn "Gray Ogre"

#guard hunterActivatedNextTurn.log.any (fun s => mentions s "activates Snowslope Hunter")
#guard hunterActivatedNextTurn.log.any (fun s => mentions s "sacrifices Gray Ogre")

def hunterPermissionExpired : Game :=
  let g := skipTo hunterOnNextTurn .end 80
  let g := passBoth g
  let g := skipTo g .precombatMain 80
  mustApply g ⟨1⟩ .pass

#guard hunterPermissionExpired.activePlayer == ⟨1⟩
#guard hunterPermissionExpired.hasPriority ⟨0⟩
#guard hunterPermissionExpired.log.any (fun s =>
  mentions s "can no longer be played from exile")
#guard
  match hunterPermissionExpired.objects.find? (fun o =>
    o.zone == .exile && o.name == "Lightning Bolt") with
  | none => false
  | some o => !hunterPermissionExpired.mayPlayFromExile ⟨0⟩ o
#guard
  match hunterPermissionExpired.objects.find? (fun o =>
    o.zone == .exile && o.name == "Lightning Bolt") with
  | none => false
  | some o =>
    match hunterPermissionExpired.castSpell ⟨0⟩ o.id with
    | .error msg => mentions msg "may not play that card from exile"
    | .ok _ => false

-- Empty library: the ability still resolves.
def hunterEmptyLibrary : Game :=
  let g := skipTo started .precombatMain 80
  let g := addPermanent g snowslopeHunter ⟨0⟩ ⟨0⟩
  let g := addPermanent g ragingGoblin ⟨0⟩ ⟨0⟩
  emptyLibrary g ⟨0⟩

def resolvedHunterEmpty : Game :=
  passBoth (completeHunterActivation hunterEmptyLibrary "Raging Goblin")

#guard resolvedHunterEmpty.stack.isEmpty
#guard resolvedHunterEmpty.log.any (fun s => mentions s "no cards in their library to exile")
#guard !(resolvedHunterEmpty.objects.any (fun o => o.zone == .exile))

/-- Orcish Siegemaster grants trample to other Orcs and Goblins you control. -/
def siegeAndGoblin : Game :=
  addPermanent (addPermanent started orcishSiegemaster ⟨0⟩ ⟨0⟩) ragingGoblin ⟨0⟩ ⟨0⟩

def siegeAndOgre : Game :=
  addPermanent (addPermanent started orcishSiegemaster ⟨0⟩ ⟨0⟩) grayOgre ⟨0⟩ ⟨0⟩

def siegeAndOppGoblin : Game :=
  addPermanent (addPermanent started orcishSiegemaster ⟨0⟩ ⟨0⟩) ragingGoblin ⟨1⟩ ⟨1⟩

#guard siegeAndGoblin.hasTrample (namedPermanent siegeAndGoblin "Orcish Siegemaster")
#guard siegeAndGoblin.hasTrample (namedPermanent siegeAndGoblin "Raging Goblin")
#guard KeywordAbility.hasTrample (siegeAndGoblin.effectiveKeywords (namedPermanent siegeAndGoblin "Raging Goblin"))
#guard KeywordAbility.hasHaste (siegeAndGoblin.effectiveKeywords (namedPermanent siegeAndGoblin "Raging Goblin"))
#guard !withGoblin.hasTrample (lastPermanent withGoblin)
#guard !siegeAndOgre.hasTrample (namedPermanent siegeAndOgre "Gray Ogre")
#guard !siegeAndOppGoblin.hasTrample (namedPermanent siegeAndOppGoblin "Raging Goblin")

/-- Snowslope Hunter (a Goblin) trampling over Llanowar Elves. -/
def siegeHunterVsElves : Game :=
  let g := addPermanent started orcishSiegemaster ⟨0⟩ ⟨0⟩
  let g := addPermanent g snowslopeHunter ⟨0⟩ ⟨0⟩
  addPermanent g llanowarElves ⟨1⟩ ⟨1⟩

def hunterGrantedTrampleAttack : Game :=
  let g := passBoth (skipTo siegeHunterVsElves .beginningOfCombat 80)
  mustApply g ⟨0⟩ (.declareAttackers #[(namedPermanent g "Snowslope Hunter").id])

def hunterGrantedTrampleBlocked : Game :=
  let g := passBoth hunterGrantedTrampleAttack
  mustApply g ⟨1⟩ (.declareBlockers #[(
    (namedPermanent g "Llanowar Elves").id,
    (namedPermanent g "Snowslope Hunter").id)])

def afterGrantedTrample : Game := passBoth hunterGrantedTrampleBlocked

#guard afterGrantedTrample.log.any (fun s =>
  mentions s "Snowslope Hunter deals 1 combat damage to Llanowar Elves")
#guard afterGrantedTrample.log.any (fun s =>
  mentions s "Snowslope Hunter tramples for 1 to Nissa")
#guard (afterGrantedTrample.player ⟨1⟩).life == 19

/-- Without the Siegemaster, the same Goblin assigns all damage to the blocker. -/
def hunterOnlyVsElves : Game :=
  addPermanent (addPermanent started snowslopeHunter ⟨0⟩ ⟨0⟩) llanowarElves ⟨1⟩ ⟨1⟩

def afterHunterNoTrample : Game :=
  let g := passBoth (skipTo hunterOnlyVsElves .beginningOfCombat 80)
  let g := mustApply g ⟨0⟩ (.declareAttackers #[(namedPermanent g "Snowslope Hunter").id])
  let g := passBoth g
  let g := mustApply g ⟨1⟩ (.declareBlockers #[(
    (namedPermanent g "Llanowar Elves").id,
    (namedPermanent g "Snowslope Hunter").id)])
  passBoth g

#guard afterHunterNoTrample.log.any (fun s =>
  mentions s "Snowslope Hunter deals 2 combat damage to Llanowar Elves")
#guard !afterHunterNoTrample.log.any (fun s => mentions s "tramples")
#guard (afterHunterNoTrample.player ⟨1⟩).life == 20

/-- A non-Orc, non-Goblin does not receive the grant. -/
def siegeOgreVsElves : Game :=
  let g := addPermanent started orcishSiegemaster ⟨0⟩ ⟨0⟩
  let g := addPermanent g grayOgre ⟨0⟩ ⟨0⟩
  addPermanent g llanowarElves ⟨1⟩ ⟨1⟩

def afterOgreNoTrample : Game :=
  let g := passBoth (skipTo siegeOgreVsElves .beginningOfCombat 80)
  let g := mustApply g ⟨0⟩ (.declareAttackers #[(namedPermanent g "Gray Ogre").id])
  let g := passBoth g
  let g := mustApply g ⟨1⟩ (.declareBlockers #[(
    (namedPermanent g "Llanowar Elves").id,
    (namedPermanent g "Gray Ogre").id)])
  passBoth g

#guard afterOgreNoTrample.log.any (fun s =>
  mentions s "Gray Ogre deals 2 combat damage to Llanowar Elves")
#guard !afterOgreNoTrample.log.any (fun s => mentions s "tramples")

/-- Attack trigger: +X/+0 where X is the greatest power among creatures you control. -/
def siegeGiantVsBears : Game :=
  let g := addPermanent started orcishSiegemaster ⟨0⟩ ⟨0⟩
  let g := addPermanent g hillGiant ⟨0⟩ ⟨0⟩
  addPermanent g grizzlyBears ⟨1⟩ ⟨1⟩

def siegeAttackDeclared : Game :=
  let g := passBoth (skipTo siegeGiantVsBears .beginningOfCombat 80)
  mustApply g ⟨0⟩ (.declareAttackers #[(namedPermanent g "Orcish Siegemaster").id])

#guard siegeAttackDeclared.stack.size == 1
#guard (siegeAttackDeclared.object! siegeAttackDeclared.stack.back!.objectId).name ==
  "Orcish Siegemaster's ability"
#guard (siegeAttackDeclared.object! siegeAttackDeclared.stack.back!.objectId).sourceId ==
  some (namedPermanent siegeAttackDeclared "Orcish Siegemaster").id
#guard siegeAttackDeclared.log.any (fun s => mentions s "attack trigger is put on the stack")
#guard siegeAttackDeclared.power (namedPermanent siegeAttackDeclared "Orcish Siegemaster") == 0
#guard siegeAttackDeclared.step == .declareAttackers
#guard siegeAttackDeclared.hasPriority ⟨0⟩

def siegePumpResolved : Game := passBoth siegeAttackDeclared

#guard siegePumpResolved.stack.isEmpty
#guard siegePumpResolved.power (namedPermanent siegePumpResolved "Orcish Siegemaster") == 3
#guard siegePumpResolved.log.any (fun s => mentions s "gets +3/+0 until end of turn")
#guard siegePumpResolved.step == .declareAttackers

def siegeReadyToBlock : Game := passBoth siegePumpResolved

#guard siegeReadyToBlock.pending == .declareBlockers

def siegeBlocked : Game :=
  let g := siegeReadyToBlock
  mustApply g ⟨1⟩ (.declareBlockers #[(
    (namedPermanent g "Grizzly Bears").id,
    (namedPermanent g "Orcish Siegemaster").id)])

def afterSiegeCombat : Game := passBoth siegeBlocked

#guard afterSiegeCombat.log.any (fun s =>
  mentions s "Orcish Siegemaster deals 2 combat damage to Grizzly Bears")
#guard afterSiegeCombat.log.any (fun s =>
  mentions s "Orcish Siegemaster tramples for 1 to Nissa")
#guard (afterSiegeCombat.player ⟨1⟩).life == 19

/-- Alone, X is the Siegemaster's own power (0). -/
def siegeAloneResolved : Game :=
  let g := addPermanent started orcishSiegemaster ⟨0⟩ ⟨0⟩
  let g := passBoth (skipTo g .beginningOfCombat 80)
  let g := mustApply g ⟨0⟩ (.declareAttackers #[(namedPermanent g "Orcish Siegemaster").id])
  passBoth g

#guard siegeAloneResolved.power (namedPermanent siegeAloneResolved "Orcish Siegemaster") == 0
#guard siegeAloneResolved.log.any (fun s => mentions s "gets +0/+0 until end of turn")

/-- Opponent creatures do not count toward X. -/
def siegeVsWurmResolved : Game :=
  let g := addPermanent started orcishSiegemaster ⟨0⟩ ⟨0⟩
  let g := addPermanent g crawWurm ⟨1⟩ ⟨1⟩
  let g := passBoth (skipTo g .beginningOfCombat 80)
  let g := mustApply g ⟨0⟩ (.declareAttackers #[(namedPermanent g "Orcish Siegemaster").id])
  passBoth g

#guard siegeVsWurmResolved.power (namedPermanent siegeVsWurmResolved "Orcish Siegemaster") == 0

/-- X uses current power, including until-end-of-turn pumps. -/
def siegePumpedGiantResolved : Game :=
  let g := addPermanent started orcishSiegemaster ⟨0⟩ ⟨0⟩
  let g := addPermanent g hillGiant ⟨0⟩ ⟨0⟩
  let g := g.applyEffect ⟨0⟩ (Effect.pump 2 0)
    #[Target.permanent (namedPermanent g "Hill Giant").id]
  let g := passBoth (skipTo g .beginningOfCombat 80)
  let g := mustApply g ⟨0⟩ (.declareAttackers #[(namedPermanent g "Orcish Siegemaster").id])
  passBoth g

#guard siegePumpedGiantResolved.power (namedPermanent siegePumpedGiantResolved "Hill Giant") == 5
#guard siegePumpedGiantResolved.power (namedPermanent siegePumpedGiantResolved "Orcish Siegemaster") == 5
#guard siegePumpedGiantResolved.log.any (fun s => mentions s "gets +5/+0 until end of turn")

/-- If the source leaves before the trigger resolves, the pump does not happen. -/
def siegeSourceGone : Game :=
  let g := siegeAttackDeclared
  let id := (namedPermanent g "Orcish Siegemaster").id
  let (g, _) := g.move id (.graveyard (g.object! id).owner) none
  passBoth g

#guard siegeSourceGone.stack.isEmpty
#guard !(siegeSourceGone.battlefield.any (fun o => o.name == "Orcish Siegemaster"))
#guard siegeSourceGone.log.any (fun s => mentions s "source is no longer in play")
#guard (siegeSourceGone.pumpOf (namedPermanent siegeSourceGone "Hill Giant")).1 == 0

/-- The +X/+0 wears off in cleanup. -/
def afterSiegeCleanup : Game := passBoth (skipTo siegePumpResolved .end 80)

#guard afterSiegeCleanup.power (namedPermanent afterSiegeCleanup "Orcish Siegemaster") == 0
#guard (afterSiegeCleanup.pumpOf (namedPermanent afterSiegeCleanup "Orcish Siegemaster")).1 == 0

/-- Printed trample still assigns leftover damage (Beorn 5/5 vs Grizzly Bears 2/2). -/
def afterBeornTrample : Game :=
  let g := addPermanent (addPermanent started beornReluctantHost ⟨0⟩ ⟨0⟩)
    grizzlyBears ⟨1⟩ ⟨1⟩
  let g := passBoth (skipTo g .beginningOfCombat 80)
  let g := mustApply g ⟨0⟩ (.declareAttackers #[(namedPermanent g "Beorn, Reluctant Host").id])
  let g := passBoth g
  let g := mustApply g ⟨1⟩ (.declareBlockers #[(
    (namedPermanent g "Grizzly Bears").id,
    (namedPermanent g "Beorn, Reluctant Host").id)])
  passBoth g

#guard afterBeornTrample.log.any (fun s =>
  mentions s "Beorn, Reluctant Host deals 2 combat damage to Grizzly Bears")
#guard afterBeornTrample.log.any (fun s =>
  mentions s "Beorn, Reluctant Host tramples for 3 to Nissa")
#guard (afterBeornTrample.player ⟨1⟩).life == 17

/-- Battle-Scarred Goblin vs Grizzly Bears: becomes-blocked trigger, then combat. -/
def goblinVsBears : Game :=
  addPermanent (addPermanent started battleScarredGoblin ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩

def goblinDeclaredAttacker : Game :=
  let g := passBoth (skipTo goblinVsBears .beginningOfCombat 80)
  mustApply g ⟨0⟩ (.declareAttackers #[(namedPermanent g "Battle-Scarred Goblin").id])

def goblinReadyToBlock : Game := passBoth goblinDeclaredAttacker

def goblinBlockedByBears : Game :=
  let g := goblinReadyToBlock
  mustApply g ⟨1⟩ (.declareBlockers #[(
    (namedPermanent g "Grizzly Bears").id,
    (namedPermanent g "Battle-Scarred Goblin").id)])

#guard goblinBlockedByBears.stack.size == 1
#guard (goblinBlockedByBears.object! goblinBlockedByBears.stack.back!.objectId).name ==
  "Battle-Scarred Goblin's ability"
#guard (goblinBlockedByBears.object! goblinBlockedByBears.stack.back!.objectId).sourceId ==
  some (namedPermanent goblinBlockedByBears "Battle-Scarred Goblin").id
#guard goblinBlockedByBears.log.any (fun s => mentions s "becomes-blocked trigger is put on the stack")
#guard (namedPermanent goblinBlockedByBears "Battle-Scarred Goblin").status.blocked
#guard goblinBlockedByBears.step == .declareBlockers
#guard goblinBlockedByBears.hasPriority ⟨0⟩
#guard (namedPermanent goblinBlockedByBears "Grizzly Bears").status.damage == 0

def goblinTriggerResolved : Game := passBoth goblinBlockedByBears

#guard goblinTriggerResolved.stack.isEmpty
#guard (namedPermanent goblinTriggerResolved "Grizzly Bears").status.damage == 1
#guard goblinTriggerResolved.log.any (fun s =>
  mentions s "Battle-Scarred Goblin deals 1 damage to Grizzly Bears")
#guard goblinTriggerResolved.step == .declareBlockers
#guard goblinTriggerResolved.battlefield.any (fun o => o.name == "Grizzly Bears")
#guard (goblinTriggerResolved.player ⟨1⟩).life == 20

def afterGoblinBearsCombat : Game := passBoth goblinTriggerResolved

#guard afterGoblinBearsCombat.log.any (fun s =>
  mentions s "Battle-Scarred Goblin deals 2 combat damage to Grizzly Bears")
#guard afterGoblinBearsCombat.log.any (fun s =>
  mentions s "Grizzly Bears deals 2 combat damage to Battle-Scarred Goblin")
#guard (afterGoblinBearsCombat.player ⟨1⟩).life == 20
#guard !(afterGoblinBearsCombat.battlefield.any (fun o => o.name == "Battle-Scarred Goblin"))
#guard !(afterGoblinBearsCombat.battlefield.any (fun o => o.name == "Grizzly Bears"))

/-- A 1/1 blocker dies to the trigger; the Goblin stays blocked and assigns no
combat damage (CR 509.1h / 510.1c). -/
def goblinVsElves : Game :=
  addPermanent (addPermanent started battleScarredGoblin ⟨0⟩ ⟨0⟩) llanowarElves ⟨1⟩ ⟨1⟩

def goblinBlockedByElves : Game :=
  let g := passBoth (skipTo goblinVsElves .beginningOfCombat 80)
  let g := mustApply g ⟨0⟩ (.declareAttackers #[(namedPermanent g "Battle-Scarred Goblin").id])
  let g := passBoth g
  mustApply g ⟨1⟩ (.declareBlockers #[(
    (namedPermanent g "Llanowar Elves").id,
    (namedPermanent g "Battle-Scarred Goblin").id)])

def goblinElvesAfterTrigger : Game := passBoth goblinBlockedByElves

#guard goblinElvesAfterTrigger.stack.isEmpty
#guard goblinElvesAfterTrigger.log.any (fun s =>
  mentions s "Battle-Scarred Goblin deals 1 damage to Llanowar Elves")
#guard goblinElvesAfterTrigger.log.any (fun s => mentions s "Llanowar Elves dies from lethal damage")
#guard !(goblinElvesAfterTrigger.battlefield.any (fun o => o.name == "Llanowar Elves"))
#guard goblinElvesAfterTrigger.objects.any (fun o =>
  o.name == "Llanowar Elves" && o.zone == .graveyard ⟨1⟩)
#guard (namedPermanent goblinElvesAfterTrigger "Battle-Scarred Goblin").status.blocked
#guard goblinElvesAfterTrigger.step == .declareBlockers
#guard (goblinElvesAfterTrigger.player ⟨1⟩).life == 20

def afterGoblinElvesCombat : Game := passBoth goblinElvesAfterTrigger

#guard afterGoblinElvesCombat.log.any (fun s =>
  mentions s "blocked with no remaining blockers and assigns no combat damage")
#guard !afterGoblinElvesCombat.log.any (fun s => mentions s "combat damage to Nissa")
#guard (afterGoblinElvesCombat.player ⟨1⟩).life == 20
#guard afterGoblinElvesCombat.battlefield.any (fun o => o.name == "Battle-Scarred Goblin")
#guard (namedPermanent afterGoblinElvesCombat "Battle-Scarred Goblin").status.damage == 0

/-- Unblocked: the trigger does not fire, and combat damage hits the player. -/
def afterGoblinUnblocked : Game :=
  passBoth (mustApply goblinReadyToBlock ⟨1⟩ (.declareBlockers #[]))

#guard afterGoblinUnblocked.stack.isEmpty
#guard !afterGoblinUnblocked.log.any (fun s => mentions s "becomes-blocked trigger")
#guard (afterGoblinUnblocked.player ⟨1⟩).life == 18
#guard afterGoblinUnblocked.log.any (fun s =>
  mentions s "Battle-Scarred Goblin deals 2 combat damage to Nissa")

/-- CR 509.3c: two blockers still produce one trigger; each takes 1 damage. -/
def goblinVsTwoElves : Game :=
  let g := addPermanent started battleScarredGoblin ⟨0⟩ ⟨0⟩
  let g := addPermanent g llanowarElves ⟨1⟩ ⟨1⟩
  addPermanent g llanowarElves ⟨1⟩ ⟨1⟩

def goblinBlockedByTwoElves : Game :=
  let g := passBoth (skipTo goblinVsTwoElves .beginningOfCombat 80)
  let goblin := namedPermanent g "Battle-Scarred Goblin"
  let elves := g.battlefield.filter (fun o => o.name == "Llanowar Elves")
  let g := mustApply g ⟨0⟩ (.declareAttackers #[goblin.id])
  let g := passBoth g
  mustApply g ⟨1⟩ (.declareBlockers #[(elves[0]!.id, goblin.id), (elves[1]!.id, goblin.id)])

#guard goblinBlockedByTwoElves.stack.size == 1
#guard (goblinBlockedByTwoElves.battlefield.filter (fun o =>
  !o.status.blocking.isEmpty)).size == 2

def goblinTwoElvesAfterTrigger : Game := passBoth goblinBlockedByTwoElves

#guard (goblinTwoElvesAfterTrigger.log.filter (fun s =>
  mentions s "Battle-Scarred Goblin deals 1 damage to Llanowar Elves")).size == 2
#guard (goblinTwoElvesAfterTrigger.battlefield.filter (fun o =>
  o.name == "Llanowar Elves")).isEmpty
#guard (goblinTwoElvesAfterTrigger.objects.filter (fun o =>
  o.name == "Llanowar Elves" && o.zone == .graveyard ⟨1⟩)).size == 2

/-- Two Goblins, one blocked: only the blocked one triggers. -/
def twoGoblinsOneBlocked : Game :=
  let g := addPermanent started battleScarredGoblin ⟨0⟩ ⟨0⟩
  let g := addPermanent g battleScarredGoblin ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨1⟩ ⟨1⟩
  let g := passBoth (skipTo g .beginningOfCombat 80)
  let goblins := g.battlefield.filter (fun o => o.name == "Battle-Scarred Goblin")
  let g := mustApply g ⟨0⟩ (.declareAttackers (goblins.map (·.id)))
  let g := passBoth g
  mustApply g ⟨1⟩ (.declareBlockers #[(
    (namedPermanent g "Grizzly Bears").id,
    goblins[0]!.id)])

#guard twoGoblinsOneBlocked.stack.size == 1
#guard (twoGoblinsOneBlocked.battlefield.filter (fun o =>
  o.name == "Battle-Scarred Goblin" && o.status.blocked)).size == 1
#guard (twoGoblinsOneBlocked.battlefield.filter (fun o =>
  o.name == "Battle-Scarred Goblin" && o.status.attacking && !o.status.blocked)).size == 1

/-- If the source leaves before the trigger resolves, blockers are unharmed. -/
def goblinSourceGone : Game :=
  let g := goblinBlockedByBears
  let id := (namedPermanent g "Battle-Scarred Goblin").id
  let (g, _) := g.move id (.graveyard (g.object! id).owner) none
  passBoth g

#guard goblinSourceGone.stack.isEmpty
#guard goblinSourceGone.log.any (fun s => mentions s "source is no longer in play")
#guard (namedPermanent goblinSourceGone "Grizzly Bears").status.damage == 0

/-- Granted trample plus a killed 1/1 blocker: leftover damage goes to the player
(CR 702.19d). -/
def siegeGoblinVsElves : Game :=
  let g := addPermanent started orcishSiegemaster ⟨0⟩ ⟨0⟩
  let g := addPermanent g battleScarredGoblin ⟨0⟩ ⟨0⟩
  addPermanent g llanowarElves ⟨1⟩ ⟨1⟩

def afterSiegeGoblinElves : Game :=
  let g := passBoth (skipTo siegeGoblinVsElves .beginningOfCombat 80)
  let g := mustApply g ⟨0⟩ (.declareAttackers #[(namedPermanent g "Battle-Scarred Goblin").id])
  let g := passBoth g
  let g := mustApply g ⟨1⟩ (.declareBlockers #[(
    (namedPermanent g "Llanowar Elves").id,
    (namedPermanent g "Battle-Scarred Goblin").id)])
  let g := passBoth g
  passBoth g

#guard afterSiegeGoblinElves.log.any (fun s =>
  mentions s "Battle-Scarred Goblin deals 1 damage to Llanowar Elves")
#guard afterSiegeGoblinElves.log.any (fun s => mentions s "Llanowar Elves dies from lethal damage")
#guard afterSiegeGoblinElves.log.any (fun s =>
  mentions s "Battle-Scarred Goblin tramples for 2 to Nissa")
#guard (afterSiegeGoblinElves.player ⟨1⟩).life == 18
#guard afterSiegeGoblinElves.battlefield.any (fun o => o.name == "Battle-Scarred Goblin")

end Mtg.Engine.Tests
end

/-! ## Consolidated from `Abilities.lean` -/

section
/-!
# Additional costs, graveyard activations, mass effects, and MSH smokes.
-/

namespace Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

/- Black Hobbit Welcome Deck: structured abilities for each remaining card. -/

/-- Front Porch Sentries: dies, target opposing creature gets -1 / -1. -/
def sentriesDied : Game :=
  let g := addPermanent afterDraw frontPorchSentries ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨1⟩ ⟨1⟩
  let (g, _) := g.move (namedPermanent g "Front Porch Sentries").id (.graveyard ⟨0⟩) none
  g.receivePriority ⟨0⟩

#guard sentriesDied.pending == .chooseTargets ⟨0⟩
#guard (sentriesDied.object! sentriesDied.stack.back!.objectId).triggeredAbility ==
  some (.onDiesOppCreatureGets (-1) (-1))
#guard sentriesDied.log.any (fun s => mentions s "dies trigger is put on the stack")
#guard
  match Agent.choose sentriesDied ⟨0⟩ with
  | some (.target (Target.permanent id)) =>
    (sentriesDied.object! id).name == "Grizzly Bears"
  | _ => false

def sentriesPumpResolved : Game :=
  let g := mustApply sentriesDied ⟨0⟩
    (.target (Target.permanent (namedPermanent sentriesDied "Grizzly Bears").id))
  passBoth g

#guard sentriesPumpResolved.power (namedPermanent sentriesPumpResolved "Grizzly Bears") == 1
#guard sentriesPumpResolved.toughness (namedPermanent sentriesPumpResolved "Grizzly Bears") == 1
#guard sentriesPumpResolved.log.any (fun s =>
  mentions s "Grizzly Bears gets -1/-1 until end of turn")

#guard
  let g := addPermanent afterDraw frontPorchSentries ⟨0⟩ ⟨0⟩
  let (g, _) := g.move (namedPermanent g "Front Porch Sentries").id (.graveyard ⟨0⟩) none
  let g := g.receivePriority ⟨0⟩
  g.stack.isEmpty && g.log.any (fun s => mentions s "no legal target")

/-- Great Fierce Bee: another creature dying scries 1. -/
def beeOtherDied : Game :=
  let g := addPermanent afterDraw greatFierceBee ⟨0⟩ ⟨0⟩
  let g := addPermanent g ragingGoblin ⟨0⟩ ⟨0⟩
  let (g, _) := g.move (namedPermanent g "Raging Goblin").id (.graveyard ⟨0⟩) none
  g.receivePriority ⟨0⟩

#guard beeOtherDied.stack.size == 1
#guard (beeOtherDied.object! beeOtherDied.stack.back!.objectId).triggeredAbility ==
  some (.onOneOrMoreOtherCreaturesDieScry 1)
#guard beeOtherDied.loggedCreatureDeaths > 0

def beeScrying : Game := passBoth beeOtherDied

#guard
  match beeScrying.pending with
  | .scry ⟨0⟩ 1 _ => true
  | _ => false
#guard beeScrying.log.any (fun s => mentions s "scries 1")

#guard
  let g := addPermanent afterDraw greatFierceBee ⟨0⟩ ⟨0⟩
  let (g, _) := g.move (namedPermanent g "Great Fierce Bee").id (.graveyard ⟨0⟩) none
  let g := g.receivePriority ⟨0⟩
  g.stack.isEmpty && g.loggedCreatureDeaths > 0

#guard
  let g := addPermanent afterDraw greatFierceBee ⟨0⟩ ⟨0⟩
  let g := addPermanent g ragingGoblin ⟨0⟩ ⟨0⟩
  let g := addPermanent g grayOgre ⟨1⟩ ⟨1⟩
  let g := g.withBatch none fun g =>
    let (g, _) := g.move (namedPermanent g "Raging Goblin").id (.graveyard ⟨0⟩) none
    (g.move (namedPermanent g "Gray Ogre").id (.graveyard ⟨1⟩) none).1
  let g := g.receivePriority ⟨0⟩
  g.stack.size == 1

/-- Stir Up Trouble: additional cost is sacrifice or pay {4}, then destroy.
Additional costs are announced at CR 601.2b, before targets at 601.2c. -/
def stirReady : Game :=
  let g := addPermanent afterDraw ragingGoblin ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨1⟩ ⟨1⟩
  let g := readyMain (emptyHand g ⟨0⟩)
  withBlackMana (addToHand g stirUpTrouble ⟨0⟩) ⟨0⟩ 1

#guard stirReady.canCast ⟨0⟩ (handCardNamed stirReady ⟨0⟩ "Stir Up Trouble")
#guard
  let g := addPermanent afterDraw grizzlyBears ⟨1⟩ ⟨1⟩
  let g := readyMain (emptyHand g ⟨0⟩)
  let g := withBlackMana (addToHand g stirUpTrouble ⟨0⟩) ⟨0⟩ 5
  g.canCast ⟨0⟩ (handCardNamed g ⟨0⟩ "Stir Up Trouble")

def proposedStir : Game :=
  mustApply stirReady ⟨0⟩ (.cast (handCardNamed stirReady ⟨0⟩ "Stir Up Trouble").id)

#guard
  match proposedStir.pending with
  | .chooseAdditionalCost ⟨0⟩ => true
  | _ => false
#guard proposedStir.log.any (fun s =>
  mentions s "must choose an additional cost (CR 601.2b)")
#guard
  match proposedStir.apply ⟨0⟩
      (.target (Target.permanent (namedPermanent proposedStir "Grizzly Bears").id)) with
  | .error msg => mentions msg "Not time to choose targets (CR 601.2c)"
  | .ok _ => false
#guard
  match Agent.choose proposedStir ⟨0⟩ with
  | some (.chooseAdditionalCost false) => true
  | _ => false

/-- Alias used by the demo: the 601.2b additional-cost window. -/
def stirChooseAdditional : Game := proposedStir

def stirSacChosen : Game :=
  mustApply stirChooseAdditional ⟨0⟩ (.chooseAdditionalCost false)

#guard
  match stirSacChosen.pending with
  | .chooseTargets ⟨0⟩ => true
  | _ => false
#guard
  match stirSacChosen.proposedSpell with
  | some prop => prop.needsSacrificeOther && prop.cost == ManaCost.ofColor .black
  | none => false
#guard stirSacChosen.log.any (fun s =>
  mentions s "chooses to sacrifice an artifact or creature (CR 601.2b)")

def stirSacTargeted : Game :=
  mustApply stirSacChosen ⟨0⟩
    (.target (Target.permanent (namedPermanent stirSacChosen "Grizzly Bears").id))

#guard stirSacTargeted.pending == .activateManaAbilities ⟨0⟩

def stirPaidSac : Game := mustApply stirSacTargeted ⟨0⟩ .pay

#guard
  match stirPaidSac.pending with
  | .resolutionChoice ⟨0⟩ (.payProposalCost _ .sacrificeArtifactOrCreature) => true
  | _ => false

def stirCastViaSac : Game :=
  mustApply stirPaidSac ⟨0⟩ (.sacrifice (namedPermanent stirPaidSac "Raging Goblin").id)

#guard stirCastViaSac.log.any (fun s => mentions s "casts Stir Up Trouble")
#guard !(stirCastViaSac.battlefield.any (fun o => o.name == "Raging Goblin"))

def stirResolvedViaSac : Game := passBoth stirCastViaSac

#guard !(stirResolvedViaSac.battlefield.any (fun o => o.name == "Grizzly Bears"))
#guard stirResolvedViaSac.log.any (fun s => mentions s "Grizzly Bears is destroyed")

def stirPayGenericReady : Game :=
  let g := addPermanent afterDraw grizzlyBears ⟨1⟩ ⟨1⟩
  let g := readyMain (emptyHand g ⟨0⟩)
  withBlackMana (addToHand g stirUpTrouble ⟨0⟩) ⟨0⟩ 5

def stirPayGenericChosen : Game :=
  let g := mustApply stirPayGenericReady ⟨0⟩
    (.cast (handCardNamed stirPayGenericReady ⟨0⟩ "Stir Up Trouble").id)
  let g := mustApply g ⟨0⟩ (.chooseAdditionalCost true)
  mustApply g ⟨0⟩
    (.target (Target.permanent (namedPermanent g "Grizzly Bears").id))

#guard
  match stirPayGenericChosen.proposedSpell with
  | some prop =>
    !prop.needsSacrificeOther && prop.cost.manaValue == 5
  | none => false
#guard stirPayGenericChosen.pending == .activateManaAbilities ⟨0⟩
#guard stirPayGenericChosen.log.any (fun s =>
  mentions s "chooses to pay {4} as an additional cost (CR 601.2b)")

def stirResolvedViaPay : Game :=
  passBoth (mustApply stirPayGenericChosen ⟨0⟩ .pay)

#guard !(stirResolvedViaPay.battlefield.any (fun o => o.name == "Grizzly Bears"))

/-- Haunt of the Dead Marshes: GY activate only with a legendary creature. -/
def hauntAbility : ActivatedAbility :=
  hauntOfTheDeadMarshes.activatedAbilities[0]!

def hauntInGy : Game :=
  let g := readyMain (addToGraveyard afterDraw hauntOfTheDeadMarshes ⟨0⟩)
  withBlackMana g ⟨0⟩ 3

#guard !(hauntInGy.canActivate ⟨0⟩
  (namedGraveyardCard hauntInGy ⟨0⟩ "Haunt of the Dead Marshes") hauntAbility)

def hauntInGyWithLegend : Game :=
  addPermanent hauntInGy gollumSilentSlinker ⟨0⟩ ⟨0⟩

#guard hauntInGyWithLegend.canActivate ⟨0⟩
  (namedGraveyardCard hauntInGyWithLegend ⟨0⟩ "Haunt of the Dead Marshes") hauntAbility
#guard
  let g := addPermanent hauntInGy hauntOfTheDeadMarshes ⟨0⟩ ⟨0⟩
  let g := addPermanent g gollumSilentSlinker ⟨0⟩ ⟨0⟩
  !(g.canActivate ⟨0⟩ (namedPermanent g "Haunt of the Dead Marshes") hauntAbility)

def hauntReturned : Game :=
  let g := hauntInGyWithLegend
  let src := namedGraveyardCard g ⟨0⟩ "Haunt of the Dead Marshes"
  let g := mustApply g ⟨0⟩ (.activate src.id 0)
  let g := mustApply g ⟨0⟩ .pay
  passBoth g

#guard hauntReturned.battlefield.any (fun o =>
  o.name == "Haunt of the Dead Marshes" && o.status.tapped)
#guard hauntReturned.log.any (fun s =>
  mentions s "returns to the battlefield tapped")
#guard hauntReturned.stack.size == 1
#guard (hauntReturned.object! hauntReturned.stack.back!.objectId).triggeredAbility ==
  some (.onEnterScry 1)

/-- Gollum, Silent Slinker: menace requires two blockers. -/
def gollumMenaceField : Game :=
  let g := addPermanent afterDraw gollumSilentSlinker ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨1⟩ ⟨1⟩
  addPermanent g llanowarElves ⟨1⟩ ⟨1⟩

#guard KeywordAbility.hasMenace (namedPermanent gollumMenaceField "Gollum, Silent Slinker").printed.keywords
#guard gollumMenaceField.minBlockersRequired
  (namedPermanent gollumMenaceField "Gollum, Silent Slinker") == 2

def gollumAttacking : Game :=
  let g := passBoth (skipTo gollumMenaceField .beginningOfCombat 80)
  mustApply g ⟨0⟩ (.declareAttackers #[(namedPermanent g "Gollum, Silent Slinker").id])

def gollumDeclareBlockers : Game := passBoth gollumAttacking

#guard gollumDeclareBlockers.pending == .declareBlockers
#guard
  match gollumDeclareBlockers.apply ⟨1⟩ (.declareBlockers #[(
    (namedPermanent gollumDeclareBlockers "Grizzly Bears").id,
    (namedPermanent gollumDeclareBlockers "Gollum, Silent Slinker").id)]) with
  | .error msg => mentions msg "two or more creatures"
  | .ok _ => false

def gollumBlockedByTwo : Game :=
  mustApply gollumDeclareBlockers ⟨1⟩ (.declareBlockers #[
    ((namedPermanent gollumDeclareBlockers "Grizzly Bears").id,
      (namedPermanent gollumDeclareBlockers "Gollum, Silent Slinker").id),
    ((namedPermanent gollumDeclareBlockers "Llanowar Elves").id,
      (namedPermanent gollumDeclareBlockers "Gollum, Silent Slinker").id)])

#guard (namedPermanent gollumBlockedByTwo "Gollum, Silent Slinker").status.blocked
#guard gollumBlockedByTwo.log.any (fun s => mentions s "Grizzly Bears blocks")
#guard gollumBlockedByTwo.log.any (fun s => mentions s "Llanowar Elves blocks")

/-- Bilbo's Deadly Slice destroys a creature. -/
def sliceSetup : Game :=
  let g := addPermanent afterDraw grizzlyBears ⟨1⟩ ⟨1⟩
  let g := readyMain (emptyHand g ⟨0⟩)
  withBlackMana (addToHand g bilbosDeadlySlice ⟨0⟩) ⟨0⟩ 3

#guard sliceSetup.canCast ⟨0⟩ (handCardNamed sliceSetup ⟨0⟩ "Bilbo's Deadly Slice")
#guard
  match Agent.choose sliceSetup ⟨0⟩ with
  | some (.cast id) => (sliceSetup.object! id).name == "Bilbo's Deadly Slice"
  | _ => false

def sliceResolved : Game :=
  let g := mustApply sliceSetup ⟨0⟩
    (.cast (handCardNamed sliceSetup ⟨0⟩ "Bilbo's Deadly Slice").id)
  let g := mustApply g ⟨0⟩
    (.target (Target.permanent (namedPermanent g "Grizzly Bears").id))
  passBoth (mustApply g ⟨0⟩ .pay)

#guard !(sliceResolved.battlefield.any (fun o => o.name == "Grizzly Bears"))
#guard sliceResolved.log.any (fun s => mentions s "Grizzly Bears is destroyed")

/-- Dreaded Bat-Cloud costs {3} less if a creature died this turn. -/
def batCloudFull : Game :=
  let g := readyMain (emptyHand afterDraw ⟨0⟩)
  withBlackMana (addToHand g dreadedBatCloud ⟨0⟩) ⟨0⟩ 5

def batCloudReduced : Game :=
  batCloudFull.record (GameEvent.moved batCloudFull.turnNumber
    { id := some ⟨73⟩, controller := some ⟨1⟩, owner := ⟨1⟩, types := #[.creature] }
    .battlefield (.graveyard ⟨1⟩) (cause := .stateBased .lethalDamage))

#guard batCloudFull.canCast ⟨0⟩ (handCardNamed batCloudFull ⟨0⟩ "Dreaded Bat-Cloud")
#guard
  match batCloudFull.apply ⟨0⟩
      (.cast (handCardNamed batCloudFull ⟨0⟩ "Dreaded Bat-Cloud").id) with
  | .ok g' =>
    match g'.proposedSpell with
    | some prop => prop.cost.manaValue == 5
    | none => false
  | .error _ => false
#guard
  match batCloudReduced.apply ⟨0⟩
      (.cast (handCardNamed batCloudReduced ⟨0⟩ "Dreaded Bat-Cloud").id) with
  | .ok g' =>
    match g'.proposedSpell with
    | some prop => prop.cost.manaValue == 2
    | none => false
  | .error _ => false
#guard
  let g := addPermanent afterDraw hillGiant ⟨0⟩ ⟨0⟩
  let (g, _) := g.move (namedPermanent g "Hill Giant").id (.graveyard ⟨0⟩) none
  g.loggedCreatureDeaths > 0
#guard
  let g := addPermanent afterDraw hillGiant ⟨0⟩ ⟨0⟩
  let o := namedPermanent g "Hill Giant"
  let g := g.createEffect (.exileIfDiesUntilEot o.id)
  let (g, _) := g.move (namedPermanent g "Hill Giant").id (.graveyard ⟨0⟩) none
  g.loggedCreatureDeaths == 0


/-- Languish: all creatures get -4 / -4. -/
def languishReady : Game :=
  let g := addPermanent afterDraw ragingGoblin ⟨0⟩ ⟨0⟩
  let g := addPermanent g rumblingBaloth ⟨1⟩ ⟨1⟩
  let g := readyMain (emptyHand g ⟨0⟩)
  withBlackMana (addToHand g languish ⟨0⟩) ⟨0⟩ 4

#guard languishReady.canCast ⟨0⟩ (handCardNamed languishReady ⟨0⟩ "Languish")
#guard !languish.requiresTarget
#guard
  match Agent.choose languishReady ⟨0⟩ with
  | some (.cast id) => (languishReady.object! id).name == "Languish"
  | _ => false

def languishResolved : Game :=
  let g := mustApply languishReady ⟨0⟩
    (.cast (handCardNamed languishReady ⟨0⟩ "Languish").id)
  passBoth (mustApply g ⟨0⟩ .pay)

#guard !(languishResolved.battlefield.any (fun o => o.name == "Raging Goblin"))
#guard !(languishResolved.battlefield.any (fun o => o.name == "Rumbling Baloth"))
#guard languishResolved.log.any (fun s =>
  mentions s "gets -4/-4 until end of turn")

/-- Shadow of the Enemy: exile GY creatures and grant any-mana casts. -/
def shadowReady : Game :=
  let g := addToGraveyard afterDraw grayOgre ⟨1⟩
  let g := addToGraveyard g lightningBolt ⟨1⟩
  let g := readyMain (emptyHand g ⟨0⟩)
  withBlackMana (addToHand g shadowOfTheEnemy ⟨0⟩) ⟨0⟩ 6

def shadowResolved : Game :=
  let g := mustApply shadowReady ⟨0⟩
    (.cast (handCardNamed shadowReady ⟨0⟩ "Shadow of the Enemy").id)
  let g := mustApply g ⟨0⟩ (.target (Target.player ⟨1⟩))
  passBoth (mustApply g ⟨0⟩ .pay)

#guard shadowResolved.objects.any (fun o =>
  o.name == "Gray Ogre" && o.zone == .exile)
#guard shadowResolved.objects.any (fun o =>
  o.name == "Lightning Bolt" && o.zone == .graveyard ⟨1⟩)
#guard
  match (shadowResolved.objects.find? (fun o =>
      o.name == "Gray Ogre" && o.zone == .exile)) with
  | some ogre =>
    match shadowResolved.playPermission ogre with
    | some perm => perm.whileExiled && perm.anyMana && perm.player == ⟨0⟩
    | none => false
  | none => false

#guard
  match (shadowResolved.objects.find? (fun o =>
      o.name == "Gray Ogre" && o.zone == .exile)) with
  | none => false
  | some ogre =>
    match shadowResolved.apply ⟨0⟩ (.cast ogre.id) with
    | .ok g' =>
      match g'.proposedSpell with
      | some prop =>
        let sp := g'.proposedManaSpend prop
        prop.cost == grayOgre.manaCost &&
          sp.spendAsAnyType &&
          (ManaPool.empty.add (.colored .green) 3).canPay prop.cost (spend := sp)
      | none => false
    | .error _ => false

def shadowCastOgre : Game :=
  let g := readyMain (emptyHand shadowResolved ⟨0⟩)
  let g := g.emptyManaPools
  let g := withGreenMana g ⟨0⟩ 3
  match g.objects.find? (fun o => o.name == "Gray Ogre" && o.zone == .exile) with
  | none => panic! "expected Gray Ogre in exile"
  | some ogre =>
    let g := mustApply g ⟨0⟩ (.cast ogre.id)
    passBoth (mustApply g ⟨0⟩ .pay)

#guard shadowCastOgre.battlefield.any (fun o => o.name == "Gray Ogre")

/-- Gollum the Abandoned: can't block; ETB exile GY + opps lose 2; GY to hand. -/
def abandonedAbility : ActivatedAbility :=
  gollumTheAbandoned.activatedAbilities[0]!

#guard
  let g := addPermanent afterDraw gollumTheAbandoned ⟨1⟩ ⟨1⟩
  !g.mayDeclareAsBlocker (namedPermanent g "Gollum the Abandoned")

#guard
  let g := addPermanent afterDraw gollumTheAbandoned ⟨1⟩ ⟨1⟩
  let g := addPermanent g ragingGoblin ⟨0⟩ ⟨0⟩
  let g := passBoth (skipTo g .beginningOfCombat 80)
  let g := mustApply g ⟨0⟩ (.declareAttackers #[(namedPermanent g "Raging Goblin").id])
  let g := passBoth g
  match g.apply ⟨1⟩ (.declareBlockers #[(
    (namedPermanent g "Gollum the Abandoned").id,
    (namedPermanent g "Raging Goblin").id)]) with
  | .error msg => mentions msg "cannot block"
  | .ok _ => false

def abandonedEtbReady : Game :=
  let g := addToGraveyard afterDraw llanowarElves ⟨1⟩
  let g := readyMain (emptyHand g ⟨0⟩)
  withBlackMana (addToHand g gollumTheAbandoned ⟨0⟩) ⟨0⟩ 2

def abandonedEntered : Game :=
  let g := mustApply abandonedEtbReady ⟨0⟩
    (.cast (handCardNamed abandonedEtbReady ⟨0⟩ "Gollum the Abandoned").id)
  passBoth (mustApply g ⟨0⟩ .pay)

#guard abandonedEntered.pending == .chooseTargets ⟨0⟩
#guard (abandonedEntered.object! abandonedEntered.stack.back!.objectId).triggeredAbility ==
  some (.onEnterExileOppGyCardOppsLoseLife 2)

def abandonedDeclined : Game :=
  let g := mustApply abandonedEntered ⟨0⟩ .decline
  passBoth g

#guard (abandonedDeclined.player ⟨1⟩).life == 18
#guard abandonedDeclined.objects.any (fun o =>
  o.name == "Llanowar Elves" && o.zone == .graveyard ⟨1⟩)
#guard abandonedDeclined.log.any (fun s => mentions s "Nissa loses 2 life")

def abandonedExiled : Game :=
  let g := mustApply abandonedEntered ⟨0⟩
    (.target (Target.card (namedGraveyardCard abandonedEntered ⟨1⟩ "Llanowar Elves").id))
  passBoth g

#guard abandonedExiled.objects.any (fun o =>
  o.name == "Llanowar Elves" && o.zone == .exile)
#guard (abandonedExiled.player ⟨1⟩).life == 18

def abandonedInGy : Game :=
  let g := addToGraveyard afterDraw gollumTheAbandoned ⟨0⟩
  let g := addPermanent g ragingGoblin ⟨0⟩ ⟨0⟩
  let g := readyMain g
  withBlackMana g ⟨0⟩ 2

#guard abandonedInGy.canActivate ⟨0⟩
  (namedGraveyardCard abandonedInGy ⟨0⟩ "Gollum the Abandoned") abandonedAbility

def abandonedReturnedToHand : Game :=
  let g := abandonedInGy
  let src := namedGraveyardCard g ⟨0⟩ "Gollum the Abandoned"
  let g := mustApply g ⟨0⟩ (.activate src.id 0)
  let g := mustApply g ⟨0⟩ .pay
  let g := mustApply g ⟨0⟩ (.choosePermanents #[(namedPermanent g "Raging Goblin").id])
  passBoth g

#guard (abandonedReturnedToHand.handObjects ⟨0⟩).any (fun o =>
  o.name == "Gollum the Abandoned")
#guard !(abandonedReturnedToHand.battlefield.any (fun o => o.name == "Raging Goblin"))
#guard abandonedReturnedToHand.log.any (fun s =>
  mentions s "returned to Chandra's hand")

/-- Gnashing of Teeth: -5 / -5 exile-if-dies, or creatures of a player -1 / -1. -/
def gnashingReady : Game :=
  let g := addPermanent afterDraw rumblingBaloth ⟨1⟩ ⟨1⟩
  let g := readyMain (emptyHand g ⟨0⟩)
  withBlackMana (addToHand g gnashingOfTeeth ⟨0⟩) ⟨0⟩ 3

#guard gnashingOfTeeth.isModal
#guard
  match Agent.choose gnashingReady ⟨0⟩ with
  | some (.cast id) => (gnashingReady.object! id).name == "Gnashing of Teeth"
  | _ => false

def gnashingMinusFive : Game :=
  let g := mustApply gnashingReady ⟨0⟩
    (.cast (handCardNamed gnashingReady ⟨0⟩ "Gnashing of Teeth").id)
  let g := mustApply g ⟨0⟩ (.chooseMode 0)
  let g := mustApply g ⟨0⟩
    (.target (Target.permanent (namedPermanent g "Rumbling Baloth").id))
  passBoth (mustApply g ⟨0⟩ .pay)

#guard !(gnashingMinusFive.battlefield.any (fun o => o.name == "Rumbling Baloth"))
#guard gnashingMinusFive.objects.any (fun o =>
  o.name == "Rumbling Baloth" && o.zone == .exile)
#guard gnashingMinusFive.log.any (fun s =>
  mentions s "If Rumbling Baloth would die this turn, exile it instead")
#guard gnashingMinusFive.log.any (fun s => mentions s "exiled instead of dying")

def gnashingPlayerPump : Game :=
  let g := addPermanent gnashingReady grizzlyBears ⟨0⟩ ⟨0⟩
  let g := mustApply g ⟨0⟩
    (.cast (handCardNamed g ⟨0⟩ "Gnashing of Teeth").id)
  let g := mustApply g ⟨0⟩ (.chooseMode 1)
  let g := mustApply g ⟨0⟩ (.target (Target.player ⟨0⟩))
  passBoth (mustApply g ⟨0⟩ .pay)

#guard gnashingPlayerPump.power (namedPermanent gnashingPlayerPump "Grizzly Bears") == 1
#guard gnashingPlayerPump.toughness (namedPermanent gnashingPlayerPump "Grizzly Bears") == 1

/-- Troll of Khazad-dûm: can't be blocked except by three or more. -/
def trollField : Game :=
  let g := addPermanent afterDraw trollOfKhazadDum ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨1⟩ ⟨1⟩
  let g := addPermanent g llanowarElves ⟨1⟩ ⟨1⟩
  addPermanent g giantSpider ⟨1⟩ ⟨1⟩

#guard trollField.minBlockersRequired (namedPermanent trollField "Troll of Khazad-dûm") == 3

def trollDeclareBlockers : Game :=
  let g := passBoth (skipTo trollField .beginningOfCombat 80)
  let g := mustApply g ⟨0⟩ (.declareAttackers #[(namedPermanent g "Troll of Khazad-dûm").id])
  passBoth g

#guard
  match trollDeclareBlockers.apply ⟨1⟩ (.declareBlockers #[
    ((namedPermanent trollDeclareBlockers "Grizzly Bears").id,
      (namedPermanent trollDeclareBlockers "Troll of Khazad-dûm").id),
    ((namedPermanent trollDeclareBlockers "Llanowar Elves").id,
      (namedPermanent trollDeclareBlockers "Troll of Khazad-dûm").id)]) with
  | .error msg => mentions msg "3 or more creatures"
  | .ok _ => false

def trollBlockedByThree : Game :=
  mustApply trollDeclareBlockers ⟨1⟩ (.declareBlockers #[
    ((namedPermanent trollDeclareBlockers "Grizzly Bears").id,
      (namedPermanent trollDeclareBlockers "Troll of Khazad-dûm").id),
    ((namedPermanent trollDeclareBlockers "Llanowar Elves").id,
      (namedPermanent trollDeclareBlockers "Troll of Khazad-dûm").id),
    ((namedPermanent trollDeclareBlockers "Giant Spider").id,
      (namedPermanent trollDeclareBlockers "Troll of Khazad-dûm").id)])

#guard (namedPermanent trollBlockedByThree "Troll of Khazad-dûm").status.blocked

/-- Merciless Executioner: each player sacrifices a creature. -/
def executionerReady : Game :=
  let g := addPermanent afterDraw ragingGoblin ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨1⟩ ⟨1⟩
  let g := readyMain (emptyHand g ⟨0⟩)
  withBlackMana (addToHand g mercilessExecutioner ⟨0⟩) ⟨0⟩ 3

def executionerEntered : Game :=
  let g := mustApply executionerReady ⟨0⟩
    (.cast (handCardNamed executionerReady ⟨0⟩ "Merciless Executioner").id)
  passBoth (mustApply g ⟨0⟩ .pay)

#guard executionerEntered.stack.size == 1
#guard (executionerEntered.object! executionerEntered.stack.back!.objectId).triggeredAbility ==
  some .onEnterEachPlayerSacrificesCreature

def executionerSacrificing : Game := passBoth executionerEntered

#guard
  match executionerSacrificing.pending with
  | .resolutionChoice ⟨0⟩ (.chooseObjects { acceptSacrificeAlias := true, .. }) => true
  | _ => false

def executionerBothSac : Game :=
  let g := mustApply executionerSacrificing ⟨0⟩
    (.sacrifice (namedPermanent executionerSacrificing "Raging Goblin").id)
  mustApply g ⟨1⟩ (.sacrifice (namedPermanent g "Grizzly Bears").id)

#guard !(executionerBothSac.battlefield.any (fun o => o.name == "Raging Goblin"))
#guard !(executionerBothSac.battlefield.any (fun o => o.name == "Grizzly Bears"))
#guard executionerBothSac.battlefield.any (fun o => o.name == "Merciless Executioner")
#guard executionerBothSac.pending == .none

/-- Bitter Downfall: destroy and controller loses 2; {3} less if damaged. -/
def downfallSetup (damaged : Bool) : Game :=
  let g := addPermanent afterDraw grizzlyBears ⟨1⟩ ⟨1⟩
  let g :=
    if damaged then
      let o := namedPermanent g "Grizzly Bears"
      setMarkedDamage g o.id 1
    else g
  let g := readyMain (emptyHand g ⟨0⟩)
  withBlackMana (addToHand g bitterDownfall ⟨0⟩) ⟨0⟩ 4

def downfallFull : Game := downfallSetup false
def downfallCheap : Game := downfallSetup true

#guard
  match downfallFull.apply ⟨0⟩
      (.cast (handCardNamed downfallFull ⟨0⟩ "Bitter Downfall").id) with
  | .ok g' =>
    match g'.proposedSpell with
    | some prop => prop.cost.manaValue == 4
    | none => false
  | .error _ => false

def downfallCheapLocked : Game :=
  let g := mustApply downfallCheap ⟨0⟩
    (.cast (handCardNamed downfallCheap ⟨0⟩ "Bitter Downfall").id)
  mustApply g ⟨0⟩
    (.target (Target.permanent (namedPermanent g "Grizzly Bears").id))

#guard
  match downfallCheapLocked.proposedSpell with
  | some prop => prop.cost.manaValue == 1
  | none => false

def downfallResolved : Game :=
  passBoth (mustApply downfallCheapLocked ⟨0⟩ .pay)

#guard !(downfallResolved.battlefield.any (fun o => o.name == "Grizzly Bears"))
#guard (downfallResolved.player ⟨1⟩).life == 18
#guard downfallResolved.log.any (fun s => mentions s "Nissa loses 2 life")

/-- Reverent Howl: draw 2 lose 2, or +2/+2 and lifelink. -/
def howlReady : Game :=
  let g := addPermanent afterDraw ragingGoblin ⟨0⟩ ⟨0⟩
  let g := readyMain (emptyHand g ⟨0⟩)
  withBlackMana (addToHand g reverentHowl ⟨0⟩) ⟨0⟩ 3

def howlDraw : Game :=
  let g := mustApply howlReady ⟨0⟩
    (.cast (handCardNamed howlReady ⟨0⟩ "Reverent Howl").id)
  let g := mustApply g ⟨0⟩ (.chooseMode 0)
  let g := mustApply g ⟨0⟩ (.target (Target.player ⟨0⟩))
  passBoth (mustApply g ⟨0⟩ .pay)

#guard (howlDraw.player ⟨0⟩).life == 18
#guard (howlDraw.player ⟨0⟩).hand.size == 2
#guard howlDraw.log.any (fun s => mentions s "Chandra loses 2 life")

def howlLifelink : Game :=
  let g := mustApply howlReady ⟨0⟩
    (.cast (handCardNamed howlReady ⟨0⟩ "Reverent Howl").id)
  let g := mustApply g ⟨0⟩ (.chooseMode 1)
  let g := mustApply g ⟨0⟩
    (.target (Target.permanent (namedPermanent g "Raging Goblin").id))
  passBoth (mustApply g ⟨0⟩ .pay)

#guard howlLifelink.power (namedPermanent howlLifelink "Raging Goblin") == 3
#guard howlLifelink.toughness (namedPermanent howlLifelink "Raging Goblin") == 3
#guard howlLifelink.hasLifelink (namedPermanent howlLifelink "Raging Goblin")
#guard howlLifelink.log.any (fun s => mentions s "gains lifelink until end of turn")

def howlCombat : Game :=
  let g := passBoth (skipTo howlLifelink .beginningOfCombat 80)
  let g := mustApply g ⟨0⟩ (.declareAttackers #[(namedPermanent g "Raging Goblin").id])
  let g := passBoth g
  let g := mustApply g ⟨1⟩ (.declareBlockers #[])
  passBoth g

#guard (howlCombat.player ⟨1⟩).life == 17
#guard (howlCombat.player ⟨0⟩).life == 23
#guard howlCombat.log.any (fun s => mentions s "gains 3 life")

/-- Night's Whisper: draw 2, lose 2 (no target). -/
def whisperReady : Game :=
  let g := readyMain (emptyHand afterDraw ⟨0⟩)
  withBlackMana (addToHand g nightsWhisper ⟨0⟩) ⟨0⟩ 2

#guard whisperReady.canCast ⟨0⟩ (handCardNamed whisperReady ⟨0⟩ "Night's Whisper")
#guard !nightsWhisper.requiresTarget
#guard
  match Agent.choose whisperReady ⟨0⟩ with
  | some (.cast id) => (whisperReady.object! id).name == "Night's Whisper"
  | _ => false

def whisperResolved : Game :=
  let g := mustApply whisperReady ⟨0⟩
    (.cast (handCardNamed whisperReady ⟨0⟩ "Night's Whisper").id)
  passBoth (mustApply g ⟨0⟩ .pay)

#guard (whisperResolved.player ⟨0⟩).life == 18
#guard (whisperResolved.player ⟨0⟩).hand.size == 2
#guard whisperResolved.log.any (fun s => mentions s "Chandra loses 2 life")

/-- Stony-Voiced Goblins: each opponent discards a card. -/
def stonyReady : Game :=
  let g := readyMain (emptyHand afterDraw ⟨0⟩)
  withBlackMana (addToHand g stonyVoicedGoblins ⟨0⟩) ⟨0⟩ 2

def stonyEntered : Game :=
  let g := mustApply stonyReady ⟨0⟩
    (.cast (handCardNamed stonyReady ⟨0⟩ "Stony-Voiced Goblins").id)
  passBoth (mustApply g ⟨0⟩ .pay)

#guard stonyEntered.stack.size == 1
#guard (stonyEntered.object! stonyEntered.stack.back!.objectId).triggeredAbility ==
  some .onEnterEachOpponentDiscards

def stonyDiscarding : Game := passBoth stonyEntered

#guard
  match stonyDiscarding.pending with
  | .resolutionChoice ⟨1⟩ (.chooseObjects { action := .discardChain .., .. }) => true
  | _ => false
#guard (stonyDiscarding.player ⟨1⟩).hand.size == 7
#guard
  match Agent.choose stonyDiscarding ⟨1⟩ with
  | some (.discard _) => true
  | _ => false

def stonyAfterDiscard : Game := applyIdle stonyDiscarding

#guard (stonyAfterDiscard.player ⟨1⟩).hand.size == 6
#guard stonyAfterDiscard.pending == .none
#guard stonyAfterDiscard.log.any (fun s => mentions s "Nissa discards")

/-- “Discard two cards” starts one pending discard and keeps a remaining
count; calling `beginDiscardCards` twice only replaced the choice. -/
def discardTwoPending : Game :=
  afterDraw.beginDiscardCards #[⟨0⟩] 2

#guard
  match discardTwoPending.pending with
  | .resolutionChoice ⟨0⟩ (.chooseObjects { action := .discardChain .., .. }) => true
  | _ => false
#guard discardTwoPending.pendingDiscardsLeft == 2
#guard (discardTwoPending.player ⟨0⟩).hand.size == 7
#guard
  (discardTwoPending.log.filter (fun s => mentions s "must discard a card")).size == 1

def discardTwoAfterFirst : Game :=
  mustApply discardTwoPending ⟨0⟩
    (.discard (discardTwoPending.player ⟨0⟩).hand.back!)

#guard
  match discardTwoAfterFirst.pending with
  | .resolutionChoice ⟨0⟩ (.chooseObjects { action := .discardChain .., .. }) => true
  | _ => false
#guard discardTwoAfterFirst.pendingDiscardsLeft == 1
#guard (discardTwoAfterFirst.player ⟨0⟩).hand.size == 6
#guard (discardTwoAfterFirst.player ⟨0⟩).graveyard.size == 1

def discardTwoAfterSecond : Game :=
  mustApply discardTwoAfterFirst ⟨0⟩
    (.discard (discardTwoAfterFirst.player ⟨0⟩).hand.back!)

#guard discardTwoAfterSecond.pending == .none
#guard discardTwoAfterSecond.pendingDiscardsLeft == 0
#guard (discardTwoAfterSecond.player ⟨0⟩).hand.size == 5
#guard (discardTwoAfterSecond.player ⟨0⟩).graveyard.size == 2

/-- An artifact does not finish a required two-card discard (unlike Thirst). -/
def discardTwoArtifactStillNeedsSecond : Bool :=
  let g := addToHand afterDraw theMindStone ⟨0⟩
  let g := g.beginDiscardCards #[⟨0⟩] 2
  let g := mustApply g ⟨0⟩ (.discard (handCardNamed g ⟨0⟩ "The Mind Stone").id)
  (match g.pending with
   | .resolutionChoice ⟨0⟩ (.chooseObjects { action := .discardChain .., .. }) => true
   | _ => false) &&
    g.pendingDiscardsLeft == 1 &&
    (g.player ⟨0⟩).graveyard.any (fun id => (g.object! id).name == "The Mind Stone")

#guard discardTwoArtifactStillNeedsSecond

/-- HYDRA Infiltration: target opponent discards two cards. -/
def hydraInfiltrationDiscarding : Game :=
  afterDraw.applyTriggeredAbility ⟨0⟩ (.onEnterTargetOpponentDiscards 2) none
    #[Target.player ⟨1⟩]

#guard
  match hydraInfiltrationDiscarding.pending with
  | .resolutionChoice ⟨1⟩ (.chooseObjects { action := .discardChain .., .. }) => true
  | _ => false
#guard hydraInfiltrationDiscarding.pendingDiscardsLeft == 2
#guard (hydraInfiltrationDiscarding.player ⟨1⟩).hand.size == 7
#guard
  (hydraInfiltrationDiscarding.log.filter (fun s =>
    mentions s "must discard a card")).size == 1

def hydraInfiltrationAfterFirst : Game :=
  mustApply hydraInfiltrationDiscarding ⟨1⟩
    (.discard (hydraInfiltrationDiscarding.player ⟨1⟩).hand.back!)

#guard
  match hydraInfiltrationAfterFirst.pending with
  | .resolutionChoice ⟨1⟩ (.chooseObjects { action := .discardChain .., .. }) => true
  | _ => false
#guard (hydraInfiltrationAfterFirst.player ⟨1⟩).hand.size == 6

def hydraInfiltrationAfterSecond : Game :=
  mustApply hydraInfiltrationAfterFirst ⟨1⟩
    (.discard (hydraInfiltrationAfterFirst.player ⟨1⟩).hand.back!)

#guard hydraInfiltrationAfterSecond.pending == .none
#guard (hydraInfiltrationAfterSecond.player ⟨1⟩).hand.size == 5
#guard hydraInfiltrationAfterSecond.log.any (fun s => mentions s "Nissa discards")

/-- Super Speed: enchanted creature gains first strike until EOT. -/
def superSpeedFirstStrikeOk : Bool :=
  let g := addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩
  let g := addPermanent g superSpeed ⟨0⟩ ⟨0⟩
  let host := namedPermanent g "Grizzly Bears"
  let aura := namedPermanent g "Super Speed"
  let g := g.attachSourceTo aura host
  let g := g.applyTriggeredAbility ⟨0⟩
    (.onEnterEnchanted (Instruction.grantKeywords · #[Keyword.firstStrike])) (some aura.id)
  KeywordAbility.hasFirstStrike (g.currentKeywords (g.object! host.id))

#guard superSpeedFirstStrikeOk

/-- Frozen in Ice: tap enchanted creature. -/
def frozenInIceTapOk : Bool :=
  let g := addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩
  let g := addPermanent g frozenInIce ⟨0⟩ ⟨0⟩
  let host := namedPermanent g "Grizzly Bears"
  let aura := namedPermanent g "Frozen in Ice"
  let g := g.attachSourceTo aura host
  let g := g.applyTriggeredAbility ⟨0⟩ (.onEnterEnchanted .tap) (some aura.id)
  (g.object! host.id).status.tapped

#guard frozenInIceTapOk

/-- Super Suit: attach then untap the host. -/
def superSuitUntapOk : Bool :=
  let g := addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩
  let host := namedPermanent g "Grizzly Bears"
  let g := setTapped g host.id true
  let g := addPermanent g superSuit ⟨0⟩ ⟨0⟩
  let eq := namedPermanent g "Super Suit"
  let g := g.applyTriggeredAbility ⟨0⟩ (.onEnterAttachThen .untap)
    (some eq.id) #[Target.permanent host.id]
  !(g.object! host.id).status.tapped &&
    (g.object! eq.id).attachedTo == some host.id

#guard superSuitUntapOk

/-- Stolen Stark Tech: attach then grant indestructible. -/
def stolenStarkIndestructibleOk : Bool :=
  let g := addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩
  let g := addPermanent g stolenStarkTech ⟨0⟩ ⟨0⟩
  let host := namedPermanent g "Grizzly Bears"
  let eq := namedPermanent g "Stolen Stark Tech"
  let g := g.applyTriggeredAbility ⟨0⟩
    (.onEnterAttachThen (Instruction.grantKeywords · #[Keyword.indestructible]))
    (some eq.id) #[Target.permanent host.id]
  KeywordAbility.hasIndestructible (g.currentKeywords (g.object! host.id)) &&
    (g.object! eq.id).attachedTo == some host.id

#guard stolenStarkIndestructibleOk

/-- Doctor Doom: create two Doombots. -/
def doctorDoomDoombotsOk : Bool :=
  let g := addPermanent afterDraw doctorDoom ⟨0⟩ ⟨0⟩
  let doom := namedPermanent g "Doctor Doom"
  let g := g.applyTriggeredAbility ⟨0⟩ (.onEnterCreateTokens .doombot 2) (some doom.id)
  (g.battlefield.filter (fun o => o.name == "Doombot")).size == 2

#guard doctorDoomDoombotsOk

/-- Thor: exile an instant from the graveyard; it is playable until next turn. -/
def thorExilePlayOk : Bool :=
  let g := addPermanent afterDraw thorGodOfThunder ⟨0⟩ ⟨0⟩
  let g := addToGraveyard g lightningBolt ⟨0⟩
  let thor := namedPermanent g "Thor, God of Thunder"
  let bolt := namedGraveyardCard g ⟨0⟩ "Lightning Bolt"
  let g := g.applyTriggeredAbility ⟨0⟩ (.onEnter Effect.enterExileGyPlayUntilNextTurn)
    (some thor.id) #[Target.card bolt.id]
  match g.objects.find? (fun o => o.zone == .exile && o.name == "Lightning Bolt") with
  | some bolt =>
    match g.playPermission bolt with
    | some perm => perm.player == ⟨0⟩ && g.playPermissionDuration bolt == some (.untilEndOfNextTurnOf ⟨0⟩)
    | none => false
  | none => false

#guard thorExilePlayOk

/-- Wolverine fights another creature. Use a 4/4 so both sides survive
sequential damage (a 3/3 would die before dealing damage back). -/
def wolverineFightOk : Bool :=
  let g := addPermanent afterDraw wolverineFierceFighter ⟨0⟩ ⟨0⟩
  let g := addPermanent g rumblingBaloth ⟨1⟩ ⟨1⟩
  let w := namedPermanent g "Wolverine, Fierce Fighter"
  let baloth := namedPermanent g "Rumbling Baloth"
  let g := g.applyTriggeredAbility ⟨0⟩ (.onEnter Effect.enterFightUpToOne)
    (some w.id) #[Target.permanent baloth.id]
  (namedPermanent g "Wolverine, Fierce Fighter").status.damage > 0 &&
    (namedPermanent g "Rumbling Baloth").status.damage > 0

#guard wolverineFightOk

/-- Justice returns a nonland nontoken. -/
def justiceBounceOk : Bool :=
  let g := addPermanent afterDraw justiceVanceAstrovik ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨1⟩ ⟨1⟩
  let j := namedPermanent g "Justice, Vance Astrovik"
  let bears := namedPermanent g "Grizzly Bears"
  let g := g.applyTriggeredAbility ⟨0⟩ (.onEnter Effect.enterReturnNonlandNontoken)
    (some j.id) #[Target.permanent bears.id]
  !g.battlefield.any (fun o => o.name == "Grizzly Bears") &&
    (g.handObjects ⟨1⟩).any (fun o => o.name == "Grizzly Bears")

#guard justiceBounceOk

/-- S.H.I.E.L.D. Flying Car: exile until the next end step. -/
def flyingCarFlickerOk : Bool :=
  let g := addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩
  let g := addPermanent g sHIELDFlyingCar ⟨0⟩ ⟨0⟩
  let bears := namedPermanent g "Grizzly Bears"
  let car := namedPermanent g "S.H.I.E.L.D. Flying Car"
  let g := g.applyTriggeredAbility ⟨0⟩ .onEnterExileCreatureReturnEndStep
    (some car.id) #[Target.permanent bears.id]
  !g.battlefield.any (fun o => o.name == "Grizzly Bears") &&
    g.delayedTriggers.size == 1

#guard flyingCarFlickerOk

/-- Giant-Sized Flying Ant: choose tap. -/
def flyingAntTapOk : Bool :=
  let g := addPermanent afterDraw grizzlyBears ⟨1⟩ ⟨1⟩
  let g := addPermanent g giantSizedFlyingAnt ⟨0⟩ ⟨0⟩
  let bears := namedPermanent g "Grizzly Bears"
  let ant := namedPermanent g "Giant-Sized Flying Ant"
  let g := g.putTriggeredAbilityOnStack ⟨0⟩ ant .onEnterTapOrUntapNonland "enter"
  let g := mustApply g ⟨0⟩ (.chooseMode 0)
  let g := mustApply g ⟨0⟩ (.target (Target.permanent bears.id))
  let g := g.resolveTop
  (g.object! bears.id).status.tapped

#guard flyingAntTapOk

/-- Ant-Man's Army: choose Treasure. -/
def antManArmyTreasureOk : Bool :=
  let g := addPermanent afterDraw antManSArmy ⟨0⟩ ⟨0⟩
  let army := namedPermanent g "Ant-Man's Army"
  let g := g.applyTriggeredAbility ⟨0⟩ .onEnterCreateFoodOrTreasure (some army.id)
  let g := mustApply g ⟨0⟩ (.chooseMode 1)
  g.battlefield.any (fun o => g.hasSubtype o .treasure) &&
    !g.battlefield.any (fun o => g.hasSubtype o .food && o.printed.isToken)

#guard antManArmyTreasureOk

/-- White Widow: choose +1/+1 counters on the targeted creature. -/
def whiteWidowPlusOneOk : Bool :=
  let g := addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩
  let g := addPermanent g whiteWidowFreeAgent ⟨0⟩ ⟨0⟩
  let bears := namedPermanent g "Grizzly Bears"
  let widow := namedPermanent g "White Widow, Free Agent"
  let g := g.applyTriggeredAbility ⟨0⟩ (.onEnter Effect.enterPlusOnesOrReturnArtEnch)
    (some widow.id) #[Target.permanent bears.id]
  let g := mustApply g ⟨0⟩ (.chooseMode 0)
  (g.object! bears.id).status.plusOnePlusOne == 1 &&
    g.topInterp?.isNone && g.pending == .none

#guard whiteWidowPlusOneOk

/-- Hero in Training: draw, and gain 2 if another Hero is present. -/
def heroInTrainingLifeOk : Bool :=
  let g := addPermanent afterDraw captainAmericaSuperSoldier ⟨0⟩ ⟨0⟩
  let g := addPermanent g heroInTraining ⟨0⟩ ⟨0⟩
  let hero := namedPermanent g "Hero in Training"
  let life0 := (g.player ⟨0⟩).life
  let hand0 := (g.player ⟨0⟩).hand.size
  let g := g.applyTriggeredAbility ⟨0⟩ .onEnterDrawGainLifeIfAnotherHero (some hero.id)
  (g.player ⟨0⟩).hand.size == hand0 + 1 && (g.player ⟨0⟩).life == life0 + 2

#guard heroInTrainingLifeOk

/-- Wakandan Royal Guard: two +1/+1s on another Hero. -/
def wakandanRoyalGuardHeroOk : Bool :=
  let g := addPermanent afterDraw captainAmericaSuperSoldier ⟨0⟩ ⟨0⟩
  let g := addPermanent g wakandanRoyalGuard ⟨0⟩ ⟨0⟩
  let cap := namedPermanent g "Captain America, Super-Soldier"
  let guard := namedPermanent g "Wakandan Royal Guard"
  let before := (g.object! cap.id).status.plusOnePlusOne
  let g := g.applyTriggeredAbility ⟨0⟩ .onEnterPlusOneOrTwoIfAnotherHero
    (some guard.id) #[Target.permanent cap.id]
  (g.object! cap.id).status.plusOnePlusOne == before + 2

#guard wakandanRoyalGuardHeroOk

/-- Wakandan Royal Guard: one +1/+1 on a creature that is not another Hero. -/
def wakandanRoyalGuardBearOk : Bool :=
  let g := addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩
  let g := addPermanent g wakandanRoyalGuard ⟨0⟩ ⟨0⟩
  let bears := namedPermanent g "Grizzly Bears"
  let guard := namedPermanent g "Wakandan Royal Guard"
  let before := (g.object! bears.id).status.plusOnePlusOne
  let g := g.applyTriggeredAbility ⟨0⟩ .onEnterPlusOneOrTwoIfAnotherHero
    (some guard.id) #[Target.permanent bears.id]
  (g.object! bears.id).status.plusOnePlusOne == before + 1

#guard wakandanRoyalGuardBearOk

/-- Wakandan Royal Guard: one +1/+1 on itself, a Hero that is not another. -/
def wakandanRoyalGuardSelfOk : Bool :=
  let g := addPermanent afterDraw wakandanRoyalGuard ⟨0⟩ ⟨0⟩
  let guard := namedPermanent g "Wakandan Royal Guard"
  let before := guard.status.plusOnePlusOne
  let g := g.applyTriggeredAbility ⟨0⟩ .onEnterPlusOneOrTwoIfAnotherHero
    (some guard.id) #[Target.permanent guard.id]
  (g.object! guard.id).status.plusOnePlusOne == before + 1

#guard wakandanRoyalGuardSelfOk

/-- HYDRA Troopers: mill two when fewer than two creature cards are in the graveyard. -/
def hydraTroopersMillOk : Bool :=
  let g := addPermanent afterDraw hYDRATroopers ⟨0⟩ ⟨0⟩
  let troopers := namedPermanent g "HYDRA Troopers"
  let lib0 := (g.player ⟨0⟩).library.size
  let g := g.applyTriggeredAbility ⟨0⟩ .onEnterVillainIfGyElseMill (some troopers.id)
  (g.player ⟨0⟩).library.size == lib0 - 2 &&
    !(g.battlefield.any (fun o => o.printed.isToken && g.hasSubtype o .villain))

#guard hydraTroopersMillOk

/-- HYDRA Troopers: a tapped 2/1 Villain when two creature cards are in the graveyard. -/
def hydraTroopersVillainOk : Bool :=
  let g := addToGraveyard (addToGraveyard afterDraw grizzlyBears ⟨0⟩) grayOgre ⟨0⟩
  let g := addPermanent g hYDRATroopers ⟨0⟩ ⟨0⟩
  let troopers := namedPermanent g "HYDRA Troopers"
  let lib0 := (g.player ⟨0⟩).library.size
  let g := g.applyTriggeredAbility ⟨0⟩ .onEnterVillainIfGyElseMill (some troopers.id)
  (g.player ⟨0⟩).library.size == lib0 &&
    (g.battlefield.any (fun o =>
      o.printed.isToken && g.hasSubtype o .villain && o.status.tapped &&
        g.power o == 2 && g.toughness o == 1))

#guard hydraTroopersVillainOk

/-- K'un-Lun Warrior: discard, then draw. -/
def kunLunDiscardDrawOk : Bool :=
  let g := addPermanent afterDraw kUnLunWarrior ⟨0⟩ ⟨0⟩
  let w := namedPermanent g "K'un-Lun Warrior"
  let g := g.applyTriggeredAbility ⟨0⟩ .onEnterMaySacArtifactOrDiscardDraw (some w.id)
  let hand0 := (g.player ⟨0⟩).hand.size
  let disc := (g.player ⟨0⟩).hand.back!
  let g := mustApply g ⟨0⟩ (.discard disc)
  (g.player ⟨0⟩).hand.size == hand0

#guard kunLunDiscardDrawOk

/-- A single-card discard still finishes after one card. -/
def discardOneStillOne : Bool :=
  let g := afterDraw.beginDiscardCards #[⟨0⟩] 1
  let g := mustApply g ⟨0⟩ (.discard (g.player ⟨0⟩).hand.back!)
  g.pending == .none && (g.player ⟨0⟩).hand.size == 6

#guard discardOneStillOne

/- CR 726.2 / Ruling 938: Inherent monarch end-step trigger is sourceless and draws for that monarch even if monarchy changes before resolution. -/
#guard
  let g0 := afterDraw.becomeMonarch ⟨0⟩
  let hand0 := (g0.player ⟨0⟩).hand.size
  let gEnd := (g0.record (GameEvent.stepped g0.turnNumber .end ⟨0⟩)).receivePriority ⟨0⟩
  let gRes := (gEnd.becomeMonarch ⟨1⟩).resolveTop
  gEnd.stack.size == 1 &&
    (gEnd.object! gEnd.stack.back!.objectId).sourceId == none &&
    (gRes.player ⟨1⟩).isMonarch &&
    (gRes.player ⟨0⟩).hand.size == hand0 + 1

end Mtg.Engine.Tests
end

/-! ## Consolidated from `EffectsB.lean` -/

section
/-!
# Tokens, sequenced resolution effects, and Sagas.
-/

namespace Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests.Idle


/-- Thranduil copies `{T}: Add {G}` from Llanowar Elves in the graveyard. -/
def thranduilWithLlanowarGy : Game :=
  let g := addPermanent afterDraw thranduilTheElvenking ⟨0⟩ ⟨0⟩
  addToGraveyard g llanowarElves ⟨0⟩

#guard
  let o := namedPermanent thranduilWithLlanowarGy "Thranduil, the Elvenking"
  (thranduilWithLlanowarGy.manaAbilitiesOf o).contains (.colored .green) &&
    !o.printed.manaAbilities.contains (.colored .green)

def thranduilTappedForCopiedGreen : Game :=
  match thranduilWithLlanowarGy.tapForMana ⟨0⟩
      (namedPermanent thranduilWithLlanowarGy "Thranduil, the Elvenking").id
      (.colored .green) with
  | .ok g => g
  | .error e => panic! e

#guard
  (thranduilTappedForCopiedGreen.player ⟨0⟩).manaPool.get (.colored .green) == 1 &&
    (namedPermanent thranduilTappedForCopiedGreen "Thranduil, the Elvenking").status.tapped

/-!
# Supported Saga cards (CR 715)

Catalog Sagas store structured chapter `Effect`s. Entering a Saga puts a lore
counter on it and the matching chapter goes on the stack.
-/

def catalogSagasImplemented : Bool :=
  #[burnBurnTreeAndFern, downInTheValley, downDownToGoblinTown,
    oldFatSpiderCanTSeeMe, roadsGoEverEverOn, rollRollRollRoll,
    theMistyMountainsCold, theMountainKingSReturn].all (fun c =>
      let chs := c.sagaChapters
      !chs.isEmpty &&
        chs.all (fun ch =>
          ch.effect.body != .noop &&
            (ch.chapterNumbers?.map (!·.isEmpty)).getD false))

#guard catalogSagasImplemented
#guard burnBurnTreeAndFern.finalChapterNumber == 4
#guard theMountainKingSReturn.finalChapterNumber == 3
#guard (burnBurnTreeAndFern.sagaChapters.filter (fun ch => (ch.chapterNumbers?.map (·.contains 3)).getD false)).size == 1
#guard (burnBurnTreeAndFern.sagaChapters.filter (fun ch => (ch.chapterNumbers?.map (·.contains 4)).getD false)).size == 1

/-- Put `card` onto the battlefield and run its enters/chapter triggers. -/
def enterSaga (g : Game) (card : CardDef) : Game :=
  let (g, obj) := g.allocObject card ⟨0⟩ (.outside ⟨0⟩) none
  let (g, newId) := g.putOntoBattlefield obj.id ⟨0⟩ (summoningSick := false)
  g.afterPermanentEnters (g.object! newId) |>.receivePriority ⟨0⟩

def burnChapterI : Game :=
  let g := addPermanent afterDraw grayOgre ⟨1⟩ ⟨1⟩
  settle (enterSaga g burnBurnTreeAndFern) 24

#guard
  (namedPermanent burnChapterI "Burn, Burn, Tree and Fern").status.lore == 1 &&
    !burnChapterI.battlefield.any (fun o => o.name == "Gray Ogre") &&
    (namedGraveyardCard burnChapterI ⟨1⟩ "Gray Ogre").zone == .graveyard ⟨1⟩ &&
    burnChapterI.log.any (fun s => mentions s "deals 6 damage to Gray Ogre") &&
    burnChapterI.log.any (fun s => mentions s "gets a lore counter") &&
    burnChapterI.log.any (fun s => mentions s "saga chapter")

def burnChapterII : Game :=
  let g := addPermanent burnChapterI wayfarersBauble ⟨1⟩ ⟨1⟩
  addSagaLore g "Burn, Burn, Tree and Fern"

#guard
  (namedPermanent burnChapterII "Burn, Burn, Tree and Fern").status.lore == 2 &&
    !burnChapterII.battlefield.any (fun o => o.name == "Wayfarer's Bauble") &&
    burnChapterII.log.any (fun s => mentions s "is destroyed")

def burnChapterIII : Game :=
  addSagaLore burnChapterII "Burn, Burn, Tree and Fern"

#guard
  (namedPermanent burnChapterIII "Burn, Burn, Tree and Fern").status.lore == 3 &&
    (burnChapterIII.player ⟨0⟩).manaPool.get (.colored .red) == 1

def burnChapterIV : Game :=
  addSagaLore burnChapterIII "Burn, Burn, Tree and Fern"

#guard
  !burnChapterIV.battlefield.any (fun o => o.name == "Burn, Burn, Tree and Fern") &&
    (burnChapterIV.player ⟨0⟩).manaPool.get (.colored .red) == 2 &&
    burnChapterIV.log.any (fun s => mentions s "CR 715.4")

def valleyChapterI : Game :=
  let g := addToLibraryTop afterDraw forest ⟨0⟩
  settle (enterSaga g downInTheValley) 24

#guard
  (valleyChapterI.player ⟨0⟩).hand.size == (afterDraw.player ⟨0⟩).hand.size + 1 &&
    (valleyChapterI.player ⟨0⟩).hand.any (fun id =>
      isBasicLandCard (valleyChapterI.object! id).printed) &&
    (namedPermanent valleyChapterI "Down in the Valley").status.lore == 1

def valleyLandfall : Game :=
  let g := addSagaLore valleyChapterI "Down in the Valley"
  let (g, f) := g.allocObject forest ⟨0⟩ (.outside ⟨0⟩) none
  let (g, newId) := g.putOntoBattlefield f.id ⟨0⟩ (summoningSick := false)
  g.afterLandEnters (g.object! newId) |>.receivePriority ⟨0⟩ |> (settle · 24)

#guard
  valleyLandfall.battlefield.any (fun o =>
    o.name == "Elf" && o.printed.isToken) &&
    (valleyLandfall.triggeredAbilities (namedPermanent valleyLandfall "Down in the Valley")).size ==
      downInTheValley.triggeredAbilities.size + 1

def valleyElvesPumped : Game :=
  let g := addPermanent valleyLandfall llanowarElves ⟨0⟩ ⟨0⟩
  addSagaLore g "Down in the Valley"

#guard
  let elf := namedPermanent valleyElvesPumped "Llanowar Elves"
  valleyElvesPumped.power elf == 2 && valleyElvesPumped.hasVigilance elf

def goblinTownChapterI : Game :=
  settle (enterSaga afterDraw downDownToGoblinTown) 24

#guard
  (goblinTownChapterI.player ⟨1⟩).hand.size ==
    (afterDraw.player ⟨1⟩).hand.size - 1 &&
    goblinTownChapterI.log.any (fun s => mentions s "reveals")

def goblinTownAmass : Game :=
  addSagaLore goblinTownChapterI "Down, Down to Goblin-town"

#guard
  goblinTownAmass.battlefield.any (fun o => o.name == "Goblin Army") &&
    (namedPermanent goblinTownAmass "Goblin Army").status.plusOnePlusOne == 1

def goblinTownDrain : Game :=
  addSagaLore goblinTownAmass "Down, Down to Goblin-town"

#guard
  (goblinTownDrain.player ⟨1⟩).life == (goblinTownAmass.player ⟨1⟩).life - 1 &&
    (goblinTownDrain.player ⟨0⟩).life == (goblinTownAmass.player ⟨0⟩).life + 1

def spiderHexproof : Game :=
  let g := addPermanent afterDraw llanowarElves ⟨0⟩ ⟨0⟩
  settle (enterSaga g oldFatSpiderCanTSeeMe) 24

#guard
  spiderHexproof.hasHexproof (namedPermanent spiderHexproof "Llanowar Elves") &&
    (spiderHexproof.hexproofGrantedBy (namedPermanent spiderHexproof "Llanowar Elves")).size == 1

def spiderPrevent : Game :=
  let g := addPermanent spiderHexproof grayOgre ⟨1⟩ ⟨1⟩
  addSagaLore g "Old Fat Spider Can't See Me"

#guard
  (spiderPrevent.preventDamageGrantedBy (namedPermanent spiderPrevent "Gray Ogre")).size == 1 &&
    (spiderPrevent.replaceDamage 1 (src? := some (namedPermanent spiderPrevent "Gray Ogre"))).prevented

def spiderPreventedDamage : Game :=
  spiderPrevent.dealDamageFrom "Gray Ogre"
    (namedPermanent spiderPrevent "Llanowar Elves") 1
    (source := some (namedPermanent spiderPrevent "Gray Ogre"))

#guard
  (namedPermanent spiderPreventedDamage "Llanowar Elves").status.damage == 0 &&
    spiderPreventedDamage.log.any (fun s => mentions s "is prevented")

def spiderDraw : Game :=
  addSagaLore spiderPrevent "Old Fat Spider Can't See Me"

#guard
  (spiderDraw.player ⟨0⟩).hand.size == (spiderPrevent.player ⟨0⟩).hand.size + 1

def spiderLeaves : Game :=
  addSagaLore spiderDraw "Old Fat Spider Can't See Me"

#guard
  !spiderLeaves.battlefield.any (fun o => o.name == "Old Fat Spider Can't See Me") &&
    !spiderLeaves.hasHexproof (namedPermanent spiderLeaves "Llanowar Elves") &&
    !(spiderLeaves.replaceDamage 1 (src? := some (namedPermanent spiderLeaves "Gray Ogre"))).prevented

def roadsChapterI : Game :=
  let g := addToLibraryTop (addToLibraryTop afterDraw plains ⟨0⟩) plains ⟨0⟩
  settle (enterSaga g roadsGoEverEverOn) 24

#guard
  (roadsChapterI.player ⟨0⟩).life == (afterDraw.player ⟨0⟩).life + 2 &&
    (namedPermanent roadsChapterI "Roads Go Ever, Ever On").leaveTriggerExile.size == 2 &&
    (namedPermanent roadsChapterI "Roads Go Ever, Ever On").linkedExile.isEmpty

def roadsReturn : Game :=
  addSagaLore roadsChapterI "Roads Go Ever, Ever On"

#guard
  (roadsReturn.player ⟨0⟩).hand.any (fun id =>
    (roadsReturn.object! id).name == "Plains") &&
    (namedPermanent roadsReturn "Roads Go Ever, Ever On").leaveTriggerExile.size == 1 &&
    (namedPermanent roadsReturn "Roads Go Ever, Ever On").linkedExile.isEmpty

def roadsChapterIII : Game :=
  addSagaLore roadsReturn "Roads Go Ever, Ever On"

#guard
  ((roadsChapterIII.player ⟨0⟩).hand.filter (fun id =>
    (roadsChapterIII.object! id).name == "Plains")).size == 2 &&
    (namedPermanent roadsChapterIII "Roads Go Ever, Ever On").leaveTriggerExile.isEmpty &&
    (namedPermanent roadsChapterIII "Roads Go Ever, Ever On").linkedExile.isEmpty

def roadsChapterIV : Game :=
  addSagaLore roadsChapterIII "Roads Go Ever, Ever On"

#guard
  !roadsChapterIV.battlefield.any (fun o => o.name == "Roads Go Ever, Ever On") &&
    (roadsChapterIV.delayedTriggers.filter (fun dt => dt.controller == ⟨0⟩ &&
      (match dt.kind with | .onAttackThisTurn _ => true | _ => false))).size == 1 &&
    roadsChapterIV.log.any (fun s => mentions s "CR 715.4")

def roadsAttackPump : Game :=
  let g := addPermanent roadsChapterIV llanowarElves ⟨0⟩ ⟨0⟩
  let g := addUntappedLand g plains
  let g := passBoth (skipTo g .beginningOfCombat 80)
  let g := mustApply g ⟨0⟩ (.declareAttackers #[(namedPermanent g "Llanowar Elves").id])
  settle g 24

#guard
  roadsAttackPump.power (namedPermanent roadsAttackPump "Llanowar Elves") == 2 &&
    roadsAttackPump.toughness (namedPermanent roadsAttackPump "Llanowar Elves") == 2

def rollBlink : Game :=
  let g := addPermanent afterDraw llanowarElves ⟨0⟩ ⟨0⟩
  let g := settle (enterSaga g rollRollRollRoll) 24
  g

#guard
  !rollBlink.battlefield.any (fun o => o.name == "Llanowar Elves") &&
    rollBlink.delayedTriggers.size == 1

def rollReturned : Game :=
  settle (rollBlink.beginStep .end) 24

#guard
  rollReturned.battlefield.any (fun o => o.name == "Llanowar Elves") &&
    rollReturned.log.any (fun s => mentions s "beginning of end step")

def mistyTreasures : Game :=
  let g := settle (enterSaga afterDraw theMistyMountainsCold) 24
  let g := addSagaLore g "The Misty Mountains Cold"
  let g := addSagaLore g "The Misty Mountains Cold"
  addSagaLore g "The Misty Mountains Cold"

#guard
  !mistyTreasures.battlefield.any (fun o => o.name == "The Misty Mountains Cold") &&
    mistyTreasures.battlefield.any (fun o => o.name == "Dragon") &&
    (mistyTreasures.battlefield.filter (fun o => o.name == "Treasure")).size == 4 &&
    (namedPermanent mistyTreasures "Dragon").printed.power == some (.fixed 6)

def mountainKingRecruit : Game :=
  settle (enterSaga afterDraw theMountainKingSReturn) 24

#guard
  mountainKingRecruit.log.any (fun s => mentions s "discards") &&
    (namedPermanent mountainKingRecruit "The Mountain-king's Return").status.lore == 1

def mountainKingReturn : Game :=
  let g := addToGraveyard mountainKingRecruit llanowarElves ⟨0⟩
  addSagaLore g "The Mountain-king's Return"

#guard
  mountainKingReturn.battlefield.any (fun o => o.name == "Llanowar Elves")

def mountainKingPlusOne : Game :=
  addSagaLore mountainKingReturn "The Mountain-king's Return"

#guard
  !mountainKingPlusOne.battlefield.any (fun o =>
    o.name == "The Mountain-king's Return") &&
    (namedPermanent mountainKingPlusOne "Llanowar Elves").status.plusOnePlusOne == 1 &&
    mountainKingPlusOne.log.any (fun s => mentions s "CR 715.4")

/-- A later first-main lore counter advances a Saga that entered this turn. -/
def loreAfterFirstMain : Game :=
  let g := addPermanent afterDraw grayOgre ⟨1⟩ ⟨1⟩
  let g := settle (enterSaga g burnBurnTreeAndFern) 24
  let g := skipTo g .end 80
  let g := passBoth g
  let g := skipTo g .end 80
  let g := passBoth g
  skipTo g .precombatMain 80

#guard
  loreAfterFirstMain.battlefield.any (fun o =>
    o.name == "Burn, Burn, Tree and Fern" && o.status.lore ≥ 2)

/-- Counter-unless-pays is `unlessPays` of a counter. Declining still counters. -/
def counterUnlessPaysOnBolt : Game :=
  let g := addToHand afterDraw lightningBolt ⟨1⟩
  let bolt := handCardNamed g ⟨1⟩ "Lightning Bolt"
  let (g, spellId) := g.move bolt.id .stack (some ⟨1⟩)
  g.applyEffect ⟨0⟩ (Effect.counterUnlessPays 4) #[Target.card spellId]

#guard
  match counterUnlessPaysOnBolt.pending with
  | .resolutionChoice p (.chooseBool _ (some cs) _ _ (.interp true (some _)) ..) =>
    p == ⟨1⟩ && cs.mana == ManaCost.ofGeneric 4
  | _ => false

def counterUnlessPaysDeclined : Game :=
  match counterUnlessPaysOnBolt.pending with
  | .resolutionChoice p (.chooseBool ..) => mustApply counterUnlessPaysOnBolt p .decline
  | _ => counterUnlessPaysOnBolt

#guard counterUnlessPaysDeclined.objects.any (fun o =>
  o.name == "Lightning Bolt" && o.zone == .graveyard ⟨1⟩)

/-- Any instruction can sit under `unlessPays`. Declining destroys; paying doesn't. -/
def unlessPaysDestroyAsked : Game :=
  let g := addPermanent afterDraw grayOgre ⟨1⟩ ⟨1⟩
  let id := (namedPermanent g "Gray Ogre").id
  g.applyEffect ⟨0⟩ (Effect.mkSpell .creature
      (.unlessPays (.controllerOf (.target 0)) (CostSpec.ofGeneric 2) (Instruction.destroy (.target 0))))
    #[Target.permanent id]

#guard
  match unlessPaysDestroyAsked.pending with
  | .resolutionChoice p (.chooseBool _ (some cs) _ _ (.interp true _) ..) =>
    p == ⟨1⟩ && cs.mana == ManaCost.ofGeneric 2 && unlessPaysDestroyAsked.topInterp?.isSome
  | _ => false

def unlessPaysDestroyDeclined : Game :=
  match unlessPaysDestroyAsked.pending with
  | .resolutionChoice p (.chooseBool ..) => mustApply unlessPaysDestroyAsked p .decline
  | _ => unlessPaysDestroyAsked

#guard unlessPaysDestroyDeclined.objects.any (fun o =>
  o.name == "Gray Ogre" && o.zone == .graveyard ⟨1⟩)
#guard unlessPaysDestroyDeclined.topInterp?.isNone

def unlessPaysDestroyPaid : Game :=
  let g := withRedMana unlessPaysDestroyAsked ⟨1⟩ 2
  match g.pending with
  | .resolutionChoice p (.chooseBool ..) => mustApply g p .payGeneric
  | _ => g

#guard unlessPaysDestroyPaid.battlefield.any (fun o => o.name == "Gray Ogre")
#guard (unlessPaysDestroyPaid.player ⟨1⟩).manaPool.isEmpty

/-- Putting a creature on top or bottom is `or` of those two placements.
The owner chooses, and that choice applies the selected resolution. -/
def ownerLibraryChoice : Game :=
  let g := addPermanent afterDraw grizzlyBears ⟨1⟩ ⟨1⟩
  let bear := namedPermanent g "Grizzly Bears"
  g.applyEffect ⟨0⟩ Effect.putOnTopOrBottom #[Target.permanent bear.id]

#guard
  match ownerLibraryChoice.pending with
  | .resolutionChoice p (.chooseOption (.mode (.interp true _ id ..) ..)) =>
    p == ⟨1⟩ && id == some (namedPermanent ownerLibraryChoice "Grizzly Bears").id &&
      ownerLibraryChoice.topInterp?.isSome
  | _ => false

def ownerLibraryTop : Game :=
  mustApply ownerLibraryChoice ⟨1⟩ .chooseTop

#guard
  ownerLibraryTop.topInterp?.isNone &&
    ((ownerLibraryTop.player ⟨1⟩).library.back?.map fun id =>
      (ownerLibraryTop.object! id).name) == some "Grizzly Bears" &&
    !ownerLibraryTop.battlefield.any (fun o => o.name == "Grizzly Bears")

def ownerLibraryBottom : Game :=
  mustApply ownerLibraryChoice ⟨1⟩ .chooseBottom

#guard
  ((ownerLibraryBottom.player ⟨1⟩).library[0]?.map fun id =>
    (ownerLibraryBottom.object! id).name) == some "Grizzly Bears"

/-- `ifCond` resolves its instruction only when the target has the subtype. -/
def ifDwarfPumped : Game :=
  let g := addPermanent afterDraw bofurReliableGuardian ⟨0⟩ ⟨0⟩
  let id := (namedPermanent g "Bofur, Reliable Guardian").id
  g.applyEffect ⟨0⟩
    (Effect.mkSpell .creatureYouControl
      (Instruction.ifThen (.exists (.filter (.target 0) (.hasSubtype (.literal .dwarf))))
        (Instruction.pumpFixed (.target 0) 1 1)))
    #[Target.permanent id]

#guard ifDwarfPumped.power (namedPermanent ifDwarfPumped "Bofur, Reliable Guardian") == 2

def ifScoutPumped : Game :=
  let g := addPermanent afterDraw bofurReliableGuardian ⟨0⟩ ⟨0⟩
  let id := (namedPermanent g "Bofur, Reliable Guardian").id
  g.applyEffect ⟨0⟩
    (Effect.mkSpell .creatureYouControl
      (Instruction.ifThen (.exists (.filter (.target 0) (.hasSubtype (.literal .scout))))
        (Instruction.pumpFixed (.target 0) 3 0)))
    #[Target.permanent id]

#guard ifScoutPumped.power (namedPermanent ifScoutPumped "Bofur, Reliable Guardian") == 4

def ifDwarfSkipsBear : Game :=
  let g := addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩
  let id := (namedPermanent g "Grizzly Bears").id
  g.applyEffect ⟨0⟩
    (Effect.mkSpell .creatureYouControl
      (Instruction.ifThen (.exists (.filter (.target 0) (.hasSubtype (.literal .dwarf))))
        (Instruction.pumpFixed (.target 0) 1 1)))
    #[Target.permanent id]

#guard ifDwarfSkipsBear.power (namedPermanent ifDwarfSkipsBear "Grizzly Bears") == 2

/-- `optional` asks before resolving its instruction. Declining skips it. -/
def mayGainLifeAsked : Game :=
  afterDraw.applyEffect ⟨0⟩
    (Effect.mkSpell .none (Instruction.may .you none (Instruction.gainLifeFixed 3))) #[]

#guard
  match mayGainLifeAsked.pending with
  | .resolutionChoice p (.chooseBool ..) =>
    p == ⟨0⟩ && mayGainLifeAsked.topInterp?.isSome &&
      mayGainLifeAsked.actor == some ⟨0⟩
  | _ => false
#guard
  match Agent.choose mayGainLifeAsked ⟨0⟩ with
  | some .accept => true
  | _ => false
#guard
  let g := afterDraw.applyEffect ⟨0⟩
    (Effect.mkSpell .none (Instruction.may .you none (Instruction.loseLifeFixed 1 .you))) #[]
  match Agent.choose g ⟨0⟩ with
  | some .decline => true
  | _ => false

def mayGainLifeDeclined : Game :=
  mustApply mayGainLifeAsked ⟨0⟩ .decline

#guard
  (mayGainLifeDeclined.player ⟨0⟩).life == (afterDraw.player ⟨0⟩).life &&
    mayGainLifeDeclined.pending == .none &&
    mayGainLifeDeclined.topInterp?.isNone

def mayGainLifeAccepted : Game :=
  mustApply mayGainLifeAsked ⟨0⟩ .accept

#guard
  (mayGainLifeAccepted.player ⟨0⟩).life == (afterDraw.player ⟨0⟩).life + (3 : Int) &&
    mayGainLifeAccepted.pending == .none &&
    mayGainLifeAccepted.topInterp?.isNone

#guard
  match mayGainLifeAsked.apply ⟨1⟩ .accept with
  | .error msg => mentions msg "Only Chandra may accept"
  | .ok _ => false

/-- `ifCond` of `optional` asks only when the target has the subtype. -/
def mayIfDwarfAsked : Game :=
  let g := addPermanent afterDraw bofurReliableGuardian ⟨0⟩ ⟨0⟩
  let id := (namedPermanent g "Bofur, Reliable Guardian").id
  g.applyEffect ⟨0⟩
    (Effect.mkSpell .creatureYouControl
      (Instruction.ifThen (.exists (.filter (.target 0) (.hasSubtype (.literal .dwarf))))
        (Instruction.may .you none (Instruction.gainLifeFixed 2))))
    #[Target.permanent id]

#guard
  match mayIfDwarfAsked.pending with
  | .resolutionChoice p (.chooseBool ..) => p == ⟨0⟩
  | _ => false

#guard
  let accepted := mustApply mayIfDwarfAsked ⟨0⟩ .accept
  (accepted.player ⟨0⟩).life == (afterDraw.player ⟨0⟩).life + (2 : Int)

def mayIfDwarfSkipsBear : Game :=
  let g := addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩
  let id := (namedPermanent g "Grizzly Bears").id
  g.applyEffect ⟨0⟩
    (Effect.mkSpell .creatureYouControl
      (Instruction.ifThen (.exists (.filter (.target 0) (.hasSubtype (.literal .dwarf))))
        (Instruction.may .you none (Instruction.gainLifeFixed 2))))
    #[Target.permanent id]

#guard
  mayIfDwarfSkipsBear.pending == .none &&
    (mayIfDwarfSkipsBear.player ⟨0⟩).life == (afterDraw.player ⟨0⟩).life

/-- `ifCond` resolves the true branch when the condition holds, and the false
branch otherwise. -/
def ifElseDwarfGainsLife : Game :=
  let g := addPermanent afterDraw bofurReliableGuardian ⟨0⟩ ⟨0⟩
  let id := (namedPermanent g "Bofur, Reliable Guardian").id
  g.applyEffect ⟨0⟩
    (Effect.mkSpell .creatureYouControl
      (.ifCond (.exists (.filter (.target 0) (.hasSubtype (.literal .dwarf))))
        (Instruction.gainLifeFixed 3) (Instruction.drawFixed 1)))
    #[Target.permanent id]

#guard
  (ifElseDwarfGainsLife.player ⟨0⟩).life == (afterDraw.player ⟨0⟩).life + (3 : Int) &&
    (ifElseDwarfGainsLife.player ⟨0⟩).hand.size == (afterDraw.player ⟨0⟩).hand.size

def ifElseBearDraws : Game :=
  let g := addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩
  let id := (namedPermanent g "Grizzly Bears").id
  g.applyEffect ⟨0⟩
    (Effect.mkSpell .creatureYouControl
      (.ifCond (.exists (.filter (.target 0) (.hasSubtype (.literal .dwarf))))
        (Instruction.gainLifeFixed 3) (Instruction.drawFixed 1)))
    #[Target.permanent id]

#guard
  (ifElseBearDraws.player ⟨0⟩).life == (afterDraw.player ⟨0⟩).life &&
    (ifElseBearDraws.player ⟨0⟩).hand.size == (afterDraw.player ⟨0⟩).hand.size + 1

/-- `ifCond` on mana value uses the targeted spell's mana value. -/
def ifElseMvAtMostDraws : Game :=
  let g := addToHand afterDraw lightningBolt ⟨1⟩
  let bolt := handCardNamed g ⟨1⟩ "Lightning Bolt"
  let (g, spellId) := g.move bolt.id .stack (some ⟨1⟩)
  g.applyEffect ⟨0⟩
    (Effect.mkSpell .spell
      (.ifCond (.exists (.filter (.target 0) (.stat .manaValue .le (.const 1))))
        (Instruction.drawFixed 1) (Instruction.gainLifeFixed 3)))
    #[Target.card spellId]

#guard
  (ifElseMvAtMostDraws.player ⟨0⟩).hand.size == (afterDraw.player ⟨0⟩).hand.size + 1 &&
    (ifElseMvAtMostDraws.player ⟨0⟩).life == (afterDraw.player ⟨0⟩).life

def ifElseMvAboveGainsLife : Game :=
  let g := addToHand afterDraw lightningBolt ⟨1⟩
  let bolt := handCardNamed g ⟨1⟩ "Lightning Bolt"
  let (g, spellId) := g.move bolt.id .stack (some ⟨1⟩)
  g.applyEffect ⟨0⟩
    (Effect.mkSpell .spell
      (.ifCond (.exists (.filter (.target 0) (.stat .manaValue .le (.const 0))))
        (Instruction.drawFixed 1) (Instruction.gainLifeFixed 3)))
    #[Target.card spellId]

#guard
  (ifElseMvAboveGainsLife.player ⟨0⟩).hand.size == (afterDraw.player ⟨0⟩).hand.size &&
    (ifElseMvAboveGainsLife.player ⟨0⟩).life == (afterDraw.player ⟨0⟩).life + (3 : Int)

/-- `chooseModes (chooseAtResolution := true)` applies whichever option is chosen. -/
def spellOrAsked : Game :=
  afterDraw.applyEffect ⟨0⟩
    (Effect.mkSpell .none
      (.chooseModes {
        modes := #[Effect.draw 1, Effect.gainLife 3, Effect.scry 1]
        chooseAtResolution := true })) #[]

#guard
  match spellOrAsked.pending with
  | .resolutionChoice p (.chooseOption (.mode ..)) =>
    p == ⟨0⟩ && spellOrAsked.topInterp?.isSome
  | _ => false

def spellOrDrew : Game :=
  mustApply spellOrAsked ⟨0⟩ (.chooseMode 0)

#guard
  (spellOrDrew.player ⟨0⟩).hand.size == (afterDraw.player ⟨0⟩).hand.size + 1 &&
    (spellOrDrew.player ⟨0⟩).life == (afterDraw.player ⟨0⟩).life &&
    spellOrDrew.topInterp?.isNone

def spellOrGained : Game :=
  mustApply spellOrAsked ⟨0⟩ (.chooseMode 1)

#guard
  (spellOrGained.player ⟨0⟩).life == (afterDraw.player ⟨0⟩).life + (3 : Int) &&
    (spellOrGained.player ⟨0⟩).hand.size == (afterDraw.player ⟨0⟩).hand.size

def spellOrScried : Game :=
  mustApply spellOrAsked ⟨0⟩ (.chooseMode 2)

#guard
  match spellOrScried.pending with
  | .scry p 1 _ => p == ⟨0⟩ && spellOrScried.topInterp?.isNone
  | _ => false

#guard
  let before := (afterDraw.player ⟨0⟩).hand.size
  let g := afterDraw.applyEffect ⟨0⟩
    (Effect.mkSpell .none
      (.chooseModes { modes := #[Effect.draw 1], chooseAtResolution := true })) #[]
  (g.player ⟨0⟩).hand.size == before + 1 && g.pending == .none && g.topInterp?.isNone

#guard uneasyPartings.spellEffect == some Effect.putOnTopOrBottom

/-- Putting counters on `.allTargets` puts the requested kind on each creature target.
+1/+1 still uses the counter triggers. -/
def countersOnTargets (kind : CounterKind) (n : Nat) : Game :=
  let g := addPermanent (addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩) rumblingBaloth ⟨0⟩ ⟨0⟩
  let bears := namedPermanent g "Grizzly Bears"
  let baloth := namedPermanent g "Rumbling Baloth"
  g.applyEffect ⟨0⟩
    { targets := TargetSpec.creature.asUpTo 2
      body := Instruction.putCounters .allTargets kind (.const (Int.ofNat n)) }
    #[Target.permanent bears.id, Target.permanent baloth.id]

#guard
  let g := countersOnTargets .stun 2
  (namedPermanent g "Grizzly Bears").status.stun == 2 &&
    (namedPermanent g "Rumbling Baloth").status.stun == 2 &&
    (namedPermanent g "Grizzly Bears").status.plusOnePlusOne == 0 &&
    !g.gotPlusOneThisTurn (namedPermanent g "Grizzly Bears").id

#guard
  let g := countersOnTargets .flying 1
  (namedPermanent g "Grizzly Bears").status.counters.count .flying == 1 &&
    (namedPermanent g "Rumbling Baloth").status.counters.count .flying == 1

#guard
  let g := countersOnTargets .firstStrike 1
  (namedPermanent g "Grizzly Bears").status.counters.count .firstStrike == 1

#guard
  let g := countersOnTargets .shield 3
  (namedPermanent g "Grizzly Bears").status.shield == 3 &&
    (namedPermanent g "Rumbling Baloth").status.shield == 3

def plusOneCreatureAndLife : Game :=
  let g := addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩
  let bears := namedPermanent g "Grizzly Bears"
  g.applyEffect ⟨0⟩ (Effect.plusOneUpToOneAndPlayerGainsLife 2)
    #[Target.permanent bears.id, Target.player ⟨0⟩]

#guard
  (namedPermanent plusOneCreatureAndLife "Grizzly Bears").status.plusOnePlusOne == 1 &&
    plusOneCreatureAndLife.gotPlusOneThisTurn (namedPermanent plusOneCreatureAndLife "Grizzly Bears").id &&
    plusOneCreatureAndLife.loggedLifeGained ⟨0⟩ == 2

#guard
  let g := addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩
  let g := g.applyEffect ⟨0⟩
    (Effect.plusOneUpToOneAndPlayerGainsLife 1 .minusOneMinusOne)
    #[Target.player ⟨0⟩]
  (namedPermanent g "Grizzly Bears").status.minusOneMinusOne == 0 &&
    g.loggedLifeGained ⟨0⟩ == 1

/-- `.target 0` puts counters only on the first slot (creature you control).
A later opposing creature is left alone. +1/+1 still uses the counter triggers. -/
def countersOnFirstYouControl : Game :=
  let g := addPermanent (addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩) rumblingBaloth ⟨1⟩ ⟨1⟩
  let bears := namedPermanent g "Grizzly Bears"
  let baloth := namedPermanent g "Rumbling Baloth"
  g.applyEffect ⟨0⟩
    (Effect.mkSpell .creatureYouControlThenOppCreature
      (Instruction.putCounters (.target 0) .plusOnePlusOne (.const 2)))
    #[Target.permanent bears.id, Target.permanent baloth.id]

#guard
  (namedPermanent countersOnFirstYouControl "Grizzly Bears").status.plusOnePlusOne == 2 &&
    countersOnFirstYouControl.gotPlusOneThisTurn (namedPermanent countersOnFirstYouControl "Grizzly Bears").id &&
    (namedPermanent countersOnFirstYouControl "Rumbling Baloth").status.plusOnePlusOne == 0

#guard
  let g := addPermanent (addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩) rumblingBaloth ⟨1⟩ ⟨1⟩
  let bears := namedPermanent g "Grizzly Bears"
  let baloth := namedPermanent g "Rumbling Baloth"
  let g := g.applyEffect ⟨0⟩
    (Effect.mkSpell .creatureYouControlThenOppCreature
      (Instruction.putCounters (.target 0) .stun (.const 2)))
    #[Target.permanent bears.id, Target.permanent baloth.id]
  (namedPermanent g "Grizzly Bears").status.stun == 2 &&
    (namedPermanent g "Rumbling Baloth").status.stun == 0

/- A first target you do not control is illegal for `.creatureYouControl`. -/
#guard
  let g := addPermanent afterDraw grizzlyBears ⟨1⟩ ⟨1⟩
  let bears := namedPermanent g "Grizzly Bears"
  let g := g.applyEffect ⟨0⟩
    (Effect.mkSpell .creatureYouControl
      (Instruction.putCounters (.target 0) .stun (.const 1)))
    #[Target.permanent bears.id]
  (namedPermanent g "Grizzly Bears").status.stun == 0

/-- Plus-one-then-fight puts the counters, then the two creatures fight.
Counters still land when the opposing creature is already gone. -/
def plusOneThenFightResolved : Game :=
  let g := addPermanent (addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩) rumblingBaloth ⟨1⟩ ⟨1⟩
  let bears := namedPermanent g "Grizzly Bears"
  let baloth := namedPermanent g "Rumbling Baloth"
  g.applyEffect ⟨0⟩ (Effect.plusOneThenFight 2)
    #[Target.permanent bears.id, Target.permanent baloth.id]

#guard
  (namedPermanent plusOneThenFightResolved "Grizzly Bears").status.plusOnePlusOne == 2 &&
    (namedPermanent plusOneThenFightResolved "Grizzly Bears").status.damage == 4 &&
    (namedPermanent plusOneThenFightResolved "Rumbling Baloth").status.damage == 4 &&
    (namedPermanent plusOneThenFightResolved "Rumbling Baloth").status.plusOnePlusOne == 0

#guard
  let g := addPermanent (addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩) rumblingBaloth ⟨1⟩ ⟨1⟩
  let bears := namedPermanent g "Grizzly Bears"
  let baloth := namedPermanent g "Rumbling Baloth"
  let (g, _) := g.move baloth.id (.graveyard ⟨1⟩) none
  let g := g.applyEffect ⟨0⟩ (Effect.plusOneThenFight 2)
    #[Target.permanent bears.id, Target.permanent baloth.id]
  (namedPermanent g "Grizzly Bears").status.plusOnePlusOne == 2 &&
    (namedPermanent g "Grizzly Bears").status.damage == 0

/- Hexproof on the opposing creature makes that fight target illegal.
The counters still land. The same check is `Effect.fight`. -/
#guard
  let g := addPermanent (addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩) rumblingBaloth ⟨1⟩ ⟨1⟩
  let bears := namedPermanent g "Grizzly Bears"
  let baloth := namedPermanent g "Rumbling Baloth"
  let g := g.createEffect (.keywordsUntilEot baloth.id #[Keyword.hexproof])
  let fought := g.applyEffect ⟨0⟩ (Effect.plusOneThenFight 2)
    #[Target.permanent bears.id, Target.permanent baloth.id]
  let alone := g.applyEffect ⟨0⟩ Effect.fight
    #[Target.permanent bears.id, Target.permanent baloth.id]
  (namedPermanent fought "Grizzly Bears").status.plusOnePlusOne == 2 &&
    (namedPermanent fought "Grizzly Bears").status.damage == 0 &&
    (namedPermanent fought "Rumbling Baloth").status.damage == 0 &&
    (namedPermanent alone "Grizzly Bears").status.damage == 0 &&
    (namedPermanent alone "Rumbling Baloth").status.damage == 0

/-- From hand, only the targeted creature gets a counter. From a graveyard,
each other creature you control gets one too, and the target is not counted twice.
An opponent's creature is left alone. -/
def momentBoard : Game :=
  let g := addPermanent (addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩
  addPermanent g rumblingBaloth ⟨1⟩ ⟨1⟩

def momentFromHand : Game :=
  let bears := namedPermanent momentBoard "Grizzly Bears"
  momentBoard.applyEffect ⟨0⟩ Effect.plusOneThenEachOtherIfFromGy
    #[Target.permanent bears.id] (castFromGraveyard := false)

def momentFromGraveyard : Game :=
  let bears := namedPermanent momentBoard "Grizzly Bears"
  momentBoard.applyEffect ⟨0⟩ Effect.plusOneThenEachOtherIfFromGy
    #[Target.permanent bears.id] (castFromGraveyard := true)

#guard
  (namedPermanent momentFromHand "Grizzly Bears").status.plusOnePlusOne == 1 &&
    (namedPermanent momentFromHand "Hill Giant").status.plusOnePlusOne == 0 &&
    (namedPermanent momentFromHand "Rumbling Baloth").status.plusOnePlusOne == 0

#guard
  (namedPermanent momentFromGraveyard "Grizzly Bears").status.plusOnePlusOne == 1 &&
    (namedPermanent momentFromGraveyard "Hill Giant").status.plusOnePlusOne == 1 &&
    (namedPermanent momentFromGraveyard "Rumbling Baloth").status.plusOnePlusOne == 0 &&
    momentFromGraveyard.gotPlusOneThisTurn (namedPermanent momentFromGraveyard "Grizzly Bears").id &&
    momentFromGraveyard.gotPlusOneThisTurn (namedPermanent momentFromGraveyard "Hill Giant").id

/- An illegal target resolves none of the sequence, including the graveyard follow-up. -/
#guard
  let g := momentBoard
  let bears := namedPermanent g "Grizzly Bears"
  let (g, moved) := g.move bears.id (.graveyard ⟨0⟩) none
  let g := g.applyEffect ⟨0⟩ Effect.plusOneThenEachOtherIfFromGy
    #[Target.permanent bears.id] (castFromGraveyard := true)
  (namedPermanent g "Hill Giant").status.plusOnePlusOne == 0 &&
    (g.object! moved).status.plusOnePlusOne == 0

/-- `.loseLife` sends the loss to the named recipient. The controller is
untouched when an opponent, a targeted player, or a permanent's controller
loses the life. -/
def opponentsLoseTwo : Game :=
  afterDraw.applyEffect ⟨0⟩ (Effect.eachOpponentLosesLife 2) #[]

#guard
  (opponentsLoseTwo.player ⟨0⟩).life == (afterDraw.player ⟨0⟩).life &&
    (opponentsLoseTwo.player ⟨1⟩).life == (afterDraw.player ⟨1⟩).life - 2

def targetPlayerLosesThree : Game :=
  afterDraw.applyEffect ⟨0⟩
    (Effect.mkSpell .player (Instruction.loseLifeFixed 3 (.target 0)))
    #[Target.player ⟨1⟩]

#guard
  (targetPlayerLosesThree.player ⟨0⟩).life == (afterDraw.player ⟨0⟩).life &&
    (targetPlayerLosesThree.player ⟨1⟩).life == (afterDraw.player ⟨1⟩).life - 3

def controllerOfBearLosesTwo : Game :=
  let g := addPermanent afterDraw grizzlyBears ⟨1⟩ ⟨1⟩
  let bears := namedPermanent g "Grizzly Bears"
  g.applyEffect ⟨0⟩ (Effect.destroyTargetCreatureControllerLosesLife 2)
    #[Target.permanent bears.id]

#guard
  (controllerOfBearLosesTwo.player ⟨0⟩).life == (afterDraw.player ⟨0⟩).life &&
    (controllerOfBearLosesTwo.player ⟨1⟩).life == (afterDraw.player ⟨1⟩).life - 2 &&
    !controllerOfBearLosesTwo.battlefield.any (fun o => o.name == "Grizzly Bears")

/-- `.millThenPut` puts the named slice of the milled cards into hand.
`oneOf` asks for one instant or sorcery, `upTo` may take lands, and `allOf`
moves every instant or sorcery without a choice. -/
def millLibrary : Game :=
  emptyHand (emptyLibrary afterDraw ⟨0⟩) ⟨0⟩

def millOneInstantOrSorcery : Game :=
  let g := addToLibraryTop (addToLibraryTop millLibrary mountain ⟨0⟩) lightningBolt ⟨0⟩
  (addToLibraryTop g shock ⟨0⟩).applyEffect ⟨0⟩ (Effect.millThenPutInstantOrSorcery 3) #[]

#guard
  match millOneInstantOrSorcery.pending with
  | .resolutionChoice ⟨0⟩ (.chooseObjects { candidates := ids, policy := .range 1 1 .., action := .toHand, .. }) => ids.size == 2
  | _ => false

def millUpToTwoLands : Game :=
  let g := addToLibraryTop (addToLibraryTop millLibrary shock ⟨0⟩) forest ⟨0⟩
  (addToLibraryTop g mountain ⟨0⟩).applyEffect ⟨0⟩ (Effect.millThenPutLands 3 2) #[]

#guard
  match millUpToTwoLands.pending with
  | .resolutionChoice ⟨0⟩ (.chooseObjects { candidates := ids, policy := .range 0 2 .., action := .toHand, .. }) => ids.size == 2
  | _ => false

def millAllInstants : Game :=
  (addToLibraryTop (addToLibraryTop millLibrary mountain ⟨0⟩) lightningBolt ⟨0⟩).applyEffect
    ⟨0⟩ (Effect.millThenPutAllInstantsOrSorceries 2) #[]

#guard
  let hand := (millAllInstants.player ⟨0⟩).hand
  let gy := (millAllInstants.player ⟨0⟩).graveyard
  hand.any (fun id => (millAllInstants.object! id).name == "Lightning Bolt") &&
    gy.any (fun id => (millAllInstants.object! id).name == "Mountain") &&
    !hand.any (fun id => (millAllInstants.object! id).name == "Mountain")

/-- `.spellsCostLessThisTurn` records the named characteristic. A card-type
discount does not also discount a supertype, and the reverse. -/
def artifactsCostOneLess : Game :=
  afterDraw.applyEffect ⟨0⟩ (Effect.artifactSpellsCostLessThisTurn 1) #[]

#guard
  artifactsCostOneLess.typeSpellCostLessThisTurn ⟨0⟩ == #[(.artifact, 1)] &&
    (artifactsCostOneLess.supertypeSpellCostLessThisTurn ⟨0⟩).isEmpty &&
    (artifactsCostOneLess.typeSpellCostLessThisTurn ⟨1⟩).isEmpty

def legendariesCostTwoLess : Game :=
  afterDraw.applyEffect ⟨0⟩ (Effect.supertypeSpellsCostLessThisTurn 2) #[]

#guard
  legendariesCostTwoLess.supertypeSpellCostLessThisTurn ⟨0⟩ ==
      #[(.legendary, 2)] &&
    (legendariesCostTwoLess.typeSpellCostLessThisTurn ⟨0⟩).isEmpty &&
    (legendariesCostTwoLess.supertypeSpellCostLessThisTurn ⟨1⟩).isEmpty

/-- `.dealDamageToEachCreature` damages the named set. The controller's Bear
is spared when only opposing creatures are damaged, and the Goblin is spared
when the damage skips that subtype. -/
def bearAndGoblin : Game :=
  addPermanent (addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩) ragingGoblin ⟨1⟩ ⟨1⟩

def oppCreaturesTakeTwo : Game :=
  bearAndGoblin.applyEffect ⟨0⟩ (Effect.dealDamageToEachOppCreature 2) #[]

#guard
  (namedPermanent oppCreaturesTakeTwo "Grizzly Bears").status.damage == 0 &&
    (namedPermanent oppCreaturesTakeTwo "Raging Goblin").status.damage == 2

def eachCreatureTakesOne : Game :=
  bearAndGoblin.applyEffect ⟨0⟩ (Effect.dealDamageToEachCreature 1) #[]

#guard
  (namedPermanent eachCreatureTakesOne "Grizzly Bears").status.damage == 1 &&
    (namedPermanent eachCreatureTakesOne "Raging Goblin").status.damage == 1

def nonGoblinsTakeThree : Game :=
  bearAndGoblin.applyEffect ⟨0⟩
    (Effect.mkSpell .none
      (.damage (.deal .this (.objects (.inZones .battlefield (.all #[.hasType .creature, .not (.hasSubtype (.literal .goblin))]))) (.const 3) {}))) #[]

#guard
  (namedPermanent nonGoblinsTakeThree "Grizzly Bears").status.damage == 3 &&
    (namedPermanent nonGoblinsTakeThree "Raging Goblin").status.damage == 0

/-- `.draw` sends the cards to the named recipient. The controller's hand is
untouched when the targeted player draws. -/
def targetPlayerDrawsTwo : Game :=
  afterDraw.applyEffect ⟨0⟩ (Effect.targetPlayerDraw 2) #[Target.player ⟨1⟩]

#guard
  (targetPlayerDrawsTwo.player ⟨0⟩).hand.size == (afterDraw.player ⟨0⟩).hand.size &&
    (targetPlayerDrawsTwo.player ⟨1⟩).hand.size == (afterDraw.player ⟨1⟩).hand.size + 2

/-- A token put into a graveyard ceases to exist, and that graveyard keeps
neither the token nor its id (CR 111.7 / 704.5d). A card already there stays. -/
def tokenInGraveyardCeases : Game :=
  let g := addToGraveyard afterDraw lightningBolt ⟨0⟩
  let (g, tok) := g.createToken ⟨0⟩ Game.humanSoldierToken
  let (g, _) := g.move tok.id (.graveyard ⟨0⟩) none
  g.checkSBA

#guard
  let before :=
    let g := addToGraveyard afterDraw lightningBolt ⟨0⟩
    let (g, tok) := g.createToken ⟨0⟩ Game.humanSoldierToken
    g.move tok.id (.graveyard ⟨0⟩) none
  let (_, movedId) := before
  let g := before.1
  (g.findObject? movedId).any (·.printed.isToken) &&
    (g.player ⟨0⟩).graveyard.contains movedId &&
    (g.player ⟨0⟩).graveyard.size == 2
#guard
  let g := tokenInGraveyardCeases
  let gy := (g.player ⟨0⟩).graveyard
  gy.size == 1 &&
    (g.object! gy[0]!).name == "Lightning Bolt" &&
    !gy.any (fun id => (g.findObject? id).isNone) &&
    !g.objects.any (·.printed.isToken) &&
    g.log.any (fun s => mentions s "ceases to exist")

/-- A token returned to hand ceases there, and the hand keeps no leftover id
(CR 704.5d). -/
def tokenInHandCeases : Game :=
  let (g, tok) := afterDraw.createToken ⟨0⟩ Game.humanSoldierToken
  let (g, _) := g.move tok.id (.hand ⟨0⟩) none
  g.checkSBA

#guard
  let g := tokenInHandCeases
  (g.player ⟨0⟩).hand.size == (afterDraw.player ⟨0⟩).hand.size &&
    (g.player ⟨0⟩).hand.all (fun id => (g.findObject? id).isSome) &&
    !g.objects.any (·.printed.isToken)

/-- `.createTokens` gives the tokens to the named recipient. The controller
gets none when the targeted player creates them. -/
def targetPlayerCreatesLeviathan : Game :=
  afterDraw.applyEffect ⟨0⟩
    (Effect.targetPlayerCreatesTokens .leviathan65hexproof 1)
    #[Target.player ⟨1⟩]

#guard
  let leviathans :=
    targetPlayerCreatesLeviathan.battlefield.filter (fun o => o.name == "Leviathan")
  leviathans.size == 1 &&
    targetPlayerCreatesLeviathan.controlledBy (leviathans[0]!) ⟨1⟩ &&
    !targetPlayerCreatesLeviathan.controlledBy (leviathans[0]!) ⟨0⟩

/- CR 111.2 / 603.6a / 701.7a: when player 0 creates a creature token that enters
under player 1's control, `TriggerPattern.createTokens .you (.hasType .creature)` matches player 0 while
`TriggerPattern.creatureYouControlEnters` matches player 1. -/
#guard
  let creatorWatcher : CardDef := {
    name := "Creator Watcher", types := #[.enchantment]
    triggeredAbilities := #[TriggeredAbility.ofPattern (.createTokens .you (.hasType .creature))
      (Instruction.drawFixed 1)
      (grouping := .oncePerBatch)]
  }
  let enterWatcher : CardDef := {
    name := "Enter Watcher", types := #[.enchantment]
    triggeredAbilities := #[TriggeredAbility.mkTrigger .creatureYouControlEnters (Effect.triggerGainLife 1)]
  }
  let g0 :=
    addPermanent
      (addPermanent
        (addPermanent
          (addPermanent afterDraw creatorWatcher ⟨0⟩ ⟨0⟩)
          creatorWatcher ⟨1⟩ ⟨1⟩)
        enterWatcher ⟨0⟩ ⟨0⟩)
      enterWatcher ⟨1⟩ ⟨1⟩
  let tokDef := Game.humanSoldierToken
  let tokSnap : EventObject := {
    id := some ⟨g0.nextObjectId⟩
    name := tokDef.name
    owner := ⟨1⟩
    controller := some ⟨1⟩
    zone := .battlefield
    types := tokDef.types
    subtypes := #[.human, .soldier]
    power := tokDef.powerValue
    toughness := tokDef.toughnessValue
    token := true
    printed := some tokDef
  }
  let g1 := g0.record (GameEvent.created g0.turnNumber ⟨0⟩ tokSnap
    (cause := .oneShotEffect (some ⟨999⟩) none (some ⟨0⟩)))
  g1.waitingTriggers.size == 2 &&
    g1.waitingTriggers.any (fun wt => wt.controller == ⟨0⟩ && wt.source.name == "Creator Watcher") &&
    g1.waitingTriggers.any (fun wt => wt.controller == ⟨1⟩ && wt.source.name == "Enter Watcher")

end Mtg.Engine.Tests
end

/-! ## Consolidated from `Fight.lean` -/

section
/-!
# Fight spells, landfall pumps, and APNAP dies triggers.
-/

namespace Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

/- Fire of Orthanc (CR 701.8 / 509.1b / 611.2a). -/

/-- Fire of Orthanc in hand, an opposing Forest, enough mana. -/
def fireOfOrthancSetup : Game :=
  let g := addPermanent afterDraw forest ⟨1⟩ ⟨1⟩
  withRedMana (addToHand g fireOfOrthanc ⟨0⟩) ⟨0⟩ 4

#guard fireOfOrthanc.isSorcery
#guard fireOfOrthanc.requiresTarget
#guard fireOfOrthanc.spellEffect == some (Effect.destroyArtifactOrLandNonflyersCantBlock)
#guard fireOfOrthancSetup.canCast ⟨0⟩ (handCardNamed fireOfOrthancSetup ⟨0⟩ "Fire of Orthanc")
#guard fireOfOrthancSetup.asSorcery? ⟨0⟩
#guard
  (fireOfOrthancSetup.legalTargets ⟨0⟩ (Effect.destroyArtifactOrLandNonflyersCantBlock)).contains
    (Target.permanent (namedPermanent fireOfOrthancSetup "Forest").id)

-- Cannot cast with no artifact or land.
#guard
  let g := withRedMana (addToHand afterDraw fireOfOrthanc ⟨0⟩) ⟨0⟩ 4
  !g.canCast ⟨0⟩ (handCardNamed g ⟨0⟩ "Fire of Orthanc")
#guard
  let g := addPermanent afterDraw grizzlyBears ⟨1⟩ ⟨1⟩
  let g := withRedMana (addToHand g fireOfOrthanc ⟨0⟩) ⟨0⟩ 4
  !g.canCast ⟨0⟩ (handCardNamed g ⟨0⟩ "Fire of Orthanc")
#guard
  let g := withRedMana (addToHand afterDraw fireOfOrthanc ⟨0⟩) ⟨0⟩ 4
  match g.apply ⟨0⟩ (.cast (handCardNamed g ⟨0⟩ "Fire of Orthanc").id) with
  | .error msg => mentions msg "requires a target"
  | .ok _ => false

-- An opposing artifact is a legal target; a non-artifact creature is not.
#guard
  let g := addPermanent afterDraw wayfarersBauble ⟨1⟩ ⟨1⟩
  let g := addPermanent g grizzlyBears ⟨1⟩ ⟨1⟩
  let g := withRedMana (addToHand g fireOfOrthanc ⟨0⟩) ⟨0⟩ 4
  (g.legalTargets ⟨0⟩ (Effect.destroyArtifactOrLandNonflyersCantBlock)).contains
    (Target.permanent (namedPermanent g "Wayfarer's Bauble").id) &&
    !(g.legalTargets ⟨0⟩ (Effect.destroyArtifactOrLandNonflyersCantBlock)).contains
      (Target.permanent (namedPermanent g "Grizzly Bears").id)

-- Own lands are legal; hexproof on an opponent's land is not (CR 702.11b).
#guard
  let g := addPermanent afterDraw mountain ⟨0⟩ ⟨0⟩
  let g := withRedMana (addToHand g fireOfOrthanc ⟨0⟩) ⟨0⟩ 4
  g.canCast ⟨0⟩ (handCardNamed g ⟨0⟩ "Fire of Orthanc") &&
    (g.legalTargets ⟨0⟩ (Effect.destroyArtifactOrLandNonflyersCantBlock)).contains
      (Target.permanent (namedPermanent g "Mountain").id)
#guard
  let g := addPermanent afterDraw forest ⟨1⟩ ⟨1⟩
  let forest := namedPermanent g "Forest"
  let g := g.createEffect (.keywordsUntilEot forest.id #[Keyword.hexproof])
  let g := withRedMana (addToHand g fireOfOrthanc ⟨0⟩) ⟨0⟩ 4
  !g.canCast ⟨0⟩ (handCardNamed g ⟨0⟩ "Fire of Orthanc")

def proposedFireOfOrthanc : Game :=
  mustApply fireOfOrthancSetup ⟨0⟩
    (.cast (handCardNamed fireOfOrthancSetup ⟨0⟩ "Fire of Orthanc").id)

#guard proposedFireOfOrthanc.pending == .chooseTargets ⟨0⟩
#guard proposedFireOfOrthanc.log.any (fun s => mentions s "begins casting Fire of Orthanc")
#guard proposedFireOfOrthanc.log.any (fun s => mentions s "must choose a target (CR 601.2c)")

-- Cannot target a player or a creature that is not an artifact.
#guard
  match proposedFireOfOrthanc.apply ⟨0⟩ (.target (Target.player ⟨1⟩)) with
  | .error msg => mentions msg "Illegal target"
  | .ok _ => false

def targetedFireOfOrthanc : Game :=
  mustApply proposedFireOfOrthanc ⟨0⟩
    (.target (Target.permanent (namedPermanent proposedFireOfOrthanc "Forest").id))

#guard targetedFireOfOrthanc.pending == .activateManaAbilities ⟨0⟩
#guard targetedFireOfOrthanc.stack.back!.targets ==
  #[Target.permanent (namedPermanent targetedFireOfOrthanc "Forest").id]

#guard
  match Agent.choose proposedFireOfOrthanc ⟨0⟩ with
  | some (.target (Target.permanent tid)) =>
    (proposedFireOfOrthanc.object! tid).name == "Forest"
  | _ => false

-- Prefer an opposing land over your own (CR 601.2c heuristic).
#guard
  let g := addPermanent fireOfOrthancSetup mountain ⟨0⟩ ⟨0⟩
  let g := mustApply g ⟨0⟩ (.cast (handCardNamed g ⟨0⟩ "Fire of Orthanc").id)
  match Agent.choose g ⟨0⟩ with
  | some (.target (Target.permanent tid)) =>
    (g.object! tid).name == "Forest"
  | _ => false

def paidFireOfOrthanc : Game := mustApply targetedFireOfOrthanc ⟨0⟩ .pay

#guard paidFireOfOrthanc.hasPriority ⟨0⟩
#guard paidFireOfOrthanc.stack.size == 1
#guard paidFireOfOrthanc.log.any (fun s => mentions s "casts Fire of Orthanc")

def resolvedFireOfOrthanc : Game := passBoth paidFireOfOrthanc

#guard resolvedFireOfOrthanc.stack.isEmpty
#guard !(resolvedFireOfOrthanc.battlefield.any (fun o => o.name == "Forest"))
#guard resolvedFireOfOrthanc.objects.any (fun o =>
  o.name == "Forest" && o.zone == .graveyard ⟨1⟩)
#guard resolvedFireOfOrthanc.log.any (fun s => mentions s "Forest is destroyed")
#guard resolvedFireOfOrthanc.log.any (fun s =>
  mentions s "Creatures without flying can't block this turn")
#guard resolvedFireOfOrthanc.creaturesWithoutFlyingCantBlock
#guard (resolvedFireOfOrthanc.player ⟨0⟩).graveyard.any (fun id =>
  (resolvedFireOfOrthanc.object! id).name == "Fire of Orthanc")

-- Destroying an artifact also sets the can't-block effect.
#guard
  let g := addPermanent afterDraw wayfarersBauble ⟨1⟩ ⟨1⟩
  let g := g.applyEffect ⟨0⟩ (Effect.destroyArtifactOrLandNonflyersCantBlock)
    #[Target.permanent (namedPermanent g "Wayfarer's Bauble").id]
  !(g.battlefield.any (fun o => o.name == "Wayfarer's Bauble")) &&
    g.creaturesWithoutFlyingCantBlock &&
    g.log.any (fun s => mentions s "Wayfarer's Bauble is destroyed")

-- If the target leaves before resolution, neither effect happens (CR 608.2b).
def fireOfOrthancTargetGone : Game :=
  let id := (namedPermanent paidFireOfOrthanc "Forest").id
  let (g, _) := paidFireOfOrthanc.move id (.graveyard ⟨1⟩) none
  passBoth g

#guard fireOfOrthancTargetGone.log.any (fun s => mentions s "no longer in play")
#guard !fireOfOrthancTargetGone.creaturesWithoutFlyingCantBlock

/-- Chandra's Gray Ogre attacks after Fire of Orthanc; Nissa's Grizzly Bears
cannot block. -/
def fireOfOrthancReadyToBlock : Game :=
  let g := addPermanent started grayOgre ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨1⟩ ⟨1⟩
  let g := addPermanent g forest ⟨1⟩ ⟨1⟩
  let g := g.applyEffect ⟨0⟩ (Effect.destroyArtifactOrLandNonflyersCantBlock)
    #[Target.permanent (namedPermanent g "Forest").id]
  let g := passBoth (skipTo g .beginningOfCombat 80)
  let g := mustApply g ⟨0⟩ (.declareAttackers #[(namedPermanent g "Gray Ogre").id])
  passBoth g

#guard fireOfOrthancReadyToBlock.pending == .declareBlockers
#guard fireOfOrthancReadyToBlock.creaturesWithoutFlyingCantBlock
#guard
  let g := fireOfOrthancReadyToBlock
  !g.canBlock (namedPermanent g "Grizzly Bears") (namedPermanent g "Gray Ogre")
#guard
  match fireOfOrthancReadyToBlock.apply ⟨1⟩ (.declareBlockers #[(
    (namedPermanent fireOfOrthancReadyToBlock "Grizzly Bears").id,
    (namedPermanent fireOfOrthancReadyToBlock "Gray Ogre").id)]) with
  | .error msg => mentions msg "cannot block"
  | .ok _ => false

/-- A flying creature can still block after Fire of Orthanc. -/
def fireOfOrthancFlyerReadyToBlock : Game :=
  let g := addPermanent started grayOgre ⟨0⟩ ⟨0⟩
  let g := addPermanent g velvetwingButterflies ⟨1⟩ ⟨1⟩
  let g := addPermanent g forest ⟨1⟩ ⟨1⟩
  let g := g.applyEffect ⟨0⟩ (Effect.destroyArtifactOrLandNonflyersCantBlock)
    #[Target.permanent (namedPermanent g "Forest").id]
  let g := passBoth (skipTo g .beginningOfCombat 80)
  let g := mustApply g ⟨0⟩ (.declareAttackers #[(namedPermanent g "Gray Ogre").id])
  passBoth g

#guard
  let g := fireOfOrthancFlyerReadyToBlock
  g.canBlock (namedPermanent g "Velvetwing Butterflies") (namedPermanent g "Gray Ogre")

def fireOfOrthancFlyerBlocks : Game :=
  let g := fireOfOrthancFlyerReadyToBlock
  mustApply g ⟨1⟩ (.declareBlockers #[(
    (namedPermanent g "Velvetwing Butterflies").id,
    (namedPermanent g "Gray Ogre").id)])

#guard (namedPermanent fireOfOrthancFlyerBlocks "Velvetwing Butterflies").status.blocking ==
  #[(namedPermanent fireOfOrthancFlyerBlocks "Gray Ogre").id]
#guard (namedPermanent fireOfOrthancFlyerBlocks "Gray Ogre").status.blocked

/-- The can't-block effect wears off in cleanup (CR 514.2). -/
def afterFireOfOrthancCleanup : Game :=
  passBoth (skipTo resolvedFireOfOrthanc .end 80)

#guard afterFireOfOrthancCleanup.turnNumber == 2
#guard !afterFireOfOrthancCleanup.creaturesWithoutFlyingCantBlock

/-- The agent casts Fire of Orthanc when that is the playable spell. -/
def agentFireOfOrthancOnly : Game :=
  let g := addPermanent afterDraw forest ⟨1⟩ ⟨1⟩
  let g := clearHandPlayedLand g ⟨0⟩
  withRedMana (addToHand g fireOfOrthanc ⟨0⟩) ⟨0⟩ 4

#guard
  match Agent.choose agentFireOfOrthancOnly ⟨0⟩ with
  | some (.cast id) => (agentFireOfOrthancOnly.object! id).name == "Fire of Orthanc"
  | _ => false

/- Quarrel: target creature you control deals damage equal to its power to
target creature an opponent controls (CR 601.2c / 608.2b / 120.3a). -/

/-- Propose a two-target spell (CR 601.2a / 601.2c). -/
def proposeTwoTargeted (g : Game) (p : PlayerId) (id : ObjectId) (t1 t2 : Target) : Game :=
  mustApply (proposeTargeted g p id t1) p (.target t2)

/-- Quarrel in hand, Llanowar Elves you control, Grizzly Bears opposing. -/
def quarrelSetup : Game :=
  let g := addPermanent afterDraw llanowarElves ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨1⟩ ⟨1⟩
  withGreenMana (addToHand g quarrel ⟨0⟩) ⟨0⟩ 2

#guard quarrel.isInstant
#guard quarrel.requiresTarget
#guard Effect.creatureYouControlDealsPowerToOppCreature.targetCount == 2
#guard quarrelSetup.canCast ⟨0⟩ (handCardNamed quarrelSetup ⟨0⟩ "Quarrel")
#guard quarrelSetup.asSorcery? ⟨0⟩
#guard (quarrelSetup.legalTargets ⟨0⟩ (Effect.creatureYouControlDealsPowerToOppCreature)).size == 2

-- Cannot cast with no creature you control.
#guard
  let g := addPermanent afterDraw grizzlyBears ⟨1⟩ ⟨1⟩
  let g := withGreenMana (addToHand g quarrel ⟨0⟩) ⟨0⟩ 2
  !g.canCast ⟨0⟩ (handCardNamed g ⟨0⟩ "Quarrel")
#guard
  let g := addPermanent afterDraw grizzlyBears ⟨1⟩ ⟨1⟩
  let g := withGreenMana (addToHand g quarrel ⟨0⟩) ⟨0⟩ 2
  match g.apply ⟨0⟩ (.cast (handCardNamed g ⟨0⟩ "Quarrel").id) with
  | .error msg => mentions msg "requires a target"
  | .ok _ => false

-- Cannot cast with no opposing creature.
#guard
  let g := addPermanent afterDraw llanowarElves ⟨0⟩ ⟨0⟩
  let g := withGreenMana (addToHand g quarrel ⟨0⟩) ⟨0⟩ 2
  !g.canCast ⟨0⟩ (handCardNamed g ⟨0⟩ "Quarrel")

-- Hexproof makes an opposing creature an illegal dest (CR 702.11b).
#guard
  let g := addPermanent afterDraw llanowarElves ⟨0⟩ ⟨0⟩
  let g := addPermanent g hexproofFlyer ⟨1⟩ ⟨1⟩
  let g := withGreenMana (addToHand g quarrel ⟨0⟩) ⟨0⟩ 2
  !g.canCast ⟨0⟩ (handCardNamed g ⟨0⟩ "Quarrel")

def proposedQuarrel : Game :=
  mustApply quarrelSetup ⟨0⟩ (.cast (handCardNamed quarrelSetup ⟨0⟩ "Quarrel").id)

#guard proposedQuarrel.pending == .chooseTargets ⟨0⟩
#guard proposedQuarrel.stack.back!.targets.isEmpty
#guard proposedQuarrel.log.any (fun s => mentions s "begins casting Quarrel")
#guard proposedQuarrel.log.any (fun s => mentions s "must choose a target (CR 601.2c)")

-- Distinct instances of the word “target” are announced sequentially (CR 601.2c).
#guard
  match proposedQuarrel.announceTargetChoices ⟨0⟩
      #[(Target.permanent (namedPermanent proposedQuarrel "Llanowar Elves").id, none),
        (Target.permanent (namedPermanent proposedQuarrel "Grizzly Bears").id, none)] with
  | .error msg => mentions msg "separately"
  | .ok _ => false

-- First target must be a creature you control, not a player or an opponent's creature.
#guard
  match proposedQuarrel.apply ⟨0⟩ (.target (Target.player ⟨1⟩)) with
  | .error msg => mentions msg "Illegal target"
  | .ok _ => false
#guard
  match proposedQuarrel.apply ⟨0⟩
      (.target (Target.permanent (namedPermanent proposedQuarrel "Grizzly Bears").id)) with
  | .error msg => mentions msg "Illegal target"
  | .ok _ => false

-- The heuristic's first target is the creature you control.
#guard
  match Agent.choose proposedQuarrel ⟨0⟩ with
  | some (.target (Target.permanent tid)) =>
    (proposedQuarrel.object! tid).name == "Llanowar Elves"
  | _ => false

def quarrelSourceChosen : Game :=
  mustApply proposedQuarrel ⟨0⟩
    (.target (Target.permanent (namedPermanent proposedQuarrel "Llanowar Elves").id))

#guard quarrelSourceChosen.pending == .chooseTargets ⟨0⟩
#guard quarrelSourceChosen.proposedSpell.isSome
#guard quarrelSourceChosen.stack.back!.targets ==
  #[Target.permanent (namedPermanent quarrelSourceChosen "Llanowar Elves").id]
#guard quarrelSourceChosen.log.any (fun s => mentions s "chooses Llanowar Elves as a target")

-- Second target must be an opposing creature.
#guard
  match quarrelSourceChosen.apply ⟨0⟩ (.target (Target.player ⟨1⟩)) with
  | .error msg => mentions msg "Illegal target"
  | .ok _ => false
#guard
  match quarrelSourceChosen.apply ⟨0⟩
      (.target (Target.permanent (namedPermanent quarrelSourceChosen "Llanowar Elves").id)) with
  | .error msg => mentions msg "Illegal target"
  | .ok _ => false

-- The heuristic's second target is the opposing creature.
#guard
  match Agent.choose quarrelSourceChosen ⟨0⟩ with
  | some (.target (Target.permanent tid)) =>
    (quarrelSourceChosen.object! tid).name == "Grizzly Bears"
  | _ => false

def targetedQuarrel : Game :=
  mustApply quarrelSourceChosen ⟨0⟩
    (.target (Target.permanent (namedPermanent quarrelSourceChosen "Grizzly Bears").id))

#guard targetedQuarrel.pending == .activateManaAbilities ⟨0⟩
#guard targetedQuarrel.stack.back!.targets ==
  #[Target.permanent (namedPermanent targetedQuarrel "Llanowar Elves").id,
    Target.permanent (namedPermanent targetedQuarrel "Grizzly Bears").id]

def paidQuarrel : Game := mustApply targetedQuarrel ⟨0⟩ .pay

#guard paidQuarrel.hasPriority ⟨0⟩
#guard paidQuarrel.log.any (fun s => mentions s "casts Quarrel")

def resolvedQuarrel : Game := passBoth paidQuarrel

#guard resolvedQuarrel.stack.isEmpty
#guard resolvedQuarrel.battlefield.any (fun o => o.name == "Grizzly Bears")
#guard (namedPermanent resolvedQuarrel "Grizzly Bears").status.damage == 1
#guard resolvedQuarrel.log.any (fun s => mentions s "Llanowar Elves deals 1 damage to Grizzly Bears")
#guard resolvedQuarrel.log.any (fun s => mentions s "goes to the graveyard")
#guard (resolvedQuarrel.player ⟨0⟩).graveyard.any (fun id =>
  (resolvedQuarrel.object! id).name == "Quarrel")

/-- A 3-power source deals lethal damage to a 2/2. -/
def quarrelLethalSetup : Game :=
  let g := addPermanent afterDraw hillGiant ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨1⟩ ⟨1⟩
  withGreenMana (addToHand g quarrel ⟨0⟩) ⟨0⟩ 2

def resolvedQuarrelLethal : Game :=
  let g := proposeTwoTargeted quarrelLethalSetup ⟨0⟩
    (handCardNamed quarrelLethalSetup ⟨0⟩ "Quarrel").id
    (Target.permanent (namedPermanent quarrelLethalSetup "Hill Giant").id)
    (Target.permanent (namedPermanent quarrelLethalSetup "Grizzly Bears").id)
  passBoth (mustApply g ⟨0⟩ .pay)

#guard resolvedQuarrelLethal.stack.isEmpty
#guard !(resolvedQuarrelLethal.battlefield.any (fun o => o.name == "Grizzly Bears"))
#guard resolvedQuarrelLethal.log.any (fun s => mentions s "Hill Giant deals 3 damage to Grizzly Bears")
#guard resolvedQuarrelLethal.log.any (fun s => mentions s "Grizzly Bears dies from lethal damage")

/-- Pumping the source after targeting uses the new power (CR 608.2h / 611.3a). -/
def quarrelPumpedSource : Game :=
  let g := addToHand paidQuarrel giantGrowth ⟨0⟩
  let g := withGreenMana g ⟨0⟩ 1
  let g := proposeTargeted g ⟨0⟩ (handCardNamed g ⟨0⟩ "Giant Growth").id
    (Target.permanent (namedPermanent g "Llanowar Elves").id)
  let g := mustApply g ⟨0⟩ .pay
  passBoth (passBoth g)

#guard quarrelPumpedSource.power (namedPermanent quarrelPumpedSource "Llanowar Elves") == 4
#guard !(quarrelPumpedSource.battlefield.any (fun o => o.name == "Grizzly Bears"))
#guard quarrelPumpedSource.log.any (fun s =>
  mentions s "Llanowar Elves deals 4 damage to Grizzly Bears")

/-- If the dest leaves before resolution, no damage is dealt (CR 608.2b). -/
def quarrelDestGone : Game :=
  let dest := namedPermanent paidQuarrel "Grizzly Bears"
  let (g, _) := paidQuarrel.move dest.id (.graveyard dest.owner) none
  passBoth g

#guard quarrelDestGone.log.any (fun s => mentions s "The target is no longer in play")
#guard !quarrelDestGone.log.any (fun s => mentions s "deals")
#guard !(quarrelDestGone.battlefield.any (fun o => o.name == "Grizzly Bears"))

/-- If the source leaves before resolution, no damage is dealt (CR 608.2b). -/
def quarrelSourceGone : Game :=
  let src := namedPermanent paidQuarrel "Llanowar Elves"
  let (g, _) := paidQuarrel.move src.id (.graveyard src.owner) none
  passBoth g

#guard quarrelSourceGone.log.any (fun s => mentions s "The target is no longer in play")
#guard !quarrelSourceGone.log.any (fun s => mentions s "deals")
#guard quarrelSourceGone.battlefield.any (fun o => o.name == "Grizzly Bears")
#guard (namedPermanent quarrelSourceGone "Grizzly Bears").status.damage == 0

/-- Hexproof gained after targeting makes the dest illegal (CR 608.2b / 702.11b). -/
def quarrelDestHexproof : Game :=
  let dest := namedPermanent paidQuarrel "Grizzly Bears"
  let g := paidQuarrel.createEffect (.keywordsUntilEot dest.id #[Keyword.hexproof])
  passBoth g

#guard quarrelDestHexproof.log.any (fun s => mentions s "The target is no longer legal")
#guard !quarrelDestHexproof.log.any (fun s => mentions s "deals")
#guard (namedPermanent quarrelDestHexproof "Grizzly Bears").status.damage == 0

/-- The heuristic casts Quarrel when it is the playable spell. -/
def agentQuarrel : Game :=
  let g := clearHandPlayedLand afterDraw ⟨0⟩
  let g := addPermanent g llanowarElves ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨1⟩ ⟨1⟩
  withGreenMana (addToHand g quarrel ⟨0⟩) ⟨0⟩ 2

#guard
  match Agent.choose agentQuarrel ⟨0⟩ with
  | some (.cast id) => (agentQuarrel.object! id).name == "Quarrel"
  | _ => false

/- Attercop: reach, deathtouch, and landfall +1/+1 until end of turn. -/

#guard KeywordAbility.hasReach attercop.keywords
#guard KeywordAbility.hasDeathtouch attercop.keywords
#guard attercop.triggeredAbilities == #[(.onLandYouControlEntersGets 1 1)]
#guard attercop.power == some (.fixed 2)
#guard attercop.toughness == some (.fixed 1)

/-- A flying attacker can be blocked by Attercop (reach) but not by a Gray Ogre. -/
def flyerVsAttercop : Game :=
  let g := addPermanent started smaugTheGreatCalamity ⟨0⟩ ⟨0⟩
  let g := addPermanent g attercop ⟨1⟩ ⟨1⟩
  let g := addPermanent g grayOgre ⟨1⟩ ⟨1⟩
  let smaug := namedPermanent g "Smaug, the Great Calamity"
  g.markAttacking smaug.id

#guard flyerVsAttercop.canBlock
  (namedPermanent flyerVsAttercop "Attercop")
  (namedPermanent flyerVsAttercop "Smaug, the Great Calamity")
#guard !flyerVsAttercop.canBlock
  (namedPermanent flyerVsAttercop "Gray Ogre")
  (namedPermanent flyerVsAttercop "Smaug, the Great Calamity")

/-- Attercop in play; a Forest in hand. -/
def attercopLandfallSetup : Game :=
  let g := addPermanent afterDraw attercop ⟨0⟩ ⟨0⟩
  addToHand g forest ⟨0⟩

#guard attercopLandfallSetup.canPlayLand ⟨0⟩
#guard attercopLandfallSetup.power (namedPermanent attercopLandfallSetup "Attercop") == 2
#guard attercopLandfallSetup.toughness (namedPermanent attercopLandfallSetup "Attercop") == 1

def attercopLandPlayed : Game :=
  mustApply attercopLandfallSetup ⟨0⟩
    (.playLand (handCardNamed attercopLandfallSetup ⟨0⟩ "Forest").id)

#guard attercopLandPlayed.pending == .none
#guard attercopLandPlayed.hasPriority ⟨0⟩
#guard attercopLandPlayed.stack.size == 1
#guard (attercopLandPlayed.object! attercopLandPlayed.stack.back!.objectId).triggeredAbility ==
  some (.onLandYouControlEntersGets 1 1)
#guard (attercopLandPlayed.object! attercopLandPlayed.stack.back!.objectId).sourceId ==
  some (namedPermanent attercopLandPlayed "Attercop").id
#guard attercopLandPlayed.stack.back!.targets.isEmpty
#guard attercopLandPlayed.log.any (fun s => mentions s "landfall trigger is put on the stack")
#guard attercopLandPlayed.power (namedPermanent attercopLandPlayed "Attercop") == 2

def attercopLandfallResolved : Game := passBoth attercopLandPlayed

#guard attercopLandfallResolved.stack.isEmpty
#guard attercopLandfallResolved.hasPriority ⟨0⟩
#guard (attercopLandfallResolved.pumpOf (namedPermanent attercopLandfallResolved "Attercop")).1 == 1
#guard (attercopLandfallResolved.pumpOf (namedPermanent attercopLandfallResolved "Attercop")).2 == 1
#guard attercopLandfallResolved.power
  (namedPermanent attercopLandfallResolved "Attercop") == 3
#guard attercopLandfallResolved.toughness
  (namedPermanent attercopLandfallResolved "Attercop") == 2
#guard attercopLandfallResolved.log.any (fun s =>
  mentions s "Attercop gets +1/+1 until end of turn")

-- Direct resolution of a landfall pump stacks with an existing pump.
#guard
  let id := (namedPermanent attercopLandfallResolved "Attercop").id
  let g := attercopLandfallResolved.applyTriggeredAbility ⟨0⟩
    (.onLandYouControlEntersGets 1 1) (some id)
  g.power (namedPermanent g "Attercop") == 4 &&
    g.toughness (namedPermanent g "Attercop") == 3

#guard nissaLandVsAttercop.stack.isEmpty
#guard !(nissaLandVsAttercop.log.any (fun s => mentions s "landfall"))
#guard nissaLandVsAttercop.power (namedPermanent nissaLandVsAttercop "Attercop") == 2

/-- If Attercop leaves before the trigger resolves, it is not pumped. -/
def attercopSourceGone : Game :=
  let id := (namedPermanent attercopLandPlayed "Attercop").id
  let (g, _) := attercopLandPlayed.move id (.graveyard ⟨0⟩) none
  passBoth g

#guard attercopSourceGone.log.any (fun s => mentions s "source is no longer in play")
#guard !(attercopSourceGone.battlefield.any (fun o => o.name == "Attercop"))

/-- The +1/+1 wears off in cleanup (CR 514.2). -/
def afterAttercopCleanup : Game := passBoth (skipTo attercopLandfallResolved .end 80)

#guard afterAttercopCleanup.power (namedPermanent afterAttercopCleanup "Attercop") == 2
#guard afterAttercopCleanup.toughness (namedPermanent afterAttercopCleanup "Attercop") == 1
#guard (afterAttercopCleanup.pumpOf (namedPermanent afterAttercopCleanup "Attercop")).1 == 0
#guard (afterAttercopCleanup.pumpOf (namedPermanent afterAttercopCleanup "Attercop")).2 == 0

/-- Two Attercops both trigger from one land; the controller chooses order
(CR 603.3b). -/
def twoAttercopsLandPending : Game :=
  let g := addPermanent afterDraw attercop ⟨0⟩ ⟨0⟩
  let g := addPermanent g attercop ⟨0⟩ ⟨0⟩
  let g := addToHand g forest ⟨0⟩
  mustApply g ⟨0⟩ (.playLand (handCardNamed g ⟨0⟩ "Forest").id)

#guard twoAttercopsLandPending.pending == .chooseTriggerToStack ⟨0⟩
#guard twoAttercopsLandPending.waitingTriggers.size == 2
#guard twoAttercopsLandPending.stack.isEmpty
#guard twoAttercopsLandPending.actor == some ⟨0⟩
#guard twoAttercopsLandPending.log.any (fun s => mentions s "CR 603.3b")
#guard
  match Agent.choose twoAttercopsLandPending ⟨0⟩ with
  | some (.stackTriggers ids) =>
    ids == twoAttercopsLandPending.defaultTriggerSourceIds ⟨0⟩
  | _ => false

def twoAttercopsLandPlayed : Game := applyIdle twoAttercopsLandPending

#guard twoAttercopsLandPlayed.stack.size == 2
#guard (twoAttercopsLandPlayed.object! twoAttercopsLandPlayed.stack.back!.objectId).triggeredAbility ==
  some (.onLandYouControlEntersGets 1 1)
#guard (twoAttercopsLandPlayed.object!
  twoAttercopsLandPlayed.stack[0]!.objectId).triggeredAbility ==
  some (.onLandYouControlEntersGets 1 1)

def twoAttercopsPumped : Game := passBoth (passBoth twoAttercopsLandPlayed)

#guard twoAttercopsPumped.stack.isEmpty
#guard
  let spiders := twoAttercopsPumped.battlefield.filter (fun o => o.name == "Attercop")
  spiders.size == 2 && spiders.all (fun o => twoAttercopsPumped.power o == 3)

/- CR 603.3b: APNAP order and the controller's chosen order. -/

/-- The controller may put the newer Attercop's trigger first (bottom). -/
def twoAttercopsReversed : Game :=
  let ids := twoAttercopsLandPending.defaultTriggerSourceIds ⟨0⟩
  mustApply twoAttercopsLandPending ⟨0⟩ (.stackTriggers ids.reverse)

#guard twoAttercopsReversed.pending == .none
#guard twoAttercopsReversed.stack.size == 2
#guard twoAttercopsReversed.waitingTriggers.isEmpty
#guard twoAttercopsReversed.hasPriority ⟨0⟩
#guard
  let wts := twoAttercopsLandPending.waitingTriggersOf ⟨0⟩
  (twoAttercopsReversed.object! twoAttercopsReversed.stack[0]!.objectId).sourceId ==
    some wts[1]!.source.id &&
    (twoAttercopsReversed.object! twoAttercopsReversed.stack.back!.objectId).sourceId ==
      some wts[0]!.source.id
#guard twoAttercopsReversed.log.any (fun s =>
  mentions s "chooses the order of triggered abilities")

-- An incomplete list is illegal.
#guard
  match twoAttercopsLandPending.apply ⟨0⟩
      (.stackTriggers (twoAttercopsLandPending.defaultTriggerSourceIds ⟨0⟩).pop) with
  | .error msg => mentions msg "CR 603.3b"
  | .ok _ => false

-- Only the controller of those triggers may choose the order.
#guard
  match twoAttercopsLandPending.apply ⟨1⟩
      (.stackTriggers (twoAttercopsLandPending.defaultTriggerSourceIds ⟨0⟩)) with
  | .error msg => mentions msg "CR 603.3b"
  | .ok _ => false

/-- Both Fireleapers in play with a creature each side can target. -/
def apnapDiesSetup : Game :=
  let g := addPermanent afterDraw goblinFireleaper ⟨0⟩ ⟨0⟩
  let g := addPermanent g goblinFireleaper ⟨1⟩ ⟨1⟩
  let g := addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩
  addPermanent g grizzlyBears ⟨1⟩ ⟨1⟩

def fireleaperControlledBy (g : Game) (p : PlayerId) : ObjectId :=
  match (g.permanentsOf p).find? (fun o => o.name == "Goblin Fireleaper") with
  | some o => o.id
  | none => panic! "expected Goblin Fireleaper"

/-- Chandra (AP) and Nissa each have a dies trigger; AP puts first and
announces targets before NAP's trigger is stacked (CR 603.3b / 603.3d). -/
def apnapDiesTriggers : Game :=
  let chandraId := fireleaperControlledBy apnapDiesSetup ⟨0⟩
  let nissaId := fireleaperControlledBy apnapDiesSetup ⟨1⟩
  let (g, _) := apnapDiesSetup.move chandraId (.graveyard ⟨0⟩) none
  let (g, _) := g.move nissaId (.graveyard ⟨1⟩) none
  g.receivePriority ⟨0⟩

#guard apnapDiesTriggers.stack.size == 1
#guard apnapDiesTriggers.waitingTriggers.size == 1
#guard apnapDiesTriggers.waitingTriggers[0]!.controller == ⟨1⟩
#guard apnapDiesTriggers.pending == .chooseTargets ⟨0⟩
#guard apnapDiesTriggers.stack[0]!.controller == ⟨0⟩
#guard (apnapDiesTriggers.object! apnapDiesTriggers.stack[0]!.objectId).sourceId ==
  some (fireleaperControlledBy apnapDiesSetup ⟨0⟩)

def apnapDiesAfterApTargets : Game :=
  match (apnapDiesTriggers.permanentsOf ⟨1⟩).find? (fun o => o.name == "Grizzly Bears") with
  | none => panic! "expected Nissa's Grizzly Bears"
  | some bears =>
    mustApply apnapDiesTriggers ⟨0⟩ (.target (Target.permanent bears.id))

#guard apnapDiesAfterApTargets.stack.size == 2
#guard apnapDiesAfterApTargets.waitingTriggers.isEmpty
#guard apnapDiesAfterApTargets.pending == .chooseTargets ⟨1⟩
#guard apnapDiesAfterApTargets.stack[0]!.controller == ⟨0⟩
#guard apnapDiesAfterApTargets.stack.back!.controller == ⟨1⟩
#guard (apnapDiesAfterApTargets.object! apnapDiesAfterApTargets.stack.back!.objectId).sourceId ==
  some (fireleaperControlledBy apnapDiesSetup ⟨1⟩)

#guard attercopWoodElvesResolved.battlefield.any (fun o => o.name == "Forest")
#guard attercopWoodElvesResolved.stack.size == 1
#guard (attercopWoodElvesResolved.object!
  attercopWoodElvesResolved.stack.back!.objectId).triggeredAbility ==
  some (.onLandYouControlEntersGets 1 1)
#guard attercopWoodElvesResolved.log.any (fun s => mentions s "landfall trigger is put on the stack")

def attercopWoodElvesPumped : Game := passBoth attercopWoodElvesResolved

#guard attercopWoodElvesPumped.stack.isEmpty
#guard attercopWoodElvesPumped.power
  (namedPermanent attercopWoodElvesPumped "Attercop") == 3
#guard attercopWoodElvesPumped.log.any (fun s =>
  mentions s "Attercop gets +1/+1 until end of turn")

/-- The heuristic plays a land when Attercop is in play. -/
def agentAttercopLand : Game :=
  let g := emptyHand afterDraw ⟨0⟩
  let g := addPermanent g attercop ⟨0⟩ ⟨0⟩
  addToHand g forest ⟨0⟩

#guard
  match Agent.choose agentAttercopLand ⟨0⟩ with
  | some (.playLand id) => (agentAttercopLand.object! id).name == "Forest"
  | _ => false

end Mtg.Engine.Tests
end

/-! ## Consolidated from `Turns.lean` -/

section
/-!
# Turn structure, cleanup, zone helpers, and basic combat or bolt smoke tests.
-/

namespace Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

#guard atEndStep.step == .end
#guard atEndStep.turnNumber == 1
#guard atEndStep.activePlayer == ⟨0⟩
#guard afterSilentCleanup.turnNumber == 2
#guard afterSilentCleanup.step == .upkeep
#guard afterSilentCleanup.activePlayer == ⟨1⟩
#guard !afterSilentCleanup.cleanupGivesPriority
#guard !afterSilentCleanup.log.any (· == "Players receive priority during cleanup (CR 514.3a)")

/-- Opponent's untap (CR 502.3) does not untap Chandra's land. -/
def nissaTurn2 : Game := passBoth (skipTo tappedMountain .end 80)

#guard nissaTurn2.turnNumber == 2
#guard nissaTurn2.activePlayer == ⟨1⟩
#guard nissaTurn2.step == .upkeep
#guard nissaTurn2.battlefield.any (·.status.tapped)
#guard !nissaTurn2.skipsFirstDraw

/-- The second player does draw on their first turn and receives priority
during the draw step (CR 103.8a applies only to the starting player). -/
def nissaDraw : Game := passBoth nissaTurn2

#guard nissaDraw.step == .draw
#guard nissaDraw.playersReceivePriority
#guard nissaDraw.hasPriority ⟨1⟩
#guard nissaDraw.actor == some ⟨1⟩
#guard (nissaDraw.player ⟨1⟩).hand.size == 8
#guard (nissaDraw.player ⟨0⟩).hand.size == 7
#guard !nissaDraw.asSorcery? ⟨1⟩
#guard nissaDraw.log.any (fun s => mentions s "Nissa draws")

/-- The pass that ends Nissa's turn also runs Chandra's untap. Occupants are
unchanged, but the land is now untapped (CR 502.3). -/
def nissaEnd : Game := skipTo nissaTurn2 .end 80
def chandraTurn3 : Game := passBoth nissaEnd

#guard nissaEnd.turnNumber == 2
#guard nissaEnd.step == .end
#guard nissaEnd.battlefield.any (·.status.tapped)
#guard chandraTurn3.turnNumber == 3
#guard chandraTurn3.activePlayer == ⟨0⟩
#guard chandraTurn3.step == .upkeep
#guard !(chandraTurn3.battlefield.any (·.status.tapped))
#guard nissaEnd.battlefield.map (·.id) == chandraTurn3.battlefield.map (·.id)
#guard chandraTurn3.log.any (fun s => mentions s "untaps Mountain")

/-- CR 514.3a: ending a pump that was keeping a 0/0 alive causes a state-based
action, so the active player receives priority still in cleanup. -/
def cleanupWithSBA : Game :=
  passBoth (addPumpedCreature atEndStep zeroZero 1 1)

#guard cleanupWithSBA.step == .cleanup
#guard cleanupWithSBA.cleanupGivesPriority
#guard cleanupWithSBA.playersReceivePriority
#guard cleanupWithSBA.actor == some ⟨0⟩
#guard cleanupWithSBA.hasPriority ⟨0⟩
#guard (cleanupWithSBA.battlefield.filter (fun o => o.name == "Zero/Zero")).isEmpty
#guard cleanupWithSBA.log.any (· == "Players receive priority during cleanup (CR 514.3a)")

/-- After the 514.3a priority window, another cleanup begins; with no further
state-based actions it ends the turn (CR 514.3a last sentence). -/
def afterExceptionCleanup : Game := passBoth cleanupWithSBA

#guard afterExceptionCleanup.turnNumber == 2
#guard afterExceptionCleanup.step == .upkeep
#guard afterExceptionCleanup.activePlayer == ⟨1⟩
#guard !afterExceptionCleanup.cleanupGivesPriority

/-- Lightning Bolt to a player (CR 120.3a) changes that player's life total. -/
def afterBolt : Game :=
  started.applyEffect ⟨0⟩ (Effect.dealDamage 3) #[Target.player ⟨1⟩]

#guard (started.player ⟨1⟩).life == 20
#guard (afterBolt.player ⟨1⟩).life == 17
#guard (afterBolt.player ⟨0⟩).life == 20
#guard afterBolt.log.any (fun s => mentions s "17 life")

/-- Unblocked combat damage (CR 510.1a / 120.3a) also changes life. -/
def attackingGoblin : Game :=
  let g := addPermanent started ragingGoblin ⟨0⟩ ⟨0⟩
  let o := lastPermanent g
  g.markAttacking o.id

def afterCombatDamage : Game := attackingGoblin.combatDamage

#guard ragingGoblin.power == some (.fixed 1)
#guard (attackingGoblin.player ⟨1⟩).life == 20
#guard (afterCombatDamage.player ⟨1⟩).life == 19
#guard afterCombatDamage.log.any (fun s => mentions s "19 life")

#guard (boltSetup.player ⟨0⟩).manaPool.isEmpty
#guard !(boltSetup.player ⟨0⟩).manaPool.canPay lightningBolt.manaCost
#guard (boltSetup.availableMana ⟨0⟩).canPay lightningBolt.manaCost
#guard boltSetup.canCast ⟨0⟩ boltInHand
#guard boltSetup.hasPriority ⟨0⟩

/-- The agent proposes a spell instead of tapping first. -/
def agentBeginsCast : Bool :=
  match Agent.choose boltSetup ⟨0⟩ with
  | some (.cast _) => true
  | _ => false

#guard agentBeginsCast

#guard
  match proposedBolt.pending with
  | .chooseTargets ⟨0⟩ => true
  | _ => false
#guard proposedBolt.proposedSpell.isSome
#guard !proposedBolt.stack.isEmpty
#guard proposedBolt.stack.back!.targets.isEmpty
#guard !(proposedBolt.player ⟨0⟩).hand.contains boltInHand.id
#guard (proposedBolt.player ⟨0⟩).manaPool.isEmpty
#guard !proposedBolt.hasPriority ⟨0⟩
#guard !proposedBolt.canActivateManaAbility ⟨0⟩
#guard proposedBolt.actor == some ⟨0⟩
#guard proposedBolt.log.any (fun s => mentions s "begins casting Lightning Bolt")
#guard proposedBolt.log.any (fun s => mentions s "must choose a target (CR 601.2c)")

-- CR 601.2c comes before mana abilities and payment.
#guard
  match proposedBolt.apply ⟨0⟩ .pay with
  | .error msg => mentions msg "Choose a target first"
  | .ok _ => false
#guard
  match proposedBolt.apply ⟨0⟩ (.target (Target.permanent ⟨99999⟩)) with
  | .error msg => mentions msg "Illegal target"
  | .ok _ => false
#guard
  match proposedBolt.apply ⟨1⟩ (.target (Target.player ⟨1⟩)) with
  | .error msg => mentions msg "may choose targets"
  | .ok _ => false

def agentChoosesTarget : Bool :=
  match Agent.choose proposedBolt ⟨0⟩ with
  | some (.target (Target.player q)) => q == ⟨1⟩
  | _ => false

#guard agentChoosesTarget

#guard targetedBolt.pending == .activateManaAbilities ⟨0⟩
#guard targetedBolt.stack.back!.targets == #[Target.player ⟨1⟩]
#guard targetedBolt.canActivateManaAbility ⟨0⟩
#guard !targetedBolt.canActivateManaAbility ⟨1⟩
#guard targetedBolt.log.any (fun s => mentions s "chooses Nissa as a target (CR 601.2c)")
#guard targetedBolt.log.any (fun s => mentions s "may activate mana abilities (CR 601.2g)")

/-- Opponent cannot activate mana abilities during the caster's 601.2g window. -/
def nissaTapDenied : Bool :=
  match targetedBolt.tapForMana ⟨1⟩ boltMountain.id (.colored .red) with
  | .error _ => true
  | .ok _ => false

#guard nissaTapDenied

def agentTapsInWindow : Bool :=
  match Agent.choose targetedBolt ⟨0⟩ with
  | some (.tapForMana id _) => id == boltMountain.id
  | _ => false

#guard agentTapsInWindow

#guard (tappedForBolt.player ⟨0⟩).manaPool.canPay lightningBolt.manaCost
#guard tappedForBolt.pending == .activateManaAbilities ⟨0⟩
#guard tappedForBolt.battlefield.any (·.status.tapped)

def agentPaysInWindow : Bool :=
  match Agent.choose tappedForBolt ⟨0⟩ with
  | some .pay => true
  | _ => false

#guard agentPaysInWindow

/-- Passing priority is not how the 601.2h payment is made. -/
def passDuringWindowDenied : Bool :=
  match targetedBolt.apply ⟨0⟩ .pass with
  | .error _ => true
  | .ok _ => false

#guard passDuringWindowDenied

#guard paidBolt.pending == .none
#guard paidBolt.proposedSpell.isNone
#guard paidBolt.hasPriority ⟨0⟩
#guard (paidBolt.player ⟨0⟩).manaPool.isEmpty
#guard !paidBolt.stack.isEmpty
#guard paidBolt.log.any (fun s => mentions s "casts Lightning Bolt")

/-- Paying without enough mana reverses the cast (CR 601.2 / 734.1). -/
def reversedBolt : Game :=
  mustApply targetedBolt ⟨0⟩ .pay

#guard reversedBolt.pending == .none
#guard reversedBolt.proposedSpell.isNone
#guard reversedBolt.stack.isEmpty
#guard reversedBolt.hasPriority ⟨0⟩
#guard (reversedBolt.handObjects ⟨0⟩).any (fun o => o.name == "Lightning Bolt")
#guard !(reversedBolt.battlefield.any (·.status.tapped))
#guard (reversedBolt.player ⟨0⟩).manaPool.isEmpty
#guard reversedBolt.log.any (fun s => mentions s "the casting is reversed")

/-- Mana abilities activated at 601.2g are reversed with the illegal cast. -/
def ogreSetup : Game :=
  addToHand (addUntappedLand (skipTo started .precombatMain 80) mountain) grayOgre ⟨0⟩

def proposedOgre : Game :=
  mustApply ogreSetup ⟨0⟩ (.cast (handCardNamed ogreSetup ⟨0⟩ "Gray Ogre").id)

def tappedForOgre : Game :=
  mustApply proposedOgre ⟨0⟩ (.tapForMana (lastPermanent ogreSetup).id (.colored .red))

#guard tappedForOgre.pending == .activateManaAbilities ⟨0⟩
#guard (tappedForOgre.player ⟨0⟩).manaPool.canPay (ManaCost.ofColor .red)
#guard !(tappedForOgre.player ⟨0⟩).manaPool.canPay grayOgre.manaCost
#guard tappedForOgre.battlefield.any (·.status.tapped)

def reversedOgre : Game :=
  mustApply tappedForOgre ⟨0⟩ .pay

#guard reversedOgre.stack.isEmpty
#guard reversedOgre.hasPriority ⟨0⟩
#guard !(reversedOgre.battlefield.any (·.status.tapped))
#guard (reversedOgre.player ⟨0⟩).manaPool.isEmpty
#guard (reversedOgre.handObjects ⟨0⟩).any (fun o => o.name == "Gray Ogre")
#guard reversedOgre.log.any (fun s => mentions s "the casting is reversed")

/-- A resolved Lightning Bolt still changes life after the 601.2g window. -/
def resolvedBolt : Game :=
  mustApply (mustApply paidBolt ⟨0⟩ .pass) ⟨1⟩ .pass

#guard resolvedBolt.stack.isEmpty
#guard (resolvedBolt.player ⟨1⟩).life == 17
#guard resolvedBolt.log.any (fun s => mentions s "casts Lightning Bolt")

/-- Two ready creatures: declaring a subset of attackers leaves the rest
untapped and not attacking. -/
def twoReadyAttackers : Game :=
  addPermanent (addPermanent started grizzlyBears ⟨0⟩ ⟨0⟩) grayOgre ⟨0⟩ ⟨0⟩

def readyToDeclareAttackers : Game :=
  passBoth (skipTo twoReadyAttackers .beginningOfCombat 80)

#guard readyToDeclareAttackers.step == .declareAttackers
#guard readyToDeclareAttackers.pending == .declareAttackers
#guard (readyToDeclareAttackers.battlefield.filter (readyToDeclareAttackers.canAttack)).size == 2

def onlyBearsAttack : Game :=
  match readyToDeclareAttackers.apply ⟨0⟩
      (.declareAttackers #[(namedPermanent readyToDeclareAttackers "Grizzly Bears").id]) with
  | .ok g => g
  | .error e => panic! e

#guard (namedPermanent onlyBearsAttack "Grizzly Bears").status.attacking
#guard (namedPermanent onlyBearsAttack "Grizzly Bears").status.attackingTarget == some (.player ⟨1⟩)
#guard (namedPermanent onlyBearsAttack "Grizzly Bears").status.tapped
#guard !(namedPermanent onlyBearsAttack "Gray Ogre").status.attacking
#guard !(namedPermanent onlyBearsAttack "Gray Ogre").status.tapped
#guard onlyBearsAttack.log.any (fun s => mentions s "attacks Nissa with Grizzly Bears")
#guard !onlyBearsAttack.log.any (fun s => mentions s "with Gray Ogre")

/-- Declaring both creatures still works; the demo's bare `attack` uses this. -/
def bothAttack : Game :=
  let ids := readyToDeclareAttackers.battlefield.filter (readyToDeclareAttackers.canAttack) |>.map (·.id)
  match readyToDeclareAttackers.apply ⟨0⟩ (.declareAttackers ids) with
  | .ok g => g
  | .error e => panic! e

#guard (namedPermanent bothAttack "Grizzly Bears").status.attacking
#guard (namedPermanent bothAttack "Gray Ogre").status.attacking

#guard readyToDeclareBlockers.step == .declareBlockers
#guard readyToDeclareBlockers.pending == .declareBlockers
#guard readyToDeclareBlockers.actor == some ⟨1⟩
#guard (namedPermanent readyToDeclareBlockers "Gray Ogre").status.attacking
#guard (namedPermanent readyToDeclareBlockers "Grizzly Bears").status.blocking.isEmpty

#guard (namedPermanent bearsBlockOgre "Grizzly Bears").status.blocking ==
  #[(namedPermanent bearsBlockOgre "Gray Ogre").id]
#guard (namedPermanent bearsBlockOgre "Gray Ogre").status.blocked
#guard bearsBlockOgre.log.any (fun s => mentions s "Grizzly Bears blocks Gray Ogre")
#guard bearsBlockOgre.pending == .none

/-- Blocking sends combat damage to the creature, not the defending player. -/
def afterBlockedDamage : Game := passBoth bearsBlockOgre

#guard (afterBlockedDamage.player ⟨1⟩).life == 20
#guard afterBlockedDamage.log.any (fun s =>
  mentions s "Gray Ogre deals 2 combat damage to Grizzly Bears")
#guard afterBlockedDamage.log.any (fun s =>
  mentions s "Grizzly Bears deals 2 combat damage to Gray Ogre")
#guard !afterBlockedDamage.log.any (fun s =>
  mentions s "deals 2 combat damage to Nissa")

def afterUnblockedDamage : Game :=
  passBoth (mustApply readyToDeclareBlockers ⟨1⟩ (.declareBlockers #[]))

#guard (afterUnblockedDamage.player ⟨1⟩).life == 18
#guard afterUnblockedDamage.log.any (fun s =>
  mentions s "Gray Ogre deals 2 combat damage to Nissa")

/-- Unused mana is emptied as a turn-based action (CR 500.5). -/
def emptiedPool : Game := tappedMountain.emptyManaPools

#guard (emptiedPool.player ⟨0⟩).manaPool.isEmpty
#guard emptiedPool.log.any (fun s => mentions s "empties mana pool")

/- CR 122.1d / 611.2a: Untap-step stun-counter removal expires `.whileSourceHasCounter` effects immediately. -/
#guard
  let g0 := addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩
  let b := namedPermanent g0 "Grizzly Bears"
  let g1 := (setTapped g0 b.id true).recordPutCounters b.id .stun 1 (byPlayer := some ⟨0⟩)
  let g2 := g1.createEffect
    (.layered (.objects #[b.id]) (.ptModify 2 2) (.whileSourceHasCounter b.id .stun))
  let g3 := g2.untapStepPermanents #[b.id]
  g2.power (g2.object! b.id) == 4 &&
    (g3.object! b.id).status.tapped &&
    (g3.object! b.id).status.stun == 0 &&
    g3.power (g3.object! b.id) == 2

end Mtg.Engine.Tests
end

/-! ## Consolidated from `Pathmaker.lean` -/

section
/-!
# Mana-payment heuristics and characteristic-defining P/T.
-/

namespace Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

/-- Forest is listed before the Mountain, so a greedy tap would waste it on `{R}`. -/
def forestFirstBolt : Game :=
  let g := addUntappedLand started forest
  let g := addToHand (addUntappedLand g mountain) lightningBolt ⟨0⟩
  proposeTargeted g ⟨0⟩ (handCardNamed g ⟨0⟩ "Lightning Bolt").id (Target.player ⟨1⟩)

#guard
  let sources := forestFirstBolt.manaSources ⟨0⟩
  sources.size == 2 && sources[0]!.1.name == "Forest"

#guard
  match Agent.chooseManaPayment forestFirstBolt ⟨0⟩ with
  | some (.tapForMana id (.colored .red)) =>
    (forestFirstBolt.object! id).name == "Mountain"
  | _ => false

/-- Weavemaster's Elf-only mana cannot pay Giant Growth; the Forest can. -/
def weavemasterForestGrowth : Game :=
  let g := addUntappedLand weavemasterReady forest
  let g := addToHand g giantGrowth ⟨0⟩
  proposeTargeted g ⟨0⟩ (handCardNamed g ⟨0⟩ "Giant Growth").id
    (Target.permanent (namedPermanent g "Woodland Weavemaster").id)

#guard
  match weavemasterForestGrowth.proposedSpell with
  | some prop =>
    let sources := weavemasterForestGrowth.manaSourcesForProposed ⟨0⟩ prop
    sources.size == 1 && sources[0]!.1.name == "Forest"
  | none => false

#guard
  match Agent.chooseManaPayment weavemasterForestGrowth ⟨0⟩ with
  | some (.tapForMana id (.colored .green)) =>
    (weavemasterForestGrowth.object! id).name == "Forest"
  | _ => false

/-- Delighted Halfling's colored mana is legendary-only; Giant Growth is not. -/
def delightedHalflingForestGrowth : Game :=
  let g := addPermanent afterDraw delightedHalfling ⟨0⟩ ⟨0⟩
  let g := addUntappedLand g forest
  let g := addToHand g giantGrowth ⟨0⟩
  proposeTargeted g ⟨0⟩ (handCardNamed g ⟨0⟩ "Giant Growth").id
    (Target.permanent (namedPermanent g "Delighted Halfling").id)

#guard
  match delightedHalflingForestGrowth.proposedSpell with
  | some prop =>
    let sources := delightedHalflingForestGrowth.manaSourcesForProposed ⟨0⟩ prop
    let half := sources.find? (fun (o, _) => o.name == "Delighted Halfling")
    let forestSrc := sources.find? (fun (o, _) => o.name == "Forest")
    half.any (fun (_, types) =>
      types.size == 1 && types.contains .colorless) &&
      forestSrc.any (fun (_, types) => types.contains (.colored .green))
  | none => false

#guard
  match Agent.chooseManaPayment delightedHalflingForestGrowth ⟨0⟩ with
  | some (.tapForMana id (.colored .green)) =>
    (delightedHalflingForestGrowth.object! id).name == "Forest"
  | _ => false

/-- With only legendary-restricted colored mana, do not tap Halfling for `{G}`. -/
def delightedHalflingGrowth : Game :=
  let g := addPermanent afterDraw delightedHalfling ⟨0⟩ ⟨0⟩
  let g := addToHand g giantGrowth ⟨0⟩
  proposeTargeted g ⟨0⟩ (handCardNamed g ⟨0⟩ "Giant Growth").id
    (Target.permanent (namedPermanent g "Delighted Halfling").id)

#guard
  match Agent.chooseManaPayment delightedHalflingGrowth ⟨0⟩ with
  | some .pay =>
    !(namedPermanent delightedHalflingGrowth "Delighted Halfling").status.tapped
  | _ => false

/-- Halfling may tap for colored mana when the pending spell is legendary. -/
def delightedHalflingCeleborn : Game :=
  let g := addPermanent afterDraw delightedHalfling ⟨0⟩ ⟨0⟩
  let g := addToHand g celebornTheWise ⟨0⟩
  mustApply g ⟨0⟩ (.cast (handCardNamed g ⟨0⟩ "Celeborn the Wise").id)

#guard
  match delightedHalflingCeleborn.proposedSpell with
  | some prop =>
    delightedHalflingCeleborn.restrictionAllowsProposed (some .legendarySpell) prop &&
      (delightedHalflingCeleborn.manaSourcesForProposed ⟨0⟩ prop).any (fun (o, types) =>
        o.name == "Delighted Halfling" && types.contains (.colored .green))
  | none => false

#guard
  match Agent.chooseManaPayment delightedHalflingCeleborn ⟨0⟩ with
  | some (.tapForMana id (.colored .green)) =>
    (delightedHalflingCeleborn.object! id).name == "Delighted Halfling"
  | _ => false

/-- Llanowar Elves is listed before the Forest; autopay should still tap the
land and leave the creature untapped. -/
def elvesFirstGrowth : Game :=
  let g := addPermanent afterDraw llanowarElves ⟨0⟩ ⟨0⟩
  let g := addUntappedLand g forest
  let g := addToHand g giantGrowth ⟨0⟩
  proposeTargeted g ⟨0⟩ (handCardNamed g ⟨0⟩ "Giant Growth").id
    (Target.permanent (namedPermanent g "Llanowar Elves").id)

#guard
  let sources := elvesFirstGrowth.manaSources ⟨0⟩
  sources.size == 2 && sources[0]!.1.name == "Llanowar Elves"

#guard
  match Agent.chooseManaPayment elvesFirstGrowth ⟨0⟩ with
  | some (.tapForMana id (.colored .green)) =>
    (elvesFirstGrowth.object! id).name == "Forest"
  | _ => false

/-- Mountain is listed before Rogue's Passage; `{2}` can use colorless, so
tap the Passage first and leave the Mountain. -/
def mountainThenPassageBauble : Game :=
  let g := skipTo started .precombatMain 80
  let g := addUntappedLand g mountain
  let g := addPermanent g roguesPassage ⟨0⟩ ⟨0⟩
  let g := addPermanent g wayfarersBauble ⟨0⟩ ⟨0⟩
  let g := g.recordLandPlayed ⟨0⟩
  mustApply g ⟨0⟩ (.activate (namedPermanent g "Wayfarer's Bauble").id 0)

#guard
  match mountainThenPassageBauble.proposedSpell with
  | some prop =>
    let sources := mountainThenPassageBauble.manaSourcesForProposed ⟨0⟩ prop
    sources.size == 2 && sources[0]!.1.name == "Mountain"
  | none => false

#guard
  match Agent.chooseManaPayment mountainThenPassageBauble ⟨0⟩ with
  | some (.tapForMana id .colorless) =>
    (mountainThenPassageBauble.object! id).name == "Rogue's Passage"
  | _ => false

/-- A source that lists green before colorless still taps for `{C}` when the
remaining cost is generic. -/
def greenThenColorlessLand : CardDef :=
  land "Silent Caves" "{T}: Add {G} or {C}."
    (activatedAbilities := #[ActivatedAbility.manaAbility (.oneOf (.explicit #[.colored .green, .colorless]) (.const 1))])

def silentCavesReady : Game :=
  addPermanent afterDraw greenThenColorlessLand ⟨0⟩ ⟨0⟩

#guard
  let src := namedPermanent silentCavesReady "Silent Caves"
  let types := silentCavesReady.manaAbilitiesOf src
  types[0]? == some (.colored .green) &&
    silentCavesReady.preferredManaType ⟨0⟩ src types (ManaCost.ofGeneric 1) == some .colorless &&
    silentCavesReady.preferredManaType ⟨0⟩ src types (ManaCost.ofColor .green) == some (.colored .green)

/-- Island `{U}` plus Mountain `{R}` pays `{1}{U}` (generic after colored). -/
def islandMountainApothecary : Game :=
  let g := addUntappedLand afterDraw island
  let g := addToHand (addUntappedLand g mountain) lakeshoreApothecary ⟨0⟩
  mustApply g ⟨0⟩ (.cast (handCardNamed g ⟨0⟩ "Lakeshore Apothecary").id)

#guard
  match islandMountainApothecary.proposedSpell with
  | some prop =>
    let avail := islandMountainApothecary.availableMana ⟨0⟩
    toString avail == "{U}×1 {R}×1" && avail.canPay prop.cost &&
      prop.cost == ManaCost.ofGenericAndColor 1 .blue
  | none => false

#guard
  match Agent.chooseManaPayment islandMountainApothecary ⟨0⟩ with
  | some (.tapForMana id (.colored .blue)) =>
    (islandMountainApothecary.object! id).name == "Island"
  | _ => false

def islandTappedForApothecary : Game :=
  mustApply islandMountainApothecary ⟨0⟩
    (.tapForMana (namedPermanent islandMountainApothecary "Island").id (.colored .blue))

#guard
  match Agent.chooseManaPayment islandTappedForApothecary ⟨0⟩ with
  | some (.tapForMana id (.colored .red)) =>
    (islandTappedForApothecary.object! id).name == "Mountain"
  | _ => false

def bothTappedForApothecary : Game :=
  mustApply islandTappedForApothecary ⟨0⟩
    (.tapForMana (namedPermanent islandTappedForApothecary "Mountain").id (.colored .red))

#guard
  let pool := (bothTappedForApothecary.player ⟨0⟩).manaPool
  toString pool == "{U}×1 {R}×1" &&
    pool.canPay (ManaCost.ofGenericAndColor 1 .blue)

#guard
  match Agent.chooseManaPayment bothTappedForApothecary ⟨0⟩ with
  | some .pay => true
  | _ => false

/- Mirkwood Pathmaker: power and toughness equal lands you control in all
zones (CR 208.2a / 604.3). -/

#guard mirkwoodPathmaker.staticAbilities == #[.powerToughnessEqualLandsYouControl]
#guard mirkwoodPathmaker.power == some (.star 0)
#guard mirkwoodPathmaker.toughness == some (.star 0)
#guard mentions mirkwoodPathmaker.summary "*/*"

#guard pathmakerWithLands.power (namedPermanent pathmakerWithLands "Mirkwood Pathmaker") == 2
#guard pathmakerWithLands.toughness
  (namedPermanent pathmakerWithLands "Mirkwood Pathmaker") == 2
#guard pathmakerWithLands.basePower
  (namedPermanent pathmakerWithLands "Mirkwood Pathmaker") == 2
#guard pathmakerWithLands.snapshotPower
  (namedPermanent pathmakerWithLands "Mirkwood Pathmaker") == 2
#guard pathmakerWithLands.snapshotToughness
  (namedPermanent pathmakerWithLands "Mirkwood Pathmaker") == 2
#guard (namedPermanent pathmakerWithLands "Mirkwood Pathmaker").printed.power == some (.star 0)
#guard pathmakerWithLands.landsYouControl ⟨0⟩ == 2

/-- Opponent lands do not count. -/
def pathmakerOppLands : Game :=
  addPermanent (addForests pathmakerWithLands ⟨1⟩ 5) grayOgre ⟨1⟩ ⟨1⟩

#guard pathmakerOppLands.power (namedPermanent pathmakerOppLands "Mirkwood Pathmaker") == 2
#guard pathmakerOppLands.landsYouControl ⟨1⟩ == 5

/-- A stolen Pathmaker uses its controller's lands (CR 109.5). -/
def stolenPathmaker : Game :=
  let g := addForests afterDraw ⟨0⟩ 3
  let g := addForests g ⟨1⟩ 1
  addPermanent g mirkwoodPathmaker ⟨0⟩ ⟨1⟩

#guard stolenPathmaker.power (namedPermanent stolenPathmaker "Mirkwood Pathmaker") == 1
#guard (namedPermanent stolenPathmaker "Mirkwood Pathmaker").owner == ⟨0⟩
#guard (namedPermanent stolenPathmaker "Mirkwood Pathmaker").controller == some ⟨1⟩

#guard pathmakerInHand.power (handCardNamed pathmakerInHand ⟨0⟩ "Mirkwood Pathmaker") == 2
#guard pathmakerInHand.toughness (handCardNamed pathmakerInHand ⟨0⟩ "Mirkwood Pathmaker") == 2
#guard (handCardNamed pathmakerInHand ⟨0⟩ "Mirkwood Pathmaker").controller.isNone
#guard pathmakerInHand.you (handCardNamed pathmakerInHand ⟨0⟩ "Mirkwood Pathmaker") == ⟨0⟩

#guard pathmakerInGraveyard.power
  (namedGraveyardCard pathmakerInGraveyard ⟨0⟩ "Mirkwood Pathmaker") == 3
#guard pathmakerInGraveyard.toughness
  (namedGraveyardCard pathmakerInGraveyard ⟨0⟩ "Mirkwood Pathmaker") == 3

/-- Mirkwood Pathmaker in hand with two Forests in play and enough mana. -/
def pathmakerSetup : Game :=
  withGreenMana (addToHand (addForests afterDraw ⟨0⟩ 2) mirkwoodPathmaker ⟨0⟩) ⟨0⟩ 3

#guard pathmakerSetup.canCast ⟨0⟩ (handCardNamed pathmakerSetup ⟨0⟩ "Mirkwood Pathmaker")
#guard pathmakerSetup.asSorcery? ⟨0⟩
#guard mirkwoodPathmaker.hasSorcerySpeed
#guard pathmakerSetup.power (handCardNamed pathmakerSetup ⟨0⟩ "Mirkwood Pathmaker") == 2

def proposedPathmaker : Game :=
  mustApply pathmakerSetup ⟨0⟩ (.cast (handCardNamed pathmakerSetup ⟨0⟩ "Mirkwood Pathmaker").id)

#guard proposedPathmaker.pending == .activateManaAbilities ⟨0⟩
#guard proposedPathmaker.log.any (fun s => mentions s "begins casting Mirkwood Pathmaker")

def paidPathmaker : Game := mustApply proposedPathmaker ⟨0⟩ .pay

#guard paidPathmaker.stack.size == 1
#guard paidPathmaker.hasPriority ⟨0⟩
#guard paidPathmaker.power (paidPathmaker.object! paidPathmaker.stack.back!.objectId) == 2
#guard (paidPathmaker.object! paidPathmaker.stack.back!.objectId).controller == some ⟨0⟩
#guard paidPathmaker.log.any (fun s => mentions s "casts Mirkwood Pathmaker")

def pathmakerEntered : Game := passBoth paidPathmaker

#guard pathmakerEntered.stack.isEmpty
#guard pathmakerEntered.power (namedPermanent pathmakerEntered "Mirkwood Pathmaker") == 2
#guard pathmakerEntered.toughness (namedPermanent pathmakerEntered "Mirkwood Pathmaker") == 2
#guard (namedPermanent pathmakerEntered "Mirkwood Pathmaker").status.summoningSick
#guard !(pathmakerEntered.canAttack (namedPermanent pathmakerEntered "Mirkwood Pathmaker"))
#guard pathmakerEntered.log.any (fun s => mentions s "enters the battlefield")

/-- 0/0 Pathmaker dies (CR 704.5f). -/
def pathmakerZeroLands : Game :=
  (addPermanent afterDraw mirkwoodPathmaker ⟨0⟩ ⟨0⟩).checkSBA

#guard !(pathmakerZeroLands.battlefield.any (fun o => o.name == "Mirkwood Pathmaker"))
#guard pathmakerZeroLands.log.any (fun s => mentions s "dies (toughness 0)")

/-- Casting with no lands also dies on resolution. -/
def pathmakerEntersZero : Game :=
  let g := withGreenMana (addToHand afterDraw mirkwoodPathmaker ⟨0⟩) ⟨0⟩ 3
  let g := mustApply g ⟨0⟩ (.cast (handCardNamed g ⟨0⟩ "Mirkwood Pathmaker").id)
  let g := mustApply g ⟨0⟩ .pay
  passBoth g

#guard !(pathmakerEntersZero.battlefield.any (fun o => o.name == "Mirkwood Pathmaker"))
#guard pathmakerEntersZero.log.any (fun s => mentions s "dies (toughness 0)")

/-- Playing a land updates P/T immediately (continuous effect). -/
def pathmakerGrowsWithLand : Game :=
  let g := addToHand pathmakerWithLands forest ⟨0⟩
  mustApply g ⟨0⟩ (.playLand (handCardNamed g ⟨0⟩ "Forest").id)

#guard pathmakerGrowsWithLand.power
  (namedPermanent pathmakerGrowsWithLand "Mirkwood Pathmaker") == 3
#guard pathmakerGrowsWithLand.toughness
  (namedPermanent pathmakerGrowsWithLand "Mirkwood Pathmaker") == 3
#guard pathmakerGrowsWithLand.landsYouControl ⟨0⟩ == 3

/-- Pumps, counters, lords, and Auras apply on top of the land-count base. -/
def pathmakerPumped : Game :=
  pathmakerWithLands.applyEffect ⟨0⟩ (Effect.pump 2 2)
    #[Target.permanent (namedPermanent pathmakerWithLands "Mirkwood Pathmaker").id]

#guard pathmakerPumped.power (namedPermanent pathmakerPumped "Mirkwood Pathmaker") == 4
#guard pathmakerPumped.basePower (namedPermanent pathmakerPumped "Mirkwood Pathmaker") == 2
#guard pathmakerPumped.toughness (namedPermanent pathmakerPumped "Mirkwood Pathmaker") == 4

def pathmakerWithCounter : Game :=
  let o := namedPermanent pathmakerWithLands "Mirkwood Pathmaker"
  pathmakerWithLands.recordPutCounters o.id .plusOnePlusOne 1

#guard pathmakerWithCounter.power
  (namedPermanent pathmakerWithCounter "Mirkwood Pathmaker") == 3
#guard pathmakerWithCounter.basePower
  (namedPermanent pathmakerWithCounter "Mirkwood Pathmaker") == 2

def pathmakerWithArchdruid : Game :=
  addPermanent pathmakerWithLands elvishArchdruid ⟨0⟩ ⟨0⟩

#guard pathmakerWithArchdruid.power
  (namedPermanent pathmakerWithArchdruid "Mirkwood Pathmaker") == 3
#guard pathmakerWithArchdruid.toughness
  (namedPermanent pathmakerWithArchdruid "Mirkwood Pathmaker") == 3
#guard pathmakerWithArchdruid.basePower
  (namedPermanent pathmakerWithArchdruid "Mirkwood Pathmaker") == 2

def pathmakerWithGift : Game :=
  let host := namedPermanent pathmakerWithLands "Mirkwood Pathmaker"
  addAttachedAura pathmakerWithLands giftOfStrands host ⟨0⟩ ⟨0⟩

#guard pathmakerWithGift.power (namedPermanent pathmakerWithGift "Mirkwood Pathmaker") == 5
#guard pathmakerWithGift.toughness
  (namedPermanent pathmakerWithGift "Mirkwood Pathmaker") == 5
#guard pathmakerWithGift.basePower (namedPermanent pathmakerWithGift "Mirkwood Pathmaker") == 2

/-- Combat uses the land-count power. -/
def afterPathmakerCombat : Game :=
  let g := passBoth (skipTo pathmakerWithLands .beginningOfCombat 80)
  let g := mustApply g ⟨0⟩
    (.declareAttackers #[(namedPermanent g "Mirkwood Pathmaker").id])
  let g := passBoth g
  let g := mustApply g ⟨1⟩ (.declareBlockers #[])
  passBoth g

#guard afterPathmakerCombat.log.any (fun s =>
  mentions s "Mirkwood Pathmaker deals 2 combat damage to Nissa")
#guard (afterPathmakerCombat.player ⟨1⟩).life == 18

/-- Returning Pathmaker from the graveyard gains life equal to its CDA power. -/
def elkReturnsPathmakerEntered : Game :=
  let g := addToGraveyard (addForests afterDraw ⟨0⟩ 2) mirkwoodPathmaker ⟨0⟩
  let g := withGreenMana (addToHand g mirkwoodElk ⟨0⟩) ⟨0⟩ 6
  let g := mustApply g ⟨0⟩ (.cast (handCardNamed g ⟨0⟩ "Mirkwood Elk").id)
  let g := mustApply g ⟨0⟩ .pay
  passBoth g

def elkReturnsPathmaker : Game :=
  let g := mustApply elkReturnsPathmakerEntered ⟨0⟩
    (.target (Target.card (namedGraveyardCard elkReturnsPathmakerEntered ⟨0⟩
      "Mirkwood Pathmaker").id))
  passBoth g

#guard (elkReturnsPathmaker.player ⟨0⟩).life == 22
#guard (elkReturnsPathmaker.handObjects ⟨0⟩).any (fun o => o.name == "Mirkwood Pathmaker")
#guard elkReturnsPathmaker.power
  (handCardNamed elkReturnsPathmaker ⟨0⟩ "Mirkwood Pathmaker") == 2
#guard elkReturnsPathmaker.log.any (fun s => mentions s "Chandra gains 2 life (22 life)")

/-- The heuristic casts Pathmaker when it is the playable creature. -/
def agentPathmaker : Game :=
  let g := clearHandPlayedLand afterDraw ⟨0⟩
  let g := addForests g ⟨0⟩ 2
  withGreenMana (addToHand g mirkwoodPathmaker ⟨0⟩) ⟨0⟩ 3

#guard
  match Agent.choose agentPathmaker ⟨0⟩ with
  | some (.cast id) => (agentPathmaker.object! id).name == "Mirkwood Pathmaker"
  | _ => false

end Mtg.Engine.Tests
end
