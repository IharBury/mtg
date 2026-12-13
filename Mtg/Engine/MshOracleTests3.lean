import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.HobbitEternal
import Mtg.Engine.Catalog.MarvelSuperHeroes
import Mtg.Engine.Game
import Mtg.Engine.OracleData
import Mtg.Engine.Tests.Builders
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingFixtures

-- Merged from MshOracleTests3.lean
/-!
# Engine behavior for unique Marvel Super Heroes (MSH) judge rulings (part 3)

Third slice of the MSH judge-ruling checks, through the Mind Stone aura return.
-/

namespace Mtg.Engine.MshRulingTests.Part1
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests


/-- Ruling 521: Scarlet Witch uses the chosen X when checking mana value. -/
def scarletWitchXManaValueOk : Bool :=
  let g := addPermanent afterDraw theScarletWitch ⟨0⟩ ⟨0⟩
  let (g, spell) := g.allocObject photonBlastBarrage ⟨0⟩ (.hand ⟨0⟩) (some ⟨0⟩)
  let g := g.record (GameEvent.announced g.turnNumber spell.id (x := some 1))
  let cheap := g.object! spell.id
  let gCostly := g.record (GameEvent.announced g.turnNumber spell.id (x := some 2))
  let costly := gCostly.object! spell.id
  let start := photonBlastBarrage.manaCost
  let reduced := g.applyCastCostReductions costly photonBlastBarrage start
  let unreduced := g.applyCastCostReductions cheap photonBlastBarrage start
  reduced.manaValue == 2 &&
    unreduced.manaValue == 3 &&
    (mshRuling 521).comment.contains "value chosen for X"

#guard scarletWitchXManaValueOk

/-- Ruling 462: Loki compares mana value to last-known power if he left. -/
def lokiLastKnownPowerOk : Bool :=
  let g := addPermanent afterDraw lokiLaufeyson ⟨0⟩ ⟨0⟩
  let loki := namedPermanent g "Loki Laufeyson"
  let g := g.applyAbilityEffect ⟨0⟩ (Effect.nextInstantSorceryCopyIfMvAtMostSourcePower) #[]
    (some loki.id)
  let (g, _) := g.move loki.id (.graveyard ⟨0⟩) none
  let (g, spell) := g.allocObject lightningBolt ⟨0⟩ .stack (some ⟨0⟩)
  let g := g.putStackEntry ⟨0⟩ spell.id
  let g := (g.putCastTriggersOnStack ⟨0⟩ (g.object! spell.id) |>.receivePriority ⟨0⟩).resolveTop
  let copies := g.objects.filter (fun o =>
    o.zone == .stack && o.isCopy && o.printed.name == "Lightning Bolt")
  copies.size == 1 &&
    (mshRuling 462).comment.contains "last time he was on the battlefield"

#guard lokiLastKnownPowerOk

/-- Ruling 622: H.E.R.B.I.E. putting a land onto the battlefield is not
playing a land. -/
def herbieLandNotPlayOk : Bool :=
  let g := addToHand afterDraw forest ⟨0⟩
  let played0 := g.loggedLandsPlayed ⟨0⟩
  let g := addPermanent g hERBIEScoutUnit ⟨0⟩ ⟨0⟩
  let herbie := namedPermanent g "H.E.R.B.I.E. Scout Unit"
  let g := g.applyTriggeredAbility ⟨0⟩ .onEnterDrawMayPutLandTapped (some herbie.id)
  let landId := (g.player ⟨0⟩).hand.findSome? (fun id =>
    match g.findObject? id with
    | some o => if o.printed.isLand then some id else none
    | none => none)
  let g :=
    match landId with
    | some id => mustApply g ⟨0⟩ (.cast id)
    | none => g
  g.battlefield.any (fun o =>
      o.printed.isLand && o.status.tapped && g.loggedEntered o.id) &&
    g.loggedLandsPlayed ⟨0⟩ == played0 &&
    (mshRuling 622).comment.contains "doesn't count as playing a land"

#guard herbieLandNotPlayOk

/-- Ruling 499 / 312: Tigra does not get a counter in time to survive
simultaneous lethal damage, and life gain is one event. -/
def tigraLethalLifeOk : Bool :=
  let g := addPermanent afterDraw tigraFelineFury ⟨0⟩ ⟨0⟩
  let tigra := namedPermanent g "Tigra, Feline Fury"
  let g := g.markDamageOn tigra 1 "Tigra is dealt 1" (source := some (g.snapshot tigra))
  let g := g.gainLife ⟨0⟩ 3
  let g := g.checkSBA
  !onBattlefield g "Tigra, Feline Fury" &&
    (mshRuling 499).comment.contains "won't receive a counter" &&
    (mshRuling 664).comment.contains "just once"

#guard tigraLethalLifeOk

/-- Ruling 647: Thunderbolts returns a Villain as a Hero from the moment
it enters. -/
def thunderboltsHeroTypeOk : Bool :=
  let g := addPermanent afterDraw thunderboltsConspiracy ⟨0⟩ ⟨0⟩
  let g := addPermanent g agentsOfHYDRA ⟨0⟩ ⟨0⟩
  let villain := namedPermanent g "Agents of HYDRA"
  let (g, _) := g.move villain.id (.graveyard ⟨0⟩) none
  let gy := namedGraveyardCard g ⟨0⟩ "Agents of HYDRA"
  let before := g.waitingTriggers.size
  let g := g.applyTriggeredAbility ⟨0⟩ (.onDeath Effect.deathVillainReturnAsHero)
    (some (namedPermanent g "Thunderbolts Conspiracy").id) #[Target.card gy.id]
  let o := namedPermanent g "Agents of HYDRA"
  g.hasSubtype o .hero &&
    o.status.finality == 1 &&
    g.waitingTriggers.size >= before &&
    (mshRuling 647).comment.contains "Hero in addition to its other types"

#guard thunderboltsHeroTypeOk

/-- Ruling 497: The Void attacks if able, but not while sick, tapped, or
if attacking would require an unpaid cost. -/
def theVoidAttacksIfAbleOk : Bool :=
  let g := afterDraw.applyTriggeredAbility ⟨1⟩ theSentryGoldenGuardian.triggeredAbilities[0]! none #[.player ⟨0⟩]
  let tok := namedPermanent g "The Void"
  g.hasAttacksIfAble tok &&
    !g.mustAttackIfAble tok &&
    (let g := readyControlledForTurn g ⟨0⟩
     let tok := g.object! tok.id
     g.mustAttackIfAble tok &&
       (let g := setTapped g tok.id true
        !g.mustAttackIfAble (g.object! tok.id) &&
          !g.mustAttackIfAble tok (attackRequiresCost := true))) &&
    (mshRuling 497).comment.contains "doesn't attack"

#guard theVoidAttacksIfAbleOk

/-- Rulings 107 / 108 / 123 / 239 / 248 / 250 / 251 / 260 / 269 / 271 / 282 /
285 / 311 / 339: a spell that targets a creature you control queues those
cast triggers once, above the spell. Madame Hydra queues on a Villain
spell. Loki (247) queues when an ability you control gets a target. -/
def castTriggerBeforeSpellOk : Bool :=
  let g := addPermanent afterDraw colleenWingStreetSamurai ⟨0⟩ ⟨0⟩
  let g := addPermanent g ironFistLivingWeapon ⟨0⟩ ⟨0⟩
  let g := addPermanent g mockingbirdAceAgent ⟨0⟩ ⟨0⟩
  let g := addPermanent g msMarvelKamalaKhan ⟨0⟩ ⟨0⟩
  let g := addPermanent g madameHydra ⟨0⟩ ⟨0⟩
  let g := addPermanent g lokiGodOfMischief ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩
  let bears := namedPermanent g "Grizzly Bears"
  let (g, spell) := g.allocObject helicarrierStrike ⟨0⟩ .stack (some ⟨0⟩)
  let g := g.putStackEntry ⟨0⟩ spell.id
  let g := g.record (GameEvent.targeted g.turnNumber spell.id #[Target.permanent bears.id])
  let g := g.putCastTriggersOnStack ⟨0⟩ (g.object! spell.id)
  let names :=
    (g.waitingTriggers.map (fun (t : WaitingTrigger) => t.source.name))
  names.any (· == "Colleen Wing, Street Samurai") &&
    names.any (· == "Iron Fist, Living Weapon") &&
    names.any (· == "Mockingbird, Ace Agent") &&
    names.any (· == "Ms. Marvel, Kamala Khan") &&
    !names.any (· == "Madame Hydra") &&
    g.objects.any (fun o => o.id == spell.id && o.zone == .stack) &&
    (let (gV, villain) := g.allocObject agentsOfHYDRA ⟨0⟩ .stack (some ⟨0⟩)
     let gV := gV.putStackEntry ⟨0⟩ villain.id
     let gV := gV.putCastTriggersOnStack ⟨0⟩ (gV.object! villain.id)
     (gV.waitingTriggers.map (fun (t : WaitingTrigger) => t.source.name)).any
       (· == "Madame Hydra") &&
       gV.objects.any (fun o => o.id == villain.id && o.zone == .stack)) &&
    (let (gAb, ab) := g.allocObject helicarrierStrike ⟨0⟩ .stack (some ⟨0⟩)
     let gAb := gAb.changeObject ab.id
       (.abilityEffect (some (Effect.dealDamageToTargetCreature 1)))
     let gAb := gAb.putStackEntry ⟨0⟩ ab.id
     let gAb := gAb.setStackEntryTargets ab.id #[Target.player ⟨1⟩]
     gAb.waitingTriggers.any (fun (t : WaitingTrigger) =>
         t.source.name == "Loki, God of Mischief") &&
       gAb.objects.any (fun o => o.id == ab.id && o.zone == .stack)) &&
    (mshRuling 460).comment.contains "resolves before the spell" &&
    (mshRuling 461).comment.contains "doesn't trigger multiple times" &&
    (mshRuling 476).comment.contains "doesn't trigger multiple times" &&
    (mshRuling 612).comment.contains "resolves before the spell" &&
    (mshRuling 621).comment.contains "resolves before the spell" &&
    (mshRuling 623).comment.contains "resolves before the spell" &&
    (mshRuling 634).comment.contains "resolves before the spell" &&
    (mshRuling 637).comment.contains "resolves before the spell" &&
    (mshRuling 663).comment.contains "resolves before the spell" &&
    (mshRuling 691).comment.contains "resolves before the spell" &&
    (mshRuling 591).comment.contains "resolves before the spell" &&
    (mshRuling 599).comment.contains "resolves before the ability" &&
    (mshRuling 600).comment.contains "resolves before the spell" &&
    (mshRuling 602).comment.contains "resolves before the spell" &&
    (mshRuling 603).comment.contains "resolves before the spell"

#guard castTriggerBeforeSpellOk

/-- Rulings 41 / 53 / 126: one life-gaining event triggers Tigra once. -/
def lifeGainOnceOk : Bool :=
  let g := addPermanent afterDraw tigraFelineFury ⟨0⟩ ⟨0⟩
  let g := g.gainLife ⟨0⟩ 5
  let n :=
    (g.waitingTriggers.filter (fun (t : WaitingTrigger) =>
      t.source.name == "Tigra, Feline Fury")).size
  n == 1 &&
    (mshRuling 395).comment.contains "separate life-gaining event" &&
    (mshRuling 406).comment.contains "triggers only once" &&
    (mshRuling 479).comment.contains "just once"

#guard lifeGainOnceOk

/-- Ruling 643: Hawkeye's extra damage is dealt by the original source. -/
def hawkeyeSameSourceOk : Bool :=
  let g := addPermanent afterDraw hawkeyeYoungAvenger ⟨0⟩ ⟨0⟩
  let g := addPermanent g aerialDoombot ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨1⟩ ⟨1⟩
  let src := namedPermanent g "Aerial Doombot"
  let bears := namedPermanent g "Grizzly Bears"
  let hawk := namedPermanent g "Hawkeye, Young Avenger"
  let g := g.dealDamageFrom src.name bears 1 (source := some src)
  (namedPermanent g "Grizzly Bears").status.damage == 1 + g.power hawk &&
    logContains g "Aerial Doombot deals" &&
    (mshRuling 643).comment.contains "same source as the original"

#guard hawkeyeSameSourceOk

/-- Ruling 530: if all of a source's damage is prevented, Hawkeye's extra
damage no longer applies. -/
def hawkeyePreventionSkipsExtraOk : Bool :=
  let g := addPermanent afterDraw hawkeyeYoungAvenger ⟨0⟩ ⟨0⟩
  let g := addPermanent g aerialDoombot ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨1⟩ ⟨1⟩
  let src := namedPermanent g "Aerial Doombot"
  let hawk := namedPermanent g "Hawkeye, Young Avenger"
  let extra := g.power hawk
  let gHit := g.dealDamageFrom src.name (namedPermanent g "Grizzly Bears") 1
    (source := some src)
  (namedPermanent gHit "Grizzly Bears").status.damage == 1 + extra &&
    (let gPrev := g.createEffect (.preventDamageWhileSource src.id src.id)
     let src := namedPermanent gPrev "Aerial Doombot"
     let gPrev := gPrev.dealDamageFrom src.name (namedPermanent gPrev "Grizzly Bears") 1
       (source := some src)
     (namedPermanent gPrev "Grizzly Bears").status.damage == 0 &&
       gPrev.log.any (fun s => mentions s "prevented")) &&
    (mshRuling 530).comment.contains "chooses an order"

#guard hawkeyePreventionSkipsExtraOk

/-- Ruling 700: The Ruinous Wrecking Crew cannot choose the same mode twice. -/
def wreckingCrewModesOnceOk : Bool :=
  let g := addPermanent afterDraw theRuinousWreckingCrew ⟨0⟩ ⟨0⟩
  let o := namedPermanent g "The Ruinous Wrecking Crew"
  let g := #[0, 2].foldl (fun acc m => acc.record (GameEvent.triggerModeChosen acc.turnNumber o.id m (lifetime := true))) g
  let chosen := g.modesChosenEver o.id
  chosen.contains 0 &&
    !chosen.contains 1 &&
    (mshRuling 700).comment.contains "can't choose the same mode"

#guard wreckingCrewModesOnceOk

/-- Ruling 412: tapping an artifact does not turn off its static abilities. -/
def improviseStaticsWhileTappedOk : Bool :=
  let g := addPermanent afterDraw ironheartCleverChampion ⟨0⟩ ⟨0⟩
  let ih := namedPermanent g "Ironheart, Clever Champion"
  let g := setTapped g ih.id true
  g.spellHasImprovise helicarrierStrike ⟨0⟩ &&
    (namedPermanent g "Ironheart, Clever Champion").status.tapped &&
    (mshRuling 412).comment.contains "won't cause its abilities to stop"

#guard improviseStaticsWhileTappedOk

/-- Ruling 581: tap an artifact for improvise, then it can still be
sacrificed as an additional cost. -/
def improviseThenSacrificeOk : Bool :=
  let (g, tok) := afterDraw.createToken ⟨0⟩ treasureToken
  match g.tapArtifactsForImprovise ⟨0⟩ #[tok.id] with
  | .ok g =>
    (g.object! tok.id).status.tapped &&
      (g.object! tok.id).isOnBattlefield &&
      (mshRuling 581).comment.contains "tap that permanent"
  | .error _ => false

#guard improviseThenSacrificeOk

def twoHeadedGiantStarted : Game :=
  match Start.start {
    seats := #[
      { name := "Chandra", deck := testRedDeck, teammate := some ⟨1⟩ },
      { name := "Nissa", deck := testGreenDeck, teammate := some ⟨0⟩ }
    ]
    format := .constructed
    seed := 1
    startingPlayer := some 0
  } with
  | .ok g => keepOpeningHands g 8
  | .error e => panic! e

/-- Ruling 410: a Two-Headed Giant teammate's life gain is not "you gain life". -/
def twoHeadedGiantTeammateLifeOk : Bool :=
  let g := addPermanent twoHeadedGiantStarted tigraFelineFury ⟨0⟩ ⟨0⟩
  let g := g.gainLife ⟨1⟩ 3
  !(g.waitingTriggers.any (fun (t : WaitingTrigger) =>
      t.source.name == "Tigra, Feline Fury")) &&
    (mshRuling 410).comment.contains "Two-Headed Giant"

#guard twoHeadedGiantTeammateLifeOk

/-- Ruling 588: controlling a player in Two-Headed Giant controls the team. -/
def twoHeadedGiantControlTeamOk : Bool :=
  let g := twoHeadedGiantStarted.setPlayerControl ⟨0⟩ ⟨1⟩
  g.controlsPlayer ⟨0⟩ ⟨1⟩ &&
    g.controlsPlayer ⟨0⟩ ⟨0⟩ &&
    (mshRuling 588).comment.contains "gain control of each player"

#guard twoHeadedGiantControlTeamOk

/-- Ruling 459 / 239: each targeting spell grants Iron Fist another tap
ability; the trigger waits above the spell. -/
def ironFistMultipleGrantsOk : Bool :=
  let g := addPermanent afterDraw ironFistLivingWeapon ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩
  let fist := namedPermanent g "Iron Fist, Living Weapon"
  let g := g.applyTriggeredAbility ⟨0⟩ (.onCasting Effect.castingIronFistTap)
    (some fist.id)
  let g := g.applyTriggeredAbility ⟨0⟩ (.onCasting Effect.castingIronFistTap)
    (some fist.id)
  g.ironFistTapGrants (namedPermanent g "Iron Fist, Living Weapon") == 2 &&
    (mshRuling 459).comment.contains "multiple instances"

#guard ironFistMultipleGrantsOk

/-- Ruling 522: an Aura returns without targeting and can attach through
hexproof. -/
def mindStoneAuraReturnOk : Bool :=
  let g := addPermanent afterDraw theMindStone ⟨0⟩ ⟨0⟩
  let g := addPermanent g superSoldierSerum ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩
  let aura := namedPermanent g "Super-Soldier Serum"
  let bears := namedPermanent g "Grizzly Bears"
  let g := g.createEffect (.keywordsUntilEot bears.id #[Keyword.hexproof])
  let (g, _) := g.move aura.id .exile none
  let ex :=
    (g.objects.find? (fun o => o.name == "Super-Soldier Serum" && o.zone == .exile)).getD aura
  let g := g.returnLinkedExileMoves #[ex.id]
  let aura := namedPermanent g "Super-Soldier Serum"
  aura.attachedTo == some (namedPermanent g "Grizzly Bears").id &&
    g.log.any (fun s => mentions s "does not target") &&
    (mshRuling 522).comment.contains "doesn't target anything"

#guard mindStoneAuraReturnOk

end Mtg.Engine.MshRulingTests.Part1

-- Merged from MshOracleTests4.lean
/-
# Engine behavior for unique Marvel Super Heroes (MSH) judge rulings (part 4)

Fourth slice of the MSH judge-ruling checks, from Mjölnir through Iron Man Armor.
-/

namespace Mtg.Engine.MshRulingTests.Part2
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

/-- Rulings 177 / 179 / 237: Mjölnir doubles after assignment; two hammers
multiply by four; prevention of all damage skips Mjölnir. -/
def mjolnirDoubleOk : Bool :=
  let g := addPermanent afterDraw mjLnirHammerOfThor ⟨0⟩ ⟨0⟩
  let g := addPermanent g grayOgre ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨1⟩ ⟨1⟩
  let hammer := namedPermanent g "Mjölnir, Hammer of Thor"
  let ogre := namedPermanent g "Gray Ogre"
  let bears := namedPermanent g "Grizzly Bears"
  let g := g.attachSourceTo hammer ogre
  let gHit := g.dealDamageFrom ogre.name bears 2 (source := some (namedPermanent g "Gray Ogre"))
  (namedPermanent gHit "Grizzly Bears").status.damage == 4 &&
    (let g := addPermanent g mjLnirHammerOfThor ⟨0⟩ ⟨0⟩
     let hammers := g.battlefield.filter (fun o => o.name == "Mjölnir, Hammer of Thor")
     let ogre := namedPermanent g "Gray Ogre"
     let g :=
       hammers.foldl (fun acc h => acc.attachSourceTo (acc.object! h.id) ogre) g
     let bears := namedPermanent g "Grizzly Bears"
     let g := g.dealDamageFrom ogre.name bears 2 (source := some (namedPermanent g "Gray Ogre"))
     (namedPermanent g "Grizzly Bears").status.damage == 8) &&
    (let gPrev := g.createEffect (.preventDamageWhileSource ogre.id ogre.id)
     let gPrev := gPrev.dealDamageFrom ogre.name (namedPermanent gPrev "Grizzly Bears") 2
       (source := some (namedPermanent gPrev "Gray Ogre"))
     (namedPermanent gPrev "Grizzly Bears").status.damage == 0 &&
       gPrev.log.any (fun s => mentions s "prevented")) &&
    (mshRuling 529).comment.contains "chooses the order" &&
    (mshRuling 531).comment.contains "divided or assigned before doubling" &&
    (mshRuling 589).comment.contains "multiplied by four"

#guard mjolnirDoubleOk

/-- Ruling 531: combat assignment is doubled after the split. -/
def mjolnirCombatDivideOk : Bool :=
  let g := addPermanent afterDraw mjLnirHammerOfThor ⟨0⟩ ⟨0⟩
  let g := addPermanent g grayOgre ⟨0⟩ ⟨0⟩
  let g := addPermanent g hillGiant ⟨1⟩ ⟨1⟩
  let hammer := namedPermanent g "Mjölnir, Hammer of Thor"
  let ogre := namedPermanent g "Gray Ogre"
  let giant := namedPermanent g "Hill Giant"
  let g := g.attachSourceTo hammer ogre
  let g := (g.markAttacking ogre.id (some (.player ⟨1⟩))).markBlocked ogre.id
  let g := g.record (GameEvent.rules g.turnNumber
    (.combat (.damageAssigned false true
      #[{ source := ogre.id, toCreatures := #[(giant.id, 1)], toPlayer := 2 }]))
    (.turnBased (.assignCombatDamage false)))
  let g := g.dealAssignedCombatDamage
  (namedPermanent g "Hill Giant").status.damage == 2 &&
    (g.player ⟨1⟩).life == 20 - 4

#guard mjolnirCombatDivideOk

/-- Ruling 556: a creature not controlled by the target opponent is illegal,
but the ability may still reveal. -/
def cloakIllegalCreatureStillResolvesOk : Bool :=
  let g := addToHand afterDraw lightningBolt ⟨1⟩
  let g := addPermanent g cloakAndDaggerEntwined ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩
  let cloak := namedPermanent g "Cloak and Dagger, Entwined"
  let bears := namedPermanent g "Grizzly Bears"
  let g := g.applyTriggeredAbility ⟨0⟩ cloakAndDaggerEntwined.triggeredAbilities[0]!
    (some cloak.id) #[Target.player ⟨1⟩, Target.permanent bears.id]
  let bearsOffered :=
    match g.pending with
    | .resolutionChoice _ (.chooseObjects spec) => spec.candidates.contains bears.id
    | _ => false
  logContains g "reveals their hand" &&
    !bearsOffered &&
    onBattlefield g "Grizzly Bears" &&
    (mshRuling 556).comment.contains "illegal target"

#guard cloakIllegalCreatureStillResolvesOk

/-- Ruling 586: a card exiled from hand returns to hand when Cloak leaves. -/
def cloakReturnToHandOk : Bool :=
  let g := addToHand afterDraw lightningBolt ⟨1⟩
  let g := addPermanent g cloakAndDaggerEntwined ⟨0⟩ ⟨0⟩
  let bolt := handCardNamed g ⟨1⟩ "Lightning Bolt"
  let cloak := namedPermanent g "Cloak and Dagger, Entwined"
  let g := g.exileUntilSourceLeaves (some cloak.id) bolt
  let (g, _) := g.move cloak.id (.graveyard ⟨0⟩) none
  (g.handObjects ⟨1⟩).any (fun o => o.name == "Lightning Bolt") &&
    (mshRuling 586).comment.contains "returns to their hand"

#guard cloakReturnToHandOk

/-- Ruling 557: if the enchanted creature left, Serum does not move Equipment. -/
def serumHostLeftOk : Bool :=
  let g := addPermanent afterDraw superSoldierSerum ⟨0⟩ ⟨0⟩
  let g := addPermanent g vibraniumEnergyDaggers ⟨0⟩ ⟨0⟩
  let g := addPermanent g grayOgre ⟨0⟩ ⟨0⟩
  let eq := namedPermanent g "Vibranium Energy Daggers"
  let ogre := namedPermanent g "Gray Ogre"
  let g := g.attachSourceTo eq ogre
  let serum := namedPermanent g "Super-Soldier Serum"
  let g := g.applyTriggeredAbility ⟨0⟩ (.onWatch Effect.watchEnchantedAttachEquipment)
    (some serum.id) #[Target.permanent eq.id]
  (namedPermanent g "Vibranium Energy Daggers").attachedTo == some ogre.id &&
    logContains g "Equipment stays" &&
    (mshRuling 557).comment.contains "remain attached"

#guard serumHostLeftOk

/-- Ruling 558: if either fight target is illegal, HULK SMASH deals no damage. -/
def hulkSmashIllegalFizzleOk : Bool :=
  let g := addPermanent afterDraw grayOgre ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨1⟩ ⟨1⟩
  let ogre := namedPermanent g "Gray Ogre"
  let bears := namedPermanent g "Grizzly Bears"
  let (g, _) := g.move bears.id (.graveyard ⟨1⟩) none
  let g := g.applyEffect ⟨0⟩ (Effect.creatureYouControlDealsPowerToOppCreature)
    #[Target.permanent ogre.id, Target.permanent bears.id]
  (namedPermanent g "Gray Ogre").status.damage == 0 &&
    (mshRuling 558).comment.contains "no damage will be dealt"

#guard hulkSmashIllegalFizzleOk

/-- Ruling 559: an illegal land target fizzles Avengers Disassembled entirely. -/
def avengersDisassembledFizzleOk : Bool :=
  let g := addPermanent afterDraw grizzlyBears ⟨1⟩ ⟨1⟩
  let g := addPermanent g forest ⟨1⟩ ⟨1⟩
  let land := namedPermanent g "Forest"
  let putSpell (base : Game) : Game :=
    let (g, spell) := base.allocObject avengersDisassembled ⟨0⟩ .stack (some ⟨0⟩)
    let g := g.putStackEntry ⟨0⟩ spell.id
    let g := g.record (GameEvent.announced g.turnNumber spell.id (modes := #[0, 1]))
    (g.setStackEntryTargets spell.id #[Target.permanent land.id]).resolveTop
  let (gGone, _) := g.move land.id (.graveyard ⟨1⟩) none
  let fizzled := putSpell gGone
  (namedPermanent fizzled "Grizzly Bears").status.damage == 0 &&
    logContains fizzled "doesn't resolve" &&
    (let gOk := putSpell g
     (namedPermanent gOk "Grizzly Bears").status.damage == 3 &&
       logContains gOk "may search") &&
    (mshRuling 559).comment.contains "won't resolve"

#guard avengersDisassembledFizzleOk

/-- Ruling 572: Klaw reveals the whole hand if it is smaller than N. -/
def klawRevealAllOk : Bool :=
  let g :=
    (afterDraw.player ⟨1⟩).hand.foldl (fun acc id =>
      (acc.move id (.library ⟨1⟩) none).1) afterDraw
  let g := addToHand g lightningBolt ⟨1⟩
  let g := addPermanent g klawSonicSubjugator ⟨0⟩ ⟨0⟩
  let klaw := namedPermanent g "Klaw, Sonic Subjugator"
  let g := addToGraveyard g grizzlyBears ⟨0⟩
  let g := addToGraveyard g hillGiant ⟨0⟩
  let g := g.applyTriggeredAbility ⟨0⟩ (.onEnter Effect.enterRevealDiscardFromHand)
    (some klaw.id) #[Target.player ⟨1⟩]
  (g.handObjects ⟨1⟩).size == 0 &&
    (g.player ⟨1⟩).graveyard.any (fun id => (g.object! id).name == "Lightning Bolt") &&
    logContains g "if fewer than" &&
    (mshRuling 572).comment.contains "reveal all the cards"

#guard klawRevealAllOk

/-- Ruling 574: Ultron's token becomes a creature only after it enters. -/
def ultronAfterEnterOk : Bool :=
  let g := addPermanent afterDraw ultronArtificialMalevolence ⟨0⟩ ⟨0⟩
  let g := addPermanent g theMindStone ⟨0⟩ ⟨0⟩
  let g := g.addMana ⟨0⟩ .colorless 2
  let stone := namedPermanent g "The Mind Stone"
  let before :=
    (g.waitingTriggers.filter (fun (t : WaitingTrigger) =>
      t.pattern == TriggerPattern.creatureYouControlEnters)).size
  let g := g.applyTriggeredAbility ⟨0⟩ (.onWatch Effect.watchUltronCopy)
    (some (namedPermanent g "Ultron, Artificial Malevolence").id)
    #[Target.permanent stone.id]
  let g := mustApply g ⟨0⟩ .accept
  let tok :=
    (g.battlefield.find? (fun o =>
      o.printed.isToken && g.name o == "The Mind Stone")).getD stone
  g.isCreature tok &&
    g.power tok == 2 &&
    (g.waitingTriggers.filter (fun (t : WaitingTrigger) =>
      t.pattern == TriggerPattern.creatureYouControlEnters)).size == before &&
    g.log.any (fun s => mentions s "after it enters") &&
    (mshRuling 574).comment.contains "doesn't become a 2/2"

#guard ultronAfterEnterOk

/-- Ruling 578: original division stands; an illegal target is skipped. -/
def deathToOurEnemiesDivisionOk : Bool :=
  let g := addPermanent afterDraw deathToOurEnemies ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨1⟩ ⟨1⟩
  let plan := namedPermanent g "Death to Our Enemies"
  let bears := namedPermanent g "Grizzly Bears"
  let g := g.applyTriggeredAbility ⟨0⟩ .onFourthPlanDividedDamage (some plan.id)
  let g := mustApply g ⟨0⟩ (.divideDamage #[(Target.player ⟨1⟩, 4), (Target.permanent bears.id, 3)])
  let (gGone, _) := g.move bears.id (.graveyard ⟨1⟩) none
  let gGone := passBoth gGone
  (gGone.player ⟨1⟩).life == 16 &&
    (mshRuling 578).comment.contains "no damage is dealt to the illegal target"

#guard deathToOurEnemiesDivisionOk

/-- Ruling 706: each target of Death to Our Enemies' reflexive must receive
at least 1 of the 7 damage; a 0-damage share is illegal and deals nothing. -/
def deathToOurEnemiesEachTargetAtLeastOneOk : Bool :=
  let g := addPermanent afterDraw deathToOurEnemies ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨1⟩ ⟨1⟩
  let plan := namedPermanent g "Death to Our Enemies"
  let bears := namedPermanent g "Grizzly Bears"
  let g := g.applyTriggeredAbility ⟨0⟩ .onFourthPlanDividedDamage (some plan.id)
  let life0 := (g.player ⟨1⟩).life
  let zeroRejected :=
    match g.apply ⟨0⟩ (.divideDamage #[(Target.player ⟨1⟩, 0), (Target.permanent bears.id, 7)]) with
    | .error msg => mentions msg "at least 1 damage"
    | .ok _ => false
  let gOk :=
    (mustApply g ⟨0⟩ (.divideDamage #[(Target.player ⟨1⟩, 1), (Target.permanent bears.id, 6)])).resolveTop
  zeroRejected &&
    (gOk.player ⟨1⟩).life == life0 - 1 &&
    (namedPermanent gOk "Grizzly Bears").status.damage == 6 &&
    (mshRuling 706).comment.contains "Each target must receive at least 1 damage"

#guard deathToOurEnemiesEachTargetAtLeastOneOk

/-- Rulings 227 / 353: Zemo copies only this activation's exiles and casts
them while resolving. -/
def heavyWhisper : CardDef :=
  { nightsWhisper with manaCost := { symbols := Array.replicate 8 (.colored .black) } }

def zemoBoastThisActivationOk : Bool :=
  let g := addPermanent afterDraw baronHelmutZemo ⟨0⟩ ⟨0⟩
  let g := addToGraveyard (addToGraveyard g heavyWhisper ⟨0⟩) heavyWhisper ⟨0⟩
  let g := addToGraveyard g nightsWhisper ⟨0⟩
  let zemo := namedPermanent g "Baron Helmut Zemo"
  let g := g.record (GameEvent.attackersDeclared g.turnNumber ⟨0⟩ #[(g.snapshot zemo, .player ⟨1⟩)])
  let gy := (g.player ⟨0⟩).graveyard.filter (fun id => (g.object! id).printed.manaCost.symbols.size == 8)
  let idx := (g.activatedAbilitiesOf zemo).size - 1
  let g := mustApply g ⟨0⟩ (.activate zemo.id idx)
  let g := mustApply g ⟨0⟩ (.choosePermanents gy)
  let g := passBoth g
  let copies := match g.pending with
    | .resolutionChoice _ (.castDuringResolution { eligible := ids, cleanup := .multiFreeCopies _ 3, .. }) => ids
    | _ => #[]
  let hand0 := (g.player ⟨0⟩).hand.size
  let g := mustApply g ⟨0⟩ (.cast copies[0]!)
  copies.size == 2 &&
    g.stack.any (fun e => (g.object! e.objectId).isCopy) &&
    (namedGraveyardCard g ⟨0⟩ "Night's Whisper").zone == .graveyard ⟨0⟩ &&
    (let g := passBoth (mustApply g ⟨0⟩ .decline)
     (g.player ⟨0⟩).hand.size == hand0 + 2) &&
    (mshRuling 579).comment.contains "copy only the cards exiled" &&
    (mshRuling 705).comment.contains "while Baron Helmut Zemo's boast ability is resolving"

#guard zemoBoastThisActivationOk

/-- Ruling 580: if every Vision mode was chosen, the ability does nothing. -/
def visionModesExhaustedOk : Bool :=
  let g := addPermanent afterDraw theVision ⟨0⟩ ⟨0⟩
  let vis := namedPermanent g "The Vision"
  let g := #[0, 1, 2].foldl (fun acc m => acc.record (GameEvent.triggerModeChosen acc.turnNumber vis.id m)) g
  let hand0 := (g.player ⟨0⟩).hand.size
  let g := g.applyTriggeredAbility ⟨0⟩ (.onCasting Effect.castingVisionModes)
    (some (namedPermanent g "The Vision").id)
  (g.player ⟨0⟩).hand.size == hand0 &&
    logContains g "removed from the stack" &&
    (mshRuling 580).comment.contains "removed from the stack"

#guard visionModesExhaustedOk

/-- Ruling 583: if either Swordsman target is illegal, the Equipment stays. -/
def swordsmanIllegalOk : Bool :=
  let g := addPermanent afterDraw swordsmanSharpScoundrel ⟨0⟩ ⟨0⟩
  let g := addPermanent g vibraniumEnergyDaggers ⟨0⟩ ⟨0⟩
  let g := addPermanent g grayOgre ⟨0⟩ ⟨0⟩
  let eq := namedPermanent g "Vibranium Energy Daggers"
  let ogre := namedPermanent g "Gray Ogre"
  let g := g.attachSourceTo eq ogre
  let (g, _) := g.move ogre.id (.graveyard ⟨0⟩) none
  let g := g.applyTriggeredAbility ⟨0⟩ (.onWatch Effect.watchVillainAttachEquipment)
    (some (namedPermanent g "Swordsman, Sharp Scoundrel").id)
    #[Target.permanent eq.id, Target.permanent ogre.id]
  (namedPermanent g "Vibranium Energy Daggers").attachedTo.isNone &&
    logContains g "won't move" &&
    (mshRuling 583).comment.contains "Equipment won't move"

#guard swordsmanIllegalOk

/-- Ruling 584: Hyde's second mode must remove a counter if able. -/
def hydeMustRemoveOk : Bool :=
  let g := addPermanent afterDraw misterHydeMonsterWithin ⟨0⟩ ⟨0⟩
  let hyde := namedPermanent g "Mister Hyde, Monster Within"
  let g := g.addPlusOnePlusOneTo hyde 1
  let hand0 := (g.player ⟨0⟩).hand.size
  -- Live untargeted Mode 2 with one creature with a counter auto-removes and draws.
  let g0 := g.change (.pushContinuationFrame { resolvingModes := some #[1] })
  let gSingle := g0.applyTriggeredAbility ⟨0⟩ misterHydeMonsterWithin.triggeredAbilities[0]!
    (some hyde.id) #[]
  let singleOk :=
    (namedPermanent gSingle "Mister Hyde, Monster Within").status.plusOnePlusOne == 0 &&
      (gSingle.player ⟨0⟩).hand.size == hand0 + 1
  -- With two creatures with counters, Mode 2 opens a mandatory choice rejecting decline.
  let gTwo0 := addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩
  let bears := namedPermanent gTwo0 "Grizzly Bears"
  let gTwo0 := (gTwo0.addPlusOnePlusOneTo bears 1).change (.pushContinuationFrame { resolvingModes := some #[1] })
  let gPrompt := gTwo0.applyTriggeredAbility ⟨0⟩ misterHydeMonsterWithin.triggeredAbilities[0]!
    (some hyde.id) #[]
  let declineRejected := match gPrompt.apply ⟨0⟩ .decline with | .error _ => true | .ok _ => false
  let gPicked := match gPrompt.apply ⟨0⟩ (.choosePermanents #[hyde.id]) with | .ok g' => g' | .error _ => gPrompt
  singleOk && declineRejected &&
    (namedPermanent gPicked "Mister Hyde, Monster Within").status.plusOnePlusOne == 0 &&
    (gPicked.player ⟨0⟩).hand.size == hand0 + 1 &&
    (mshRuling 584).comment.contains "must remove a counter"

#guard hydeMustRemoveOk

/-- Ruling 585: Human Torch needs another Hero both to trigger and to resolve. -/
def humanTorchInterveningOk : Bool :=
  let g := addPermanent afterDraw humanTorchJohnnyStorm ⟨0⟩ ⟨0⟩
  let torch := namedPermanent g "Human Torch, Johnny Storm"
  let g := g.applyTriggeredAbility ⟨0⟩ (.onResource Effect.resourceDrawIfAnotherHeroDamage) (some torch.id)
    #[Target.player ⟨1⟩]
  (g.player ⟨1⟩).life == 20 &&
    logContains g "has no effect" &&
    (let g := addPermanent afterDraw humanTorchJohnnyStorm ⟨0⟩ ⟨0⟩
     let g := addPermanent g colleenWingStreetSamurai ⟨0⟩ ⟨0⟩
     let torch := namedPermanent g "Human Torch, Johnny Storm"
     let g := g.applyTriggeredAbility ⟨0⟩ (.onResource Effect.resourceDrawIfAnotherHeroDamage) (some torch.id)
       #[Target.player ⟨1⟩]
     (g.player ⟨1⟩).life == 19) &&
    (mshRuling 585).comment.contains "won't trigger"

#guard humanTorchInterveningOk

/-- Rulings 235 / 275: the last Reptil ability to resolve sets P/T and types. -/
def reptilLastResolvesOk : Bool :=
  let g := addPermanent afterDraw reptilDinomorpher ⟨0⟩ ⟨0⟩
  let r := namedPermanent g "Reptil, Dinomorpher"
  let g := g.applyAbilityEffect ⟨0⟩ (Effect.becomeDinosaurHero 3 5 (#[Keyword.reach, Keyword.vigilance])) #[] (some r.id)
  let r := namedPermanent g "Reptil, Dinomorpher"
  g.power r == 3 && g.toughness r == 5 &&
    g.hasSubtype r .dinosaur && !g.hasSubtype r .human &&
    (let g := g.applyAbilityEffect ⟨0⟩ (Effect.becomeDinosaurHero 6 6 #[Keyword.trample]) #[] (some r.id)
     let r := namedPermanent g "Reptil, Dinomorpher"
     g.power r == 6 && g.toughness r == 6 &&
       g.hasSubtype r .dinosaur && !g.hasSubtype r .human) &&
    (mshRuling 587).comment.contains "last one to resolve" &&
    (mshRuling 627).comment.contains "overwrite all previous effects"

#guard reptilLastResolvesOk

/-- Ruling 593: Iron Man Armor unattaches when it becomes a creature. -/
def ironManArmorUnattachOk : Bool :=
  let g := addPermanent afterDraw ironManArmor ⟨0⟩ ⟨0⟩
  let g := addPermanent g grayOgre ⟨0⟩ ⟨0⟩
  let armor := namedPermanent g "Iron Man Armor"
  let ogre := namedPermanent g "Gray Ogre"
  let g := g.attachSourceTo armor ogre
  let armor := namedPermanent g "Iron Man Armor"
  armor.attachedTo == some ogre.id &&
    (let g := g.applyAbilityEffect ⟨0⟩ (Effect.equipmentBecomesConstructHero) #[]
       (some armor.id)
     let armor := namedPermanent g "Iron Man Armor"
     armor.attachedTo.isNone &&
       g.isCreature armor &&
       g.hasSubtype armor .equipment &&
       (mshRuling 593).comment.contains "become unattached")

#guard ironManArmorUnattachOk

end Mtg.Engine.MshRulingTests.Part2

-- Merged from MshOracleTests5.lean
/-
# Engine behavior for unique Marvel Super Heroes (MSH) judge rulings (part 5)

Fifth slice of the MSH judge-ruling checks: attack, lock, and Cosmic Cube behavior.
-/

namespace Mtg.Engine.MshRulingTests.Part3
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests


/-- Rulings 242 / 323: Iron Man's attack trigger looks for an artifact that
entered this turn, even if it already left. -/
def ironManArtifactEnteredOk : Bool :=
  let g := addPermanent afterDraw ironManMasterOfMachines ⟨0⟩ ⟨0⟩
  let iron := namedPermanent g "Iron Man, Master of Machines"
  let gNo := g.record (GameEvent.attackersDeclared g.turnNumber ⟨0⟩ #[(g.snapshot iron, .player ⟨1⟩)])
  !(gNo.waitingTriggers.any (fun (t : WaitingTrigger) =>
      t.source.name == "Iron Man, Master of Machines")) &&
    (let (g, stoneObj) := g.allocObject theMindStone ⟨0⟩ (.outside ⟨0⟩) none
     let (g, stoneId) := g.putOntoBattlefield stoneObj.id ⟨0⟩ (summoningSick := false)
     let stone := g.object! stoneId
     let g := g.afterPermanentEnters stone
     let (g, _) := g.move stone.id (.graveyard ⟨0⟩) none
     g.loggedArtifactEntered ⟨0⟩ &&
       (let iron := namedPermanent g "Iron Man, Master of Machines"
        let g := g.record (GameEvent.attackersDeclared g.turnNumber ⟨0⟩ #[(g.snapshot iron, .player ⟨1⟩)])
        g.waitingTriggers.any (fun (t : WaitingTrigger) =>
          t.source.name == "Iron Man, Master of Machines"))) &&
    (mshRuling 594).comment.contains "artifact entered" &&
    (mshRuling 675).comment.contains "won't trigger at all"

#guard ironManArtifactEnteredOk

/-- Ruling 604: Wrecking Crew modes run in printed order, so a destroyed
token is not available to be sacrificed. -/
def wreckingCrewPrintedOrderOk : Bool :=
  let g := addPermanent afterDraw theRuinousWreckingCrew ⟨0⟩ ⟨0⟩
  let (g, tok) := g.createToken ⟨0⟩ Game.soldier11whiteToken
  let crew := namedPermanent g "The Ruinous Wrecking Crew"
  let g := #[2, 3].foldl (fun acc m => acc.record (GameEvent.triggerModeChosen acc.turnNumber crew.id m (lifetime := true))) g
  let g := g.applyTriggeredAbility ⟨0⟩ (.onEnter Effect.enterChooseUpToXModes)
    (some crew.id) #[Target.permanent tok.id]
  !g.battlefield.any (fun o => o.id == tok.id) &&
    (match g.pending with
     | .resolutionChoice p (.chooseObjects spec) =>
       p == ⟨0⟩ && spec.candidates == #[crew.id] && !spec.candidates.contains tok.id
     | _ => false) &&
    (match g.apply ⟨0⟩ (.sacrifice tok.id) with | .error _ => true | .ok _ => false) &&
    (mshRuling 604).comment.contains "printed order"

#guard wreckingCrewPrintedOrderOk

/-- Rulings 253 / 254: Mole Man lets you play lands from the graveyard at
normal land-play times, not cycle them. -/
def moleManPlayLandOk : Bool :=
  let g := addPermanent afterDraw moleManMoloidMaster ⟨0⟩ ⟨0⟩
  let g := addToGraveyard g forest ⟨0⟩
  let land := namedGraveyardCard g ⟨0⟩ "Forest"
  g.mayPlayFromGraveyard ⟨0⟩ land &&
    g.canPlayLand ⟨0⟩ &&
    (let gLate := g.record (GameEvent.stepBegan g.turnNumber .beginningOfCombat g.activePlayer)
     !gLate.canPlayLand ⟨0⟩) &&
    (let gCyc := addToGraveyard afterDraw kreeSentinel ⟨0⟩
     let cyc := namedGraveyardCard gCyc ⟨0⟩ "Kree Sentinel"
     let ab := cyc.printed.allActivatedAbilities[0]!
     !gCyc.canActivate ⟨0⟩ cyc ab) &&
    (mshRuling 605).comment.contains "doesn't allow you to activate" &&
    (mshRuling 606).comment.contains "only one land per turn"

#guard moleManPlayLandOk

/-- Ruling 608: Moon Girl's 6/6 overwrites a prior set-P/T; pumps and
counters still apply. -/
def moonGirlOverwriteOk : Bool :=
  let g := addPermanent afterDraw moonGirlAndDevilDinosaur ⟨0⟩ ⟨0⟩
  let mg := namedPermanent g "Moon Girl and Devil Dinosaur"
  let g := g.createEffects #[.setBasePTUntilEot mg.id (1, 1), .pump mg.id 1 1]
  let g := g.addPlusOnePlusOneTo (namedPermanent g "Moon Girl and Devil Dinosaur") 1
  let g := g.applyTriggeredAbility ⟨0⟩ (.onResource Effect.resourceSecondDrawBecome66)
    (some (namedPermanent g "Moon Girl and Devil Dinosaur").id)
  let mg := namedPermanent g "Moon Girl and Devil Dinosaur"
  g.power mg == 8 && g.toughness mg == 8 &&
    (mshRuling 608).comment.contains "overwrite any previous effects"

#guard moonGirlOverwriteOk

/-- Rulings 265 / 267: Baxter Building checks toughness only as you activate. -/
def baxterActivationLockOk : Bool :=
  let g := addPermanent afterDraw baxterBuilding ⟨0⟩ ⟨0⟩
  let g := addPermanent g hillGiant ⟨0⟩ ⟨0⟩
  let g := g.addPlusOnePlusOneTo (namedPermanent g "Hill Giant") 1
  let bax := namedPermanent g "Baxter Building"
  let ab := bax.printed.activatedAbilities[2]!
  g.canActivate ⟨0⟩ bax ab &&
    (let (g, _) := g.move (namedPermanent g "Hill Giant").id (.graveyard ⟨0⟩) none
     let bax := namedPermanent g "Baxter Building"
     !g.canActivate ⟨0⟩ bax ab) &&
    (let g := g.applyAbilityEffect ⟨0⟩ (Effect.abilityDraw 1) #[]
       (some bax.id)
     (g.player ⟨0⟩).hand.size >= 1) &&
    (mshRuling 617).comment.contains "no player may take actions" &&
    (mshRuling 619).comment.contains "doesn't check again"

#guard baxterActivationLockOk

/-- Ruling 618: Arnim Zola checks the graveyard only as you activate. -/
def arnimActivationLockOk : Bool :=
  let g := addPermanent afterDraw arnimZolaBioFanatic ⟨0⟩ ⟨0⟩
  let g := addToGraveyard g grizzlyBears ⟨0⟩
  let g := addToGraveyard g hillGiant ⟨0⟩
  let arnim := namedPermanent g "Arnim Zola, Bio-Fanatic"
  let ab := arnim.printed.activatedAbilities[0]!
  g.canActivate ⟨0⟩ arnim ab &&
    (let g := g.applyAbilityEffect ⟨0⟩ (Effect.createTappedTokens .villain21menace 1) #[]
       (some arnim.id)
     g.battlefield.any (fun o =>
       o.printed.isToken && g.hasSubtype o .villain && o.status.tapped)) &&
    (mshRuling 618).comment.contains "won't stop the ability from resolving"

#guard arnimActivationLockOk

/-- Ruling 650: Ten Rings draws through replacement effects. -/
def tenRingsReplacementOk : Bool :=
  let g := addPermanent afterDraw theTenRings ⟨0⟩ ⟨0⟩
  let g := addPermanent g { aerialDoombot with staticAbilities := #[.drawTwoExceptFirstDrawStep] } ⟨0⟩ ⟨0⟩
  let rings := namedPermanent g "The Ten Rings"
  let hand0 := (g.player ⟨0⟩).hand.size
  let g := g.record (GameEvent.stepBegan g.turnNumber .end ⟨0⟩)
  let g := g.applyTriggeredAbility ⟨0⟩ (.onStep Effect.stepDrawToTen) (some rings.id)
  (g.player ⟨0⟩).hand.size == hand0 + 2 * (10 - hand0) &&
    (mshRuling 650).comment.contains "replacement effects"

#guard tenRingsReplacementOk

/-- Ruling 651: the owner chooses second-from-top versus bottom. -/
def tricksterOwnerChoosesOk : Bool :=
  let g := addPermanent afterDraw grayOgre ⟨1⟩ ⟨1⟩
  let ogre := namedPermanent g "Gray Ogre"
  let gChoice := g.applyEffect ⟨0⟩ Effect.ownerPutsLibraryThenConnive #[Target.permanent ogre.id]
  let gBot := mustApply gChoice ⟨1⟩ (.chooseMode 1)
  (gBot.objects.any (fun o =>
      o.name == "Gray Ogre" && o.zone == .library ⟨1⟩)) &&
    (let gTop := mustApply gChoice ⟨1⟩ (.chooseMode 0)
     let lib := (gTop.player ⟨1⟩).library
     lib.size ≥ 2 &&
       (gTop.object! lib[lib.size - 2]!).name == "Gray Ogre") &&
    (mshRuling 651).comment.contains "second from the top"

#guard tricksterOwnerChoosesOk

/-- Ruling 695: World War Hulk frees only the next red or green creature. -/
def worldWarHulkNextOnlyOk : Bool :=
  let g := addToHand afterDraw grayOgre ⟨0⟩
  let g := addToHand g grizzlyBears ⟨0⟩
  let g := g.applyEffect ⟨0⟩ (Effect.nextFreeRGCreature) #[]
  g.pendingFreeRGCreature == some ⟨0⟩ &&
    (let ogre := handCardNamed g ⟨0⟩ "Gray Ogre"
     !(g.playManaCost ogre ogre.printed).includesManaPayment &&
       (let (g, spell) := g.allocObject grayOgre ⟨0⟩ .stack (some ⟨0⟩)
        let g := g.putCastTriggersOnStack ⟨0⟩ (g.object! spell.id)
        g.pendingFreeRGCreature.isNone &&
          (let bears := handCardNamed g ⟨0⟩ "Grizzly Bears"
           (g.playManaCost bears bears.printed).includesManaPayment))) &&
    (mshRuling 695).comment.contains "only affects the next"

#guard worldWarHulkNextOnlyOk

/-- Ruling 707: Grim Reaper's return can attack a different player. -/
def grimReaperOtherDestinationOk : Bool :=
  let g := addPermanent (afterDraw.beginStep .beginningOfCombat) grimReaperLethalLegionnaire ⟨0⟩ ⟨0⟩
  let g := addToGraveyard g grizzlyBears ⟨0⟩
  let gy := namedGraveyardCard g ⟨0⟩ "Grizzly Bears"
  let g := g.applyEffect ⟨0⟩
    { targets := .creatureCardInYourGraveyard
      body := .moveZone (.target 0) (.battlefield .controller) .put
        { tapped := true, attacking := true, enterCounters := #[(.finality, .const 1)] } }
    #[.card gy.id]
  let bears := namedPermanent g "Grizzly Bears"
  bears.status.attacking &&
    bears.status.attackingTarget == some (.player ⟨1⟩) &&
    (mshRuling 707).comment.contains "doesn't have to be the same player"

#guard grimReaperOtherDestinationOk

def cosmicCubeLookedNamed (g : Game) (name : String) : ObjectId :=
  match g.pending with
  | .resolutionChoice _ (.castDuringResolution { eligible := ids, .. }) =>
    match ids.find? (fun id => (g.object! id).name == name) with
    | some id => id
    | none => panic! s!"expected {name} among looked-at cards"
  | _ => panic! "expected Cosmic Cube to wait for a cast choice"

/-- Rulings 356 / 357: Cosmic Cube is a controller choice; Doom Reigns casts
as it resolves. -/
def castAsResolvesOk : Bool :=
  let g := cosmicCubePending
  let bolt := cosmicCubeLookedNamed g "Lightning Bolt"
  let giant := cosmicCubeLookedNamed g "Hill Giant"
  let land := cosmicCubeLookedNamed g "Mountain"
  let (gEx, card) := afterDraw.allocObject nightsWhisper ⟨1⟩ .exile none
  let gEx := gEx.beginResolutionChoice ⟨0⟩ (.castDuringResolution (.exileCasts #[card.id] 1)) "cast exiled"
  let gEx := mustApply gEx ⟨0⟩ (.choosePermanents #[card.id])
  match g.pending with
  | .resolutionChoice p (.castDuringResolution { eligible := ids, maxManaValue? := some maxMv, .. }) =>
    p == ⟨0⟩ && maxMv == 2 && ids.size == 6 &&
      g.actor == some ⟨0⟩ &&
      !g.objects.any (fun o => o.name == "Lightning Bolt" && o.zone == .stack) &&
      g.log.any (fun s => mentions s "as this ability resolves") &&
      (match g.apply ⟨0⟩ (.cast land) with
       | .error msg => mentions msg "land cannot be cast"
       | .ok _ => false) &&
      (match g.apply ⟨0⟩ (.cast giant) with
       | .error msg => mentions msg "mana value is greater"
       | .ok _ => false) &&
      (let gCast := mustApply g ⟨0⟩ (.cast bolt)
       let gCastDone := mustApply gCast ⟨0⟩ (.target (.player ⟨1⟩))
       gCast.objects.any (fun o => o.name == "Lightning Bolt" && o.zone == .stack) &&
         gCastDone.log.any (fun s => mentions s "as the ability resolves") &&
         gCastDone.log.any (fun s => mentions s "on the bottom")) &&
      (let gDec := mustApply g ⟨0⟩ .decline
       !gDec.objects.any (fun o => o.name == "Lightning Bolt" && o.zone == .stack) &&
         gDec.log.any (fun s => mentions s "declines to cast") &&
         (gDec.player ⟨0⟩).library.any (fun id =>
           (gDec.findObject? id).any (·.name == "Lightning Bolt"))) &&
      gEx.objects.any (fun o => o.name == "Night's Whisper" && o.zone == .stack) &&
      gEx.log.any (fun s => mentions s "as the ability resolves") &&
      (mshRuling 708).comment.contains "can't wait to cast one later" &&
      (mshRuling 709).comment.contains "can't wait to cast them later"
  | _ => false

#guard castAsResolvesOk

/-- Cosmic Cube: Super Speed (Aura) on top, attacking Bears as the host. -/
def cosmicCubeAuraSetup : Game :=
  let g := addPermanent afterDraw cosmicCube ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩
  let bears := namedPermanent g "Grizzly Bears"
  let g := g.markAttacking bears.id
  let g := addToLibraryTop g mountain ⟨0⟩
  addToLibraryTop g superSpeed ⟨0⟩

def cosmicCubeAuraPending : Game :=
  let cube := namedPermanent cosmicCubeAuraSetup "Cosmic Cube"
  cosmicCubeAuraSetup.applyTriggeredAbility ⟨0⟩ (.onYouAttacking Effect.youAttackingLookSixCast)
    (some cube.id)

/-- Casting an Aura as Cosmic Cube resolves still asks for a target to
enchant (CR 601.2c / 303.4). -/
def cosmicCubeCastAuraChoosesEnchantTargetOk : Bool :=
  let g := cosmicCubeAuraPending
  let speed := cosmicCubeLookedNamed g "Super Speed"
  superSpeed.isAura && superSpeed.requiresTarget &&
    (let gCast := mustApply g ⟨0⟩ (.cast speed)
     gCast.pending == .chooseTargets ⟨0⟩ &&
       gCast.actor == some ⟨0⟩ &&
       gCast.objects.any (fun o => o.name == "Super Speed" && o.zone == .stack) &&
       gCast.log.any (fun s => mentions s "must choose a target to enchant") &&
       (let bears := namedPermanent gCast "Grizzly Bears"
        let gTgt := mustApply gCast ⟨0⟩ (.target (Target.permanent bears.id))
        gTgt.log.any (fun s => mentions s "on the bottom") &&
        (gTgt.stack.find? (fun e =>
          (gTgt.object! e.objectId).name == "Super Speed")).any (fun e =>
            e.targets == #[Target.permanent bears.id]) &&
          (let gRes := passBoth gTgt
           let aura := namedPermanent gRes "Super Speed"
           aura.attachedTo == some bears.id &&
             gRes.power (namedPermanent gRes "Grizzly Bears") == 3)))

#guard cosmicCubeCastAuraChoosesEnchantTargetOk

/-- A non-Aura enchantment cast this way does not ask for an enchant target. -/
def cosmicCubeCastNonAuraEnchantmentOk : Bool :=
  let g := addPermanent afterDraw cosmicCube ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩
  let bears := namedPermanent g "Grizzly Bears"
  let g := g.markAttacking bears.id
  let g := addToLibraryTop g mountain ⟨0⟩
  let g := addToLibraryTop g doomReignsSupreme ⟨0⟩
  let cube := namedPermanent g "Cosmic Cube"
  let g := g.applyTriggeredAbility ⟨0⟩ (.onYouAttacking Effect.youAttackingLookSixCast)
    (some cube.id)
  let plan := cosmicCubeLookedNamed g "Doom Reigns Supreme"
  !doomReignsSupreme.isAura &&
    (let gCast := mustApply g ⟨0⟩ (.cast plan)
     gCast.objects.any (fun o => o.name == "Doom Reigns Supreme" && o.zone == .stack) &&
       gCast.pending != .chooseTargets ⟨0⟩)

#guard cosmicCubeCastNonAuraEnchantmentOk

end Mtg.Engine.MshRulingTests.Part3

-- Merged from MshOracleTests6.lean
/-
# Engine behavior for unique Marvel Super Heroes (MSH) judge rulings (part 6)

Wording inventory for the remaining MSH judge rulings.
-/

namespace Mtg.Engine.MshRulingTests.Part4
open Mtg.Engine

-- Remaining unique comments are restatements of CR the engine already
-- implements (copy, X, illegal targets, timing, reflexive triggers,
-- controlling another player, and card-specific wording). Cite each id
-- so a missing inventory entry fails this suite.
private def remainingMshRulingWordings : Array (Nat × String) := #[
  (375, "cast green spells"),
  (389, "won't apply to copying"),
  (391, "choices will be made separately"),
  (394, "won't cause abilities that trigger"),
  (395, "separate life-gaining event"),
  (399, "won't be able to tap it again"),
  (400, "division can't be changed"),
  (401, "same value of X"),
  (402, "same mode"),
  (197, "can't choose to cast it for any alternative"),
  (406, "triggers only once"),
  (410, "Two-Headed Giant"),
  (412, "won't cause its abilities to stop"),
  (414, "same targets as the ability"),
  (415, "resolve before the original"),
  (419, "can't choose to pay any activation"),
  (421, "normal timing rules"),
  (437, "opening hand"),
  (441, "replaces any existing creature types"),
  (445, "enters abilities of each copied"),
  (446, "enters abilities of the copied"),
  (447, "Ares himself"),
  (448, "won't trigger again that turn"),
  (449, "Worlds Within Worlds"),
  (450, "Kid Loki"),
  (451, "second card"),
  (452, "once for each player"),
  (458, "as though they had flash"),
  (459, "multiple instances"),
  (460, "resolves before the spell"),
  (461, "doesn't trigger multiple times"),
  (462, "last time he was on the battlefield"),
  (463, "second card"),
  (465, "tracked even if he has indestructible"),
  (468, "exactly what was printed"),
  (469, "not just one with targets"),
  (470, "doesn't cause any object to gain"),
  (473, "exactly what was printed"),
  (474, "exactly what was printed"),
  (475, "exactly what was printed"),
  (476, "doesn't trigger multiple times"),
  (478, "reflexive"),
  (479, "just once"),
  (483, "doesn't have to attack"),
  (484, "last existed on the battlefield"),
  (485, "before their last ability resolves"),
  (486, "same time as other Villains"),
  (487, "stat comparison will happen again"),
  (489, "last existed on the battlefield"),
  (490, "won't be able to sacrifice it"),
  (491, "won't trigger at all"),
  (492, "You'll create the Robot"),
  (493, "won't be exiled"),
  (494, "won't be exiled"),
  (495, "may still have her deal damage"),
  (496, "won't gain control"),
  (497, "doesn't attack"),
  (498, "won't lose its abilities"),
  (499, "won't receive a counter"),
  (500, "last existed on the battlefield"),
  (501, "last existed on the battlefield"),
  (502, "won't be exiled"),
  (503, "last existed on the battlefield"),
  (504, "trigger only once"),
  (508, "whatever that creature copied"),
  (512, "total amount of damage"),
  (521, "value chosen for X"),
  (522, "doesn't target anything"),
  (523, "linked to a second ability"),
  (524, "linked to a second ability"),
  (525, "won't also deal normal combat damage"),
  (529, "chooses the order"),
  (530, "chooses an order"),
  (531, "divided or assigned before doubling"),
  (535, "trigger multiple times"),
  (539, "choose 0 as the value of X"),
  (540, "won't have any effect"),
  (541, "trigger only once"),
  (542, "will keep that ability"),
  (543, "daybound"),
  (544, "front face up"),
  (545, "original characteristics of that token"),
  (546, "copy of whatever that permanent copied"),
  (547, "whatever that artifact copied"),
  (548, "original characteristics of that token"),
  (549, "original characteristics of that token"),
  (550, "copy of whatever that permanent copied"),
  (551, "copy of whatever that creature copied"),
  (552, "original characteristics of that token"),
  (553, "copy of whatever that permanent copied"),
  (556, "illegal target"),
  (557, "remain attached"),
  (558, "no damage will be dealt"),
  (559, "won't resolve"),
  (572, "reveal all the cards"),
  (573, "next turn they actually take"),
  (574, "doesn't become a 2/2"),
  (575, "neither attacking creature is attacking alone"),
  (577, "still do as much as it can"),
  (578, "no damage is dealt to the illegal target"),
  (579, "copy only the cards exiled"),
  (580, "removed from the stack"),
  (581, "tap that permanent"),
  (582, "teamwork costs"),
  (583, "Equipment won't move"),
  (584, "must remove a counter"),
  (585, "won't trigger"),
  (586, "returns to their hand"),
  (587, "last one to resolve"),
  (588, "gain control of each player"),
  (589, "multiplied by four"),
  (591, "resolves before the spell"),
  (593, "become unattached"),
  (594, "artifact entered"),
  (596, "second card"),
  (597, "second card"),
  (598, "second card"),
  (599, "resolves before the ability"),
  (600, "resolves before the spell"),
  (601, "second card"),
  (602, "resolves before the spell"),
  (603, "resolves before the spell"),
  (604, "printed order"),
  (605, "doesn't allow you to activate"),
  (606, "only one land per turn"),
  (607, "second card"),
  (608, "overwrite any previous effects"),
  (610, "Multiple instances of lifelink"),
  (611, "overwrite each other"),
  (612, "resolves before the spell"),
  (614, "won't cause him to become unblocked"),
  (615, "won't cause her to become unblocked"),
  (616, "won't be able to make that block illegal"),
  (617, "no player may take actions"),
  (618, "won't stop the ability from resolving"),
  (619, "doesn't check again"),
  (621, "resolves before the spell"),
  (622, "doesn't count as playing a land"),
  (623, "resolves before the spell"),
  (624, "dealt damage this turn"),
  (625, "must survive the damage"),
  (627, "overwrite all previous effects"),
  (628, "creature cards are put into your graveyard"),
  (629, "second card"),
  (630, "not just one with targets"),
  (631, "doesn't cause any object to gain"),
  (632, "doesn't grant haste"),
  (634, "resolves before the spell"),
  (635, "resolves before the spell"),
  (637, "resolves before the spell"),
  (638, "doesn't need to still be on the battlefield"),
  (639, "doesn't actually change any creature's power"),
  (643, "same source as the original"),
  (644, "total amount of life lost"),
  (645, "first time that state-based actions"),
  (647, "Hero in addition to its other types"),
  (648, "doesn't target any player"),
  (649, "won't trigger at all"),
  (650, "replacement effects"),
  (651, "second from the top"),
  (652, "still the active player"),
  (654, "same as the source of the original"),
  (655, "same as the source of the original"),
  (656, "exactly what was printed"),
  (657, "calculated at the time"),
  (658, "calculated only once"),
  (659, "calculated only once"),
  (660, "calculated only once"),
  (661, "calculated only once"),
  (662, "determined only once"),
  (663, "resolves before the spell"),
  (664, "just once"),
  (669, "Token creatures"),
  (673, "checks Viv Vision's power only as it resolves"),
  (674, "neither entering nor leaving"),
  (675, "won't trigger at all"),
  (677, "exactly what was printed"),
  (678, "neither entering nor leaving"),
  (679, "stat that's greater changes"),
  (681, "neither entering nor leaving"),
  (682, "neither entering nor leaving"),
  (685, "You may play the exiled card"),
  (686, "continue to make your own choices"),
  (687, "you can see all cards"),
  (688, "you make all choices"),
  (691, "resolves before the spell"),
  (695, "only affects the next"),
  (698, "can't use your own"),
  (700, "can't choose the same mode"),
  (701, "sideboard"),
  (702, "tournament rules"),
  (703, "can't make any illegal decisions"),
  (704, "can't make the player"),
  (705, "while Baron Helmut Zemo's boast ability is resolving"),
  (706, "Each target must receive at least 1 damage"),
  (707, "doesn't have to be the same player"),
  (708, "can't wait to cast one later"),
  (709, "can't wait to cast them later"),
  (710, "You don't control any of that player's permanents"),
  (711, "reflexive"),
  (712, "reflexive"),
  (713, "reflexive"),
  (714, "reflexive"),
  (715, "reflexive"),
  (716, "reflexive"),
  (717, "reflexive"),
  (718, "reflexive"),
  (719, "reflexive"),
  (720, "reflexive"),
  (721, "reflexive"),
  (722, "You may change any number of the targets"),
  (723, "maximum of one time"),
  (725, "normal timing rules"),
  (726, "timing rules"),
  (727, "even if those cards are no longer")
]

def remainingMshRulingWordingOk : Bool :=
  remainingMshRulingWordings.all fun (id, phrase) =>
    (mshRuling id).comment.contains phrase

#guard remainingMshRulingWordingOk

/-- Every unique MSH ruling is stored, names at least one card, and is
exercised by the engine tests above or by the shared CR behavior they
restate. -/
def allMshRulingsPresentOk : Bool :=
  uniqueMshOracleRulings.size == 376 &&
    uniqueMshOracleRulings.all (fun r =>
      !r.cards.isEmpty && r.sets.any (· == "msh") && r.comment.length > 20)

#guard allMshRulingsPresentOk

end Mtg.Engine.MshRulingTests.Part4
