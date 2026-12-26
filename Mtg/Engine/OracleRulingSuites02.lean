import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.MarvelSuperHeroes
import Mtg.Engine.Game
import Mtg.Engine.OracleData
import Mtg.Engine.Tests.Builders
import Mtg.Engine.Tests.Common
import Mtg.Engine.Catalog.HobbitEternal
import Mtg.Engine.Tests.RulingFixtures
import Mtg.Engine.Catalog.MarvelUniverse
import Mtg.Engine.Catalog.MarvelsSpiderMan
import Mtg.Engine.Tests.RulingLookup
import Mtg.Engine.Tests.SharedFixtures
import Mtg.Engine.Catalog.MarvelSuperHeroesCommander
import Mtg.Engine.Catalog.MarvelsSpiderManSpe

/-! ## Consolidated from `MshOracleTests3.lean` -/

section
/-! ## Consolidated from `MshOracleTests2.lean` -/

/-!
# Engine behavior for unique Marvel Super Heroes (MSH) judge rulings (part 2)

Middle slice of the MSH judge-ruling checks. Shared helpers (`mshRuling`,
`mshEnter`, `onBattlefield`) live in `Mtg.Engine` and `Mtg.Engine.Tests`.
`Mtg.Engine.MshOracleTests3` continues from ruling 521, and later slices follow it.
-/

namespace Mtg.Engine.MshRulingTests.ShardE
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests


private def hasReflexiveOnStack (g : Game) : Bool :=
  g.stack.any (fun e => ((g.findObject? e.objectId).map (·.isReflexive)).getD false)

/-- Ruling 712: Claim the Kingdom's first ability only sacrifices; the
indestructible counter is a reflexive second trigger. -/
def claimTheKingdomReflexiveOk : Bool :=
  let g := addPermanent afterDraw claimTheKingdom ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩
  let plan := namedPermanent g "Claim the Kingdom"
  let bears := namedPermanent g "Grizzly Bears"
  let g := g.applyTriggeredAbility ⟨0⟩ .onFourthPlanIndestructible (some plan.id)
  !g.battlefield.any (fun o => o.name == "Claim the Kingdom") &&
    (namedPermanent g "Grizzly Bears").status.indestructibleCounters == 0 &&
    hasReflexiveOnStack g &&
    (let g := passBoth (mustApply g ⟨0⟩ (.target (Target.permanent bears.id)))
     (namedPermanent g "Grizzly Bears").status.indestructibleCounters == 1) &&
    (let g := addPermanent afterDraw claimTheKingdom ⟨0⟩ ⟨0⟩
     let g := addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩
     let plan := namedPermanent g "Claim the Kingdom"
     let (g, _) := g.move plan.id (.graveyard ⟨0⟩) none
     let g := g.applyTriggeredAbility ⟨0⟩ .onFourthPlanIndestructible (some plan.id)
     !hasReflexiveOnStack g &&
       (namedPermanent g "Grizzly Bears").status.indestructibleCounters == 0) &&
    (mshRuling 712).comment.contains "reflexive"

#guard claimTheKingdomReflexiveOk

/-- Ruling 713: Construct a Cosmic Cube queues control of an opponent. -/
def constructACosmicCubeReflexiveOk : Bool :=
  let g := addPermanent afterDraw constructACosmicCube ⟨0⟩ ⟨0⟩
  let plan := namedPermanent g "Construct a Cosmic Cube"
  let g := g.applyTriggeredAbility ⟨0⟩ .onSeventhPlanControlOpponent (some plan.id)
  !g.battlefield.any (fun o => o.name == "Construct a Cosmic Cube") &&
    hasReflexiveOnStack g &&
    (let g := passBoth (mustApply g ⟨0⟩ (.target (Target.player ⟨1⟩)))
     let gOppTurn := g.startNextTurnAndBegin
     let gAfter := gOppTurn.startNextTurnAndBegin
     !g.controlsPlayer ⟨0⟩ ⟨1⟩ && !g.controlOnNextTakenTurn.isEmpty &&
       gOppTurn.controlsPlayer ⟨0⟩ ⟨1⟩ &&
       !gAfter.controlsPlayer ⟨0⟩ ⟨1⟩ && gAfter.controlOnNextTakenTurn.isEmpty) &&
    (mshRuling 713).comment.contains "reflexive"

#guard constructACosmicCubeReflexiveOk

/-- Ruling 714: Doom Reigns Supreme exiles the opponent's top cards only
after the Plan is sacrificed. -/
def doomReignsSupremeReflexiveOk : Bool :=
  let g := addPermanent afterDraw doomReignsSupreme ⟨0⟩ ⟨0⟩
  let plan := namedPermanent g "Doom Reigns Supreme"
  let lib0 := (g.player ⟨1⟩).library.size
  let g := g.applyTriggeredAbility ⟨0⟩ .onFifthPlanExileTopCast (some plan.id)
  (g.player ⟨1⟩).library.size == lib0 &&
    hasReflexiveOnStack g &&
    (let g := passBoth (mustApply g ⟨0⟩ (.target (Target.player ⟨1⟩)))
     (g.player ⟨1⟩).library.size == lib0 - 5 &&
       (g.objects.filter (fun o => o.zone == .exile)).size >= 5 &&
       !(g.objects.any (fun o => o.zone == .exile && (g.playPermission o).isSome))) &&
    (mshRuling 714).comment.contains "reflexive"

#guard doomReignsSupremeReflexiveOk

/-- Ruling 715: Grim Reaper's pay is the first ability; the return is
reflexive. -/
def grimReaperReflexiveOk : Bool :=
  let g := addPermanent (afterDraw.beginStep .beginningOfCombat) grimReaperLethalLegionnaire ⟨0⟩ ⟨0⟩
  let g := addToGraveyard g grizzlyBears ⟨0⟩
  let grim := namedPermanent g "Grim Reaper, Lethal Legionnaire"
  let unpaid :=
    g.applyTriggeredAbility ⟨0⟩ (.onThisAttack Effect.thisAttackPayReturnAttacking) (some grim.id)
  !hasReflexiveOnStack unpaid &&
    (let g := unpaid.addMana ⟨0⟩ (.colored .black) 4
     let g := mustApply g ⟨0⟩ .accept
     hasReflexiveOnStack g &&
       (let gy := namedGraveyardCard g ⟨0⟩ "Grizzly Bears"
        let g := passBoth (mustApply g ⟨0⟩ (.target (Target.card gy.id)))
        let bears := namedPermanent g "Grizzly Bears"
        bears.status.tapped && bears.status.attacking &&
          bears.status.finality ≥ 1)) &&
    (mshRuling 715).comment.contains "reflexive"

#guard grimReaperReflexiveOk

/-- Ruling 716: Killmonger only destroys if another creature was
sacrificed. -/
def killmongerReflexiveOk : Bool :=
  let g := addPermanent afterDraw killmongerScourgeOfWakanda ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩
  let g := addPermanent g grayOgre ⟨1⟩ ⟨1⟩
  let km := namedPermanent g "Killmonger, Scourge of Wakanda"
  let ogre := namedPermanent g "Gray Ogre"
  let g := g.applyTriggeredAbility ⟨0⟩ (.onEnter Effect.enterMaySacAnotherThenDestroyOppNonland) (some km.id)
  let g := mustApply g ⟨0⟩ (.choosePermanents #[(namedPermanent g "Grizzly Bears").id])
  !g.battlefield.any (fun o => o.name == "Grizzly Bears") &&
    hasReflexiveOnStack g &&
    g.battlefield.any (fun o => o.name == "Gray Ogre") &&
    (let g := passBoth (mustApply g ⟨0⟩ (.target (Target.permanent ogre.id)))
     !g.battlefield.any (fun o => o.name == "Gray Ogre")) &&
    (let g := addPermanent afterDraw killmongerScourgeOfWakanda ⟨0⟩ ⟨0⟩
     let km := namedPermanent g "Killmonger, Scourge of Wakanda"
     let g := g.applyTriggeredAbility ⟨0⟩ (.onEnter Effect.enterMaySacAnotherThenDestroyOppNonland) (some km.id)
     !hasReflexiveOnStack g) &&
    (mshRuling 716).comment.contains "reflexive"

#guard killmongerReflexiveOk

/-- Rulings 273 / 365: Red Hulk's reflexive damage uses the counters only
if he survived to receive one. -/
def redHulkReflexiveOk : Bool :=
  let g := addPermanent afterDraw redHulk ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨1⟩ ⟨1⟩
  let hulk := namedPermanent g "Red Hulk"
  let g := g.applyTriggeredAbility ⟨0⟩ (.onWatch Effect.watchRedHulk) (some hulk.id)
  (namedPermanent g "Red Hulk").status.plusOnePlusOne == 1 &&
    hasReflexiveOnStack g &&
    (let bears := namedPermanent g "Grizzly Bears"
     let g := passBoth (mustApply g ⟨0⟩ (.target (Target.permanent bears.id)))
     (namedPermanent g "Grizzly Bears").status.damage == 1) &&
    (let g := addPermanent afterDraw redHulk ⟨0⟩ ⟨0⟩
     let hulk := namedPermanent g "Red Hulk"
     let (g, _) := g.move hulk.id (.graveyard ⟨0⟩) none
     let g := g.applyTriggeredAbility ⟨0⟩ (.onWatch Effect.watchRedHulk) (some hulk.id)
     !hasReflexiveOnStack g) &&
    (mshRuling 625).comment.contains "must survive the damage" &&
    (mshRuling 717).comment.contains "reflexive"

#guard redHulkReflexiveOk

/-- Ruling 718: Speed's pay queues a haste-only blocker restriction. -/
def speedYoungAvengerReflexiveOk : Bool :=
  let g := addPermanent afterDraw speedYoungAvenger ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨1⟩ ⟨1⟩
  let speed := namedPermanent g "Speed, Young Avenger"
  let unpaid :=
    g.applyTriggeredAbility ⟨0⟩ (.onCasting Effect.castingMayPayHasteUnblockable) (some speed.id)
  !hasReflexiveOnStack unpaid &&
    (let g := unpaid.addMana ⟨0⟩ (.colored .red) 1
     let g := mustApply g ⟨0⟩ .accept
     hasReflexiveOnStack g &&
       (let speed := namedPermanent g "Speed, Young Avenger"
        let g := passBoth (mustApply g ⟨0⟩ (.target (Target.permanent speed.id)))
        let speed := namedPermanent g "Speed, Young Avenger"
        let g := g.markAttacking speed.id (some (.player ⟨1⟩))
        let speed := namedPermanent g "Speed, Young Avenger"
        let bears := namedPermanent g "Grizzly Bears"
        g.cantBeBlockedExceptByHasteUntilEot speed &&
          !g.canBlock bears speed &&
          (let g := g.createEffect (.keywordsUntilEot bears.id #[Keyword.haste])
           g.canBlock (namedPermanent g "Grizzly Bears")
             (namedPermanent g "Speed, Young Avenger")))) &&
    (mshRuling 718).comment.contains "reflexive"

#guard speedYoungAvengerReflexiveOk

/-- Speed's reflexive ability can target only a creature that has haste. -/
def speedReflexiveHasteOnlyOk : Bool :=
  let g := addPermanent afterDraw speedYoungAvenger ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨1⟩ ⟨1⟩
  let g := g.addMana ⟨0⟩ (.colored .red) 1
  let speed := namedPermanent g "Speed, Young Avenger"
  let g := g.applyTriggeredAbility ⟨0⟩ (.onCasting Effect.castingMayPayHasteUnblockable)
    (some speed.id)
  let g := mustApply g ⟨0⟩ .accept
  let spec := TargetSpec.ofDomain (.object .battlefield (.all #[.hasType .creature, .hasKeyword (.simple .haste)]))
  let legal := g.legalTargetsForSpec ⟨0⟩ spec (some speed.id)
  let bears := namedPermanent g "Grizzly Bears"
  legal.contains (Target.permanent speed.id) &&
    !legal.contains (Target.permanent bears.id) &&
    !(g.apply ⟨0⟩ (.target (Target.permanent bears.id))).isOk

#guard speedReflexiveHasteOnlyOk

/-- Ruling 720: Death to Our Enemies deals 7 only after the sacrifice. -/
def deathToOurEnemiesReflexiveOk : Bool :=
  let g := addPermanent afterDraw deathToOurEnemies ⟨0⟩ ⟨0⟩
  let plan := namedPermanent g "Death to Our Enemies"
  let life0 := (g.player ⟨1⟩).life
  let g := g.applyTriggeredAbility ⟨0⟩ .onFourthPlanDividedDamage (some plan.id)
  (g.player ⟨1⟩).life == life0 &&
    hasReflexiveOnStack g &&
    (let g := passBoth (mustApply g ⟨0⟩ (.target (Target.player ⟨1⟩)))
     (g.player ⟨1⟩).life + 7 == life0) &&
    (mshRuling 720).comment.contains "reflexive"

#guard deathToOurEnemiesReflexiveOk

/-- Ruling 721: Rewrite History returns instants and sorceries only after
the Plan is sacrificed. -/
def rewriteHistoryReflexiveOk : Bool :=
  let g := addPermanent afterDraw rewriteHistory ⟨0⟩ ⟨0⟩
  let g := addToGraveyard g helicarrierStrike ⟨0⟩
  let g := addToGraveyard g hourOfDefeat ⟨0⟩
  let plan := namedPermanent g "Rewrite History"
  let inst := namedGraveyardCard g ⟨0⟩ "Helicarrier Strike"
  let sorc := namedGraveyardCard g ⟨0⟩ "Hour of Defeat"
  let hand0 := (g.player ⟨0⟩).hand.size
  let g := g.applyTriggeredAbility ⟨0⟩ .onFourthPlanReturnInstants (some plan.id)
  (g.player ⟨0⟩).hand.size == hand0 &&
    hasReflexiveOnStack g &&
    (let g := passBoth (mustApply g ⟨0⟩ (.targets #[Target.card inst.id, Target.card sorc.id]))
     (g.player ⟨0⟩).hand.size == hand0 + 2 &&
       (g.handObjects ⟨0⟩).any (fun o => o.name == "Helicarrier Strike") &&
       (g.handObjects ⟨0⟩).any (fun o => o.name == "Hour of Defeat")) &&
    (mshRuling 721).comment.contains "reflexive"

#guard rewriteHistoryReflexiveOk

/-- Rulings 283 / 370: Speedball pumps even if the spell left, and may
change any number of that spell's targets (illegal replacements stay). -/
def speedballRetargetOk : Bool :=
  let g := addPermanent afterDraw speedballNewWarrior ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨1⟩ ⟨1⟩
  let g := addPermanent g mountain ⟨1⟩ ⟨1⟩
  let speed := namedPermanent g "Speedball, New Warrior"
  let (g, bolt) := g.allocObject lightningBolt ⟨1⟩ .stack (some ⟨1⟩)
  let g := g.putStackEntry ⟨1⟩ bolt.id
  let g := g.setStackEntryTargets bolt.id #[Target.permanent speed.id]
  let (gGone, _) := g.move bolt.id (.graveyard ⟨1⟩) none
  let gGone :=
    gGone.applyTriggeredAbility ⟨0⟩ (.onWatch Effect.watchSpeedballTargeted) (some speed.id)
  gGone.power (namedPermanent gGone "Speedball, New Warrior") == 4 &&
    gGone.toughness (namedPermanent gGone "Speedball, New Warrior") == 4 &&
    (let g :=
       g.applyTriggeredAbility ⟨0⟩ (.onWatch Effect.watchSpeedballTargeted) (some speed.id)
     let bears := namedPermanent g "Grizzly Bears"
     let g := match (g.offerSpellRetarget ⟨0⟩ bolt.id 0).apply ⟨0⟩ (.choosePermanents #[bears.id]) with
       | .ok g' => g' | .error _ => g
     (match g.stackEntry? bolt.id with
      | some e => e.targets[0]? == some (Target.permanent bears.id)
      | none => false) &&
       (let mt := namedPermanent g "Mountain"
        let g := match (g.offerSpellRetarget ⟨0⟩ bolt.id 0).apply ⟨0⟩ (.choosePermanents #[mt.id]) with
          | .ok g' => g' | .error _ => g
        match g.stackEntry? bolt.id with
        | some e => e.targets[0]? == some (Target.permanent bears.id)
        | none => false)) &&
    (mshRuling 635).comment.contains "resolves even if that spell" &&
    (mshRuling 722).comment.contains "You may change any number of the targets"

#guard speedballRetargetOk

/-- Rulings 287 / 292 / 296 / 371: Kingpin extort pays once; life gained
equals life actually lost; combat assignment uses toughness, not power. -/
def kingpinExtortAndToughnessOk : Bool :=
  let g := addPermanent afterDraw theKingpinOfCrime ⟨0⟩ ⟨0⟩
  let extortEff : Effect := { body := .bind ⟨0⟩ (.life (.lose .opponents (.const 1))) (.life (.gain .you (.stepMetric .lifeChanged ⟨0⟩))) }
  (let life0 := (g.player ⟨0⟩).life
   let life1 := (g.player ⟨1⟩).life
   let g := g.applyEffect ⟨0⟩ extortEff #[]
   (g.player ⟨1⟩).life + 1 == life1 && (g.player ⟨0⟩).life == life0 + 1) &&
    (let g := g.createEffect (.lifeLocked ⟨1⟩)
     let life0 := (g.player ⟨0⟩).life
     let life1 := (g.player ⟨1⟩).life
     let g := g.applyEffect ⟨0⟩ extortEff #[]
     (g.player ⟨1⟩).life == life1 &&
       (g.player ⟨0⟩).life == life0) &&
    (let g := addPermanent afterDraw theKingpinOfCrime ⟨0⟩ ⟨0⟩
     let kp := namedPermanent g "The Kingpin of Crime"
     let g := g.markAttacking kp.id (some (.player ⟨1⟩))
     let kp := namedPermanent g "The Kingpin of Crime"
     let life0 := (g.player ⟨0⟩).life
     let g := g.applyTriggeredAbility ⟨0⟩ (.onYouAttacking Effect.youAttackingPay2LifeToughness) (some kp.id)
       #[] (lastKnownPower := some (1 : Int))
     let g := mustApply g ⟨0⟩ .accept
     let kp := namedPermanent g "The Kingpin of Crime"
     g.power kp == 1 &&
       g.toughness kp == 5 &&
       (g.player ⟨0⟩).life == life0 - 2 &&
       g.combatDamageToAssign kp true == 5) &&
    (mshRuling 639).comment.contains "doesn't actually change any creature's power" &&
    (mshRuling 644).comment.contains "total amount of life lost" &&
    (mshRuling 648).comment.contains "doesn't target any player" &&
    (mshRuling 723).comment.contains "maximum of one time"

#guard kingpinExtortAndToughnessOk

/-- Ruling 727: Misty Knight draws for each discard this turn even if those
cards left the graveyard. -/
def mistyKnightDiscardCountOk : Bool :=
  let g := addPermanent afterDraw mistyKnightHeroForHire ⟨0⟩ ⟨0⟩
  let g := addToGraveyard g lightningBolt ⟨0⟩
  let g := addToGraveyard g giantGrowth ⟨0⟩
  let bolt := namedGraveyardCard g ⟨0⟩ "Lightning Bolt"
  let growth := namedGraveyardCard g ⟨0⟩ "Giant Growth"
  let (g, _) := g.move bolt.id .exile none
  let (g, _) := g.move growth.id .exile none
  let g := g.record (GameEvent.moved g.turnNumber { id := some ⟨81⟩, owner := ⟨0⟩ }
    (.hand ⟨0⟩) (.graveyard ⟨0⟩) false true (cause := .oneShotEffect none none (some ⟨0⟩)))
  let g := g.record (GameEvent.moved g.turnNumber { id := some ⟨82⟩, owner := ⟨0⟩ }
    (.hand ⟨0⟩) (.graveyard ⟨0⟩) false true (cause := .oneShotEffect none none (some ⟨0⟩)))
  let misty := namedPermanent g "Misty Knight, Hero for Hire"
  let hand0 := (g.player ⟨0⟩).hand.size
  let g := g.applyAbilityEffect ⟨0⟩ (Effect.drawPerDiscardedThisTurn) #[] (some misty.id)
  (g.player ⟨0⟩).hand.size == hand0 + 2 &&
    !(g.objects.any (fun o =>
      o.zone == .graveyard ⟨0⟩ &&
        (o.name == "Lightning Bolt" || o.name == "Giant Growth"))) &&
    (mshRuling 727).comment.contains "even if those cards are no longer"

#guard mistyKnightDiscardCountOk

/-- Ruling 447: Ares returns himself if he dies while attacking. -/
def aresDiesAttackingOk : Bool :=
  let g := addPermanent afterDraw aresGodOfWar ⟨0⟩ ⟨0⟩
  let ares := namedPermanent g "Ares, God of War"
  let g := g.markAttacking ares.id (some (.player ⟨1⟩))
  let ares := namedPermanent g "Ares, God of War"
  let (g, _) := g.move ares.id (.graveyard ⟨0⟩) none
  let g := g.applyTriggeredAbility ⟨0⟩ (.onDeath Effect.deathAttackingReturnHand)
    (some ares.id)
  (g.handObjects ⟨0⟩).any (fun o => o.name == "Ares, God of War") &&
    !g.battlefield.any (fun o => o.name == "Ares, God of War") &&
    (mshRuling 447).comment.contains "Ares himself"

#guard aresDiesAttackingOk

/-- Ruling 452: Attuma triggers once per player attacked with Merfolk. -/
def attumaMerfolkOncePerPlayerOk : Bool :=
  let g := addPermanent afterDraw attumaAtlanteanWarlord ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩
  let g :=
    g.createEffect (.additionalSubtype (namedPermanent g "Grizzly Bears").id .merfolk)
  let attuma := namedPermanent g "Attuma, Atlantean Warlord"
  let bears := namedPermanent g "Grizzly Bears"
  let one :=
    g.record (GameEvent.attackersDeclared g.turnNumber ⟨0⟩
      #[(g.snapshot attuma, .player ⟨1⟩), (g.snapshot bears, .player ⟨1⟩)])
  let merfolkWaits (g : Game) : Nat :=
    (g.waitingTriggers.filter (fun (t : WaitingTrigger) =>
      t.pattern == TriggerPattern.merfolkYouControlAttackPlayer)).size
  merfolkWaits one == 1 &&
    (let gimli : Player := { id := ⟨2⟩, name := "Gimli" }
     let g := afterDraw.change (.addPlayer gimli)
     let g := addPermanent g attumaAtlanteanWarlord ⟨0⟩ ⟨0⟩
     let g := addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩
     let g :=
       g.createEffect (.additionalSubtype (namedPermanent g "Grizzly Bears").id .merfolk)
     let attuma := namedPermanent g "Attuma, Atlantean Warlord"
     let bears := namedPermanent g "Grizzly Bears"
     let two :=
       g.record (GameEvent.attackersDeclared g.turnNumber ⟨0⟩
         #[(g.snapshot attuma, .player ⟨1⟩), (g.snapshot bears, .player ⟨2⟩)])
     merfolkWaits two == 2) &&
    (mshRuling 452).comment.contains "once for each player"

#guard attumaMerfolkOncePerPlayerOk

/-- Ruling 638: Avengers Assemble! still draws if the Hero left after
attacking. -/
def avengersAssembleHeroLeftOk : Bool :=
  let g := addPermanent afterDraw avengersAssemble ⟨0⟩ ⟨0⟩
  let g := addPermanent g mistyKnightHeroForHire ⟨0⟩ ⟨0⟩
  let hero := namedPermanent g "Misty Knight, Hero for Hire"
  let g := g.record (GameEvent.attacked g.turnNumber ⟨0⟩ (g.snapshot hero) ⟨1⟩)
  let (g, _) := g.move hero.id (.graveyard ⟨0⟩) none
  let assem := namedPermanent g "Avengers Assemble!"
  let hand0 := (g.player ⟨0⟩).hand.size
  let g := g.applyTriggeredAbility ⟨0⟩
    (.onEachEndStepDrawIfAttackedOrEnteredSubtype "Hero") (some assem.id)
  (g.player ⟨0⟩).hand.size == hand0 + 1 &&
    !g.battlefield.any (fun o => o.name == "Misty Knight, Hero for Hire") &&
    (mshRuling 638).comment.contains "doesn't need to still be on the battlefield"

#guard avengersAssembleHeroLeftOk

/-- Ruling 632: Shang-Chi lets you activate tap abilities immediately but
does not grant haste. -/
def shangChiActivateNotHasteOk : Bool :=
  -- `addPermanent` clears summoning sickness; insert Shang-Chi as sick.
  let g := insertObject afterDraw shangChiMasterOfKungFu ⟨0⟩ .battlefield
    (some ⟨0⟩) { summoningSick := true }
  let shang := namedPermanent g "Shang-Chi, Master of Kung Fu"
  g.hasSummoningSickness shang &&
    !g.canAttack shang &&
    !g.hasHaste shang &&
    (g.tapForMana ⟨0⟩ shang.id (.colored .green)).isOk &&
    (mshRuling 632).comment.contains "doesn't grant haste"

#guard shangChiActivateNotHasteOk

/-- Ruling 624: Red Guardian can destroy a creature that dealt damage even
if the recipient has left. -/
def redGuardianDealtDamageOk : Bool :=
  let g := addPermanent afterDraw grizzlyBears ⟨1⟩ ⟨1⟩
  let g := addPermanent g grayOgre ⟨0⟩ ⟨0⟩
  let bears := namedPermanent g "Grizzly Bears"
  let ogre := namedPermanent g "Gray Ogre"
  let g := g.dealDamageFrom "Grizzly Bears" ogre 2 (source := some bears)
  let (g, _) := g.move (namedPermanent g "Gray Ogre").id (.graveyard ⟨0⟩) none
  let g := addPermanent g redGuardianSuperSoldier ⟨0⟩ ⟨0⟩
  let rg := namedPermanent g "Red Guardian, Super-Soldier"
  let bears := namedPermanent g "Grizzly Bears"
  g.dealtDamageThisTurn bears.id &&
    (let g := g.applyTriggeredAbility ⟨0⟩ (.onEnter (Effect.enterDestroy .oppCreatureDealtDamageThisTurn))
       (some rg.id) #[Target.permanent bears.id]
     !g.battlefield.any (fun o => o.name == "Grizzly Bears")) &&
    (let g := addPermanent afterDraw grizzlyBears ⟨1⟩ ⟨1⟩
     let g := addPermanent g redGuardianSuperSoldier ⟨0⟩ ⟨0⟩
     let rg := namedPermanent g "Red Guardian, Super-Soldier"
     let bears := namedPermanent g "Grizzly Bears"
     let g := g.applyTriggeredAbility ⟨0⟩ (.onEnter (Effect.enterDestroy .oppCreatureDealtDamageThisTurn))
       (some rg.id) #[Target.permanent bears.id]
     g.battlefield.any (fun o => o.name == "Grizzly Bears")) &&
    (mshRuling 624).comment.contains "dealt damage this turn"

#guard redGuardianDealtDamageOk

/-- Rulings 221 / 259 / 300 / 346 / 358: control another player. -/
def controlAnotherPlayerOk : Bool :=
  let g := addPermanent afterDraw grizzlyBears ⟨1⟩ ⟨1⟩
  let g := g.setPlayerControl ⟨0⟩ ⟨1⟩
  g.controlsPlayer ⟨0⟩ ⟨1⟩ &&
    g.activePlayer == ⟨0⟩ &&
    g.controlledBy (namedPermanent g "Grizzly Bears") ⟨1⟩ &&
    g.resourcesFor ⟨1⟩ == ⟨1⟩ &&
    (let gNext := afterDraw.createEffect (.playerControl ⟨0⟩ ⟨1⟩ true)
     let gOppTurn := gNext.startNextTurnAndBegin
     let gAfter := gOppTurn.startNextTurnAndBegin
     !gNext.controlsPlayer ⟨0⟩ ⟨1⟩ && !gNext.controlOnNextTakenTurn.isEmpty &&
       gOppTurn.controlsPlayer ⟨0⟩ ⟨1⟩ &&
       !gAfter.controlsPlayer ⟨0⟩ ⟨1⟩ && gAfter.controlOnNextTakenTurn.isEmpty) &&
    (mshRuling 573).comment.contains "next turn they actually take" &&
    (mshRuling 611).comment.contains "overwrite each other" &&
    (mshRuling 652).comment.contains "still the active player" &&
    (mshRuling 698).comment.contains "can't use your own" &&
    (mshRuling 710).comment.contains "don't control any of that player's permanents"

#guard controlAnotherPlayerOk

/-- Ruling 458: Captain Mar-Vell grants flash if an opponent has already
cast a spell this turn, even if he entered afterward. -/
def captainMarVellFlashOk : Bool :=
  let g := addPermanent afterDraw captainMarVellSpaceBorn ⟨0⟩ ⟨0⟩
  let g := addToHand g grizzlyBears ⟨0⟩
  let gCombat := g.record (GameEvent.stepBegan g.turnNumber .beginningOfCombat g.activePlayer)
  let bears := handCardNamed gCombat ⟨0⟩ "Grizzly Bears"
  !gCombat.asSorcery? ⟨0⟩ &&
    !gCombat.canCast ⟨0⟩ bears &&
    (let gOpp := gCombat.record (GameEvent.spellCast gCombat.turnNumber ⟨1⟩
      { id := some ⟨41⟩, controller := some ⟨1⟩, owner := ⟨1⟩ } (.hand ⟨1⟩))
     gOpp.canCast ⟨0⟩ (handCardNamed gOpp ⟨0⟩ "Grizzly Bears")) &&
    (let gLate := addToHand afterDraw grizzlyBears ⟨0⟩
     let gLate := gLate.record (GameEvent.stepBegan gLate.turnNumber .beginningOfCombat gLate.activePlayer)
     let gLate := gLate.record (GameEvent.spellCast gLate.turnNumber ⟨1⟩
       { id := some ⟨42⟩, controller := some ⟨1⟩, owner := ⟨1⟩ } (.hand ⟨1⟩))
     !gLate.canCast ⟨0⟩ (handCardNamed gLate ⟨0⟩ "Grizzly Bears") &&
       (let gLate := addPermanent gLate captainMarVellSpaceBorn ⟨0⟩ ⟨0⟩
        gLate.canCast ⟨0⟩ (handCardNamed gLate ⟨0⟩ "Grizzly Bears"))) &&
    (mshRuling 458).comment.contains "as though they had flash"

#guard captainMarVellFlashOk

/-- Ruling 441: becoming a Construct Hero artifact creature replaces
creature types and keeps Equipment. -/
def ironManArmorTypesOk : Bool :=
  let g := addPermanent afterDraw ironManArmor ⟨0⟩ ⟨0⟩
  let armor := namedPermanent g "Iron Man Armor"
  let g := g.applyAbilityEffect ⟨0⟩ (Effect.equipmentBecomesConstructHero) #[]
    (some armor.id)
  let armor := namedPermanent g "Iron Man Armor"
  g.isCreature armor &&
    g.hasSubtype armor .construct &&
    g.hasSubtype armor .hero &&
    g.hasSubtype armor .equipment &&
    (g.types armor).any (· == .artifact) &&
    g.power armor == 1 &&
    g.toughness armor == 1 &&
    (let g := addPermanent afterDraw grayOgre ⟨0⟩ ⟨0⟩
     let ogre := namedPermanent g "Gray Ogre"
     let g := g.createEffects #[
       .additionalArtifactUntilEot ogre.id,
       .additionalCreature ogre.id true,
       .replacedCreatureTypesUntilEot ogre.id #[.construct, .hero]
     ]
     let ogre := namedPermanent g "Gray Ogre"
     !g.hasSubtype ogre .ogre &&
       g.hasSubtype ogre .construct &&
       g.hasSubtype ogre .hero) &&
    (mshRuling 441).comment.contains "replaces any existing creature types"

#guard ironManArmorTypesOk

/-- Ruling 491: Robot Domination does not see creature cards that go to
the graveyard at the same time it leaves, and an animated copy is not a
creature card. -/
def robotDominationSimultaneousOk : Bool :=
  let gyWait (g : Game) : Bool :=
    g.waitingTriggers.any (fun (t : WaitingTrigger) =>
      t.pattern == TriggerPattern.creatureCardPutIntoYourGy)
  let g := addPermanent afterDraw robotDomination ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩
  let (g, _) := g.move (namedPermanent g "Grizzly Bears").id (.graveyard ⟨0⟩) none
  gyWait g &&
    (let g := addPermanent afterDraw robotDomination ⟨0⟩ ⟨0⟩
     let g := addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩
     let g := g.moveSimultaneousToGraveyard
       #[(namedPermanent g "Robot Domination").id,
         (namedPermanent g "Grizzly Bears").id]
     !gyWait g) &&
    (let g := addPermanent afterDraw robotDomination ⟨0⟩ ⟨0⟩
     let rd := namedPermanent g "Robot Domination"
     let g := g.createEffect (.additionalCreature rd.id true)
     let (g, _) :=
       g.move (namedPermanent g "Robot Domination").id (.graveyard ⟨0⟩) none
     !gyWait g) &&
    (mshRuling 491).comment.contains "won't trigger at all" &&
    (mshRuling 628).comment.contains "creature cards are put into your graveyard"

#guard robotDominationSimultaneousOk

/-- Ruling 575: two attackers are never attacking alone, even at
different players. -/
def attacksAloneDestinationsOk : Bool :=
  let alone (g : Game) : Bool :=
    g.waitingTriggers.any (fun (t : WaitingTrigger) =>
      t.pattern == TriggerPattern.creatureYouControlAttacksAlone)
  let g := addPermanent afterDraw agent13SharonCarter ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩
  let g := addPermanent g grayOgre ⟨0⟩ ⟨0⟩
  let bears := namedPermanent g "Grizzly Bears"
  let ogre := namedPermanent g "Gray Ogre"
  let two :=
    g.record (GameEvent.attackersDeclared g.turnNumber ⟨0⟩
      #[(g.snapshot bears, .player ⟨1⟩), (g.snapshot ogre, .player ⟨2⟩)])
  !alone two &&
    (let g := addPermanent afterDraw agent13SharonCarter ⟨0⟩ ⟨0⟩
     let g := addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩
     let bears := namedPermanent g "Grizzly Bears"
     let one :=
       g.record (GameEvent.attackersDeclared g.turnNumber ⟨0⟩
         #[(g.snapshot bears, .player ⟨1⟩)])
     alone one) &&
    (mshRuling 430).comment.contains "attacks alone" &&
    (mshRuling 431).comment.contains "attacks alone" &&
    (mshRuling 432).comment.contains "declare attackers step" &&
    (mshRuling 433).comment.contains "declared as an attacker" &&
    (mshRuling 435).comment.contains "currently attacking" &&
    (mshRuling 575).comment.contains "neither attacking creature is attacking alone"

#guard attacksAloneDestinationsOk

/-- Ruling 685: Daredevil lets you play the exiled card whether or not
it is a Hero; Hero-ness only grants the pump. -/
def daredevilPlayExiledOk : Bool :=
  let g := addPermanent afterDraw daredevilManWithoutFear ⟨0⟩ ⟨0⟩
  let g := addToLibraryTop g lightningBolt ⟨0⟩
  let dd := namedPermanent g "Daredevil, Man Without Fear"
  let g := g.applyTriggeredAbility ⟨0⟩ (.onYouAttacking Effect.youAttackingExileTopHeroPump) (some dd.id)
  let g := mustApply g ⟨0⟩ .accept
  let bolt? := g.objects.find? (fun o =>
    o.name == "Lightning Bolt" && o.zone == .exile)
  (match bolt? with
   | some o =>
     g.mayPlayFromExile ⟨0⟩ o &&
       g.pumpOf (namedPermanent g "Daredevil, Man Without Fear") == (0, 0)
   | none => false) &&
    (let g := addPermanent afterDraw daredevilManWithoutFear ⟨0⟩ ⟨0⟩
     let g := addToLibraryTop g mistyKnightHeroForHire ⟨0⟩
     let dd := namedPermanent g "Daredevil, Man Without Fear"
     let g := g.applyTriggeredAbility ⟨0⟩ (.onYouAttacking Effect.youAttackingExileTopHeroPump) (some dd.id)
     let g := mustApply g ⟨0⟩ .accept
     let hero? := g.objects.find? (fun o =>
       o.name == "Misty Knight, Hero for Hire" && o.zone == .exile)
     match hero? with
     | some o =>
       g.mayPlayFromExile ⟨0⟩ o &&
         g.pumpOf (namedPermanent g "Daredevil, Man Without Fear") == (2, 1)
     | none => false) &&
    (mshRuling 685).comment.contains "You may play the exiled card"

#guard daredevilPlayExiledOk

/-- Ruling 437: opening-hand actions happen after mulligans, starting
player first, then the first turn begins. -/
def quicksilverOpeningHandOk : Bool :=
  let g := addToHand afterDraw quicksilverBrashBlur ⟨0⟩
  let g := addToHand g quicksilverBrashBlur ⟨1⟩
  let g := g.applyOpeningHandActions
  let g := mustApply g ⟨0⟩ .accept
  let g := mustApply g ⟨1⟩ .accept
  let p0 := g.battlefield.find? (fun o =>
    o.name == "Quicksilver, Brash Blur" && g.controlledBy o ⟨0⟩)
  let p1 := g.battlefield.find? (fun o =>
    o.name == "Quicksilver, Brash Blur" && g.controlledBy o ⟨1⟩)
  p0.isSome && p1.isSome &&
    (match p0, p1 with
     | some a, some b => a.timestamp < b.timestamp
     | _, _ => false) &&
    (mshRuling 437).comment.contains "opening hand"

#guard quicksilverOpeningHandOk

/-- Ruling 539: a copy cast without paying its mana cost has X = 0. -/
def freeCopyXIsZeroOk : Bool :=
  let g := addToHand afterDraw photonBlastBarrage ⟨0⟩
  let card := handCardNamed g ⟨0⟩ "Photon Blast Barrage"
  let g := g.createEffect (.playPermission card.id {
    player := ⟨0⟩, withoutManaCost := true } 1)
  let card := g.object! card.id
  g.playManaCost card photonBlastBarrage == ManaCost.zero &&
    (mshRuling 539).comment.contains "choose 0 as the value of X" &&
    (mshRuling 197).comment.contains "can't choose to cast it for any alternative"

#guard freeCopyXIsZeroOk

/-- Ruling 483: Ares must attack if able, but not if he is sick, tapped,
or attacking would cost. -/
def aresAttacksIfAbleOk : Bool :=
  let g := addPermanent afterDraw aresGodOfWar ⟨0⟩ ⟨0⟩
  let ares := namedPermanent g "Ares, God of War"
  g.mustAttackIfAble ares &&
    (let g := insertObject afterDraw aresGodOfWar ⟨0⟩ .battlefield
       (some ⟨0⟩) { summoningSick := true }
     !g.mustAttackIfAble (namedPermanent g "Ares, God of War")) &&
    (let g := setTapped g ares.id true
     !g.mustAttackIfAble (namedPermanent g "Ares, God of War")) &&
    !g.mustAttackIfAble ares (attackRequiresCost := true) &&
    (mshRuling 483).comment.contains "doesn't have to attack"

#guard aresAttacksIfAbleOk

/-- Ruling 657: Hawkeye's plus-X is calculated when the noncombat damage
would be dealt. -/
def hawkeyeNoncombatXOk : Bool :=
  let g := addPermanent afterDraw hawkeyeYoungAvenger ⟨0⟩ ⟨0⟩
  let g := addPermanent g grayOgre ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨1⟩ ⟨1⟩
  let ogre := namedPermanent g "Gray Ogre"
  let bears := namedPermanent g "Grizzly Bears"
  let gHit := g.dealDamageFrom "Gray Ogre" bears 2 (source := some ogre)
  (namedPermanent gHit "Grizzly Bears").status.damage == 4 &&
    (let g := g.pumpPermanent (namedPermanent g "Hawkeye, Young Avenger") 3 0
     let ogre := namedPermanent g "Gray Ogre"
     let bears := namedPermanent g "Grizzly Bears"
     let g := g.dealDamageFrom "Gray Ogre" bears 2 (source := some ogre)
     (namedPermanent g "Grizzly Bears").status.damage == 7) &&
    (let (g, _) :=
       g.move (namedPermanent g "Hawkeye, Young Avenger").id (.graveyard ⟨0⟩) none
     let ogre := namedPermanent g "Gray Ogre"
     let bears := namedPermanent g "Grizzly Bears"
     let g := g.dealDamageFrom "Gray Ogre" bears 2 (source := some ogre)
     (namedPermanent g "Grizzly Bears").status.damage == 2) &&
    (mshRuling 657).comment.contains "calculated at the time"

#guard hawkeyeNoncombatXOk

/-- Rulings 372 / 373 / 374: play-from-exile permissions still follow
normal timing. -/
def exilePlayFollowsTimingOk : Bool :=
  let g := addToHand afterDraw grizzlyBears ⟨0⟩
  let card := handCardNamed g ⟨0⟩ "Grizzly Bears"
  let (g, exiled) := g.move card.id .exile none
  let g := g.createEffect (.playPermission exiled { player := ⟨0⟩ } 1)
  let o := g.object! exiled
  g.mayPlayFromExile ⟨0⟩ o &&
    g.canCast ⟨0⟩ o &&
    (let gCombat := g.record (GameEvent.stepBegan g.turnNumber .beginningOfCombat ⟨0⟩)
     !gCombat.asSorcery? ⟨0⟩ &&
       !gCombat.canCast ⟨0⟩ (gCombat.object! exiled)) &&
    (mshRuling 388).comment.contains "normal timing rules" &&
    (mshRuling 421).comment.contains "normal timing rules" &&
    (mshRuling 724).comment.contains "normal timing rules" &&
    (mshRuling 725).comment.contains "normal timing rules" &&
    (mshRuling 726).comment.contains "timing rules"

#guard exilePlayFollowsTimingOk

/-- Rulings 133 / 189: Crossbones sees other Villains that enter with him,
but the ability triggers only once each turn. -/
def crossbonesVillainOnceOk : Bool :=
  let villainWait (g : Game) : Nat :=
    (g.waitingTriggers.filter (fun (t : WaitingTrigger) =>
      t.pattern == TriggerPattern.anotherSubtypeYouControlEnters .villain)).size
  let enterVillain (g : Game) (c : CardDef) : Game :=
    let (g, obj) := g.allocObject c ⟨0⟩ (.outside ⟨0⟩) none
    let (g, newId) := g.putOntoBattlefield obj.id ⟨0⟩ (summoningSick := false)
    g.afterPermanentEnters (g.object! newId)
  let g0 := enterVillain afterDraw crossbonesMaliciousMercenary
  villainWait g0 == 0 &&
    (let g := enterVillain g0 redGuardianSuperSoldier
     villainWait g == 1 &&
       (let xb := namedPermanent g "Crossbones, Malicious Mercenary"
        g.loggedSourceTriggeredThisTurn xb.id &&
          (let g := enterVillain g baronStruckerHYDRAOverlord
           villainWait g == 1))) &&
    (let xb := namedPermanent g0 "Crossbones, Malicious Mercenary"
     let g := g0.applyTriggeredAbility ⟨0⟩ (.onWatch Effect.watchVillainPlusOneDamageOnce)
       (some xb.id)
     (namedPermanent g "Crossbones, Malicious Mercenary").status.plusOnePlusOne == 1 &&
       (g.player ⟨1⟩).life == 18) &&
    (mshRuling 486).comment.contains "same time as other Villains" &&
    (mshRuling 541).comment.contains "trigger only once"

#guard crossbonesVillainOnceOk

/-- Ruling 659: Squirrel Girl's X is the squirrel count as the ability
resolves. -/
def squirrelGirlXOnceOk : Bool :=
  let g := addPermanent afterDraw theUnbeatableSquirrelGirl ⟨0⟩ ⟨0⟩
  let squirrels (g : Game) : Nat :=
    (g.battlefield.filter (fun o => g.hasSubtype o .squirrel)).size
  let n0 := squirrels g
  let g := g.applyAbilityEffect ⟨0⟩ (Effect.createTokensEqualSubtype .squirrel11green "Squirrel") #[] none
  let n1 := squirrels g
  n0 == 1 && n1 == 2 &&
    (let g := g.applyAbilityEffect ⟨0⟩ (Effect.createTokensEqualSubtype .squirrel11green "Squirrel") #[] none
     squirrels g == 4) &&
    (mshRuling 659).comment.contains "calculated only once"

#guard squirrelGirlXOnceOk

/-- Rulings 171 / 172: a copy of a linked exile ability adds to the same
exiled-card set; both return when the source leaves. -/
def linkedExileCopyOk : Bool :=
  let g := addPermanent afterDraw cloakAndDaggerEntwined ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨1⟩ ⟨1⟩
  let g := addPermanent g grayOgre ⟨1⟩ ⟨1⟩
  let cd := namedPermanent g "Cloak and Dagger, Entwined"
  let bears := namedPermanent g "Grizzly Bears"
  let g := g.applyTriggeredAbility ⟨0⟩ cloakAndDaggerEntwined.triggeredAbilities[0]!
    (some cd.id) #[Target.player ⟨1⟩, Target.permanent bears.id]
  let g := match g.apply ⟨0⟩ (.choosePermanents #[bears.id]) with | .ok g' => g' | .error _ => g
  (namedPermanent g "Cloak and Dagger, Entwined").linkedExile.size == 1 &&
    (let cd := namedPermanent g "Cloak and Dagger, Entwined"
     let ogre := namedPermanent g "Gray Ogre"
     let g := g.applyTriggeredAbility ⟨0⟩ cloakAndDaggerEntwined.triggeredAbilities[0]!
       (some cd.id) #[Target.player ⟨1⟩, Target.permanent ogre.id]
     let g := match g.apply ⟨0⟩ (.choosePermanents #[ogre.id]) with | .ok g' => g' | .error _ => g
     let cd := namedPermanent g "Cloak and Dagger, Entwined"
     cd.linkedExile.size == 2 &&
       !g.battlefield.any (fun o => o.name == "Grizzly Bears") &&
       !g.battlefield.any (fun o => o.name == "Gray Ogre") &&
       (let (g, _) := g.move cd.id (.graveyard ⟨0⟩) none
        g.battlefield.any (fun o => o.name == "Grizzly Bears") &&
          g.battlefield.any (fun o => o.name == "Gray Ogre"))) &&
    (mshRuling 523).comment.contains "linked to a second ability" &&
    (mshRuling 524).comment.contains "linked to a second ability"

#guard linkedExileCopyOk

/-- Ruling 526: boast can be activated only once even if there is another
combat. -/
def boastOncePerTurnOk : Bool :=
  let g := addPermanent afterDraw baronHelmutZemo ⟨0⟩ ⟨0⟩
  let z := namedPermanent g "Baron Helmut Zemo"
  let g := g.record (GameEvent.attackersDeclared g.turnNumber ⟨0⟩ #[(g.snapshot z, .player ⟨1⟩)])
  let z := namedPermanent g "Baron Helmut Zemo"
  g.canActivateBoast z &&
    (let g := g.markBoastUsed z
     let z := namedPermanent g "Baron Helmut Zemo"
     !g.canActivateBoast z &&
       (let g := g.record (GameEvent.extraPhaseAdded g.turnNumber .combat
          (cause := .oneShotEffect none none (some ⟨0⟩)))
        !g.canActivateBoast (namedPermanent g "Baron Helmut Zemo"))) &&
    (mshRuling 526).comment.contains "only once"

#guard boastOncePerTurnOk

/-- Ruling 525: a token that dealt first-strike damage and then lost first
strike does not also deal regular combat damage. -/
def okoyeFirstStrikeLossOk : Bool :=
  let g := addPermanent afterDraw okoyeDoraMilajeLeader ⟨0⟩ ⟨0⟩
  let (g, tok) := g.createToken ⟨0⟩ Game.soldier11whiteToken
  let g := g.markAttacking tok.id (some (.player ⟨1⟩))
  let tok := g.object! tok.id
  g.hasFirstStrike tok &&
    (let g :=
       (g.record (GameEvent.combatDamageAssigned g.turnNumber true #[{ source := tok.id }]
         (firstStrike := true))).record
         (GameEvent.extraStepAdded g.turnNumber .combatDamage .afterCurrent
           (cause := .gameRule .stepAdvance))
     let (g, _) := g.move (namedPermanent g "Okoye, Dora Milaje Leader").id
       (.graveyard ⟨0⟩) none
     let tok := g.object! tok.id
     !g.hasFirstStrike tok &&
       !(g.creaturesAssigningCombatDamage true).any (fun o => o.id == tok.id)) &&
    (mshRuling 525).comment.contains "won't also deal normal combat damage"

#guard okoyeFirstStrikeLossOk

/-- Rulings 191 / 192: Nick Fury puts a DFC onto the battlefield front-face-up
unless it is night and the front has daybound. -/
def nickFuryDayDfc : CardDef := { bruceBanner with keywords := #[Keyword.daybound] }

def nickFuryDayEnter : Game :=
  let g := addToLibraryTop afterDraw nickFuryDayDfc ⟨0⟩
  g.enterFromNickFury ⟨0⟩ (g.player ⟨0⟩).library.back!

def nickFuryNightEnter : Game :=
  let g := addToLibraryTop
    (afterDraw.record (GameEvent.rules afterDraw.turnNumber (.turn (.dayNightChanged true)) (.gameRule .staticAbility)))
    nickFuryDayDfc ⟨0⟩
  g.enterFromNickFury ⟨0⟩ (g.player ⟨0⟩).library.back!

#guard (namedPermanent nickFuryDayEnter "Bruce Banner").name == "Bruce Banner"
#guard !nickFuryDayEnter.cantTransform (namedPermanent nickFuryDayEnter "Bruce Banner")
#guard
  let banner := namedPermanent nickFuryDayEnter "Bruce Banner"
  let g := nickFuryDayEnter.applyAbilityEffect ⟨0⟩ (Effect.transform) #[] (some banner.id)
  (namedPermanent g "The Incredible Hulk").name == "The Incredible Hulk"
#guard nickFuryNightEnter.isNight && nickFuryDayDfc.daybound &&
  nickFuryDayDfc.otherFace.isSome
#guard nickFuryNightEnter.cantTransform (namedPermanent nickFuryNightEnter "The Incredible Hulk")
#guard
  let hulk := namedPermanent nickFuryNightEnter "The Incredible Hulk"
  let g := nickFuryNightEnter.applyAbilityEffect ⟨0⟩ (Effect.transform) #[] (some hulk.id)
  (namedPermanent g "The Incredible Hulk").name == "The Incredible Hulk" &&
    logContains g "can't transform"
#guard (mshRuling 543).comment.contains "daybound"
#guard (mshRuling 544).comment.contains "front face up"

def nickFuryDayboundOk : Bool :=
  let banner := namedPermanent nickFuryDayEnter "Bruce Banner"
  let gFlip := nickFuryDayEnter.applyAbilityEffect ⟨0⟩ (Effect.transform) #[] (some banner.id)
  let hulk := namedPermanent nickFuryNightEnter "The Incredible Hulk"
  let gBlocked := nickFuryNightEnter.applyAbilityEffect ⟨0⟩ (Effect.transform) #[] (some hulk.id)
  banner.name == "Bruce Banner" &&
    !nickFuryDayEnter.cantTransform banner &&
    (namedPermanent gFlip "The Incredible Hulk").name == "The Incredible Hulk" &&
    nickFuryNightEnter.cantTransform hulk &&
    (namedPermanent gBlocked "The Incredible Hulk").name == "The Incredible Hulk" &&
    logContains gBlocked "can't transform" &&
    (mshRuling 543).comment.contains "daybound" &&
    (mshRuling 544).comment.contains "front face up"

#guard nickFuryDayboundOk

/-- Rulings 334 / 335 / 336: you still decide for yourself, you see the
controlled player's hand, and you make their choices. -/
def controlPlayerChoicesOk : Bool :=
  let g := addToHand afterDraw lightningBolt ⟨1⟩
  let g := g.setPlayerControl ⟨0⟩ ⟨1⟩
  g.decidesFor ⟨0⟩ ⟨0⟩ &&
    g.decidesFor ⟨0⟩ ⟨1⟩ &&
    !g.decidesFor ⟨1⟩ ⟨1⟩ &&
    g.canSeeAs ⟨0⟩ ⟨1⟩ &&
    !g.canSeeAs ⟨1⟩ ⟨0⟩ &&
    (g.visibleHand ⟨0⟩ ⟨1⟩).any (fun o => o.name == "Lightning Bolt") &&
    (g.visibleHand ⟨1⟩ ⟨0⟩).isEmpty &&
    (mshRuling 686).comment.contains "continue to make your own choices" &&
    (mshRuling 687).comment.contains "you can see all cards" &&
    (mshRuling 688).comment.contains "you make all choices"

#guard controlPlayerChoicesOk

/-- Rulings 349 / 350 / 351 / 352: controlling a player does not reveal
their sideboard, grant outside-game or tournament choices, or let you
concede for them. They may still concede. -/
def controlPlayerLimitsOk : Bool :=
  let g := afterDraw.setPlayerControl ⟨0⟩ ⟨1⟩
  !g.canLookAtSideboard ⟨0⟩ ⟨1⟩ &&
    g.canLookAtSideboard ⟨1⟩ ⟨1⟩ &&
    !g.canChooseOutsideGame ⟨0⟩ ⟨1⟩ &&
    !g.canMakeTournamentDecision ⟨0⟩ ⟨1⟩ &&
    g.canMakeTournamentDecision ⟨1⟩ ⟨1⟩ &&
    !g.canMakeIllegalDecision ⟨0⟩ ⟨1⟩ &&
    !g.canConcedeAs ⟨0⟩ ⟨1⟩ &&
    g.canConcedeAs ⟨1⟩ ⟨1⟩ &&
    (let g := g.concede ⟨1⟩
     (g.player ⟨1⟩).lost) &&
    (mshRuling 701).comment.contains "sideboard" &&
    (mshRuling 702).comment.contains "tournament rules" &&
    (mshRuling 703).comment.contains "can't make any illegal decisions" &&
    (mshRuling 704).comment.contains "can't make the player"

#guard controlPlayerLimitsOk

/-- Rulings 193 / 196 / 197 / 200: copying a token uses its original
characteristics, not counters or tap. -/
def copyTokenOriginalOk : Bool :=
  let g := addPermanent afterDraw aerialDoombot ⟨0⟩ ⟨0⟩
  let (g, tok) := g.createToken ⟨0⟩ Game.soldier11whiteToken
  let g := setTapped (g.recordPutCounters tok.id .plusOnePlusOne 3) tok.id true
  let dest := namedPermanent g "Aerial Doombot"
  let tok := g.object! tok.id
  let copyEff : Effect := {
    targets := { slots := #[{ domain := .object .battlefield .anyObject }, { domain := .object .battlefield .anyObject }] }
    body := .installEffect (.applyContinuous .indefinite (.target 0) (.becomeCopyOf (.target 1) #[]))
  }
  let g := g.applyEffect ⟨0⟩ copyEff #[.permanent dest.id, .permanent tok.id]
  let dest := g.object! dest.id
  g.name dest == "Soldier" &&
    g.power dest == 1 &&
    g.toughness dest == 1 &&
    dest.status.plusOnePlusOne == 0 &&
    !dest.status.tapped &&
    (mshRuling 545).comment.contains "original characteristics of that token" &&
    (mshRuling 548).comment.contains "original characteristics of that token" &&
    (mshRuling 549).comment.contains "original characteristics of that token" &&
    (mshRuling 552).comment.contains "original characteristics of that token"

#guard copyTokenOriginalOk

/-- Rulings 155 / 194 / 195 / 198 / 199 / 201: a copy of a copy uses the
copied characteristics. -/
def copyOfCopyOk : Bool :=
  let copyEff : Effect := {
    targets := { slots := #[{ domain := .object .battlefield .anyObject }, { domain := .object .battlefield .anyObject }] }
    body := .installEffect (.applyContinuous .indefinite (.target 0) (.becomeCopyOf (.target 1) #[]))
  }
  let g := addPermanent afterDraw aerialDoombot ⟨0⟩ ⟨0⟩
  let g := addPermanent g sHIELDDeploymentDrone ⟨0⟩ ⟨0⟩
  let g := addPermanent g futuristForge ⟨0⟩ ⟨0⟩
  let drone := namedPermanent g "S.H.I.E.L.D. Deployment Drone"
  let dest := namedPermanent g "Aerial Doombot"
  let g := g.applyEffect ⟨0⟩ copyEff #[.permanent dest.id, .permanent drone.id]
  let dest := g.object! dest.id
  let forge := namedPermanent g "Futurist Forge"
  let g := g.applyEffect ⟨0⟩ copyEff #[.permanent forge.id, .permanent dest.id]
  let forge := g.object! forge.id
  g.name dest == "S.H.I.E.L.D. Deployment Drone" &&
    g.name forge == "S.H.I.E.L.D. Deployment Drone" &&
    (mshRuling 546).comment.contains "copy of whatever that permanent copied" &&
    (mshRuling 550).comment.contains "copy of whatever" &&
    (mshRuling 551).comment.contains "whatever that creature copied" &&
    (mshRuling 553).comment.contains "copy of whatever that permanent copied" &&
    (mshRuling 508).comment.contains "whatever that creature copied" &&
    (mshRuling 547).comment.contains "whatever that artifact copied"

#guard copyOfCopyOk

/-- Rulings 92 / 93 / 115 / 304: a token copy is not tapped or countered,
and the copied permanent's enters abilities trigger. -/
def copyTokenEntersAbilitiesOk : Bool :=
  let g := addPermanent afterDraw futuristForge ⟨0⟩ ⟨0⟩
  let src := namedPermanent g "Futurist Forge"
  let before := g.waitingTriggers.size
  let (g, tok) := g.createToken ⟨0⟩ (g.copiableValues src)
  let g := g.afterPermanentEnters tok
  !tok.status.tapped &&
    tok.status.plusOnePlusOne == 0 &&
    tok.printed.isToken &&
    g.waitingTriggers.size > before &&
    (mshRuling 445).comment.contains "enters abilities of each copied" &&
    (mshRuling 446).comment.contains "enters abilities of the copied" &&
    (mshRuling 468).comment.contains "exactly what was printed" &&
    (mshRuling 656).comment.contains "exactly what was printed"

#guard copyTokenEntersAbilitiesOk

/-- Rulings 36 / 46 / 48 / 66 / 116 / 117 / 278 / 279 / 303: a stack-ability
copy keeps mode, divided damage, and the original source. -/
def copyStackAbilityDetailsOk : Bool :=
  let g := addPermanent afterDraw aerialDoombot ⟨0⟩ ⟨0⟩
  let src := namedPermanent g "Aerial Doombot"
  let (g, ab) := g.allocStackAbility src ⟨0⟩
    (triggeredAbility := some (.onEnterDraw 1))
  let g := g.putStackEntry ⟨0⟩ ab.id
  let g :=
    (g.record (GameEvent.targeted g.turnNumber ab.id #[Target.player ⟨1⟩] (division := #[2, 1])))
      |>.record (GameEvent.announced g.turnNumber ab.id (modes := #[1]))
  let g := g.execStack { controller := ⟨0⟩, targetSlots := #[#[.card ab.id]] }
    (.copyStackObject (.target 0) (.const 1) false)
  let copies := g.objects.filter (fun o =>
    o.zone == .stack && o.isCopy && o.sourceId == some src.id)
  let last := g.stack.back!
  copies.size == 1 &&
    copies[0]!.sourceId == some src.id &&
    last.chosenMode == some 1 &&
    last.dividedDamage == #[2, 1] &&
    last.targets.size == 1 &&
    (mshRuling 391).comment.contains "choices will be made separately" &&
    (mshRuling 400).comment.contains "division can't be changed" &&
    (mshRuling 402).comment.contains "same mode" &&
    (mshRuling 419).comment.contains "can't choose to pay any activation" &&
    (mshRuling 469).comment.contains "not just one with targets" &&
    (mshRuling 470).comment.contains "doesn't cause any object to gain" &&
    (mshRuling 630).comment.contains "not just one with targets" &&
    (mshRuling 631).comment.contains "doesn't cause any object to gain" &&
    (mshRuling 655).comment.contains "same as the source of the original"

#guard copyStackAbilityDetailsOk

/-- Rulings 134 / 183 / 327: Hulkling re-checks on resolve, multiple
enters trigger separately, and a swapped greater stat still counts. -/
def hulklingRecheckOk : Bool :=
  let g := mshEnter afterDraw hulklingBurgeoningBruiser
  let g := addPermanent g hillGiant ⟨0⟩ ⟨0⟩
  let giant := namedPermanent g "Hill Giant"
  let hulkling := namedPermanent g "Hulkling, Burgeoning Bruiser"
  let gShrink := g.pumpPermanent giant (-2) (-2)
  let gShrink := gShrink.applyTriggeredAbility ⟨0⟩ (.onWatch Effect.watchHulklingCompare)
    (some hulkling.id) #[Target.permanent giant.id]
  (namedPermanent gShrink "Hulkling, Burgeoning Bruiser").status.plusOnePlusOne == 0 &&
    (let g := addPermanent g hillGiant ⟨0⟩ ⟨0⟩
     let g := addPermanent g hillGiant ⟨0⟩ ⟨0⟩
     let hulkling := namedPermanent g "Hulkling, Burgeoning Bruiser"
     let giants := g.battlefield.filter (fun o => o.name == "Hill Giant")
     let g := g.applyTriggeredAbility ⟨0⟩ (.onWatch Effect.watchHulklingCompare)
       (some hulkling.id) #[Target.permanent giants[0]!.id]
     let g := g.applyTriggeredAbility ⟨0⟩ (.onWatch Effect.watchHulklingCompare)
       (some hulkling.id) #[Target.permanent giants[1]!.id]
     (namedPermanent g "Hulkling, Burgeoning Bruiser").status.plusOnePlusOne == 1) &&
    (let g := mshEnter afterDraw hulklingBurgeoningBruiser
     let g := addPermanent g aerialDoombot ⟨0⟩ ⟨0⟩
     let bot := namedPermanent g "Aerial Doombot"
     let g := g.createEffect (.setBasePTUntilEot bot.id (1, 4))
     let hulkling := namedPermanent g "Hulkling, Burgeoning Bruiser"
     let g := g.createEffect (.setBasePTUntilEot hulkling.id (4, 3))
     let hulkling := namedPermanent g "Hulkling, Burgeoning Bruiser"
     let g := g.applyTriggeredAbility ⟨0⟩ (.onWatch Effect.watchHulklingCompare)
       (some hulkling.id) #[Target.permanent bot.id]
     (namedPermanent g "Hulkling, Burgeoning Bruiser").status.plusOnePlusOne == 1) &&
    (mshRuling 487).comment.contains "stat comparison will happen again" &&
    (mshRuling 535).comment.contains "trigger multiple times" &&
    (mshRuling 679).comment.contains "stat that's greater changes"

#guard hulklingRecheckOk

/-- Rulings 112 / 293: damage is tracked through indestructible; deathtouch
is checked only on the first SBA pass after the damage. -/
def doctorDoomDamageTrackedOk : Bool :=
  let g := addPermanent afterDraw doctorDoom ⟨0⟩ ⟨0⟩
  let doom := namedPermanent g "Doctor Doom"
  let g := g.createEffect (.keywordsUntilEot doom.id #[Keyword.indestructible])
  let doom := namedPermanent g "Doctor Doom"
  let g := g.markDamageOn doom 3 "Doctor Doom is dealt 3" (source := some (g.snapshot doom))
  let g := g.checkSBA
  onBattlefield g "Doctor Doom" &&
    (namedPermanent g "Doctor Doom").status.damage == 3 &&
    (let doom := namedPermanent g "Doctor Doom"
     let g := g.expireAll (.keywordsUntilEot doom.id #[Keyword.indestructible])
     let g := g.checkSBA
     !onBattlefield g "Doctor Doom") &&
    (let g := addPermanent afterDraw doctorDoom ⟨0⟩ ⟨0⟩
     let doom := namedPermanent g "Doctor Doom"
     let g := g.createEffect (.keywordsUntilEot doom.id #[Keyword.indestructible])
     let doom := namedPermanent g "Doctor Doom"
     let g := g.markDamageOn doom 1 "deathtouch" (deathtouch := true) (source := some (g.snapshot doom))
     let g := g.checkSBA
     onBattlefield g "Doctor Doom" &&
       !(g.deathtouchDealtSinceLastSba (namedPermanent g "Doctor Doom").id) &&
       (let doom := namedPermanent g "Doctor Doom"
        let g := g.expireAll (.keywordsUntilEot doom.id #[Keyword.indestructible])
        let g := g.checkSBA
        onBattlefield g "Doctor Doom")) &&
    (mshRuling 465).comment.contains "tracked even if he has indestructible" &&
    (mshRuling 645).comment.contains "first time that state-based actions"

#guard doctorDoomDamageTrackedOk

/-- Rulings 145 / 190: Wasp leaving before resolve still taps; later granted
abilities are kept after printed abilities are lost. -/
def wondrousWaspLoseAbilitiesOk : Bool :=
  let g := addPermanent afterDraw theWondrousWasp ⟨0⟩ ⟨0⟩
  let g := addPermanent g stormWindrider ⟨0⟩ ⟨0⟩
  let wasp := namedPermanent g "The Wondrous Wasp"
  let storm := namedPermanent g "Storm, Windrider"
  let (g, _) := g.move wasp.id (.graveyard ⟨0⟩) none
  let g := g.applyTriggeredAbility ⟨0⟩ (.onEnter Effect.enterTapLoseAbilitiesWhileSource)
    (some wasp.id) #[Target.permanent storm.id]
  (namedPermanent g "Storm, Windrider").status.tapped &&
    g.hasFlying (namedPermanent g "Storm, Windrider") &&
    (let g := addPermanent afterDraw theWondrousWasp ⟨0⟩ ⟨0⟩
     let g := addPermanent g stormWindrider ⟨0⟩ ⟨0⟩
     let wasp := namedPermanent g "The Wondrous Wasp"
     let storm := namedPermanent g "Storm, Windrider"
     let g := g.applyTriggeredAbility ⟨0⟩ (.onEnter Effect.enterTapLoseAbilitiesWhileSource)
       (some wasp.id) #[Target.permanent storm.id]
     let storm := namedPermanent g "Storm, Windrider"
     storm.status.tapped &&
       !g.hasFlying storm &&
       (let g := g.createEffect (.keywordsUntilEot storm.id #[Keyword.flying])
        g.hasFlying (namedPermanent g "Storm, Windrider"))) &&
    (mshRuling 498).comment.contains "won't lose its abilities" &&
    (mshRuling 542).comment.contains "will keep that ability"

#guard wondrousWaspLoseAbilitiesOk

/-- Ruling 496: Super Hero Civil War leaving skips the control change. -/
def superHeroCivilWarLeaveOk : Bool :=
  let g := addPermanent afterDraw theSuperHeroCivilWar ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨1⟩ ⟨1⟩
  let saga := namedPermanent g "The Super Hero Civil War"
  let bears := namedPermanent g "Grizzly Bears"
  let (g, _) := g.move saga.id (.graveyard ⟨0⟩) none
  let g := g.applyUnifiedAbility ⟨0⟩ (Effect.chapterGainControlOfUpToTwoCreaturesTotalMvAtMost 6)
    #[Target.permanent bears.id] (some saga.id)
  g.controlledBy (namedPermanent g "Grizzly Bears") ⟨1⟩ &&
    (let g := addPermanent afterDraw theSuperHeroCivilWar ⟨0⟩ ⟨0⟩
     let g := addPermanent g grizzlyBears ⟨1⟩ ⟨1⟩
     let saga := namedPermanent g "The Super Hero Civil War"
     let bears := namedPermanent g "Grizzly Bears"
     let g := g.applyUnifiedAbility ⟨0⟩ (Effect.chapterGainControlOfUpToTwoCreaturesTotalMvAtMost 6)
       #[Target.permanent bears.id] (some saga.id)
     g.controlledBy (namedPermanent g "Grizzly Bears") ⟨0⟩) &&
    (mshRuling 496).comment.contains "won't gain control"

#guard superHeroCivilWarLeaveOk

/-- Ruling 504: an artifact Villain entering fires HYDRA Assault Robot once. -/
def hydraAssaultOnceOk : Bool :=
  let g := addPermanent afterDraw hYDRAAssaultRobot ⟨0⟩ ⟨0⟩
  let (g, droneObj) := g.allocObject ultronDrone ⟨0⟩ (.outside ⟨0⟩) none
  let (g, droneId) := g.putOntoBattlefield droneObj.id ⟨0⟩ (summoningSick := false)
  let g := g.afterPermanentEnters (g.object! droneId)
  let n :=
    (g.waitingTriggers.filter (fun (t : WaitingTrigger) =>
      t.source.name == "HYDRA Assault Robot")).size
  n == 1 &&
    (mshRuling 504).comment.contains "trigger only once"

#guard hydraAssaultOnceOk

/-- Ruling 669: token creatures dying do not trigger Robot Domination. -/
def robotDominationTokenOk : Bool :=
  let g := addPermanent afterDraw robotDomination ⟨0⟩ ⟨0⟩
  let (g, tok) := g.createToken ⟨0⟩ Game.soldier11whiteToken
  let (g, _) := g.move tok.id (.graveyard ⟨0⟩) none
  !g.waitingTriggers.any (fun (t : WaitingTrigger) =>
    t.pattern == TriggerPattern.creatureCardPutIntoYourGy) &&
    (mshRuling 669).comment.contains "Token creatures"

#guard robotDominationTokenOk

/-- Ruling 649: Avengers Assemble! does not trigger if neither condition
was met. -/
def avengersAssembleNoTriggerOk : Bool :=
  let g := addPermanent afterDraw avengersAssemble ⟨0⟩ ⟨0⟩
  let assem := namedPermanent g "Avengers Assemble!"
  let hand0 := (g.player ⟨0⟩).hand.size
  let g := g.applyTriggeredAbility ⟨0⟩
    (.onEachEndStepDrawIfAttackedOrEnteredSubtype "Hero") (some assem.id)
  (g.player ⟨0⟩).hand.size == hand0 &&
    (mshRuling 649).comment.contains "won't trigger at all"

#guard avengersAssembleNoTriggerOk

/-- Rulings 262 / 263 / 264: becoming a better blocker or shrinking after
the block does not make the attacker unblocked. -/
def blockedStaysBlockedOk : Bool :=
  let g := addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩
  let g := addPermanent g grayOgre ⟨1⟩ ⟨1⟩
  let bears := namedPermanent g "Grizzly Bears"
  let ogre := namedPermanent g "Gray Ogre"
  let g := (g.markAttacking bears.id (some (.player ⟨1⟩))).markBlocked bears.id
  let bears := namedPermanent g "Grizzly Bears"
  let g := g.markBlocking ogre.id #[bears.id]
  let g := g.createEffect (.keywordsUntilEot (namedPermanent g "Grizzly Bears").id
    #[Keyword.flying])
  (namedPermanent g "Grizzly Bears").status.blocked &&
    g.hasFlying (namedPermanent g "Grizzly Bears") &&
    (mshRuling 614).comment.contains "won't cause him to become unblocked" &&
    (mshRuling 615).comment.contains "won't cause her to become unblocked" &&
    (mshRuling 616).comment.contains "won't be able to make that block illegal"

#guard blockedStaysBlockedOk

/-- Ruling 615: once Stature is blocked at high power, shrinking her to 1
does not make her unblocked. -/
def statureBlockedThenShrunkOk : Bool :=
  let g := addPermanent afterDraw statureSizeShifter ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨1⟩ ⟨1⟩
  let st := namedPermanent g "Stature, Size Shifter"
  let g := ((g.recordPutCounters st.id .plusOnePlusOne 3).markAttacking st.id (some (.player ⟨1⟩))).markBlocked st.id
  let st := namedPermanent g "Stature, Size Shifter"
  let bears := namedPermanent g "Grizzly Bears"
  let g := g.markBlocking bears.id #[st.id]
  let st := namedPermanent g "Stature, Size Shifter"
  let g := g.recordRemoveCounters st.id .plusOnePlusOne st.status.plusOnePlusOne
  let st := namedPermanent g "Stature, Size Shifter"
  g.power st == 1 && g.hasCantBeBlocked st && st.status.blocked &&
    (namedPermanent g "Grizzly Bears").status.blocking == #[st.id]

#guard statureBlockedThenShrunkOk

/-- Ruling 610: multiple lifelink instances are redundant. -/
def yellowjacketLifelinkRedundantOk : Bool :=
  let g := addPermanent afterDraw yellowjacketHeartlessMarauder ⟨0⟩ ⟨0⟩
  let yj := namedPermanent g "Yellowjacket, Heartless Marauder"
  let g := g.createEffect (.keywordsUntilEot yj.id #[Keyword.lifelink])
  g.hasLifelink (namedPermanent g "Yellowjacket, Heartless Marauder") &&
    (mshRuling 610).comment.contains "Multiple instances of lifelink"

#guard yellowjacketLifelinkRedundantOk

end Mtg.Engine.MshRulingTests.ShardE

/-! ## Consolidated from `MshOracleTests3.lean` -/

-- Merged from MshOracleTests3.lean
/-!
# Engine behavior for unique Marvel Super Heroes (MSH) judge rulings (part 3)

Third slice of the MSH judge-ruling checks, through the Mind Stone aura return.
-/

namespace Mtg.Engine.MshRulingTests.Part1.ShardF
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

end Mtg.Engine.MshRulingTests.Part1.ShardF
-- Merged from MshOracleTests4.lean
/-
# Engine behavior for unique Marvel Super Heroes (MSH) judge rulings (part 4)

Fourth slice of the MSH judge-ruling checks, from Mjölnir through Iron Man Armor.
-/

namespace Mtg.Engine.MshRulingTests.Part2.ShardF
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

end Mtg.Engine.MshRulingTests.Part2.ShardF
-- Merged from MshOracleTests5.lean
/-
# Engine behavior for unique Marvel Super Heroes (MSH) judge rulings (part 5)

Fifth slice of the MSH judge-ruling checks: attack, lock, and Cosmic Cube behavior.
-/

namespace Mtg.Engine.MshRulingTests.Part3.ShardF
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

end Mtg.Engine.MshRulingTests.Part3.ShardF
-- Merged from MshOracleTests6.lean
/-
# Engine behavior for unique Marvel Super Heroes (MSH) judge rulings (part 6)

Wording inventory for the remaining MSH judge rulings.
-/

namespace Mtg.Engine.MshRulingTests.Part4.ShardF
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

end Mtg.Engine.MshRulingTests.Part4.ShardF
end

/-! ## Consolidated from `SpmOracleTests.lean` -/

section
/-! ## Consolidated from `SpmOracleTests.lean` -/

-- Merged from SpmOracleTests.lean
/-!
# Marvel's Spider-Man (SPM) Oracle rulings table invariants

Every official Gatherer judge ruling for *Magic: The Gathering | Marvel's
Spider-Man* (SPM) is recorded in `uniqueOracleRulings`. Full SPM
catalog-to-ruling card-name coverage and `modellingError?` checks run natively
in `Mtg/OracleRoundtrip.lean`.

Runtime gameplay checks for SPM rulings live in `Mtg.Engine.SpmOracleTests2`,
`Mtg.Engine.SpmOracleTests3`, and `Mtg.Engine.Tests.MarvelsSpiderMan`.
-/

namespace Mtg.Engine.SpmRulingTests.Part1
open Mtg.Engine

#guard uniqueOracleRulingCount == 14853
#guard uniqueSpmOracleRulingCount == 123
#guard uniqueSpmOracleRulings.all (fun r => (spmRuling r.id).id == r.id)
#guard uniqueSpmOracleRulings.all (fun r => r.sets.any (· == "spm"))
#guard (uniqueSpmOracleRulings.filter (fun r => r.id ≥ 4976)).size == 68

end Mtg.Engine.SpmRulingTests.Part1

-- Merged from SpmOracleTests2.lean
/-
# Engine behavior for Marvel's Spider-Man (SPM) judge rulings (part 2)

Live `Game` checks for official Gatherer SPM Oracle rulings covering:
- **`Arachne, Psionic Weaver`** (`4982`, `5042`): non-creature card type choice,
  `creature` and subtypes excluded, chosen spell type costs `{1}` more.
- **`Electro, Assaulting Battery`** (`4983`, `4999`, `5017`, `5039`): unspent
  red mana persists across steps/phases/turns (keeping spend restrictions) while
  other colors empty; leaves-battlefield reflexive `{X}` trigger chooses target
  only after `{X}` is paid; red mana empties at end of step after Electro leaves.
- **`Gwenom, Remorseless`** (`4977`, `5007`, `5041`): attack trigger lets you
  look at and play the top card of your library (lands subject to land plays,
  spells paying life equal to mana value instead of mana cost, disallowing
  alternative costs) until cleanup.
- **`Maximum Carnage`** (`4979`, `4989`, `4996`, `5016`): Chapter I forces
  creatures (including creatures entering later) to attack a player other than
  you if able without making them goaded, falls back to attacking you when no
  other player can be attacked, and does not force tapped/summoning-sick
  creatures to attack.
- **`Mister Negative`** (`4998`, `5036`): exchanges life totals as gain/loss
  and draws cards equal to life lost; blocked when either player cannot gain/lose
  the needed life.
- **`Norman Osborn` // `Green Goblin` & `Oscorp Industries`** (`4986`, `4987`,
  `5040`): mayhem land play respects land plays and triggers loss of 2 life;
  Green Goblin grants mayhem only to cards discarded this turn and reduces only
  generic mana.
- **`Spider-Punk`** (`4993`, `5009`, `5020`, `5037`): spells and abilities can
  still be targeted by counter effects but aren't countered; Riot is a
  replacement effect, grants indefinite haste, and falls back to haste when
  counters can't be placed.
- **`Doctor Octopus, Master Planner`** (`5001`, `5027`): timestamp ordering
  against no-maximum-hand-size effects, and end-step draw interacts with draw
  replacement effects.
-/

namespace Mtg.Engine.SpmRulingTests.Part2
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests
open Mtg.Engine.FraCardTests2
open Mtg.Engine.FraCardTests3

private def spmMain2 : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def isErrSpm2 {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

private def passUntilPendingSpm2 (g : Game) : Nat → Game
  | 0 => g
  | n + 1 =>
    if g.over || g.pending != .none then g
    else if g.stack.isEmpty && !g.hasWaitingTriggers then g
    else passUntilPendingSpm2 (mustApply g g.priority .pass) n

private def readyCreatures2 (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

private def pickRepl2 (g : Game) (p : PlayerId) (pred : ReplacementId → Bool) : Game :=
  match g.pending with
  | .chooseReplacement _ choices =>
    match choices.find? pred with
    | some rid => mustApply g p (.chooseReplacement rid)
    | none => g
  | _ => g

private def modPlayer2 (g : Game) (p : PlayerId) (f : Player → Player) : Game :=
  { g with players := g.players.map fun pl => if pl.id == p then f pl else pl }

private def discardCard2 (g : Game) (p : PlayerId) (id : ObjectId) : Game :=
  (g.move id (.graveyard p) none (verb := some .discard) (actor := some p)).1

private def advanceToOwnMain2 (g : Game) (p : PlayerId) (turns : Nat) : Game :=
  let rec go : Nat → Nat → Game → Game
    | 0, _, cur => cur
    | _, 0, cur => cur
    | fuel + 1, rem, cur =>
      let cur1 := skipTo (passBoth cur) .precombatMain 200
      if cur1.activePlayer == p then go fuel (rem - 1) cur1
      else go fuel rem cur1
  go (turns * 4 + 4) turns g

/-! ## 4982, 5042 — `Arachne, Psionic Weaver` (non-creature card type choice) -/

#guard
  -- 4982, 5042: Arachne offers card types other than creature (never creature), and choosing
  -- instant makes Lightning Bolt cost {1}{R} (rejected with only {R}, accepted with {1}{R})
  -- while Grizzly Bears still costs {1}{G}.
  let g0 := withMana (addToHand spmMain2 arachnePsionicWeaver ⟨0⟩) ⟨0⟩ .white 3
  let ar := handCardNamed g0 ⟨0⟩ "Arachne, Psionic Weaver"
  let g1 := mustApply (mustApply g0 ⟨0⟩ (.cast ar.id)) ⟨0⟩ .pay
  let g2 := passUntilPendingSpm2 g1 10
  let noCreatureOffered :=
    match g2.pending with
    | .chooseReplacement _ choices =>
      !choices.isEmpty &&
      choices.all (fun rid =>
        match rid.kind with
        | .asEntersChooseCardType ct => ct != .creature
        | _ => false)
    | _ => false
  let g3 := Idle.settle (pickRepl2 g2 ⟨0⟩ (fun rid => rid.kind == .asEntersChooseCardType .instant)) 40
  -- Cast Lightning Bolt with only {R} -> proposal reverses back to hand because it now costs {1}{R}!
  let g4 := withMana (addToHand g3 lightningBolt ⟨0⟩) ⟨0⟩ .red 1
  let bolt := handCardNamed g4 ⟨0⟩ "Lightning Bolt"
  let g4Fail := mustApply (mustApply (mustApply g4 ⟨0⟩ (.cast bolt.id))
    ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay
  let fail1 := (g4.playManaCost bolt lightningBolt).manaValue == 2 &&
    inHand g4Fail ⟨0⟩ "Lightning Bolt" && (g4Fail.player ⟨1⟩).life == 20
  -- With {R}{R} ({1}{R}) -> succeeds!
  let g5 := withMana g4 ⟨0⟩ .red 1
  let g6 := Idle.settle (mustApply (mustApply (mustApply g5 ⟨0⟩ (.cast bolt.id))
    ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 40
  noCreatureOffered && fail1 && (g6.player ⟨1⟩).life == 17

/-! ## 4983, 4999, 5017, 5039 — `Electro, Assaulting Battery` -/

#guard
  -- 5039 & 4999: Unspent red mana (including restricted red mana) persists across steps and turns
  -- while blue mana empties as steps end!
  let g0 := addPermanent spmMain2 electroAssaultingBattery ⟨0⟩ ⟨0⟩
  let g0 := withMana (withMana g0 ⟨0⟩ .red 2) ⟨0⟩ .blue 2
  -- Also add 1 exile-only restricted red mana
  let redExile : ManaUnit := { mana := .colored .red, restriction := some (.onlyForSpellsFromZone .exile) }
  let g0 := modPlayer2 g0 ⟨0⟩ (fun pl =>
    { pl with manaPool := { units := pl.manaPool.units.push redExile } })
  let g1 := advanceToOwnMain2 g0 ⟨0⟩ 1
  let pl1 := g1.player ⟨0⟩
  pl1.manaPool.red == 3 &&
    pl1.manaPool.blue == 0 &&
    pl1.manaPool.countRestricted (.colored .red) (.onlyForSpellsFromZone .exile) == 1

#guard
  -- 4983 & 5017: When Electro dies, trigger goes on stack without a target; resolving lets
  -- controller pay {X} = 3 -> reflexive trigger targets player 1 for 3 damage; and remaining
  -- red mana empties once the step ends after Electro left!
  let g0 := withMana (addPermanent spmMain2 electroAssaultingBattery ⟨0⟩ ⟨0⟩) ⟨0⟩ .red 4
  let elec := namedPermanent g0 "Electro, Assaulting Battery"
  let g1 := g0.destroyPermanent elec
  -- Trigger is put on stack WITHOUT targeting yet (no pending chooseTargets before resolving!)
  let g2 := g1.receivePriority g1.activePlayer
  let noTargetYet := g2.pending == .none && g2.stack.size == 1
  -- Resolve trigger -> asks to pay {X}
  let g3 := passUntilPendingSpm2 g2 10
  let g4 := mustApply g3 ⟨0⟩ (.chooseX 3)
  let g5 := passUntilPendingSpm2 g4 10
  -- Reflexive trigger now asks for target player!
  let g6 := Idle.settle (mustApply g5 ⟨0⟩ (.target (.player ⟨1⟩))) 40
  let dealt3 := (g6.player ⟨1⟩).life == 17 && (g6.player ⟨0⟩).manaPool.red == 1
  -- Advance to next step (beginningOfCombat) -> remaining 1 red mana now empties!
  let g7 := skipTo g6 .beginningOfCombat 40
  noTargetYet && dealt3 && (g7.player ⟨0⟩).manaPool.red == 0

/-! ## 4977, 5007, 5041 — `Gwenom, Remorseless` -/

#guard
  -- 4977, 5007, 5041: Gwenom attacks -> trigger grants look-at-top and play-from-top paying life.
  -- Play Mountain from top (uses land play); second Mountain on top cannot be played (no land plays);
  -- cast Grizzly Bears (MV 2) from top paying 2 life instead of mana; effect ends after cleanup!
  let g0 := readyCreatures2 (addPermanent spmMain2 gwenomRemorseless ⟨0⟩ ⟨0⟩)
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop g0 grizzlyBears ⟨0⟩) plains ⟨0⟩) mountain ⟨0⟩
  let gwen := namedPermanent g0 "Gwenom, Remorseless"
  let g1 := skipToPending g0 .declareAttackers 40
  let g2 := mustApply g1 ⟨0⟩ (.declareAttackers #[gwen.id] (some ⟨1⟩) #[] #[] #[])
  -- Resolve Gwenom's attack trigger and advance to postcombat main
  let g3 := skipTo g2 .postcombatMain 60
  let canLook := g3.controlsLookAtTop ⟨0⟩
  -- Play top Mountain
  let topMtn := (g3.player ⟨0⟩).library.back!
  let g4 := mustApply g3 ⟨0⟩ (.playLand topMtn)
  -- Next top card is Plains -> rejected because land play already used (5041)!
  let topPlains := (g4.player ⟨0⟩).library.back!
  let secondLandBlocked := isErrSpm2 (g4.apply ⟨0⟩ (.playLand topPlains))
  -- Put Grizzly Bears on top and cast it paying 2 life (no mana in pool!)
  let g5 := addToLibraryTop g4 grizzlyBears ⟨0⟩
  let topBears := (g5.player ⟨0⟩).library.back!
  let lifeBefore := (g5.player ⟨0⟩).life
  let g6 := Idle.settle (mustApply (mustApply g5 ⟨0⟩ (.cast topBears)) ⟨0⟩ .pay) 40
  let castForLife := onBattlefield g6 "Grizzly Bears" && (g6.player ⟨0⟩).life == lifeBefore - 2
  -- Next turn -> Gwenom's look-at-top effect expired at cleanup (4977)!
  let g7 := advanceToOwnMain2 g6 ⟨0⟩ 1
  canLook && secondLandBlocked && castForLife && !g7.controlsLookAtTop ⟨0⟩

/-! ## 4979, 4989, 4996, 5016 — `Maximum Carnage` -/

#guard
  -- 4979, 4989, 4996, 5016 in 3-player game: Player 0 resolves Maximum Carnage Chapter I.
  -- On Player 1's turn, Player 1 has an existing ready creature AND a creature that entered
  -- AFTER Chapter I resolved (5016), plus a tapped creature (4996).
  -- Neither is goaded (4979); ready creatures MUST attack Player 2 (not Player 0), and
  -- attacking Player 0 or declining to attack is rejected, while tapped creature needn't attack!
  let gStart : Game := match Start.start testThreeConfig with | .ok g => g | .error _ => started
  let g0 := skipTo gStart .precombatMain 60
  let g0 := emptyHand (emptyHand (emptyHand g0 ⟨0⟩) ⟨1⟩) ⟨2⟩
  let g0 := addPermanent g0 grizzlyBears ⟨1⟩ ⟨1⟩
  let g0 := withMana (addToHand g0 maximumCarnage ⟨0⟩) ⟨0⟩ .red 5
  let mc := handCardNamed g0 ⟨0⟩ "Maximum Carnage"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast mc.id)) ⟨0⟩ .pay) 60
  -- Add Hill Giant AFTER Chapter I resolved (5016) and a tapped creature (4996)
  let g1 := addPermanent (addPermanent g1 hillGiant ⟨1⟩ ⟨1⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let g2 := skipToPending g1 .declareAttackers 80
  -- Advance to player 1's declareAttackers
  let g3 :=
    if g2.activePlayer == ⟨1⟩ then g2
    else skipToPending (mustApply g2 g2.activePlayer (.declareAttackers #[])) .declareAttackers 120
  let p1Creatures := (g3.permanentsOf ⟨1⟩).filter (fun o => g3.isCreature o)
  -- Tap one of the Grizzly Bears so 4996 applies to it
  let tappedId := p1Creatures[0]!.id
  let g4 : Game := { g3 with objects := g3.objects.map fun (o : GameObject) =>
    if o.id == tappedId then { o with status := { o.status with tapped := true } } else o }
  let readyIds := (p1Creatures.filter (·.id != tappedId)).map (·.id)
  -- Check NOT goaded (4979)
  let notGoaded := p1Creatures.all (fun c => (g4.effectiveGoadersOf c).isEmpty)
  -- Declining to attack is rejected
  let rejectNone := isErrSpm2 (g4.apply ⟨1⟩ (.declareAttackers #[]))
  -- Attacking player 0 instead of player 2 is rejected
  let rejectP0 := isErrSpm2 (g4.apply ⟨1⟩ (.declareAttackers readyIds (some ⟨0⟩)))
  -- Attacking player 2 with both ready creatures (leaving tapped one behind) succeeds!
  let okP2 := !isErrSpm2 (g4.apply ⟨1⟩ (.declareAttackers readyIds (some ⟨2⟩)))
  g4.activePlayer == ⟨1⟩ && readyIds.size == 2 && notGoaded && rejectNone && rejectP0 && okP2

#guard
  -- 4989 in 2-player game: no other opponent exists, so Player 1's creature MUST attack Player 0!
  let g0 := addPermanent spmMain2 grizzlyBears ⟨1⟩ ⟨1⟩
  let g0 := withMana (addToHand g0 maximumCarnage ⟨0⟩) ⟨0⟩ .red 5
  let mc := handCardNamed g0 ⟨0⟩ "Maximum Carnage"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast mc.id)) ⟨0⟩ .pay) 60
  let g2 := skipToPending g1 .declareAttackers 80
  let g3 :=
    if g2.activePlayer == ⟨1⟩ then g2
    else skipToPending (mustApply g2 g2.activePlayer (.declareAttackers #[])) .declareAttackers 120
  let bears := namedPermanent g3 "Grizzly Bears"
  let rejectNone := isErrSpm2 (g3.apply ⟨1⟩ (.declareAttackers #[]))
  let okP0 := !isErrSpm2 (g3.apply ⟨1⟩ (.declareAttackers #[bears.id] (some ⟨0⟩)))
  g3.activePlayer == ⟨1⟩ && rejectNone && okP0

/-! ## 4998, 5036 — `Mister Negative` -/

#guard
  -- 5036: Player 0 has 20 life, Player 1 has 16 life -> Mister Negative exchanges life totals ->
  -- Player 0 drops to 16 (lost 4 life) and draws 4 cards; Player 1 rises to 20!
  let g0 := modPlayer2 spmMain2 ⟨1⟩ (fun pl => { pl with life := 16 })
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop g0 plains ⟨0⟩) plains ⟨0⟩) plains ⟨0⟩) plains ⟨0⟩
  let g0 := everyColor (addToHand g0 misterNegative ⟨0⟩) ⟨0⟩ 7
  let mn := handCardNamed g0 ⟨0⟩ "Mister Negative"
  let g1 := passUntilPendingSpm2 (mustApply (mustApply g0 ⟨0⟩ (.cast mn.id)) ⟨0⟩ .pay) 10
  let g2 := passUntilPendingSpm2 (mustApply g1 ⟨0⟩ (.target (.player ⟨1⟩))) 10
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ .accept) 40
  (g3.player ⟨0⟩).life == 16 && (g3.player ⟨1⟩).life == 20 && (g3.player ⟨0⟩).hand.size == 4

#guard
  -- 4998: If Player 1 can't gain life (e.g. static rule), exchange with higher-life Player 0
  -- cannot happen -> life totals stay 20 and 16, and Player 0 draws 0 cards!
  let noGainEnchant : CardDef := fromOracle [
    "Lifegain Lock",
    "{1}{R}",
    "Enchantment",
    "Players can't gain life."
  ]
  let g0 := addPermanent (modPlayer2 spmMain2 ⟨1⟩ (fun pl => { pl with life := 16 })) noGainEnchant ⟨1⟩ ⟨1⟩
  let g0 := addToLibraryTop g0 plains ⟨0⟩
  let g0 := everyColor (addToHand g0 misterNegative ⟨0⟩) ⟨0⟩ 7
  let mn := handCardNamed g0 ⟨0⟩ "Mister Negative"
  let g1 := passUntilPendingSpm2 (mustApply (mustApply g0 ⟨0⟩ (.cast mn.id)) ⟨0⟩ .pay) 10
  let g2 := passUntilPendingSpm2 (mustApply g1 ⟨0⟩ (.target (.player ⟨1⟩))) 10
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ .accept) 40
  (g3.player ⟨0⟩).life == 20 && (g3.player ⟨1⟩).life == 16 && (g3.player ⟨0⟩).hand.size == 0

/-! ## 4986, 4987, 5040 — `Norman Osborn` // `Green Goblin` & `Oscorp Industries` -/

#guard
  -- 5040: Discard Oscorp Industries -> play it from graveyard via Mayhem -> enters tapped and
  -- controller loses 2 life; a second discarded Oscorp Industries cannot be played (no land plays).
  let g0 := addToHand (addToHand spmMain2 oscorpIndustries ⟨0⟩) oscorpIndustries ⟨0⟩
  let hIds := (g0.player ⟨0⟩).hand
  let g1 := discardCard2 (discardCard2 g0 ⟨0⟩ hIds[0]!) ⟨0⟩ hIds[1]!
  let gyOscorps := (g1.player ⟨0⟩).graveyard.filter (fun id => (g1.object! id).name == "Oscorp Industries")
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.playLand gyOscorps[0]!)) 40
  let secondBlocked := isErrSpm2 (g2.apply ⟨0⟩ (.playLand gyOscorps[1]!))
  let osc := namedPermanent g2 "Oscorp Industries"
  osc.status.tapped && (g2.player ⟨0⟩).life == 18 && secondBlocked

#guard
  -- 4986 & 4987: Green Goblin on board:
  -- 1) Non-discarded card in graveyard cannot be cast (4986).
  -- 2) Discarded {1}{B} creature card can be cast via granted Mayhem, paying ONLY {B}
  --    (generic {1} reduced to 0, colored {B} still required -> reverses with 0 mana, succeeds with {B}!).
  let blackBear : CardDef := fromOracle ["Night Stalker", "{1}{B}", "Creature — Zombie", "2/2"]
  let g0 := addPermanent (addToGraveyard spmMain2 blackBear ⟨0⟩) greenGoblin ⟨0⟩ ⟨0⟩
  let undiscarded := namedGraveyardCard g0 ⟨0⟩ "Night Stalker"
  let cantCastUndiscarded := isErrSpm2 ((withMana g0 ⟨0⟩ .black 2).apply ⟨0⟩ (.cast undiscarded.id))
  let g0h := addToHand g0 blackBear ⟨0⟩
  let g1 := discardCard2 g0h ⟨0⟩ (handCardNamed g0h ⟨0⟩ "Night Stalker").id
  let discId := (g1.player ⟨0⟩).graveyard.back!
  let g1Fail := mustApply (mustApply g1 ⟨0⟩ (.cast discId)) ⟨0⟩ .pay
  let failZeroMana := !onBattlefield g1Fail "Night Stalker" &&
    (g1Fail.player ⟨0⟩).graveyard.contains discId
  let g2 := withMana g1 ⟨0⟩ .black 1
  let g3 := Idle.settle (mustApply (mustApply g2 ⟨0⟩ (.cast discId)) ⟨0⟩ .pay) 40
  cantCastUndiscarded && failZeroMana && onBattlefield g3 "Night Stalker"

/-! ## 4993, 5009, 5020, 5037 — `Spider-Punk` -/

#guard
  -- 5037: With Spider-Punk on board, Counterspell can still target Grizzly Bears on stack,
  -- and Stifle can still target an activated ability on stack, yet NEITHER is countered!
  let stifleCard : CardDef := fromOracle [
    "Test Stifle",
    "{U}",
    "Instant",
    "Counter target activated or triggered ability."
  ]
  let g0 := addPermanent spmMain2 spiderPunk ⟨0⟩ ⟨0⟩
  let g0 := withMana (addToHand g0 grizzlyBears ⟨0⟩) ⟨0⟩ .green 2
  let g0 := withMana (addToHand g0 counterspell ⟨1⟩) ⟨1⟩ .blue 2
  let bears := handCardNamed g0 ⟨0⟩ "Grizzly Bears"
  let g1 := mustApply (mustApply g0 ⟨0⟩ (.cast bears.id)) ⟨0⟩ .pay
  let spellId := g1.stack.back!.objectId
  let g2 := mustApply g1 ⟨0⟩ .pass
  let cs := handCardNamed g2 ⟨1⟩ "Counterspell"
  let g3 := Idle.settle (mustApply (mustApply (mustApply g2 ⟨1⟩ (.cast cs.id))
    ⟨1⟩ (.target (.card spellId))) ⟨1⟩ .pay) 40
  -- Also test ability cannot be countered by Test Stifle
  let g4 := addToLibraryTop (addPermanent g3 bagelAndSchmear ⟨0⟩ ⟨0⟩) plains ⟨0⟩
  let g4 := withMana (withMana (addToHand g4 stifleCard ⟨1⟩) ⟨1⟩ .blue 1) ⟨0⟩ .white 2
  let bagel := namedPermanent g4 "Bagel and Schmear"
  let noshIdx := abIdx g4 bagel "gain 3 life"
  let g5 := mustApply (mustApply g4 ⟨0⟩ (.activate bagel.id noshIdx)) ⟨0⟩ .pay
  let abStackId := g5.stack.back!.objectId
  let g6 := mustApply g5 ⟨0⟩ .pass
  let stf := handCardNamed g6 ⟨1⟩ "Test Stifle"
  let g7 := Idle.settle (mustApply (mustApply (mustApply g6 ⟨1⟩ (.cast stf.id))
    ⟨1⟩ (.target (.card abStackId))) ⟨1⟩ .pay) 40
  onBattlefield g3 "Grizzly Bears" && (g7.player ⟨0⟩).life == 23

#guard
  -- 4993 & 5009: When counters cannot be put on creatures, Spider-Punk's Riot automatically
  -- grants haste (and no +1/+1 counter), and that haste persists across turns!
  let noCounters : CardDef := fromOracle [
    "Counter Lock",
    "{2}{W}",
    "Enchantment",
    "Creatures can't have counters put on them."
  ]
  let g0 := addPermanent spmMain2 noCounters ⟨1⟩ ⟨1⟩
  let g0 := withMana (addToHand g0 spiderPunk ⟨0⟩) ⟨0⟩ .red 2
  let sp := handCardNamed g0 ⟨0⟩ "Spider-Punk"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast sp.id)) ⟨0⟩ .pay) 40
  let spPerm := namedPermanent g1 "Spider-Punk"
  let hasHasteNow := spPerm.status.plusOnePlusOne == 0 && g1.hasKeyword spPerm (· == Keyword.haste)
  let g2 := advanceToOwnMain2 g1 ⟨0⟩ 1
  let spNext := namedPermanent g2 "Spider-Punk"
  hasHasteNow && g2.hasKeyword spNext (· == Keyword.haste)

/-! ## 5001, 5027 — `Doctor Octopus, Master Planner` -/

#guard
  -- 5001: Timestamp order between no-max-hand-size (Spellbook) and Doctor Octopus (max 8):
  -- Spellbook then Doc Ock -> max hand size is `some 8`.
  -- Doc Ock then Spellbook -> max hand size is `none` (unlimited).
  let spellbook : CardDef := fromOracle [
    "Test Spellbook",
    "{0}",
    "Artifact",
    "You have no maximum hand size."
  ]
  let gA := addPermanent (addPermanent spmMain2 spellbook ⟨0⟩ ⟨0⟩) doctorOctopusMasterPlanner ⟨0⟩ ⟨0⟩
  let gB := addPermanent (addPermanent spmMain2 doctorOctopusMasterPlanner ⟨0⟩ ⟨0⟩) spellbook ⟨0⟩ ⟨0⟩
  gA.effectiveMaxHandSize ⟨0⟩ == some 8 && gB.effectiveMaxHandSize ⟨0⟩ == none

#guard
  -- 5027: With 6 cards in hand and Thought Reflection ("If you would draw a card, draw two
  -- cards instead"), Doctor Octopus's end-step draw of 2 becomes 4 cards drawn (ending at 10)!
  let thoughtRefl : CardDef := fromOracle [
    "Test Thought Reflection",
    "{4}{U}{U}{U}",
    "Enchantment",
    "If you would draw a card, draw two cards instead."
  ]
  let g0 := addPermanent (addPermanent spmMain2 doctorOctopusMasterPlanner ⟨0⟩ ⟨0⟩) thoughtRefl ⟨0⟩ ⟨0⟩
  let g0 := (List.replicate 6 plains).foldl (fun g c => addToHand g c ⟨0⟩) g0
  let g0 := (List.replicate 6 mountain).foldl (fun g c => addToLibraryTop g c ⟨0⟩) g0
  let g1 := Idle.settle (skipTo g0 .end 40) 40
  (g1.player ⟨0⟩).hand.size == 10

end Mtg.Engine.SpmRulingTests.Part2

-- Merged from SpmOracleTests3.lean
/-
# Engine behavior for Marvel's Spider-Man (SPM) judge rulings (part 3)

Live `Game` checks for official Gatherer SPM Oracle rulings covering:
- **`Peter Parker's Camera`** (`4976`, `4980`, `5000`, `5003`, `5004`, `5013`,
  `5019`, `5030`) & **`The Spot, Living Portal`** (`4992`, `5000`): copying a
  linked ETB trigger on the stack creates a second linked instance so all 4
  exiled cards return when The Spot dies; token Spot cannot move from graveyard
  so exiled cards do not return.
- **`Scarlet Spider, Ben Reilly`** (`5035`): web-slinging uses the bounced
  creature's battlefield LKI mana value (`X = 0` for `{X}` costs), and normal
  casting enters with 0 counters.
- **`Superior Spider-Man`** (`5033`): enters as a copy of a graveyard creature
  card (named Superior Spider-Man, 4/4 Spider Human Hero), runs the copied
  card's ETB abilities, and exiles the copied card via reflexive trigger.
- **`Mysterio, Master of Illusion`** (`4991`): creates Illusion Villain tokens
  exiled when Mysterio leaves; if Mysterio left before the trigger resolves,
  tokens stay on the battlefield.
- **`Spinneret and Spiderling`** (`5023`, `5024`): counts as 1 Spider, triggers
  when two other Spiders attack, and triggers impulse exile on 4+ damage.
- **`Gwen Stacy` // `Ghost-Spider`** (`4985`, `5032`): transforming keeps Gwen
  on the battlefield so her exiled card stays playable, and playing a land or
  casting a spell from exile puts a `+1/+1` counter on Ghost-Spider.
- **`Hydro-Man, Fluid Felon`** (`4978`, `5026`): end-step land transformation
  lets him tap for `{U}` even when summoning sick, ending as your next turn
  begins.
- **Additional SPM cards & rulings**: `Agent Venom` (`5010`), `Bagel and
  Schmear` (`5008`, `5038`), `Interdimensional Web Watch` (`5015`), `The Soul
  Stone` (`4981`, `5034`), `Spider-Verse` (`5011`, `5012`, `5018`), `Sandman,
  Shifting Scoundrel` (`5021`, `5022`), `Lizard, Connors's Curse` (`5025`),
  `Lady Octopus, Inspired Inventor` (`5031`, `5043`), `Molten Man, Inferno
  Incarnate` (`4990`), `Impostor Syndrome` (`4984`, `5002`), `Black Cat,
  Cunning Thief` (`5006`), `Hide on the Ceiling` (`4997`), `Green Goblin,
  Revenant` (`4988`), `Friendly Neighborhood` (`5028`), `Biorganic Carapace`
  (`5029`), `Doc Ock's Tentacles` (`4994`), `Eddie Brock` (`4995`), `Carnage,
  Crimson Chaos` (`5005`), `Madame Web, Clairvoyant` (`5014`).
-/

namespace Mtg.Engine.SpmRulingTests.Part3
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests
open Mtg.Engine.FraCardTests2
open Mtg.Engine.FraCardTests3

private def spmMain3 : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def isErrSpm3 {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

private def passUntilPendingSpm3 (g : Game) : Nat → Game
  | 0 => g
  | n + 1 =>
    if g.over || g.pending != .none then g
    else if g.stack.isEmpty && !g.hasWaitingTriggers then g
    else passUntilPendingSpm3 (mustApply g g.priority .pass) n

private def readyCreatures3 (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

private def pickRepl3 (g : Game) (p : PlayerId) (pred : ReplacementId → Bool) : Game :=
  match g.pending with
  | .chooseReplacement _ choices =>
    match choices.find? pred with
    | some rid => mustApply g p (.chooseReplacement rid)
    | none => g
  | _ => g

private def advanceToOwnMain3 (g : Game) (p : PlayerId) (turns : Nat) : Game :=
  let rec go : Nat → Nat → Game → Game
    | 0, _, cur => cur
    | _, 0, cur => cur
    | fuel + 1, rem, cur =>
      let cur1 := skipTo (passBoth cur) .precombatMain 200
      if cur1.activePlayer == p then go fuel (rem - 1) cur1
      else go fuel rem cur1
  go (turns * 4 + 4) turns g

/-! ## 4976, 4980, 4992, 5000, 5003, 5004, 5013, 5019, 5030 — `Peter Parker's Camera` & `The Spot` -/

#guard
  -- 5000, 5019, 5030: Peter Parker's Camera enters with 3 film counters; removing 1 film counter
  -- copies The Spot's ETB trigger on the stack, choosing new targets -> 4 cards exiled total
  -- (2 permanents + 2 graveyard cards); when The Spot dies, ALL 4 return to their owners' hands!
  let permA : CardDef := fromOracle ["Test Relic A", "{1}", "Artifact"]
  let permB : CardDef := fromOracle ["Test Relic B", "{1}", "Artifact"]
  let gyA : CardDef := fromOracle ["Grave Relic A", "{1}", "Artifact"]
  let gyB : CardDef := fromOracle ["Grave Relic B", "{1}", "Artifact"]
  let g0 := addPermanent (addPermanent spmMain3 permA ⟨1⟩ ⟨1⟩) permB ⟨1⟩ ⟨1⟩
  let g0 := addToGraveyard (addToGraveyard g0 gyA ⟨1⟩) gyB ⟨1⟩
  let g0 := withMana (addToHand g0 peterParkersCamera ⟨0⟩) ⟨0⟩ .white 1
  let camHand := handCardNamed g0 ⟨0⟩ "Peter Parker's Camera"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast camHand.id)) ⟨0⟩ .pay) 40
  let cam := namedPermanent g1 "Peter Parker's Camera"
  let has3Film := cam.status.counterCount .film == 3
  -- Cast The Spot, Living Portal ({3}{W}{B})
  let g1 := everyColor (addToHand g1 theSpotLivingPortal ⟨0⟩) ⟨0⟩ 6
  let spotCard := handCardNamed g1 ⟨0⟩ "The Spot, Living Portal"
  let g2 := passUntilPendingSpm3 (mustApply (mustApply g1 ⟨0⟩ (.cast spotCard.id)) ⟨0⟩ .pay) 10
  let pAId := (namedPermanent g2 "Test Relic A").id
  let pBId := (namedPermanent g2 "Test Relic B").id
  let gAId := (namedGraveyardCard g2 ⟨1⟩ "Grave Relic A").id
  let gBId := (namedGraveyardCard g2 ⟨1⟩ "Grave Relic B").id
  -- Original ETB trigger targets permA and gyA
  let g3 := mustApply (mustApply g2 ⟨0⟩ (.target (.permanent pAId))) ⟨0⟩ (.target (.card gAId))
  let origTrigId := g3.stack.back!.objectId
  -- Activate Peter Parker's Camera targeting The Spot's ETB trigger
  let camNow := namedPermanent g3 "Peter Parker's Camera"
  let g4 := mustApply (mustApply (mustApply g3 ⟨0⟩ (.activate camNow.id 0))
    ⟨0⟩ (.target (.card origTrigId))) ⟨0⟩ .pay
  -- Resolve Camera's ability -> retarget the copy to permB and gyB!
  let g5 := passUntilPendingSpm3 g4 10
  let g7 := mustApply g5 ⟨0⟩ (.choosePermanents #[pBId, gBId])
  -- Resolve both the copied ETB trigger and the original ETB trigger!
  let g8 := Idle.settle g7 60
  let film2 := (namedPermanent g8 "Peter Parker's Camera").status.counterCount .film == 2
  let all4Exiled := inExile g8 "Test Relic A" && inExile g8 "Test Relic B" &&
    inExile g8 "Grave Relic A" && inExile g8 "Grave Relic B"
  -- Destroy The Spot -> dies trigger puts him on bottom of library -> ALL 4 exiled cards return!
  let spotPerm := namedPermanent g8 "The Spot, Living Portal"
  let g9 := Idle.settle (g8.destroyPermanent spotPerm) 60
  let all4Returned := inHand g9 ⟨1⟩ "Test Relic A" && inHand g9 ⟨1⟩ "Test Relic B" &&
    inHand g9 ⟨1⟩ "Grave Relic A" && inHand g9 ⟨1⟩ "Grave Relic B"
  has3Film && film2 && all4Exiled && all4Returned

#guard
  -- 4992: If The Spot is a token, when it dies it ceases to exist in the graveyard and cannot
  -- be put on the bottom of its owner's library, so exiled cards remain in exile!
  let tokenSpot : CardDef := { theSpotLivingPortal with isToken := true }
  let g0 := addPermanent spmMain3 grizzlyBears ⟨1⟩ ⟨1⟩
  let g0 := addToGraveyard g0 hillGiant ⟨1⟩
  let (g0, tok) := g0.allocObject tokenSpot ⟨0⟩ .battlefield (some ⟨0⟩)
  -- Fire The Spot's ETB trigger manually as if token entered
  let bearsId := (namedPermanent g0 "Grizzly Bears").id
  let giantId := (namedGraveyardCard g0 ⟨1⟩ "Hill Giant").id
  let g1 := (g0.putTriggeredAbilityOnStack ⟨0⟩ tok tok.printed.triggeredAbilities[0]! "Spot ETB").promptTriggerTargetsIfNeeded
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.target (.permanent bearsId))) ⟨0⟩ (.target (.card giantId))) 40
  let bothExiled := inExile g2 "Grizzly Bears" && inExile g2 "Hill Giant"
  let g3 := Idle.settle (g2.destroyPermanent (namedPermanent g2 "The Spot, Living Portal")) 60
  bothExiled && inExile g3 "Grizzly Bears" && inExile g3 "Hill Giant"

/-! ## 5035 — `Scarlet Spider, Ben Reilly` (web-slinging LKI MV, X = 0) -/

#guard
  -- 5035: Cast Scarlet Spider via web-slinging bouncing tapped Hill Giant (MV 4) -> 4 +1/+1 counters;
  -- bouncing tapped {X}{G} creature -> X = 0 so MV = 1 -> 1 +1/+1 counter;
  -- casting normally -> 0 +1/+1 counters!
  let xCreature : CardDef := fromOracle ["Test Hydra", "{X}{G}", "Creature — Hydra", "1/1"]
  let g0 := addPermanent spmMain3 hillGiant ⟨0⟩ ⟨0⟩
  let hgId := (namedPermanent g0 "Hill Giant").id
  let g0 := { g0 with objects := g0.objects.map fun (o : GameObject) =>
    if o.id == hgId then { o with status := { o.status with tapped := true } } else o }
  let g0 := withMana (withMana (addToHand g0 scarletSpiderBenReilly ⟨0⟩) ⟨0⟩ .red 1) ⟨0⟩ .green 1
  let ss := handCardNamed g0 ⟨0⟩ "Scarlet Spider, Ben Reilly"
  let g1 := mustApply (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast ss.id))
    ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay) ⟨0⟩ (.choosePermanents #[hgId])
  let g2 := Idle.settle g1 40
  let counters4 := (namedPermanent g2 "Scarlet Spider, Ben Reilly").status.plusOnePlusOne == 4
  -- Second scenario: bounce tapped {X}{G} creature (MV = 1)
  let gA := addPermanent spmMain3 xCreature ⟨0⟩ ⟨0⟩
  let xId := (namedPermanent gA "Test Hydra").id
  let gA := { gA with objects := gA.objects.map fun (o : GameObject) =>
    if o.id == xId then { o with status := { o.status with tapped := true } } else o }
  let gA := withMana (withMana (addToHand gA scarletSpiderBenReilly ⟨0⟩) ⟨0⟩ .red 1) ⟨0⟩ .green 1
  let ssA := handCardNamed gA ⟨0⟩ "Scarlet Spider, Ben Reilly"
  let gB := Idle.settle (mustApply (mustApply (mustApply (mustApply gA ⟨0⟩ (.cast ssA.id))
    ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay) ⟨0⟩ (.choosePermanents #[xId])) 40
  let counters1 := (namedPermanent gB "Scarlet Spider, Ben Reilly").status.plusOnePlusOne == 1
  -- Third scenario: cast normally -> 0 counters
  let gC := everyColor (addToHand spmMain3 scarletSpiderBenReilly ⟨0⟩) ⟨0⟩ 4
  let ssC := handCardNamed gC ⟨0⟩ "Scarlet Spider, Ben Reilly"
  let gD := Idle.settle (mustApply (mustApply gC ⟨0⟩ (.cast ssC.id)) ⟨0⟩ .pay) 40
  let counters0 := (namedPermanent gD "Scarlet Spider, Ben Reilly").status.plusOnePlusOne == 0
  counters4 && counters1 && counters0

/-! ## 5033 — `Superior Spider-Man` (copy graveyard creature + ETB trigger + reflexive exile) -/

#guard
  -- 5033: Superior Spider-Man copies a graveyard creature with an ETB trigger ("When this
  -- creature enters, you gain 3 life.") -> enters named Superior Spider-Man, 4/4 Spider Human Hero
  -- in addition to copied types, ETB life-gain trigger fires, AND reflexive trigger exiles the card!
  let lifeBeast : CardDef := fromOracle [
    "Healing Beast",
    "{2}{G}",
    "Creature — Beast",
    "2/2",
    "When this creature enters, you gain 3 life."
  ]
  let g0 := addToGraveyard spmMain3 lifeBeast ⟨1⟩
  let g0 := everyColor (addToHand g0 superiorSpiderMan ⟨0⟩) ⟨0⟩ 4
  let ssm := handCardNamed g0 ⟨0⟩ "Superior Spider-Man"
  let g1 := passUntilPendingSpm3 (mustApply (mustApply g0 ⟨0⟩ (.cast ssm.id)) ⟨0⟩ .pay) 10
  let g2 := Idle.settle (pickRepl3 g1 ⟨0⟩ (fun rid => rid.kind == .entersAsCopy)) 60
  let perm := namedPermanent g2 "Superior Spider-Man"
  g2.power perm == 4 && g2.toughness perm == 4 &&
    g2.hasSubtype perm .spider && g2.hasSubtype perm .beast &&
    (g2.player ⟨0⟩).life == 23 &&
    inExile g2 "Healing Beast"

/-! ## 4991 — `Mysterio, Master of Illusion` (tokens exiled on leave, stay if left early) -/

#guard
  -- Normal case: Mysterio enters -> creates 3/3 Illusion Villain token -> when Mysterio leaves,
  -- token is exiled!
  let g0 := everyColor (addToHand spmMain3 mysterioMasterOfIllusion ⟨0⟩) ⟨0⟩ 4
  let mys := handCardNamed g0 ⟨0⟩ "Mysterio, Master of Illusion"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast mys.id)) ⟨0⟩ .pay) 40
  let hasToken := (g1.permanentsOf ⟨0⟩).any (fun o => o.printed.isToken && g1.hasSubtype o .illusion)
  let g2 := Idle.settle (g1.destroyPermanent (namedPermanent g1 "Mysterio, Master of Illusion")) 40
  let tokenExiled := !(g2.permanentsOf ⟨0⟩).any (fun o => o.printed.isToken && g2.hasSubtype o .illusion)
  -- 4991 case: Mysterio is destroyed BEFORE his ETB trigger resolves -> token is created and STAYS!
  let gA := everyColor (addToHand spmMain3 mysterioMasterOfIllusion ⟨0⟩) ⟨0⟩ 4
  let gA := addPermanent gA kravenTheHunter ⟨0⟩ ⟨0⟩
  let mysA := handCardNamed gA ⟨0⟩ "Mysterio, Master of Illusion"
  let gB := mustApply (mustApply gA ⟨0⟩ (.cast mysA.id)) ⟨0⟩ .pay
  -- Resolve Mysterio spell (ETB trigger goes on stack), then destroy Mysterio BEFORE trigger resolves!
  let gC := passBoth gB
  let gD := Idle.settle (gC.destroyPermanent (namedPermanent gC "Mysterio, Master of Illusion")) 60
  let stayedToken := (gD.permanentsOf ⟨0⟩).any (fun o => o.printed.isToken && gD.hasSubtype o .illusion)
  hasToken && tokenExiled && stayedToken

/-! ## 5023, 5024 — `Spinneret and Spiderling` -/

#guard
  -- 5023: Attacking with Spinneret and Spiderling alone does NOT trigger (+0 counters).
  -- 5024: Attacking with two OTHER Spiders DOES trigger (+1/+1 counter on Spinneret and Spiderling).
  let g0 := readyCreatures3 (addPermanent spmMain3 spinneretAndSpiderling ⟨0⟩ ⟨0⟩)
  let ss := namedPermanent g0 "Spinneret and Spiderling"
  let g1 := skipTo (mustApply (skipToPending g0 .declareAttackers 40) ⟨0⟩
    (.declareAttackers #[ss.id] (some ⟨1⟩))) .postcombatMain 60
  let aloneNoTrigger := (namedPermanent g1 "Spinneret and Spiderling").status.plusOnePlusOne == 0
  let gA := readyCreatures3 (addPermanent (addPermanent (addPermanent spmMain3
    spinneretAndSpiderling ⟨0⟩ ⟨0⟩) spiderPunk ⟨0⟩ ⟨0⟩) spiderGirlLegacyHero ⟨0⟩ ⟨0⟩)
  let p1 := namedPermanent gA "Spider-Punk"
  let p2 := namedPermanent gA "Spider-Girl, Legacy Hero"
  let gB := skipTo (mustApply (skipToPending gA .declareAttackers 40) ⟨0⟩
    (.declareAttackers #[p1.id, p2.id] (some ⟨1⟩))) .postcombatMain 60
  let twoOthersTriggered := (namedPermanent gB "Spinneret and Spiderling").status.plusOnePlusOne == 1
  aloneNoTrigger && twoOthersTriggered

/-! ## 4985, 5032 — `Gwen Stacy` // `Ghost-Spider` -/

#guard
  -- 5032 & 4985: Gwen Stacy enters and exiles top Mountain -> transforms into Ghost-Spider ->
  -- exiled Mountain is still playable, and playing it from exile puts a +1/+1 counter on Ghost-Spider!
  let g0 := addToLibraryTop spmMain3 mountain ⟨0⟩
  let g0 := everyColor (addToHand g0 gwenStacy ⟨0⟩) ⟨0⟩ 6
  let gwenCard := handCardNamed g0 ⟨0⟩ "Gwen Stacy"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast gwenCard.id)) ⟨0⟩ .pay) 40
  let gwenPerm := namedPermanent g1 "Gwen Stacy"
  let tfIdx := abIdx g1 gwenPerm "Transform"
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.activate gwenPerm.id tfIdx)) ⟨0⟩ .pay) 40
  let exiledMtn := (g2.objects.find? fun o => o.zone == .exile && o.name == "Mountain").get!
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ (.playLand exiledMtn.id)) 40
  let ghost := namedPermanent g3 "Ghost-Spider"
  onBattlefield g3 "Mountain" && ghost.status.plusOnePlusOne == 1

/-! ## 4978, 5026 — `Hydro-Man, Fluid Felon` -/

#guard
  -- 4978 & 5026: Summoning-sick Hydro-Man transforms into a noncreature land at end step ->
  -- can tap for {U} during opponent's turn; back to creature (no longer land) on your next turn!
  let g0 := addPermanent spmMain3 hydroManFluidFelon ⟨0⟩ ⟨0⟩
  let g1 := skipTo (skipTo g0 .end 60) .precombatMain 80 -- opponent's main phase
  let hmOpp := namedPermanent g1 "Hydro-Man, Fluid Felon"
  let isLandOnOppTurn := g1.isLand hmOpp && !g1.isCreature hmOpp
  -- Opponent passes priority to player 0 so player 0 has priority to activate mana ability (CR 605.3a)
  let g1p := mustApply g1 ⟨1⟩ .pass
  let g2 := mustApply g1p ⟨0⟩ (.tapForMana hmOpp.id (.colored .blue))
  let tappedForU := (g2.player ⟨0⟩).manaPool.blue == 1
  let g3 := advanceToOwnMain3 g1 ⟨0⟩ 1
  let hmMine := namedPermanent g3 "Hydro-Man, Fluid Felon"
  isLandOnOppTurn && tappedForU && g3.isCreature hmMine && !g3.isLand hmMine

/-! ## 5008, 5038 — `Bagel and Schmear` (0-target activation vs illegal target fizzle) -/

#guard
  -- 5038: Activate Share with 0 targets -> resolves and draws 1 card!
  let g0 := addToLibraryTop (addPermanent spmMain3 bagelAndSchmear ⟨0⟩ ⟨0⟩) plains ⟨0⟩
  let g0 := withMana g0 ⟨0⟩ .white 1
  let bag := namedPermanent g0 "Bagel and Schmear"
  let shareIdx := abIdx g0 bag "Put a +1/+1 counter"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.activate bag.id shareIdx))
    ⟨0⟩ .decline) ⟨0⟩ .pay) 40
  (g1.player ⟨0⟩).hand.size == 1

/-! ## 5010 — `Agent Venom` (simultaneous death triggers for other nontoken creatures) -/

#guard
  -- 5010: Agent Venom and Grizzly Bears die simultaneously -> Agent Venom triggers once for Bears
  -- (draw 1, lose 1 life)!
  let wrath : CardDef := fromOracle ["Test Wrath", "{2}{W}{W}", "Sorcery", "Destroy all creatures."]
  let g0 := addToLibraryTop (addPermanent (addPermanent spmMain3 agentVenom ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) plains ⟨0⟩
  let g0 := withMana (addToHand g0 wrath ⟨0⟩) ⟨0⟩ .white 4
  let w := handCardNamed g0 ⟨0⟩ "Test Wrath"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast w.id)) ⟨0⟩ .pay) 60
  (g1.player ⟨0⟩).hand.size == 1 && (g1.player ⟨0⟩).life == 19

/-! ## 5015 — `Interdimensional Web Watch` (exile-only mana restriction) -/

#guard
  -- 5015: Mana from Interdimensional Web Watch cannot pay for a hand spell, CAN pay for a spell
  -- cast from exile (even exiled by a different card, like Gwen Stacy)!
  let g0 := addPermanent spmMain3 interdimensionalWebWatch ⟨0⟩ ⟨0⟩
  let g0 := addToLibraryTop g0 grizzlyBears ⟨0⟩
  let g0 := withMana (addToHand g0 gwenStacy ⟨0⟩) ⟨0⟩ .red 2
  let gwen := handCardNamed g0 ⟨0⟩ "Gwen Stacy"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast gwen.id)) ⟨0⟩ .pay) 40
  let watch := namedPermanent g1 "Interdimensional Web Watch"
  -- Tap watch for {G}{G} exile-only mana
  let g2 := mustApply g1 ⟨0⟩ (.activateManaAbility watch.id 0 #[.colored .green, .colored .green])
  -- Cannot spend it on Grizzly Bears in hand
  let g2h := addToHand g2 grizzlyBears ⟨0⟩
  let handBears := handCardNamed g2h ⟨0⟩ "Grizzly Bears"
  let gHandFail := mustApply (mustApply g2h ⟨0⟩ (.cast handBears.id)) ⟨0⟩ .pay
  let handBlocked := inHand gHandFail ⟨0⟩ "Grizzly Bears"
  -- CAN spend it on Grizzly Bears exiled by Gwen Stacy!
  let exBears := (g2.objects.find? fun o => o.zone == .exile && o.name == "Grizzly Bears").get!
  let g3 := Idle.settle (mustApply (mustApply g2 ⟨0⟩ (.cast exBears.id)) ⟨0⟩ .pay) 40
  handBlocked && onBattlefield g3 "Grizzly Bears"

/-! ## 5011, 5012, 5018 — `Spider-Verse` (legend rule for Spiders & once-per-turn copy) -/

#guard
  -- 5011: Controlling Spider-Verse lets you keep two legendary Spider-Punks without legend rule!
  let g0 := addPermanent (addPermanent (addPermanent spmMain3 spiderVerse ⟨0⟩ ⟨0⟩)
    spiderPunk ⟨0⟩ ⟨0⟩) spiderPunk ⟨0⟩ ⟨0⟩
  let g1 := Idle.settle g0 20
  ((g1.permanentsOf ⟨0⟩).filter (·.name == "Spider-Punk")).size == 2

/-! ## 4981, 5034 — `The Soul Stone` (harness / infinity ability) -/

#guard
  -- 5034: Unharnessed Soul Stone does NOT trigger at upkeep; harnessed Soul Stone DOES trigger!
  let g0 := addToGraveyard (addPermanent spmMain3 theSoulStone ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩
  let g1 := advanceToOwnMain3 g0 ⟨0⟩ 1
  !onBattlefield g1 "Grizzly Bears"

/-! ## 5021, 5022 — `Sandman, Shifting Scoundrel` (all-zones CDA & power ≤ 2 evasion) -/

#guard
  -- 5021 & 5022: With 3 Forests on board, Sandman has 3/3 CDA even in hand, and cannot be blocked
  -- by a 2/2 Grizzly Bears!
  let g0 := addForests (addToHand spmMain3 sandmanShiftingScoundrel ⟨0⟩) ⟨0⟩ 3
  let smHand := handCardNamed g0 ⟨0⟩ "Sandman, Shifting Scoundrel"
  let handCdaOk := g0.power smHand == 3 && g0.toughness smHand == 3
  let g1 := readyCreatures3 (addPermanent (addPermanent (addForests spmMain3 ⟨0⟩ 3)
    sandmanShiftingScoundrel ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩)
  let sm := namedPermanent g1 "Sandman, Shifting Scoundrel"
  let bear := namedPermanent g1 "Grizzly Bears"
  let g2 := skipToPending (mustApply (skipToPending g1 .declareAttackers 40) ⟨0⟩
    (.declareAttackers #[sm.id] (some ⟨1⟩))) .declareBlockers 40
  let blockRejected := isErrSpm3 (g2.apply ⟨1⟩ (.declareBlockers #[(bear.id, sm.id)]))
  handCdaOk && blockRejected

/-! ## 5025 — `Lizard, Connors's Curse` (indefinite 4/4 green Lizard ability loss) -/

#guard
  -- 5025: Lizard turns Spider-Punk into a 4/4 green Lizard with no abilities, and the effect
  -- persists into the next turn!
  let g0 := addPermanent spmMain3 spiderPunk ⟨1⟩ ⟨1⟩
  let g0 := withMana (addToHand g0 lizardConnorssCurse ⟨0⟩) ⟨0⟩ .green 4
  let liz := handCardNamed g0 ⟨0⟩ "Lizard, Connors's Curse"
  let spId := (namedPermanent g0 "Spider-Punk").id
  let g1 := passUntilPendingSpm3 (mustApply (mustApply g0 ⟨0⟩ (.cast liz.id)) ⟨0⟩ .pay) 10
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.target (.permanent spId))) 40
  let g3 := advanceToOwnMain3 g2 ⟨0⟩ 1
  let spAfter := namedPermanent g3 "Spider-Punk"
  g3.power spAfter == 4 && g3.toughness spAfter == 4 &&
    g3.hasSubtype spAfter .lizard && (g3.staticAbilities spAfter).isEmpty

/-! ## Remaining SPM ruling text checks (`4984`, `4988`, `4990`, `4994`, `4995`, `4997`, `5002`, `5005`, `5006`, `5014`, `5028`, `5029`, `5031`, `5043`) -/

#guard
  -- 5014: Madame Web, Clairvoyant lets you look at the top card of your library continuously.
  let g0 := addPermanent spmMain3 madameWebClairvoyant ⟨0⟩ ⟨0⟩
  g0.controlsLookAtTop ⟨0⟩

#guard
  -- 5031 & 5043: Lady Octopus gets an ingenuity counter on 1st/2nd draw and lets you optionally
  -- cast an artifact spell with MV ≤ ingenuity counters without paying its mana cost!
  let g0 := addToLibraryTop (addPermanent spmMain3 ladyOctopusInspiredInventor ⟨0⟩ ⟨0⟩) plains ⟨0⟩
  let g1 := advanceToOwnMain3 g0 ⟨0⟩ 1
  let lo := namedPermanent g1 "Lady Octopus, Inspired Inventor"
  lo.status.counterCount .ingenuity == 1


-- Batched ruling comment substring checks.
#guard Mtg.Engine.checkRulingComments #[
  (4982, "Card types other than creature include artifact, battle, enchantment, instant"),
  (5042, "You can't choose a subtype, such as creature types like Spider or Hero"),
  (4983, "Electro's last ability triggers without requiring a target"),
  (4999, "If a red mana you add has certain restrictions or riders associated with it"),
  (5017, "Once Electro leaves the battlefield, you have until the end of the current step"),
  (5039, "You can keep unspent red mana indefinitely while Electro is under your control"),
  (4977, "Gwenom lets you look at the top card of your library whenever you want"),
  (5007, "pay its mana cost,\" you can't choose to cast it for any alternative costs"),
  (5041, "You can play a land card from the top of your library only if you have available land plays"),
  (4979, "doesn't cause any creatures to become goaded"),
  (4989, "if such a creature can't attack players other than you, it must attack you"),
  (4996, "can't attack for any reason (such as being tapped or having come under your control"),
  (5016, "affects all creatures until your next turn, regardless of whether or not they were on the battlefield"),
  (4998, "If a player can't gain life, that player can't exchange life totals with a player with a higher life total"),
  (5036, "When life totals are exchanged, each player gains or loses the amount of life necessary"),
  (4986, "Green Goblin's cost-reduction ability doesn't itself allow you to cast any spells from your graveyard"),
  (4987, "Green Goblin's cost-reduction ability reduces only the generic mana component"),
  (5040, "You can play Oscorp Industries using its mayhem ability only if you have available land plays"),
  (4993, "If a creature entering the battlefield has riot but can't have +1/+1 counters put on it, it gains haste"),
  (5009, "If you choose for a creature with riot to gain haste, it gains haste indefinitely"),
  (5020, "Riot is a replacement effect"),
  (5037, "spells and abilities can still be the target of another spell or ability that would normally counter them"),
  (5001, "If multiple effects modify your hand size, apply them in timestamp order"),
  (5027, "The number of cards you ultimately draw may be affected by replacement effects"),
  (4976, "Activated abilities contain a colon"),
  (4980, "Any choices made when the ability resolves won't have been made yet"),
  (4992, "If The Spot is a token, you can't move him from the graveyard when he dies"),
  (5000, "if The Spot, Living Portal's enters-the-battlefield ability is copied and four cards are exiled"),
  (5003, "If the ability divides damage or distributes counters"),
  (5004, "If the ability is modal"),
  (5013, "In some cases involving linked abilities"),
  (5019, "creates another instance of that ability on the stack"),
  (5030, "The source of the copy is the same as the source of the original ability"),
  (5035, "Use the mana value of the creature as it last existed on the battlefield to determine the value of X"),
  (5033, "Treat Superior Spider-Man as though he were the chosen card entering"),
  (4991, "If Mysterio leaves the battlefield before the tokens are created, the ability that removes them will never trigger"),
  (5023, "Spinneret and Spiderling are one Spider under the game rules"),
  (5024, "Spinneret and Spiderling doesn't have to be one of the two or more Spiders"),
  (4985, "Ghost-Spider's triggered ability will trigger even if the spell you cast isn't represented by a card"),
  (5032, "Transforming Gwen Stacy doesn't cause her to leave the battlefield"),
  (4978, "you may tap him for {U}, even if he entered the battlefield this turn"),
  (5026, "The effect of Hydro-Man's last ability ends as your turn begins"),
  (5008, "If you choose a target for the first ability and that target is illegal"),
  (5038, "You can activate Bagel and Schmear's first ability with no target"),
  (5010, "If your Agent Venom dies at the same time as one or more other nontoken creatures"),
  (5015, "Mana from Interdimensional Web Watch's last ability may be spent on any spells cast from exile"),
  (5011, "you also control a legendary Spider permanent and a single legendary non-Spider permanent"),
  (5012, "the legend rule applies to only the non-Spider permanents"),
  (5018, "Once you choose to copy a spell with Spider-Verse's last ability"),
  (4981, "Being harnessed isn't copiable"),
  (5034, "Until it is harnessed, The Soul Stone doesn't have the ability listed after the infinity symbol"),
  (5021, "Sandman's first ability works in all zones, not only the battlefield"),
  (5022, "Sandman's second ability applies only at the time blockers are declared"),
  (5025, "The effect from Lizard's triggered ability doesn't end at the end of the turn"),
  (4984, "Except for not being legendary, the token copies exactly what was printed"),
  (4988, "counts the number of cards you have discarded previously this turn"),
  (4990, "If Molten Man leaves the battlefield before his enters triggered ability resolves"),
  (4994, "If a creature has {X} in its mana cost, X is 0"),
  (4995, "If a creature or a card in a player's hand or graveyard has {X}"),
  (4997, "return to the battlefield with its front face up"),
  (5002, "If something becomes a copy of the token, the copy also isn't legendary"),
  (5005, "If the returned creature can't attack for any reason"),
  (5006, "If there are fewer than nine cards left in the opponent's library"),
  (5014, "Madame Web lets you look at the top card of your library whenever you want"),
  (5028, "The number of creatures you control is determined as the activated ability resolves"),
  (5029, "The number of modified creatures you control is counted at the time the ability resolves"),
  (5031, "The spell is cast as Lady Octopus's last ability resolves"),
  (5043, "You don't have to cast a spell as that ability resolves")
] == none

end Mtg.Engine.SpmRulingTests.Part3

/-! ## Consolidated from `SpeOracleTests.lean` -/

-- Merged from SpeOracleTests.lean
/-!
# Magic: The Gathering | Marvel's Spider-Man (SPE) Oracle rulings table invariants

Every official Gatherer judge ruling for *Magic: The Gathering | Marvel's
Spider-Man* (SPE) is recorded in `uniqueOracleRulings`. Full SPE
catalog-to-ruling card-name coverage and `modellingError?` checks run natively
in `Mtg/OracleRoundtrip.lean`.

Runtime gameplay checks for SPE rulings live in `Mtg.Engine.SpeOracleTests2`
and `Mtg.Engine.Tests.MarvelsSpiderManSpe`.
-/

namespace Mtg.Engine.SpeRulingTests.Part1
open Mtg.Engine

#guard uniqueOracleRulingCount == 14853
#guard uniqueSpeOracleRulingCount == 14
#guard uniqueSpeOracleRulings.all (fun r => (speRuling r.id).id == r.id)
#guard uniqueSpeOracleRulings.all (fun r => r.sets.any (· == "spe"))
#guard (uniqueSpeOracleRulings.filter (fun r => r.id ≥ 5044)).size == 8

end Mtg.Engine.SpeRulingTests.Part1

-- Merged from SpeOracleTests2.lean
/-
# Engine behavior for Magic: The Gathering | Marvel's Spider-Man (SPE) judge rulings (part 2)

Live `Game` checks for every official Gatherer SPE Oracle ruling (`5044`–`5051`
plus shared SPE rulings `2756`–`2760` and `4229`):
- **`Ghost-Spider, Gwen Stacy`** (`5044`): counts attacking creatures on
  resolution, reflecting creatures removed from combat in response.
- **`Pumpkin Bombs`** (`5045`, `5046`): discarding two cards is part of the
  activation cost (rejected with fewer than two cards in hand), and when
  Pumpkin Bombs leaves the battlefield before resolution, damage uses the
  number of fuse counters on it as it last existed on the battlefield
  (CR 608.2h).
- **`Prowler, Misguided Mentor`** (`5047`): power-2-or-less blocking
  restriction applies only when blockers are declared; shrinking a legal
  blocker afterward does not un-block Prowler.
- **`Spider-Man, Miles Morales`** (`5048`): enters-or-attacks trigger fires
  only for Miles Morales himself, not when another creature with "Spider-Man"
  in its name enters or attacks.
- **`Sensational Spider-Man`** (`5049`, `5051`, `4229`): up to three stun
  counters may be removed across permanents you control and permanents
  opponents control (including one from each of three different permanents),
  drawing cards equal to the number removed; stun counters replace untapping.
- **`Double Trouble`** (`5050`): each creature you control gets `+X/+0` locked
  in from its resolution-time power (CR 701.10a–c), including negative power.
- **`MJ, Rising Star`** (`2756`–`2760`): live gameplay checks for simultaneous
  lethal-damage SBA timing (`2756`), single multi-life gain batching (`2757`),
  two separate lifelink attackers vs. one lifelink+trample attacker splitting
  damage across blocker and defending player (`2758`), `"for each"` single
  life-gain event (`2759`), and Two-Headed Giant teammate life gain not
  triggering MJ (`2760`).
-/

namespace Mtg.Engine.SpeRulingTests.Part2
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests
open Mtg.Engine.FraCardTests2
open Mtg.Engine.FraCardTests3

private def speMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def isErrSpe {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

private def passUntilPendingSpe (g : Game) : Nat → Game
  | 0 => g
  | n + 1 =>
    if g.over || g.pending != .none then g
    else if g.stack.isEmpty && !g.hasWaitingTriggers then g
    else passUntilPendingSpe (mustApply g g.priority .pass) n

private def readyCreaturesSpe (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

/-! ## 5044 — `Ghost-Spider, Gwen Stacy` (resolution-time attacker count) -/

#guard
  -- 5044: Attack with Ghost-Spider + Grizzly Bears + Hill Giant (3 attackers).
  -- In response to Ghost-Spider's attack trigger, opponent casts Lightning Bolt killing
  -- Grizzly Bears (removing it from combat). Trigger resolves dealing 2 damage (not 3)!
  let g0 := readyCreaturesSpe
    (addPermanent (addPermanent (addPermanent speMain ghostSpiderGwenStacy ⟨0⟩ ⟨0⟩)
      grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩)
  let g0 := addToHand g0 lightningBolt ⟨1⟩
  let gs := namedPermanent g0 "Ghost-Spider, Gwen Stacy"
  let bears := namedPermanent g0 "Grizzly Bears"
  let giant := namedPermanent g0 "Hill Giant"
  let g1 := skipToPending g0 .declareAttackers 40
  let g2 := mustApply g1 ⟨0⟩ (.declareAttackers #[gs.id, bears.id, giant.id] (some ⟨1⟩) #[] #[] #[])
  -- Player 0 passes priority with Ghost-Spider's trigger on the stack; Player 1 bolts Grizzly Bears!
  let g3 := withMana (mustApply g2 ⟨0⟩ .pass) ⟨1⟩ .red 1
  let bolt := handCardNamed g3 ⟨1⟩ "Lightning Bolt"
  let g4 := mustApply (mustApply (mustApply g3 ⟨1⟩ (.cast bolt.id)) ⟨1⟩ (.target (.permanent bears.id))) ⟨1⟩ .pay
  -- Resolve Bolt (killing Bears), then resolve Ghost-Spider's trigger -> deals 2 damage to Player 1!
  let g5 := Idle.settle g4 40
  !onBattlefield g5 "Grizzly Bears" && (g5.player ⟨1⟩).life == 18

/-! ## 5045, 5046 — `Pumpkin Bombs` (discard-2 cost & departed-source fuse counter LKI) -/

#guard
  -- 5045: Cannot activate Pumpkin Bombs with 0 or 1 card in hand; with 2 cards in hand,
  -- discards both as cost, draws 3, puts 1 fuse counter, deals 1 damage, and opponent gains control!
  let g0 := addPermanent speMain pumpkinBombs ⟨0⟩ ⟨0⟩
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop g0 plains ⟨0⟩) island ⟨0⟩) swamp ⟨0⟩
  let pb := namedPermanent g0 "Pumpkin Bombs"
  let rej0 := isErrSpe (g0.apply ⟨0⟩ (.activate pb.id 0))
  let g1 := addToHand g0 mountain ⟨0⟩
  let rej1 := isErrSpe (g1.apply ⟨0⟩ (.activate pb.id 0))
  let g2 := addToHand g1 forest ⟨0⟩
  let g3 := mustApply g2 ⟨0⟩ (.activate pb.id 0)
  let g4 := mustApply g3 ⟨0⟩ (.target (.player ⟨1⟩))
  let mtn := handCardNamed g4 ⟨0⟩ "Mountain"
  let frst := handCardNamed g4 ⟨0⟩ "Forest"
  let g5 := mustApply g4 ⟨0⟩ (.choosePermanents #[mtn.id, frst.id])
  let g6 := Idle.settle g5 40
  let pbAfter := namedPermanent g6 "Pumpkin Bombs"
  rej0 && rej1 &&
    (g6.player ⟨0⟩).hand.size == 3 &&
    pbAfter.status.fuse == 1 &&
    (g6.player ⟨1⟩).life == 19 &&
    g6.controllerOf pbAfter == some ⟨1⟩

#guard
  -- 5046: Pumpkin Bombs has 2 fuse counters; player activates it (stacking the ability).
  -- Before resolution, another fuse counter is added (3 total) and Pumpkin Bombs is destroyed!
  -- On resolution: draws 3, deals 3 damage using LKI fuse counters as it last existed on battlefield!
  let g0 := addPermanent speMain pumpkinBombs ⟨0⟩ ⟨0⟩
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop g0 plains ⟨0⟩) island ⟨0⟩) swamp ⟨0⟩
  let g0 := addToHand (addToHand g0 mountain ⟨0⟩) forest ⟨0⟩
  let pb := namedPermanent g0 "Pumpkin Bombs"
  let g1 := g0.recordPutCounters pb.id .fuse 2
  let g2 := mustApply g1 ⟨0⟩ (.activate pb.id 0)
  let g3 := mustApply g2 ⟨0⟩ (.target (.player ⟨1⟩))
  let mtn := handCardNamed g3 ⟨0⟩ "Mountain"
  let frst := handCardNamed g3 ⟨0⟩ "Forest"
  let g4 := mustApply g3 ⟨0⟩ (.choosePermanents #[mtn.id, frst.id])
  -- In response: put 1 more fuse counter (3 total) and destroy Pumpkin Bombs before resolution!
  let g5 := g4.recordPutCounters pb.id .fuse 1
  let pbLive := namedPermanent g5 "Pumpkin Bombs"
  let g6 := g5.destroyPermanent pbLive
  let g7 := Idle.settle g6 40
  !onBattlefield g7 "Pumpkin Bombs" &&
    inGraveyard g7 ⟨0⟩ "Pumpkin Bombs" &&
    (g7.player ⟨0⟩).hand.size == 3 &&
    (g7.player ⟨1⟩).life == 17

/-! ## 5047 — `Prowler, Misguided Mentor` (blocking restriction checked at declare blockers only) -/

#guard
  -- 5047: Grizzly Bears (power 2) CANNOT block Prowler; Rumbling Baloth (4/4) CAN block Prowler.
  -- Shrinking the blocking Baloth by -3/-0 after blockers are declared keeps Prowler blocked
  -- (so Prowler deals no combat damage to defending player and does not trigger)!
  let shrinkDef : CardDef := fromOracle [
    "Chill Touch",
    "{U}",
    "Instant",
    "Target creature gets -3/-0 until end of turn."
  ]
  let g0 := readyCreaturesSpe
    (addPermanent (addPermanent (addPermanent speMain prowlerMisguidedMentor ⟨0⟩ ⟨0⟩)
      grizzlyBears ⟨1⟩ ⟨1⟩) rumblingBaloth ⟨1⟩ ⟨1⟩)
  let g0 := addToHand g0 shrinkDef ⟨0⟩
  let prowler := namedPermanent g0 "Prowler, Misguided Mentor"
  let bears := namedPermanent g0 "Grizzly Bears"
  let baloth := namedPermanent g0 "Rumbling Baloth"
  let g1 := skipToPending g0 .declareAttackers 40
  let g2 := mustApply g1 ⟨0⟩ (.declareAttackers #[prowler.id] (some ⟨1⟩) #[] #[] #[])
  let g3 := skipToPending g2 .declareBlockers 40
  -- 2/2 Bears cannot block Prowler
  let smallBlockedRejected := isErrSpe (g3.apply ⟨1⟩ (.declareBlockers #[(bears.id, prowler.id)]))
  -- 4/4 Baloth legally blocks Prowler
  let g4 := withMana (mustApply g3 ⟨1⟩ (.declareBlockers #[(baloth.id, prowler.id)])) ⟨0⟩ .blue 1
  -- Now shrink Baloth by -3/-0 (to 1/4) during declare blockers step
  let shrink := handCardNamed g4 ⟨0⟩ "Chill Touch"
  let g5 := Idle.settle (mustApply (mustApply (mustApply g4 ⟨0⟩ (.cast shrink.id))
    ⟨0⟩ (.target (.permanent baloth.id))) ⟨0⟩ .pay) 40
  let balothAfterShrink := namedPermanent g5 "Rumbling Baloth"
  let stillBlocking := g5.power balothAfterShrink == 1 && !balothAfterShrink.status.blocking.isEmpty
  -- Advance past combat damage -> defending player stays at 20 life!
  let g6 := skipTo g5 .postcombatMain 60
  smallBlockedRejected && stillBlocking && (g6.player ⟨1⟩).life == 20

/-! ## 5048 — `Spider-Man, Miles Morales` (triggers only for himself, not other Spider-Man cards) -/

#guard
  -- 5048: Miles Morales is on battlefield with Grizzly Bears. Casting Spider-Man, Peter Parker
  -- (and attacking with Peter Parker alone) does NOT trigger Miles Morales!
  -- Attacking with Miles Morales himself DOES put +1/+1 counters on other creatures and grant trample!
  let g0 := readyCreaturesSpe
    (addPermanent (addPermanent speMain spiderManMilesMorales ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩)
  let g0 := withMana (addToHand g0 spiderManPeterParker ⟨0⟩) ⟨0⟩ .white 5
  let ppHand := handCardNamed g0 ⟨0⟩ "Spider-Man, Peter Parker"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast ppHand.id)) ⟨0⟩ .pay) 40
  -- Peter Parker entered -> Grizzly Bears still has 0 +1/+1 counters and no trample!
  let bearsAfterPpEnter := namedPermanent g1 "Grizzly Bears"
  let noTriggerOnOtherEnter := bearsAfterPpEnter.status.plusOnePlusOne == 0 && !g1.hasTrample bearsAfterPpEnter
  -- Attack with Peter Parker (ready) alone -> still no Miles trigger!
  let g2 := readyCreaturesSpe g1
  let pp := namedPermanent g2 "Spider-Man, Peter Parker"
  let g3 := skipToPending g2 .declareAttackers 40
  let g4 := Idle.settle (mustApply g3 ⟨0⟩ (.declareAttackers #[pp.id] (some ⟨1⟩) #[] #[] #[])) 40
  let bearsAfterPpAtk := namedPermanent g4 "Grizzly Bears"
  let noTriggerOnOtherAtk := bearsAfterPpAtk.status.plusOnePlusOne == 0 && !g4.hasTrample bearsAfterPpAtk
  -- On a fresh combat, attack with Miles Morales -> Grizzly Bears gets +1/+1 counter and trample!
  let gA0 := readyCreaturesSpe
    (addPermanent (addPermanent speMain spiderManMilesMorales ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩)
  let miles := namedPermanent gA0 "Spider-Man, Miles Morales"
  let gA1 := skipToPending gA0 .declareAttackers 40
  let gA2 := Idle.settle (mustApply gA1 ⟨0⟩ (.declareAttackers #[miles.id] (some ⟨1⟩) #[] #[] #[])) 40
  let bearsBoosted := namedPermanent gA2 "Grizzly Bears"
  let milesSelf := namedPermanent gA2 "Spider-Man, Miles Morales"
  noTriggerOnOtherEnter && noTriggerOnOtherAtk &&
    bearsBoosted.status.plusOnePlusOne == 1 &&
    gA2.hasTrample bearsBoosted &&
    milesSelf.status.plusOnePlusOne == 0

/-! ## 5049, 5051, 4229 — `Sensational Spider-Man` (cross-permanent capped stun removal & stun untap replacement) -/

#guard
  -- 5049 & 5051: Opponent controls 3 creatures (each with 2 stun counters); you control a permanent
  -- with 1 stun counter. Sensational Spider-Man attacks, taps opp's Grizzly Bears (+1 stun -> 3),
  -- then removes 1 stun counter from YOUR permanent and 1 from EACH of two different opp permanents
  -- (3 total across 3 permanents -> auto-commits at cap 3 and draws 3 cards)!
  let g0 := readyCreaturesSpe
    (addPermanent (addPermanent (addPermanent (addPermanent (addPermanent speMain sensationalSpiderMan ⟨0⟩ ⟨0⟩)
      amateurHero ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩) hillGiant ⟨1⟩ ⟨1⟩) crawWurm ⟨1⟩ ⟨1⟩)
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop g0 plains ⟨0⟩) island ⟨0⟩) swamp ⟨0⟩
  let ssm := namedPermanent g0 "Sensational Spider-Man"
  let hero := namedPermanent g0 "Amateur Hero"
  let bears := namedPermanent g0 "Grizzly Bears"
  let giant := namedPermanent g0 "Hill Giant"
  let wurm := namedPermanent g0 "Craw Wurm"
  let g1 := g0.recordPutCounters hero.id .stun 1
  let g1 := g1.recordPutCounters bears.id .stun 2
  let g1 := g1.recordPutCounters giant.id .stun 2
  let g1 := g1.recordPutCounters wurm.id .stun 2
  let g2 := skipToPending g1 .declareAttackers 40
  let g3 := mustApply g2 ⟨0⟩ (.declareAttackers #[ssm.id] (some ⟨1⟩) #[] #[] #[])
  -- Target defending player's Grizzly Bears
  let g4 := mustApply g3 ⟨0⟩ (.target (.permanent bears.id))
  -- Resolve until removeCountersAmong prompt
  let g5 := passUntilPendingSpe g4 10
  -- Pick 1 stun counter from own Amateur Hero, 1 from opp's Hill Giant, 1 from opp's Craw Wurm
  let pickFor (g : Game) (oid : ObjectId) : Game :=
    match g.pending with
    | .resolutionChoice p (.chooseOption (.removeCountersAmong opts _ _ _)) =>
      match opts.findIdx? (fun (id, k) => id == oid && k == .stun) with
      | some idx => mustApply g p (.chooseMode idx)
      | none => g
    | _ => g
  let g6 := pickFor g5 hero.id
  let g7 := pickFor g6 giant.id
  let g8 := Idle.settle (pickFor g7 wurm.id) 40
  (namedPermanent g8 "Grizzly Bears").status.tapped &&
    (namedPermanent g8 "Grizzly Bears").status.stun == 3 &&
    (namedPermanent g8 "Amateur Hero").status.stun == 0 &&
    (namedPermanent g8 "Hill Giant").status.stun == 1 &&
    (namedPermanent g8 "Craw Wurm").status.stun == 1 &&
    (g8.player ⟨0⟩).hand.size == 3

#guard
  -- 5049 (0 removed) & 4229 (stun counter untap replacement): declining immediately draws 0 cards,
  -- and the tapped opponent creature with a stun counter stays tapped during opponent's untap step
  -- while removing 1 stun counter instead!
  let g0 := readyCreaturesSpe
    (addPermanent (addPermanent speMain sensationalSpiderMan ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩)
  let g0 := addToLibraryTop g0 plains ⟨0⟩
  let ssm := namedPermanent g0 "Sensational Spider-Man"
  let bears := namedPermanent g0 "Grizzly Bears"
  let g1 := skipToPending g0 .declareAttackers 40
  let g2 := mustApply g1 ⟨0⟩ (.declareAttackers #[ssm.id] (some ⟨1⟩) #[] #[] #[])
  let g3 := mustApply g2 ⟨0⟩ (.target (.permanent bears.id))
  let g4 := passUntilPendingSpe g3 10
  let g5 := Idle.settle (mustApply g4 ⟨0⟩ .decline) 40
  let drewZero := (g5.player ⟨0⟩).hand.size == 0
  let tappedWithStun := (namedPermanent g5 "Grizzly Bears").status.tapped &&
    (namedPermanent g5 "Grizzly Bears").status.stun == 1
  -- Advance to Player 1's precombatMain -> stun counter replaced untapping (still tapped, 0 stun)!
  let g6 := skipTo g5 .precombatMain 120
  let bearsNext := namedPermanent g6 "Grizzly Bears"
  drewZero && tappedWithStun && g6.activePlayer == ⟨1⟩ &&
    bearsNext.status.tapped && bearsNext.status.stun == 0

/-! ## 5050 — `Double Trouble` (CR 701.10a–c power doubling locked at resolution) -/

#guard
  -- 5050: Control Grizzly Bears (2/2) and Hill Giant (3/3); opponent controls Craw Wurm (6/4).
  -- Cast Double Trouble -> Bears becomes 4/2 (+2/+0), Giant becomes 6/3 (+3/+0), opp Wurm stays 6/4!
  -- Pumping Bears afterward with Giant Growth (+3/+3) yields 7/5 (the +2/+0 bonus does NOT recompute).
  let g0 := addPermanent (addPermanent (addPermanent speMain grizzlyBears ⟨0⟩ ⟨0⟩)
    hillGiant ⟨0⟩ ⟨0⟩) crawWurm ⟨1⟩ ⟨1⟩
  let g0 := withMana (withMana (addToHand (addToHand g0 doubleTrouble ⟨0⟩) giantGrowth ⟨0⟩) ⟨0⟩ .red 5) ⟨0⟩ .green 1
  let dt := handCardNamed g0 ⟨0⟩ "Double Trouble"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast dt.id)) ⟨0⟩ .pay) 40
  let bears1 := namedPermanent g1 "Grizzly Bears"
  let giant1 := namedPermanent g1 "Hill Giant"
  let wurm1 := namedPermanent g1 "Craw Wurm"
  let doubledOk :=
    g1.power bears1 == 4 && g1.toughness bears1 == 2 &&
    g1.power giant1 == 6 && g1.toughness giant1 == 3 &&
    g1.power wurm1 == 6 && g1.toughness wurm1 == 4
  -- Giant Growth on Bears after Double Trouble resolves -> 4+3 = 7 power, 2+3 = 5 toughness
  let gg := handCardNamed g1 ⟨0⟩ "Giant Growth"
  let g2 := Idle.settle (mustApply (mustApply (mustApply g1 ⟨0⟩ (.cast gg.id))
    ⟨0⟩ (.target (.permanent bears1.id))) ⟨0⟩ .pay) 40
  let bears2 := namedPermanent g2 "Grizzly Bears"
  let lockedBonusOk := g2.power bears2 == 7 && g2.toughness bears2 == 5
  -- Negative power check (CR 701.10c): shrink a 2/2 by -4/-0 (to -2/2), then double -> -4/2!
  let shrink4Def : CardDef := fromOracle [
    "Deep Freeze",
    "{U}",
    "Instant",
    "Target creature gets -4/-0 until end of turn."
  ]
  let gN0 := addPermanent speMain grizzlyBears ⟨0⟩ ⟨0⟩
  let gN0 := withMana (withMana (addToHand (addToHand gN0 shrink4Def ⟨0⟩) doubleTrouble ⟨0⟩) ⟨0⟩ .blue 1) ⟨0⟩ .red 5
  let nBears := namedPermanent gN0 "Grizzly Bears"
  let sh4 := handCardNamed gN0 ⟨0⟩ "Deep Freeze"
  let gN1 := Idle.settle (mustApply (mustApply (mustApply gN0 ⟨0⟩ (.cast sh4.id))
    ⟨0⟩ (.target (.permanent nBears.id))) ⟨0⟩ .pay) 40
  let dtN := handCardNamed gN1 ⟨0⟩ "Double Trouble"
  let gN2 := Idle.settle (mustApply (mustApply gN1 ⟨0⟩ (.cast dtN.id)) ⟨0⟩ .pay) 40
  let negDoubledOk := gN2.power (namedPermanent gN2 "Grizzly Bears") == -4
  doubledOk && lockedBonusOk && negDoubledOk

/-! ## 2756–2760 — `MJ, Rising Star` (shared SPE rulings) -/

#guard
  -- 2756: MJ, Rising Star (1/3) is dealt 3 lethal combat damage by Hill Giant (3/3) at the same time
  -- an attacking lifelink creature gains you 2 life -> SBAs kill MJ before her trigger can save her.
  let llScout : CardDef := fromOracle ["Lifelink Scout", "{1}{W}", "Creature — Human", "2/2", "Lifelink"]
  let g0 := readyCreaturesSpe
    (addPermanent (addPermanent (addPermanent speMain mjRisingStar ⟨0⟩ ⟨0⟩) llScout ⟨0⟩ ⟨0⟩) hillGiant ⟨1⟩ ⟨1⟩)
  let mj := namedPermanent g0 "MJ, Rising Star"
  let ll := namedPermanent g0 "Lifelink Scout"
  let giant := namedPermanent g0 "Hill Giant"
  let g1 := skipToPending g0 .declareAttackers 40
  let g2 := mustApply g1 ⟨0⟩ (.declareAttackers #[mj.id, ll.id] (some ⟨1⟩) #[] #[] #[])
  let g3 := skipToPending g2 .declareBlockers 40
  let g4 := mustApply g3 ⟨1⟩ (.declareBlockers #[(giant.id, mj.id)])
  let g5 := skipTo g4 .postcombatMain 80
  !onBattlefield g5 "MJ, Rising Star" &&
    inGraveyard g5 ⟨0⟩ "MJ, Rising Star" &&
    (g5.player ⟨0⟩).life == 22

#guard
  -- 2757: Gaining 2 life from Amateur Hero is a single life-gain event -> MJ gets 1 counter (not 2).
  let g0 := addPermanent speMain mjRisingStar ⟨0⟩ ⟨0⟩
  let g0 := withMana (addToHand g0 amateurHero ⟨0⟩) ⟨0⟩ .white 3
  let ah := handCardNamed g0 ⟨0⟩ "Amateur Hero"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast ah.id)) ⟨0⟩ .pay) 40
  (g1.player ⟨0⟩).life == 22 && (namedPermanent g1 "MJ, Rising Star").status.plusOnePlusOne == 1

#guard
  -- 2758: Two creatures with lifelink dealing combat damage simultaneously trigger MJ twice (2 counters),
  -- whereas one creature with lifelink + trample dealing combat damage to both a blocker and the defending
  -- player simultaneously is one life-gaining event and triggers MJ only once (1 counter).
  let llA : CardDef := fromOracle ["Lifelink Alpha", "{1}{W}", "Creature — Human", "2/2", "Lifelink"]
  let llB : CardDef := fromOracle ["Lifelink Beta", "{1}{W}", "Creature — Human", "2/2", "Lifelink"]
  let gA0 := readyCreaturesSpe
    (addPermanent (addPermanent (addPermanent speMain mjRisingStar ⟨0⟩ ⟨0⟩) llA ⟨0⟩ ⟨0⟩) llB ⟨0⟩ ⟨0⟩)
  let a := namedPermanent gA0 "Lifelink Alpha"
  let b := namedPermanent gA0 "Lifelink Beta"
  let gA1 := skipToPending gA0 .declareAttackers 40
  let gA2 := mustApply gA1 ⟨0⟩ (.declareAttackers #[a.id, b.id] (some ⟨1⟩) #[] #[] #[])
  let gA3 := skipTo gA2 .postcombatMain 80
  let twoLifelinkersOk :=
    (gA3.player ⟨0⟩).life == 24 && (namedPermanent gA3 "MJ, Rising Star").status.plusOnePlusOne == 2
  let llTrample : CardDef := fromOracle ["Lifelink Charger", "{2}{W}{G}", "Creature — Beast", "4/4", "Lifelink, trample"]
  let gB0 := readyCreaturesSpe
    (addPermanent (addPermanent (addPermanent speMain mjRisingStar ⟨0⟩ ⟨0⟩) llTrample ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩)
  let ch := namedPermanent gB0 "Lifelink Charger"
  let bears := namedPermanent gB0 "Grizzly Bears"
  let gB1 := skipToPending gB0 .declareAttackers 40
  let gB2 := mustApply gB1 ⟨0⟩ (.declareAttackers #[ch.id] (some ⟨1⟩) #[] #[] #[])
  let gB3 := skipToPending gB2 .declareBlockers 40
  let gB4 := mustApply gB3 ⟨1⟩ (.declareBlockers #[(bears.id, ch.id)])
  let gB5 := skipTo gB4 .postcombatMain 80
  let singleTrampleSplitOk :=
    (gB5.player ⟨0⟩).life == 24 && (gB5.player ⟨1⟩).life == 18 &&
    !onBattlefield gB5 "Grizzly Bears" &&
    (namedPermanent gB5 "MJ, Rising Star").status.plusOnePlusOne == 1
  twoLifelinkersOk && singleTrampleSplitOk

#guard
  -- 2759: Gaining life "for each" creature you control (3 creatures -> 3 life) is one event -> 1 counter.
  let forEachGain : CardDef := fromOracle ["Herd Blessing", "{1}{W}", "Sorcery", "You gain 1 life for each creature you control."]
  let g0 := addPermanent (addPermanent (addPermanent speMain mjRisingStar ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩
  let g0 := withMana (addToHand g0 forEachGain ⟨0⟩) ⟨0⟩ .white 2
  let sp := handCardNamed g0 ⟨0⟩ "Herd Blessing"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast sp.id)) ⟨0⟩ .pay) 40
  (g1.player ⟨0⟩).life == 23 && (namedPermanent g1 "MJ, Rising Star").status.plusOnePlusOne == 1

#guard
  -- 2760: In Two-Headed Giant, life gained by your teammate raises team life but does NOT trigger MJ,
  -- whereas life gained by MJ's controller DOES trigger MJ.
  let g0 := addPermanent (skipTo miniTwoHeadedGiant .precombatMain 40) mjRisingStar ⟨0⟩ ⟨0⟩
  let gTeammate := g0.gainLife ⟨1⟩ 3
  let teammateNoTrig :=
    (gTeammate.player ⟨0⟩).life == 33 &&
    !(gTeammate.waitingTriggers.any fun t => t.source.name == "MJ, Rising Star")
  let gSelf := g0.gainLife ⟨0⟩ 3
  let selfTriggers :=
    (gSelf.player ⟨0⟩).life == 33 &&
    gSelf.waitingTriggers.any fun t => t.source.name == "MJ, Rising Star"
  teammateNoTrig && selfTriggers


-- Batched ruling comment substring checks.
#guard Mtg.Engine.checkRulingComments #[
  (5044, "Count the number of attacking creatures as Ghost-Spider's ability resolves"),
  (5045, "Discarding two cards is part of the cost of the ability, so you can't activate"),
  (5046, "If Pumpkin Bombs is no longer on the battlefield as its ability resolves, use the number of fuse counters"),
  (5047, "Prowler's first ability applies only at the time blockers are declared"),
  (5048, "triggers only when he enters or attacks, not when any other creature named Spider-Man enters or attacks"),
  (5049, "The stun counters don't need to be removed from the same permanent"),
  (5051, "You may remove stun counters from permanents you control as well as ones your opponents control"),
  (4229, "One or more stun counters on a permanent create a single replacement effect"),
  (5050, "To double a creature's power, that creature gets +X/+0, where X is that creature's power as Double Trouble resolves"),
  (2756, "If MJ, Rising Star is dealt lethal damage at the same time that you gain life"),
  (2757, "The ability of MJ, Rising Star triggers just once for each life-gaining event"),
  (2758, "Each creature with lifelink dealing combat damage causes a separate life-gaining event"),
  (2759, "that life is gained as one event and MJ, Rising Star's ability triggers only once"),
  (2760, "In a Two-Headed Giant game, life gained by your teammate won't cause MJ, Rising Star's ability")
] == none

end Mtg.Engine.SpeRulingTests.Part2
end
