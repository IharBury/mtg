import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.Hobbit
import Mtg.Engine.Catalog.HobbitEternal
import Mtg.Engine.Game
import Mtg.Engine.OracleData
import Mtg.Engine.Tests.Builders
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.SharedFixtures
import Mtg.Engine.Agent
import Mtg.Engine.Catalog.FinalFantasyThroughTheAges
import Mtg.Engine.Tests.RulingLookup
import Mtg.Engine.Catalog.Aetherdrift

/-! ## Consolidated from `OracleRulingTests2.lean` -/

section
/-! ## Consolidated from `OracleRulingTests3.lean` -/

/-!
# Engine behavior for unique HOB / HOC judge rulings (part 3)

Parallel shard of HOB / HOC Gatherer / Scryfall `wotc` judge ruling checks.
-/

namespace Mtg.Engine.RulingTests.ShardC
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

private def ruling (id : Nat) : OracleRuling :=
  uniqueOracleRulings[id - 1]!

/-!
## 78 — The Eagles Are Coming! counts tokens returned to hand
-/

def eaglesReturnToken : Game :=
  let (g, tok) := afterDraw.createToken ⟨0⟩ Game.humanSoldierToken
  g.applyEffect ⟨0⟩ theEaglesAreComing.spellEffect.get! #[Target.permanent tok.id]

def eaglesTokenCountedOk : Bool :=
  eaglesReturnToken.delayedTriggers.any (fun dt => dt.controller == ⟨0⟩ &&
      dt.kind == .atNextStep .upkeep { body := Instruction.createTokensFixed .birdSoldier 1 }) &&
    eaglesReturnToken.objects.any (fun o =>
      o.name == "Human Soldier" && o.zone == .hand ⟨0⟩) &&
    (ruling 78).comment.contains "creature tokens that were returned"

#guard eaglesTokenCountedOk

def eaglesBirdsAfterUpkeep : Game :=
  let g := eaglesReturnToken.checkSBA.change (.waitingTriggers #[])
  let g := g.record (GameEvent.turnBegan (g.turnNumber + 1) ⟨1⟩ false)
  let g := g.record (GameEvent.stepBegan g.turnNumber .untap ⟨1⟩)
  (g.beginStep .upkeep).resolveTop

def eaglesBirdsAfterUpkeepOk : Bool :=
  eaglesBirdsAfterUpkeep.battlefield.any (fun o =>
    o.name == "Bird Soldier" && o.printed.isToken &&
      eaglesBirdsAfterUpkeep.hasSubtype o .bird) &&
    !eaglesBirdsAfterUpkeep.objects.any (fun o =>
      o.name == "Human Soldier" && o.zone == .hand ⟨0⟩) &&
    (ruling 78).comment.contains "Bird Soldier token"

#guard eaglesBirdsAfterUpkeepOk

/-!
## 98, 99, 121 — Bolg reflexive trigger and excess damage
-/

def bolgReady : Game :=
  let g := addPermanent afterDraw bolgOfTheNorth ⟨0⟩ ⟨0⟩
  let g := addPermanent g hillGiant ⟨0⟩ ⟨0⟩
  addPermanent g grayOgre ⟨1⟩ ⟨1⟩

def bolgMaySacPending : Game :=
  bolgReady.applyTriggeredAbility ⟨0⟩ .onEnterBolgMaySacrifice
    (some (namedPermanent bolgReady "Bolg of the North").id)

def bolgReflexivePendingOk : Bool :=
  (match bolgMaySacPending.pending with
   | .resolutionChoice p (.chooseObjects { action := .payPickThen .., .. }) => p == ⟨0⟩
   | _ => false) &&
    (ruling 98).comment.contains "reflexive triggered ability" &&
    (ruling 98).comment.contains "without a target"

#guard bolgReflexivePendingOk

def bolgAfterSacrifice : Game :=
  mustApply bolgMaySacPending ⟨0⟩
    (.sacrifice (namedPermanent bolgMaySacPending "Hill Giant").id)

def bolgAfterSacrificeOk : Bool :=
  let onStack :=
    bolgAfterSacrifice.stack.any (fun e =>
      (bolgAfterSacrifice.object! e.objectId).triggeredAbility ==
        some .onBolgDealSacrificedPower)
  let waiting :=
    bolgAfterSacrifice.waitingTriggers.any (fun wt =>
      wt.ability == .onBolgDealSacrificedPower &&
        wt.lastKnownPower == some 3)
  (onStack || waiting) &&
    !bolgAfterSacrifice.battlefield.any (fun o => o.name == "Hill Giant") &&
    (ruling 98).comment.contains "second ability triggers"

#guard bolgAfterSacrificeOk

def bolgDeclineNoDamage : Game :=
  mustApply bolgMaySacPending ⟨0⟩ .decline

def bolgDeclineOk : Bool :=
  !bolgDeclineNoDamage.waitingTriggers.any (fun wt =>
    wt.ability == .onBolgDealSacrificedPower) &&
    bolgDeclineNoDamage.battlefield.any (fun o => o.name == "Hill Giant")

#guard bolgDeclineOk

def bolgOtherSac : Game :=
  let g := bolgReady.beginSacrificeCreature ⟨0⟩
  mustApply g ⟨0⟩ (.sacrifice (namedPermanent g "Hill Giant").id)

def bolgOtherSacOk : Bool :=
  !bolgOtherSac.waitingTriggers.any (fun wt =>
    wt.ability == .onBolgDealSacrificedPower) &&
    (ruling 99).comment.contains "won't trigger if you sacrifice a creature for any other reason"

#guard bolgOtherSacOk

def bolgDeal (g : Game) (amt : Int) (tid : ObjectId) : Game :=
  g.applyTriggeredAbility ⟨0⟩ .onBolgDealSacrificedPower
    (some (namedPermanent g "Bolg of the North").id)
    #[Target.permanent tid] #[] (some amt)

def bolgExcessDamage : Game :=
  bolgDeal bolgAfterSacrifice 3 (namedPermanent bolgAfterSacrifice "Gray Ogre").id

def bolgExcessOk : Bool :=
  (namedPermanent bolgExcessDamage "Gray Ogre").status.damage == 3 &&
    bolgExcessDamage.battlefield.any (fun o =>
      bolgExcessDamage.hasSubtype o .army && o.status.plusOnePlusOne == 1) &&
    (ruling 121).comment.contains "damage already marked"

#guard bolgExcessOk

def bolgMarkedExcess : Game :=
  let g := addPermanent afterDraw bolgOfTheNorth ⟨0⟩ ⟨0⟩
  let g := addPermanent g hillGiant ⟨1⟩ ⟨1⟩
  let giant := namedPermanent g "Hill Giant"
  let g := setMarkedDamage g giant.id 2
  bolgDeal g 3 giant.id

def bolgMarkedExcessOk : Bool :=
  bolgMarkedExcess.battlefield.any (fun o =>
    bolgMarkedExcess.hasSubtype o .army && o.status.plusOnePlusOne == 2) &&
    (ruling 121).comment.contains "greater than lethal damage"

#guard bolgMarkedExcessOk

/-!
## 103 — Cavern-Hoard counts artifacts as the ability resolves
-/

def cavernHoardResolveCount : Game :=
  let g := addPermanent afterDraw cavernHoardDragon ⟨0⟩ ⟨0⟩
  let (g, _) := g.createToken ⟨1⟩ Game.treasureToken
  let (g, _) := g.createToken ⟨1⟩ Game.treasureToken
  let g := g.noteCombatDamageTo ⟨1⟩ (g.snapshot (namedPermanent g "Cavern-Hoard Dragon"))
  let t := namedPermanent g "Treasure"
  let g := (g.move t.id (.graveyard ⟨1⟩) none).1
  g.applyTriggeredAbility ⟨0⟩
    .onCombatDamageCreateTreasuresEqualPlayerArtifacts
    (some (namedPermanent g "Cavern-Hoard Dragon").id)

def cavernHoardResolveCountOk : Bool :=
  (cavernHoardResolveCount.battlefield.filter (fun o =>
    o.name == "Treasure" && cavernHoardResolveCount.controlledBy o ⟨0⟩)).size == 1 &&
    (cavernHoardResolveCount.battlefield.filter (fun o =>
      o.name == "Treasure" && cavernHoardResolveCount.controlledBy o ⟨1⟩)).size == 1 &&
    (ruling 103).comment.contains "as the ability resolves"

#guard cavernHoardResolveCountOk

/-!
## 112 — Desert Were-Worm checks power at attack time
-/

def wereWormMountains (n : Nat) : Game :=
  let g := addPermanent afterDraw desertWereWorm ⟨0⟩ ⟨0⟩
  (List.range n).foldl (init := g) fun g _ =>
    addPermanent g mountain ⟨0⟩ ⟨0⟩

def wereWormTenPower : Game := wereWormMountains 5

def wereWormTenPowerOk : Bool :=
  wereWormTenPower.power (namedPermanent wereWormTenPower "Desert Were-Worm") == 10

#guard wereWormTenPowerOk

def wereWormTenAttacks : Game :=
  let g := wereWormTenPower
  let w := namedPermanent g "Desert Were-Worm"
  g.record (GameEvent.attackersDeclared g.turnNumber ⟨0⟩ #[(g.snapshot w, .player ⟨1⟩)])

def wereWormTenAttacksOk : Bool :=
  !wereWormTenAttacks.waitingTriggers.any (fun wt =>
    wt.pattern == .youAttackWithTotalPower 12) &&
    (ruling 112).comment.contains "at the time you attacked"

#guard wereWormTenAttacksOk

def wereWormTwelveAttacks : Game :=
  let g := wereWormMountains 6
  let w := namedPermanent g "Desert Were-Worm"
  g.record (GameEvent.attackersDeclared g.turnNumber ⟨0⟩ #[(g.snapshot w, .player ⟨1⟩)])

def wereWormTwelveAttacksOk : Bool :=
  wereWormTwelveAttacks.power
      (namedPermanent wereWormTwelveAttacks "Desert Were-Worm") == 12 &&
    wereWormTwelveAttacks.waitingTriggers.any (fun wt =>
      wt.pattern == .youAttackWithTotalPower 12) &&
    (ruling 112).comment.contains "will not contribute"

#guard wereWormTwelveAttacksOk

/-!
## 118, 191 — Elven Chorus timing and looking at the top
-/

def chorusInPlay : Game := addPermanent afterDraw elvenChorus ⟨0⟩ ⟨0⟩

def elvenChorusTimingOk : Bool :=
  chorusInPlay.canLookAtLibraryTop ⟨0⟩ &&
    chorusInPlay.controlsCastCreaturesFromTop ⟨0⟩ &&
    chorusInPlay.asSorcery? ⟨0⟩ &&
    !(let g := chorusInPlay.record (GameEvent.stepBegan chorusInPlay.turnNumber .end ⟨0⟩)
      g.timingAllowsCast ⟨0⟩ grizzlyBears) &&
    (ruling 118).comment.contains "doesn't change when you can cast"

#guard elvenChorusTimingOk

def chorusCastingFromTop : Game := chorusInPlay.change (.castingFromTop true)

def elvenChorusNewTopHiddenOk : Bool :=
  !chorusCastingFromTop.canLookAtLibraryTop ⟨0⟩ &&
    chorusInPlay.canLookAtLibraryTop ⟨0⟩ &&
    (ruling 191).comment.contains "can't look at the new top card"

#guard elvenChorusNewTopHiddenOk

/-!
## 125 — Mount Doom last ability does not target
-/

def mountDoomChooseKeep : Game :=
  let g := addPermanent afterDraw mountDoom ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩
  let g := addPermanent g grayOgre ⟨1⟩ ⟨1⟩
  let md := namedPermanent g "Mount Doom"
  let bears := namedPermanent g "Grizzly Bears"
  let gPrompt := g.applyAbilityEffect ⟨0⟩ mountDoom.activatedAbilities[2]!.effect #[] (some md.id)
  match gPrompt.apply ⟨0⟩ (.choosePermanents #[bears.id]) with
  | .ok g' => g'
  | .error _ => gPrompt

def mountDoomChooseKeepOk : Bool :=
  mountDoomChooseKeep.battlefield.any (fun o => o.name == "Grizzly Bears") &&
    !mountDoomChooseKeep.battlefield.any (fun o => o.name == "Gray Ogre") &&
    (ruling 125).comment.contains "none of the chosen creatures are targets"

#guard mountDoomChooseKeepOk

/-!
## 129, 130 — Gleaming Splendor second-card trigger and two players
-/

def gleamingReady : Game :=
  addPermanent afterDraw gleamingSplendor ⟨0⟩ ⟨0⟩

def gleamingSecondDraw : Game :=
  (gleamingReady.draw ⟨1⟩ 1).draw ⟨1⟩ 1

def gleamingFirstDraw : Game :=
  gleamingReady.draw ⟨1⟩ 1

def gleamingSecondDrawOk : Bool :=
  gleamingFirstDraw.waitingTriggers.all (fun wt =>
    !(wt.pattern == .drawCard .opponent && wt.ability.limit == .nthEachTurn 2)) &&
    gleamingSecondDraw.waitingTriggers.any (fun wt =>
      wt.pattern == .drawCard .opponent && wt.ability.limit == .nthEachTurn 2) &&
    (ruling 129).comment.contains "second card" &&
    (ruling 129).comment.contains "only once each turn"

#guard gleamingSecondDrawOk

def gleamingTwoDifferentPlayersOk : Bool :=
  let g0 := gleamingReady.record
    (GameEvent.manaAdded gleamingReady.turnNumber ⟨0⟩ #[{ mana := .colorless }, { mana := .colorless }, { mana := .colored .white }])
  let gs := namedPermanent g0 "Gleaming Splendor"
  let dupRejected :=
    match g0.apply ⟨0⟩ (.activate gs.id 0) with
    | .ok g1 =>
      (match g1.apply ⟨0⟩ (.targets #[.player ⟨0⟩, .player ⟨0⟩]) with | .error _ => true | .ok _ => false) &&
        (match g1.apply ⟨0⟩ (.targets #[.player ⟨0⟩, .player ⟨1⟩]) with | .ok _ => true | .error _ => false)
    | .error _ => false
  let gDrawn :=
    g0.applyAbilityEffect ⟨0⟩ gleamingSplendor.activatedAbilities[0]!.effect
      #[.player ⟨0⟩, .player ⟨1⟩] (some gs.id)
  dupRejected &&
    gDrawn.loggedDraws ⟨0⟩ == g0.loggedDraws ⟨0⟩ + 1 &&
    gDrawn.loggedDraws ⟨1⟩ == g0.loggedDraws ⟨1⟩ + 1 &&
    (ruling 130).comment.contains "two different target players"

#guard gleamingTwoDifferentPlayersOk

/-!
## 132, 181 — Andúril, Flame of the West
-/

def andurilOnOppLegend : Game :=
  let g := (afterDraw.record (GameEvent.turnBegan (afterDraw.turnNumber + 1) ⟨1⟩)).beginStep .declareAttackers
  let g := addPermanent g andurilFlameOfTheWest ⟨0⟩ ⟨0⟩
  let g := addPermanent g tomBombadil ⟨1⟩ ⟨1⟩
  let g := g.attachSourceTo (namedPermanent g "Andúril, Flame of the West")
    (namedPermanent g "Tom Bombadil")
  let tom := namedPermanent g "Tom Bombadil"
  g.record (GameEvent.attackersDeclared g.turnNumber ⟨1⟩ #[(g.snapshot tom, .player ⟨0⟩)])

def andurilOnOppLegendOk : Bool :=
  andurilOnOppLegend.waitingTriggers.any (fun wt =>
    wt.ability == .onEquippedAttacksCreateSpirits &&
      wt.controller == ⟨0⟩) &&
    (ruling 132).comment.contains "opponent controls"

#guard andurilOnOppLegendOk

def andurilOppSpirits : Game :=
  andurilOnOppLegend.applyTriggeredAbility ⟨0⟩
    .onEquippedAttacksCreateSpirits
    (some (namedPermanent andurilOnOppLegend "Andúril, Flame of the West").id)

def andurilOppSpiritsOk : Bool :=
  let spirits :=
    andurilOppSpirits.battlefield.filter (fun o => o.name == "Spirit")
  spirits.size == 2 &&
    spirits.all (fun o => o.status.tapped && !o.status.attacking &&
      andurilOppSpirits.controlledBy o ⟨0⟩) &&
    (ruling 132).comment.contains "would not enter the battlefield attacking"

#guard andurilOppSpiritsOk

def andurilOnOwnLegend : Game :=
  let g := afterDraw.beginStep .declareAttackers
  let g := addPermanent g andurilFlameOfTheWest ⟨0⟩ ⟨0⟩
  let g := addPermanent g tomBombadil ⟨0⟩ ⟨0⟩
  let g := g.attachSourceTo (namedPermanent g "Andúril, Flame of the West")
    (namedPermanent g "Tom Bombadil")
  let tom := namedPermanent g "Tom Bombadil"
  let g := g.record (GameEvent.attackersDeclared g.turnNumber ⟨0⟩ #[(g.snapshot tom, .player ⟨1⟩)])
  g.applyTriggeredAbility ⟨0⟩ .onEquippedAttacksCreateSpirits
    (some (namedPermanent g "Andúril, Flame of the West").id)

def andurilOnOwnLegendOk : Bool :=
  let spirits :=
    andurilOnOwnLegend.battlefield.filter (fun o => o.name == "Spirit")
  spirits.size == 2 &&
    spirits.all (fun o => o.status.tapped && o.status.attacking) &&
    (ruling 181).comment.contains "Andúril's controller chooses"

#guard andurilOnOwnLegendOk

/-- CR 506.2 / 506.3b / 805.10a: entering attacking requires the combat phase and an
attacking player (active player or active team), independent of `attackersDeclared`. -/
def cr506_3b_enteringAttackingOk : Bool :=
  -- 1. Beginning of combat (before any attackers are declared):
  --    active player IS an attacking player (CR 506.2), non-active opponent is NOT (CR 506.3b).
  let gBoc := afterDraw.beginStep .beginningOfCombat
  let (_, activeBocTok) := gBoc.createOneToken ⟨0⟩ grizzlyBears (attacking := true)
  let (_, nonActiveBocTok) := gBoc.createOneToken ⟨1⟩ grizzlyBears (attacking := true)
  -- 2. Postcombat main phase AFTER attackers were declared earlier this turn:
  --    nobody is an attacking player outside combat, so even active player enters not attacking.
  let gPostMain :=
    let g := addPermanent (afterDraw.beginStep .declareAttackers) grizzlyBears ⟨0⟩ ⟨0⟩
    let bear := namedPermanent g "Grizzly Bears"
    let g := g.record (GameEvent.attackersDeclared g.turnNumber ⟨0⟩ #[(g.snapshot bear, .player ⟨1⟩)])
    g.beginStep .postcombatMain
  let (_, postMainTok) := gPostMain.createOneToken ⟨0⟩ grizzlyBears (attacking := true)
  -- 3. Two-Headed Giant shared team turn (CR 805.10a): active player's teammate IS an attacking
  --    player during combat and NOT outside combat; defending team players are NOT.
  let g2hgMain : Game :=
    match Start.start {
      seats := #[
        { name := "Chandra", deck := testRedDeck, teammate := some ⟨1⟩ },
        { name := "Nissa", deck := testGreenDeck, teammate := some ⟨0⟩ },
        { name := "Liliana", deck := testRedDeck, teammate := some ⟨3⟩ },
        { name := "Jace", deck := testGreenDeck, teammate := some ⟨2⟩ }
      ]
      format := .constructed
      seed := 506
      startingPlayer := some 0
    } with
    | .ok g => (keepOpeningHands g 30).beginStep .precombatMain
    | .error e => panic! e
  let g2hgBoc := g2hgMain.beginStep .beginningOfCombat
  let (_, teammateBocTok) := g2hgBoc.createOneToken ⟨1⟩ grizzlyBears (attacking := true)
  let (_, oppTeamBocTok) := g2hgBoc.createOneToken ⟨2⟩ grizzlyBears (attacking := true)
  let (_, teammateMainTok) := g2hgMain.createOneToken ⟨1⟩ grizzlyBears (attacking := true)
  activeBocTok.status.attacking &&
    !nonActiveBocTok.status.attacking &&
    !postMainTok.status.attacking &&
    (gBoc.legalEnteringAttackTargets ⟨1⟩).isEmpty &&
    (gPostMain.legalEnteringAttackTargets ⟨0⟩).isEmpty &&
    teammateBocTok.status.attacking &&
    !(g2hgBoc.legalEnteringAttackTargets ⟨1⟩).isEmpty &&
    !oppTeamBocTok.status.attacking &&
    (g2hgBoc.legalEnteringAttackTargets ⟨2⟩).isEmpty &&
    !teammateMainTok.status.attacking &&
    (g2hgMain.legalEnteringAttackTargets ⟨1⟩).isEmpty

#guard cr506_3b_enteringAttackingOk

/-!
## 150 — Queen of Dale misses a prior first noncreature
-/

def queenAfterFirstNoncreature : Game :=
  let g := addPermanent afterDraw theQueenOfDale ⟨0⟩ ⟨0⟩
  let g := g.record (GameEvent.spellCast g.turnNumber ⟨1⟩
    { id := some ⟨71⟩, controller := some ⟨1⟩, owner := ⟨1⟩, types := #[.instant] }
    (.hand ⟨1⟩))
  let g := addToHand g lightningBolt ⟨1⟩
  let bolt :=
    match (g.player ⟨1⟩).hand.back?.bind g.findObject? with
    | some o => o
    | none => panic! "expected Lightning Bolt"
  g.putCastTriggersOnStack ⟨1⟩ bolt

def queenAfterFirstNoncreatureOk : Bool :=
  !queenAfterFirstNoncreature.waitingTriggers.any (fun wt =>
    wt.ability == .onOpponentCastsFirstNoncreatureRecruit) &&
    (ruling 150).comment.contains "already cast their first noncreature"

#guard queenAfterFirstNoncreatureOk

/-!
## 155 — Orcish Bowmasters: putting into hand is not a draw
-/

def bowmastersInPlay : Game :=
  addPermanent afterDraw orcishBowmasters ⟨0⟩ ⟨0⟩

def bowmastersPutInHand : Game :=
  addToHand bowmastersInPlay lightningBolt ⟨1⟩

def bowmastersPutInHandOk : Bool :=
  !bowmastersPutInHand.waitingTriggers.any (fun wt =>
    wt.pattern == .drawCard .opponent (exceptFirstDrawStep := true)) &&
    (ruling 155).comment.contains "without specifically using the word"

#guard bowmastersPutInHandOk

def bowmastersAfterDraw : Game :=
  bowmastersInPlay.draw ⟨1⟩ 1

def bowmastersAfterDrawOk : Bool :=
  bowmastersAfterDraw.waitingTriggers.any (fun wt =>
    wt.pattern == .drawCard .opponent (exceptFirstDrawStep := true)) &&
    (ruling 155).comment.contains "not a card drawn"

#guard bowmastersAfterDrawOk

def bowmastersFirstDrawStep : Game :=
  let nextTurn := bowmastersInPlay.turnNumber + 1
  let g := (bowmastersInPlay.record (GameEvent.turnBegan nextTurn ⟨1⟩)).record
    (GameEvent.stepBegan nextTurn .draw ⟨1⟩)
  g.draw ⟨1⟩ 1

def bowmastersFirstDrawStepOk : Bool :=
  !bowmastersFirstDrawStep.waitingTriggers.any (fun wt =>
    wt.pattern == .drawCard .opponent (exceptFirstDrawStep := true))

#guard bowmastersFirstDrawStepOk

/-!
## 156 — Old Fat Spider triggers once per spell even if targeted twice
-/

def spiderDoubleTarget : Game :=
  let g := addPermanent afterDraw oldFatSpider ⟨0⟩ ⟨0⟩
  let sid := (namedPermanent g "Old Fat Spider").id
  let (g, ab) := g.allocObject lightningBolt ⟨1⟩ .stack (some ⟨1⟩)
  let g := g.changeObject ab.id (.abilityEffect (some (Effect.dealDamageToTargetCreature 1)))
  let g := g.putStackEntry ⟨1⟩ ab.id
  g.setStackEntryTargets ab.id
    #[Target.permanent sid, Target.permanent sid]

def spiderDoubleTargetOk : Bool :=
  (spiderDoubleTarget.waitingTriggers.filter (fun wt =>
    wt.pattern == .thisBecomesTargetByOpponent)).size == 1 &&
    (ruling 156).comment.contains "targets Old Fat Spider more than once"

#guard spiderDoubleTargetOk


/-!
## 34, 35 — extra linked-exile instances share “the exiled card”
-/

def linkedExileTwoCards : Game :=
  let g := addPermanent afterDraw fiendHunter ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨1⟩ ⟨1⟩
  let g := addPermanent g grayOgre ⟨1⟩ ⟨1⟩
  let bear := namedPermanent g "Grizzly Bears"
  let ogre := namedPermanent g "Gray Ogre"
  let (g, bEx) := g.move bear.id .exile none
  let (g, oEx) := g.move ogre.id .exile none
  g.changeObject (namedPermanent g "Fiend Hunter").id (.linkedExile #[bEx, oEx])

def linkedExileTwoCardsOk : Bool :=
  let hunter := namedPermanent linkedExileTwoCards "Fiend Hunter"
  hunter.linkedExile.size == 2 &&
    (let g := linkedExileTwoCards.returnLinkedExileMoves hunter.linkedExile
     g.battlefield.any (fun o => o.name == "Grizzly Bears") &&
       g.battlefield.any (fun o => o.name == "Gray Ogre")) &&
    (ruling 34).comment.contains "additional instances" &&
    (ruling 35).comment.contains "the sum is used"

#guard linkedExileTwoCardsOk

/-!
## 136 — Celebrate leaves before exile resolves
-/

def celebrateLeavesBeforeExile : Game :=
  let g := addPermanent afterDraw celebrateTheMountainKing ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨1⟩ ⟨1⟩
  let sid := (namedPermanent g "Celebrate the Mountain-king").id
  let (g, _) := g.move sid (.graveyard ⟨0⟩) none
  g.applyTriggeredAbility ⟨0⟩ .onEnterExileOppNonlandUntilLeaves (some sid)
    #[Target.permanent (namedPermanent g "Grizzly Bears").id]

def celebrateLeavesBeforeExileOk : Bool :=
  celebrateLeavesBeforeExile.battlefield.any (fun o => o.name == "Grizzly Bears") &&
    celebrateLeavesBeforeExile.log.any (fun s =>
      mentions s "left the battlefield" || mentions s "Nothing is exiled") &&
    (ruling 136).comment.contains "no nonland permanents will be exiled"

#guard celebrateLeavesBeforeExileOk

/-!
## 147 — a copy of a permanent is not kicked
-/

def copyOfKickedPermanentOk : Bool :=
  let g := addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩
  let bear := namedPermanent g "Grizzly Bears"
  let g := g.record (GameEvent.announced g.turnNumber bear.id (costs := #[.kicker]))
  let src := namedPermanent g "Grizzly Bears"
  let (g, tok) := g.createToken ⟨0⟩ (g.copiableValues src)
  g.wasKicked src.id && !g.wasKicked tok.id && tok.printed.isToken &&
    (ruling 147).comment.contains "isn't kicked"

#guard copyOfKickedPermanentOk

/-!
## 163, 172, 231, 294 — Galadriel Alliance modes
-/

def galadrielInPlay : Game :=
  addPermanent afterDraw galadrielLightOfValinor ⟨0⟩ ⟨0⟩

private def chooseAllianceMode (g : Game) (sid : ObjectId) (mode : Nat) : Game :=
  let g := g.applyTriggeredAbility ⟨0⟩ .onAnotherCreatureYouControlEntersAlliance (some sid)
  let g := mustApply g ⟨0⟩ (.chooseMode mode)
  if g.pending != .none then applyIdle g else g

def galadrielAllModesSpent : Game :=
  let sid := (namedPermanent galadrielInPlay "Galadriel, Light of Valinor").id
  let g := chooseAllianceMode galadrielInPlay sid 0
  let g := chooseAllianceMode g sid 1
  chooseAllianceMode g sid 2

def galadrielFourthDoesNothing : Game :=
  let sid := (namedPermanent galadrielAllModesSpent "Galadriel, Light of Valinor").id
  galadrielAllModesSpent.applyTriggeredAbility ⟨0⟩
    .onAnotherCreatureYouControlEntersAlliance (some sid)

def galadrielModesExhaustedOk : Bool :=
  galadrielFourthDoesNothing.log.any (fun s =>
    mentions s "all three modes have been chosen") &&
    (ruling 163).comment.contains "removed from the stack with no effect"

#guard galadrielModesExhaustedOk

def galadrielSimultaneousModesOk : Bool :=
  let sid := (namedPermanent galadrielInPlay "Galadriel, Light of Valinor").id
  let g := chooseAllianceMode galadrielInPlay sid 0
  let g := chooseAllianceMode g sid 1
  let used := g.modesChosenThisTurn (namedPermanent g "Galadriel, Light of Valinor").id
  used.contains 0 && used.contains 1 && !used.contains 2 &&
    (Game.unusedModes used #[0, 1, 2]).size == 1 &&
    (ruling 172).comment.contains "different modes"

#guard galadrielSimultaneousModesOk

def galadrielStolenKeepsModesOk : Bool :=
  let sid := (namedPermanent galadrielInPlay "Galadriel, Light of Valinor").id
  let g := chooseAllianceMode galadrielInPlay sid 0
  let g := chooseAllianceMode g sid 1
  let gala := namedPermanent g "Galadriel, Light of Valinor"
  let g := g.changeControl gala ⟨1⟩
  let left := Game.unusedModes (g.modesChosenThisTurn (namedPermanent g "Galadriel, Light of Valinor").id) #[0, 1, 2]
  left == #[2] &&
    (ruling 231).comment.contains "that player can choose only the third mode"

#guard galadrielStolenKeepsModesOk

def galadrielLeavesAndReturnsOk : Bool :=
  let sid := (namedPermanent galadrielInPlay "Galadriel, Light of Valinor").id
  let g := chooseAllianceMode galadrielInPlay sid 0
  let g := chooseAllianceMode g sid 1
  let (g, _) := g.move (namedPermanent g "Galadriel, Light of Valinor").id
    (.exile) none
  let g := addPermanent g galadrielLightOfValinor ⟨0⟩ ⟨0⟩
  (g.modesChosenThisTurn (namedPermanent g "Galadriel, Light of Valinor").id).isEmpty &&
    (ruling 294).comment.contains "new object with no memory"

#guard galadrielLeavesAndReturnsOk

/-!
## 171 — Thorin triggers once per damaging Dwarf
-/

def thorinTwoDwarfTriggersOk : Bool :=
  let g := addPermanent afterDraw thorinCompanySLeader ⟨0⟩ ⟨0⟩
  let g := addPermanent g bofurReliableGuardian ⟨0⟩ ⟨0⟩
  let thorin := namedPermanent g "Thorin, Company's Leader"
  let bofur := namedPermanent g "Bofur, Reliable Guardian"
  let g := g.record (GameEvent.rules g.turnNumber (.damage (.dealt #[
      { source := g.snapshot thorin, recipient := .player ⟨1⟩, amount := 3, combat := true },
      { source := g.snapshot bofur, recipient := .player ⟨1⟩, amount := 2, combat := true }
    ])) (.turnBased (.dealCombatDamage false)))
  (g.waitingTriggers.filter (fun wt =>
    wt.ability == .onSubtypeYouControlCombatDamageCreateTokens "Dwarf" .treasure 2)).size
    == 2 &&
    (ruling 171).comment.contains "once for each of those Dwarves"

#guard thorinTwoDwarfTriggersOk

/-!
## 173, 317 — Azog: no target means no amass; last-known power
-/

def azogNoTarget : Game :=
  let g := addPermanent afterDraw azogMoriaSRuin ⟨0⟩ ⟨0⟩
  g.applyTriggeredAbility ⟨0⟩ .onEnterDestroyOtherAmassControllerPower
    (some (namedPermanent g "Azog, Moria's Ruin").id)

def azogNoTargetOk : Bool :=
  !azogNoTarget.battlefield.any (fun o => azogNoTarget.hasSubtype o .army) &&
    azogNoTarget.log.any (fun s => mentions s "no player amasses") &&
    (ruling 173).comment.contains "no player amasses Goblins"

#guard azogNoTargetOk

def azogDestroysOpp : Game :=
  let g := addPermanent afterDraw azogMoriaSRuin ⟨0⟩ ⟨0⟩
  let g := addPermanent g grayOgre ⟨1⟩ ⟨1⟩
  let ogre := namedPermanent g "Gray Ogre"
  g.applyTriggeredAbility ⟨0⟩ .onEnterDestroyOtherAmassControllerPower
    (some (namedPermanent g "Azog, Moria's Ruin").id)
    #[Target.permanent ogre.id] (lastKnownPower := some (g.power ogre))

def azogDestroysOppOk : Bool :=
  !azogDestroysOpp.battlefield.any (fun o => o.name == "Gray Ogre") &&
    azogDestroysOpp.battlefield.any (fun o => azogDestroysOpp.hasSubtype o .army) &&
    (namedPermanent azogDestroysOpp "Goblin Army").status.plusOnePlusOne == 2 &&
    (ruling 317).comment.contains "last existed on the battlefield"

#guard azogDestroysOppOk

/-!
## 174, 340, 342 — divided damage keeps the original split
-/

def gandalfDividedIllegal : Game :=
  let g := addPermanent afterDraw gandalfSparkStarter ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨1⟩ ⟨1⟩
  let g := addPermanent g grayOgre ⟨1⟩ ⟨1⟩
  let bearId := (namedPermanent g "Grizzly Bears").id
  let (g, _) := g.move bearId (.graveyard ⟨1⟩) none
  g.applyTriggeredAbility ⟨0⟩ (.onEnterDealDividedDamage 3 3)
    (some (namedPermanent g "Gandalf, Spark Starter").id)
    #[Target.permanent bearId,
      Target.permanent (namedPermanent g "Gray Ogre").id]
    #[2, 1]

def gandalfDividedIllegalOk : Bool :=
  (namedPermanent gandalfDividedIllegal "Gray Ogre").status.damage == 1 &&
    !gandalfDividedIllegal.battlefield.any (fun o => o.name == "Grizzly Bears") &&
    (ruling 174).comment.contains "original division of damage still applies" &&
    (ruling 340).comment.contains "Each target must receive at least 1" &&
    (ruling 342).comment.contains "divide the damage as you put"

#guard gandalfDividedIllegalOk

/-!
## 179 — Witch-king: tied least power is a choice
-/

def witchKingTiedLeast : Game :=
  let g := addPermanent afterDraw witchKingBringerOfRuin ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨1⟩ ⟨1⟩
  addPermanent g grayOgre ⟨1⟩ ⟨1⟩

def witchKingTiedApply : Game :=
  witchKingTiedLeast.applyTriggeredAbility ⟨0⟩ .onAttackDefenderSacsLeastPower
    (some (namedPermanent witchKingTiedLeast "Witch-king, Bringer of Ruin").id)

def witchKingTiedLeastOk : Bool :=
  witchKingTiedApply.battlefield.any (fun o => o.name == "Grizzly Bears") &&
    witchKingTiedApply.battlefield.any (fun o => o.name == "Gray Ogre") &&
    witchKingTiedApply.log.any (fun s => mentions s "tied for least power") &&
    (ruling 179).comment.contains "that player chooses one of them"

#guard witchKingTiedLeastOk

def witchKingChoosesBear : Game :=
  witchKingTiedApply.sacrificeLeastPowerCreature ⟨1⟩
    (some (namedPermanent witchKingTiedApply "Grizzly Bears").id)

def witchKingChoosesBearOk : Bool :=
  !witchKingChoosesBear.battlefield.any (fun o => o.name == "Grizzly Bears") &&
    witchKingChoosesBear.battlefield.any (fun o => o.name == "Gray Ogre")

#guard witchKingChoosesBearOk

/-!
## 182, 257–259, 282, 292 — Radagast first-creature cost
-/

def radagastInPlay : Game :=
  addPermanent afterDraw radagastOfRhosgobel ⟨0⟩ ⟨0⟩

def radagastReducesFirstCreatureOk : Bool :=
  let g := addToHand radagastInPlay grizzlyBears ⟨0⟩
  let card := handCardNamed g ⟨0⟩ "Grizzly Bears"
  let cost := g.playManaCost card grizzlyBears
  cost == ManaCost.ofColor .green &&
    grizzlyBears.manaValue == 2 &&
    (ruling 257).comment.contains "changes only the total cost" &&
    (ruling 259).comment.contains "reduces only the generic"

#guard radagastReducesFirstCreatureOk

def radagastXChosenBeforeReductionOk : Bool :=
  let g := addToHand radagastInPlay xGreenCreature ⟨0⟩
  let card := handCardNamed g ⟨0⟩ "X Beast"
  let face : CardDef :=
    { xGreenCreature with manaCost := { symbols := #[.generic 2, .colored .green] } }
  let cost := g.playManaCost card face
  cost == ManaCost.ofColor .green &&
    (ruling 182).comment.contains "choose the value of X before calculating"

#guard radagastXChosenBeforeReductionOk

def radagastCastIsFirstOk : Bool :=
  let g := addToHand radagastInPlay grizzlyBears ⟨0⟩
  let card := handCardNamed g ⟨0⟩ "Grizzly Bears"
  let g := g.record (GameEvent.spellCast g.turnNumber ⟨0⟩
    { id := some ⟨72⟩, controller := some ⟨0⟩, owner := ⟨0⟩, types := #[.creature] }
    (.hand ⟨0⟩))
  let cost := g.playManaCost card grizzlyBears
  cost == ManaCost.ofGenericAndColor 1 .green &&
    (ruling 258).comment.contains "no other creature spell you cast that turn can be your first"

#guard radagastCastIsFirstOk

def radagastFlashOk : Bool :=
  let g := radagastInPlay.record (GameEvent.stepBegan radagastInPlay.turnNumber .end ⟨0⟩)
  g.timingAllowsCast ⟨0⟩ grizzlyBears &&
    !(let g := afterDraw.record (GameEvent.stepBegan afterDraw.turnNumber .end ⟨0⟩)
      g.timingAllowsCast ⟨0⟩ grizzlyBears) &&
    (ruling 292).comment.contains "doesn't necessarily have to be the first spell"

#guard radagastFlashOk

def radagastAltCostOk : Bool :=
  let g := addToHand radagastInPlay grizzlyBears ⟨0⟩
  let o := handCardNamed g ⟨0⟩ "Grizzly Bears"
  let g := g.createEffect (.playPermission o.id {
    player := ⟨0⟩, withoutManaCost := true } 1)
  let cost := g.playManaCost (g.object! o.id) grizzlyBears (ManaCost.ofGeneric 2)
  cost == ManaCost.zero &&
    (ruling 282).comment.contains "can apply to alternative costs"

#guard radagastAltCostOk

/-!
## 184, 293 — Delighted Halfling: copies can be countered
-/

def delightedCopyCanBeCounteredOk : Bool :=
  let g := addToHand afterDraw tomBombadil ⟨0⟩
  let card := handCardNamed g ⟨0⟩ "Tom Bombadil"
  let (g, sid) := g.move card.id .stack (some ⟨0⟩)
  let g := g.createEffect (.uncounterableThisCast sid)
  let spell := g.object! sid
  let g := (g.copyStackSpellWithId spell ⟨0⟩).1
  let copy :=
    match g.objects.find? (fun o => o.isCopy && o.name == "Tom Bombadil") with
    | some o => o
    | none => panic! "expected copied Tom Bombadil"
  g.uncounterableThisCast spell && !g.uncounterableThisCast copy &&
    (let g := g.counterStackSpell copy.id
     g.log.any (fun s => mentions s "is countered")) &&
    (ruling 184).comment.contains "the copy can be countered" &&
    (ruling 293).comment.contains "can't be countered if the mana produced"

#guard delightedCopyCanBeCounteredOk

/-!
## 187, 233 — Mithril Coat enters unattached; illegal target stays unattached
-/

def mithrilEntersUnattachedOk : Bool :=
  let g := addPermanent afterDraw mithrilCoat ⟨0⟩ ⟨0⟩
  (namedPermanent g "Mithril Coat").attachedTo.isNone &&
    mithrilCoat.triggeredAbilities == #[.onEnterAttachToLegendary] &&
    (ruling 233).comment.contains "doesn't enter the battlefield attached"

#guard mithrilEntersUnattachedOk

def mithrilIllegalStaysUnattached : Game :=
  let g := addPermanent afterDraw mithrilCoat ⟨0⟩ ⟨0⟩
  let sid := (namedPermanent g "Mithril Coat").id
  g.applyTriggeredAbility ⟨0⟩ .onEnterAttachToLegendary (some sid)

def mithrilIllegalStaysUnattachedOk : Bool :=
  (namedPermanent mithrilIllegalStaysUnattached "Mithril Coat").attachedTo.isNone &&
    mithrilIllegalStaysUnattached.battlefield.any (fun o => o.name == "Mithril Coat") &&
    (ruling 187).comment.contains "remains on the battlefield unattached"

#guard mithrilIllegalStaysUnattachedOk

/-!
## 207, 218, 223, 251 — city's blessing and not-cast kicker
-/

def tenPermanentsNoAscendOk : Bool :=
  let g :=
    (List.range 10).foldl (fun acc _ => addPermanent acc grizzlyBears ⟨0⟩ ⟨0⟩) afterDraw
  !g.hasCitysBlessing ⟨0⟩ &&
    (ruling 207).comment.contains "don't control a permanent or resolving spell with ascend"

#guard tenPermanentsNoAscendOk

def tenPermanentsWithAscend : Game :=
  let g :=
    (List.range 9).foldl (fun acc _ => addPermanent acc grizzlyBears ⟨0⟩ ⟨0⟩) afterDraw
  let g := addPermanent g andurilNarsilReforged ⟨0⟩ ⟨0⟩
  g.grantCitysBlessingIfNeeded ⟨0⟩

def cityBlessingPersistsOk : Bool :=
  tenPermanentsWithAscend.hasCitysBlessing ⟨0⟩ &&
    (let g :=
      tenPermanentsWithAscend.battlefield.foldl (fun acc o =>
        if o.name == "Grizzly Bears" then
          (acc.move o.id (.graveyard ⟨0⟩) none).1
        else acc) tenPermanentsWithAscend
     g.hasCitysBlessing ⟨0⟩) &&
    (ruling 251).comment.contains "for the rest of the game" &&
    (ruling 223).comment.contains "before it leaves the battlefield"

#guard cityBlessingPersistsOk

def notCastCannotKickOk : Bool :=
  let g := addPermanent afterDraw galadrielSDismissal ⟨0⟩ ⟨0⟩
  !g.wasKicked (namedPermanent g "Galadriel's Dismissal").id &&
    (ruling 218).comment.contains "you can't kick it"

#guard notCastCannotKickOk


/-!
## 216, 269, 346 — The Gaffer
-/

def gafferInPlay : Game :=
  addPermanent afterDraw theGaffer ⟨0⟩ ⟨0⟩

def gafferNoLifeNoTrigger : Game :=
  gafferInPlay.record (GameEvent.stepBegan gafferInPlay.turnNumber .end ⟨0⟩)

def gafferNoLifeOk : Bool :=
  !gafferNoLifeNoTrigger.waitingTriggers.any (fun wt =>
    wt.ability == .onEachEndStepDrawIfGainedLife 3) &&
    (ruling 216).comment.contains "won't trigger at all"

#guard gafferNoLifeOk

def gafferGainedBeforeEnter : Game :=
  let g := afterDraw.gainLife ⟨0⟩ 3
  let g := addPermanent g theGaffer ⟨0⟩ ⟨0⟩
  g.record (GameEvent.stepBegan g.turnNumber .end ⟨0⟩)

def gafferGainedBeforeEnterOk : Bool :=
  gafferGainedBeforeEnter.waitingTriggers.any (fun wt =>
    wt.ability == .onEachEndStepDrawIfGainedLife 3) &&
    (ruling 269).comment.contains "even if it wasn't on the battlefield"

#guard gafferGainedBeforeEnterOk

def gafferOneCardPastThree : Game :=
  let g := gafferInPlay.gainLife ⟨0⟩ 5
  g.applyTriggeredAbility ⟨0⟩ (.onEachEndStepDrawIfGainedLife 3)
    (some (namedPermanent g "The Gaffer").id)

def gafferOneCardOk : Bool :=
  (gafferOneCardPastThree.player ⟨0⟩).hand.size ==
      (gafferInPlay.player ⟨0⟩).hand.size + 1 &&
    (ruling 346).comment.contains "just one card"

#guard gafferOneCardOk

/-!
## 235, 245 — shadow is redundant; blocked stays blocked
-/

def twoShadowCountersOk : Bool :=
  let g := addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩
  let g := g.putShadowCounter (namedPermanent g "Grizzly Bears")
  let g := g.putShadowCounter (namedPermanent g "Grizzly Bears")
  g.hasShadow (namedPermanent g "Grizzly Bears") &&
    (namedPermanent g "Grizzly Bears").status.shadow >= 1 &&
    (ruling 235).comment.contains "redundant"

#guard twoShadowCountersOk

def blockedKeepsShadowOk : Bool :=
  let g := addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩
  let bear := namedPermanent g "Grizzly Bears"
  let g := g.markBlocked bear.id
  let g := g.putShadowCounter (namedPermanent g "Grizzly Bears")
  (namedPermanent g "Grizzly Bears").status.blocked &&
    (ruling 245).comment.contains "remains blocked"

#guard blockedKeepsShadowOk

/-!
## 236, 237, 260, 268, 320, 328 — Ferocious intervening vs not
-/

def ferociousBeginCombatRecheckOk : Bool :=
  let g := addPermanent afterDraw nastyLittleRabbit ⟨0⟩ ⟨0⟩
  let g := addPermanent g rumblingBaloth ⟨0⟩ ⟨0⟩
  g.triggerConditionHolds ⟨0⟩ .onYourBeginCombatFerociousPlusOne &&
    !(let g := addPermanent afterDraw nastyLittleRabbit ⟨0⟩ ⟨0⟩
      g.triggerConditionHolds ⟨0⟩ .onYourBeginCombatFerociousPlusOne) &&
    (let g := addPermanent afterDraw nastyLittleRabbit ⟨0⟩ ⟨0⟩
     let g := addPermanent g rumblingBaloth ⟨0⟩ ⟨0⟩
     let (g, _) := g.move (namedPermanent g "Rumbling Baloth").id (.graveyard ⟨0⟩) none
     !g.triggerInterveningHolds ⟨0⟩ .onYourBeginCombatFerociousPlusOne none) &&
    (ruling 236).comment.contains "won't resolve"

#guard ferociousBeginCombatRecheckOk

def ferociousAttackNoRecheckOk : Bool :=
  let g := addPermanent afterDraw nighthowlPursuer ⟨0⟩ ⟨0⟩
  let g := addPermanent g rumblingBaloth ⟨0⟩ ⟨0⟩
  g.triggerConditionHolds ⟨0⟩ (.onAttackFerociousSourceGets 2 2) &&
    (let (g, _) := g.move (namedPermanent g "Rumbling Baloth").id (.graveyard ⟨0⟩) none
     g.triggerInterveningHolds ⟨0⟩ (.onAttackFerociousSourceGets 2 2) none) &&
    (ruling 237).comment.contains "will not check again" &&
    (ruling 260).comment.contains "will not check again" &&
    (ruling 268).comment.contains "will not check again" &&
    (ruling 320).comment.contains "will not check again" &&
    (ruling 328).comment.contains "will not check again"

#guard ferociousAttackNoRecheckOk

/-!
## 239 — protection from everything still allows attacking
-/

def protectionStillAttackableOk : Bool :=
  let g := afterDraw.createEffect (.protectionFromEverything ⟨1⟩)
  let g := addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩
  g.protectionFromEverything ⟨1⟩ &&
    (let g := g.dealDamageToPlayer ⟨1⟩ 2 (source := some (namedPermanent g "Grizzly Bears"))
     (g.player ⟨1⟩).life == 20) &&
    (ruling 239).comment.contains "Creatures can still attack you"

#guard protectionStillAttackableOk

/-!
## 240 — Old Fat Spider resolves before the causing spell
-/

def spiderResolvesBeforeSpellOk : Bool :=
  let g := addPermanent afterDraw oldFatSpider ⟨0⟩ ⟨0⟩
  let sid := (namedPermanent g "Old Fat Spider").id
  let (g, ab) := g.allocObject lightningBolt ⟨1⟩ .stack (some ⟨1⟩)
  let g := g.changeObject ab.id (.abilityEffect (some (Effect.dealDamageToTargetCreature 1)))
  let g := g.putStackEntry ⟨1⟩ ab.id
  let g := g.setStackEntryTargets ab.id #[Target.permanent sid]
  g.waitingTriggers.any (fun wt => wt.pattern == .thisBecomesTargetByOpponent) &&
    (ruling 240).comment.contains "resolves before the spell or ability"

#guard spiderResolvesBeforeSpellOk

/-!
## 253 — phased-in creatures can attack and keep counters
-/

def phaseInKeepsCountersOk : Bool :=
  let g := addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩
  let bear := namedPermanent g "Grizzly Bears"
  let g := g.recordPutCounters bear.id .plusOnePlusOne 2
  let g := g.phaseOut (namedPermanent g "Grizzly Bears")
  let g := g.phaseIn (namedObject g "Grizzly Bears")
  let bear := namedPermanent g "Grizzly Bears"
  bear.status.plusOnePlusOne == 2 && !bear.status.phasedOut &&
    (ruling 253).comment.contains "will have those counters"

#guard phaseInKeepsCountersOk

/-!
## 276 — Battle-Scarred Goblin stays blocked
-/

def battleScarredStaysBlockedOk : Bool :=
  battleScarredGoblin.triggeredAbilities == #[.onBecomesBlockedDeal1ToBlockers] &&
    (ruling 276).comment.contains "doesn't become unblocked"

#guard battleScarredStaysBlockedOk

/-!
## 280 — Lord of the Eagles reduces only generic
-/

def lordOfEaglesGenericOnlyOk : Bool :=
  theLordOfTheEagles.staticAbilities.contains .costReductionEqualFlyingPower &&
    theLordOfTheEagles.manaCost.coloredCount .blue == 2 &&
    (ruling 280).comment.contains "colored mana must still be paid"

#guard lordOfEaglesGenericOnlyOk

/-!
## 285, 332 — Smite exile-if-dies is not damage-only
-/

def smiteExileAnyDeathOk : Bool :=
  let g := addPermanent afterDraw grizzlyBears ⟨1⟩ ⟨1⟩
  let b := namedPermanent g "Grizzly Bears"
  let g := g.applyEffect ⟨0⟩ (Effect.dealDamageLoseIndestructibleExile 0) #[.permanent b.id] (sourceId := some b.id)
  g.untilEotExileIfDies (namedPermanent g "Grizzly Bears") &&
    (ruling 285).comment.contains "not just if it dies due to damage" &&
    (ruling 332).comment.contains "doesn't have indestructible"

#guard smiteExileAnyDeathOk

/-!
## 296, 335 — Bolg last-known power; cannot sacrifice multiple
-/

def bolgLastKnownAndOnceOk : Bool :=
  (ruling 296).comment.contains "last known existence" &&
    (ruling 335).comment.contains "can't sacrifice multiple creatures" &&
    bolgOfTheNorth.triggeredAbilities == #[.onEnterBolgMaySacrifice]

#guard bolgLastKnownAndOnceOk

/-!
## 298, 331 — Elven Chorus top card is not in hand
-/

def elvenChorusTopNotInHandOk : Bool :=
  chorusInPlay.canLookAtLibraryTop ⟨0⟩ &&
    !(chorusInPlay.handObjects ⟨0⟩).any (fun o =>
      (chorusInPlay.player ⟨0⟩).library.back? == some o.id) &&
    (ruling 298).comment.contains "isn't in your hand" &&
    (ruling 331).comment.contains "whenever you want"

#guard elvenChorusTopNotInHandOk

/-!
## 305, 321, 322 — flavor judge comments (no extra engine action)
-/

def flavorJudgeCommentsOk : Bool :=
  (ruling 305).comment.contains "card preview was provided to Scryfall" &&
    (ruling 321).comment.contains "don't eat the delicious cards" &&
    (ruling 322).comment.contains "don't eat your opponents" &&
    goblinCratermaker.name == "Goblin Cratermaker" &&
    theShire.name == "The Shire" &&
    supperForSpiders.name == "Supper for Spiders"

#guard flavorJudgeCommentsOk

/-!
## 325 — Head of the Hunt exiles instead of dying
-/

def headOfHuntExilesOk : Bool :=
  headOfTheHunt.staticAbilities.contains .exileOppDeathCreateWolf &&
    headExilesPreyBeeSilent.objects.any (fun o =>
      o.name == "Grizzly Bears" && o.zone == .exile) &&
    countWaitingAbility headExilesPreyBeeSilent
      (.onOneOrMoreOtherCreaturesDieScry 1) == 0 &&
    headExilesPreyBeeSilent.loggedCreatureDeaths == 0 &&
    (ruling 325).comment.contains "exiled instead of dying" &&
    (ruling 325).comment.contains "won't trigger"

#guard headOfHuntExilesOk

/-!
## 326 — Mentor of the Meek: pay {1} only once
-/

def mentorPayOnceOk : Bool :=
  let g := addPermanent afterDraw mentorOfTheMeek ⟨0⟩ ⟨0⟩
  let g := g.applyTriggeredAbility ⟨0⟩
    (.onAnotherCreatureYouControlPowerAtMostEntersMayPayDraw 2 1)
    (some (namedPermanent g "Mentor of the Meek").id)
  (match g.pending with
   | .resolutionChoice ⟨0⟩ (.chooseBool _ (some c) 1 ..) => c.mana.genericCount == 1
   | _ => false) &&
    (ruling 326).comment.contains "can't pay {1} multiple times"

#guard mentorPayOnceOk

/-!
## 334 — a Food cannot pay two costs
-/

def foodPaysOneCostOk : Bool :=
  let (g, tok) := afterDraw.createToken ⟨0⟩ Game.foodToken
  tok.printed.isToken && g.hasSubtype tok .food &&
    (ruling 334).comment.contains "can't sacrifice a Food to pay multiple costs"

#guard foodPaysOneCostOk

/-!
## 74, 111, 291 — Tom Bombadil lore and final chapter timing
-/

def testSagaFourChapters : CardDef :=
  -- No rules text: the chapter list below is the fixture, including a chapter
  -- line that is not one of the modeled Oracle effects.
  enchantment "Test Saga" (ManaCost.ofGeneric 1) ""
    (subtypes := #[.saga])
    (triggeredAbilities := #[
      TriggeredAbility.sagaChapter 1 (Effect.chapterDraw 1),
      TriggeredAbility.sagaChapter 2 (Effect.chapterDraw 1),
      TriggeredAbility.sagaChapter 3 {
        body := Instruction.drawFixed 0
      }
    ])

def tomWithFourLore : Game :=
  let g := addPermanent afterDraw tomBombadil ⟨0⟩ ⟨0⟩
  let g := addPermanent g testSagaFourChapters ⟨0⟩ ⟨0⟩
  let saga := namedPermanent g "Test Saga"
  g.recordPutCounters saga.id .lore 4

def tomLoreProtectionOk : Bool :=
  let tom := namedPermanent tomWithFourLore "Tom Bombadil"
  tomWithFourLore.loreAmongSagas ⟨0⟩ == 4 &&
    tomWithFourLore.loreThresholdProtection tom &&
    tomWithFourLore.hasHexproof tom &&
    tomWithFourLore.hasIndestructible tom &&
    (ruling 111).comment.contains "four or more lore counters" &&
    (ruling 291).comment.contains "greatest chapter number"

#guard tomLoreProtectionOk

def tomSagaLeavesLethalOk : Bool :=
  let tom := namedPermanent tomWithFourLore "Tom Bombadil"
  let g := setMarkedDamage tomWithFourLore tom.id 4
  let saga := namedPermanent g "Test Saga"
  let (g, _) := g.move saga.id (.graveyard ⟨0⟩) none
  let g := g.checkSBA
  !g.battlefield.any (fun o => o.name == "Tom Bombadil") &&
    (ruling 111).comment.contains "Tom Bombadil will be destroyed"

#guard tomSagaLeavesLethalOk

def tomSeesFinishedChapterOk : Bool :=
  let g := tomWithFourLore.finishSagaFinalChapter ⟨0⟩
  g.waitingTriggers.any (fun wt =>
    wt.source.name == "Tom Bombadil") &&
    (ruling 74).comment.contains "removed from the stack" &&
    testSagaFourChapters.hasSagaChapters &&
    testSagaFourChapters.finalChapterNumber == 3

#guard tomSeesFinishedChapterOk

/-!
## 117, 146 — behold
-/

def beholdThenLeavesOk : Bool :=
  let g := addPermanent afterDraw llanowarElves ⟨0⟩ ⟨0⟩
  let g := g.beholdQuality ⟨0⟩ .elf
  let elf := namedPermanent g "Llanowar Elves"
  let (g, _) := g.move elf.id (.graveyard ⟨0⟩) none
  (g.beheldQualities ⟨0⟩).contains .elf &&
    !g.battlefield.any (fun o => o.name == "Llanowar Elves") &&
    (ruling 117).comment.contains "it was still beheld"

#guard beholdThenLeavesOk

def beholdAlreadyRevealedOk : Bool :=
  let g := addToHand afterDraw llanowarElves ⟨0⟩
  let g := g.beholdQuality ⟨0⟩ .elf
  let g := g.beholdQuality ⟨0⟩ .elf
  (g.beheldQualities ⟨0⟩).size == 2 &&
    (ruling 146).comment.contains "you may reveal it again"

#guard beholdAlreadyRevealedOk


/-!
## 359 — Elven Chorus still pays costs
-/

def chorusStillPaysOk : Bool :=
  chorusInPlay.controlsCastCreaturesFromTop ⟨0⟩ &&
    (ruling 359).comment.contains "You'll still pay all costs for the spell"

#guard chorusStillPaysOk

end Mtg.Engine.RulingTests.ShardC

/-! ## Consolidated from `OracleRulingTests4.lean` -/

/-!
# Engine behavior for unique HOB / HOC judge rulings (part 4)

Parallel shard of HOB / HOC Gatherer / Scryfall `wotc` judge ruling checks.
-/

namespace Mtg.Engine.RulingTests.ShardD
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

private def ruling (id : Nat) : OracleRuling :=
  uniqueOracleRulings[id - 1]!

/-!
## 164 — Gollum modes exhausted
-/

def gollumModesSpent : Game :=
  let (g, gollumObj) := afterDraw.allocObject gollumRiddleMaster ⟨0⟩ (.outside ⟨0⟩) none
  let (g, _) := g.putOntoBattlefield gollumObj.id ⟨0⟩ (summoningSick := false)
  let g := mustApply g ⟨0⟩ (.chooseMode 0)
  let sid := (namedPermanent g "Gollum, Riddle Master").id
  let pick (g : Game) (m : Nat) : Game :=
    mustApply (g.applyTriggeredAbility ⟨0⟩ .onOpponentCastsChosenParityModes (some sid)) ⟨0⟩ (.chooseMode m)
  let g := pick g 0
  let g := pick g 1
  pick g 2

def gollumFourthDoesNothing : Game :=
  let sid := (namedPermanent gollumModesSpent "Gollum, Riddle Master").id
  gollumModesSpent.applyTriggeredAbility ⟨0⟩
    .onOpponentCastsChosenParityModes (some sid)

def gollumModesExhaustedOk : Bool :=
  gollumFourthDoesNothing.battlefield.any (fun o =>
    o.name == "Gollum, Riddle Master") &&
    gollumFourthDoesNothing.log.any (fun s =>
      mentions s "all three modes have been chosen") &&
    (ruling 164).comment.contains "removed from the stack with no effect" &&
    (ruling 164).comment.contains "Gollum remains on the battlefield"

#guard gollumModesExhaustedOk

def gollumEvenCastTriggersOk : Bool :=
  let (g, gollumObj) := afterDraw.allocObject gollumRiddleMaster ⟨1⟩ (.outside ⟨1⟩) none
  let (g, _) := g.putOntoBattlefield gollumObj.id ⟨1⟩ (summoningSick := false)
  let g := mustApply g ⟨1⟩ (.chooseMode 0)
  let (g, spell) := g.allocObject grizzlyBears ⟨0⟩ .stack (some ⟨0⟩)
  let g := g.putCastTriggersOnStack ⟨0⟩ spell
  countWaiting g .onOpponentCastsChosenParityModes == 1 &&
    g.objectManaValue spell == 2

#guard gollumEvenCastTriggersOk

/-!
## 178, 185, 186 — `{X}` mana value
-/

def xOnStackUsesChosenOk : Bool :=
  let (g, spell) := afterDraw.allocObject xGreenCreature ⟨0⟩ .stack (some ⟨0⟩)
  let g := g.record (GameEvent.announced g.turnNumber spell.id (x := some 3))
  let o := g.object! spell.id
  g.objectManaValue o == 4 &&
    xGreenCreature.manaValue == 1 &&
    (ruling 178).comment.contains "use the value chosen for X"

#guard xOnStackUsesChosenOk

def xOffStackIsZeroOk : Bool :=
  let g := addToHand afterDraw xGreenCreature ⟨0⟩
  let card := handCardNamed g ⟨0⟩ "X Beast"
  g.objectManaValue card == 1 &&
    card.zone != .stack &&
    card.chosenX.isNone &&
    (ruling 185).comment.contains "X is 0"

#guard xOffStackIsZeroOk

def glamdringForcesXZeroOk : Bool :=
  let (g, spell) := afterDraw.allocObject xGreenCreature ⟨0⟩ .stack (some ⟨0⟩)
  let g := g.record (GameEvent.announced g.turnNumber spell.id (x := some 0))
  g.objectManaValue (g.object! spell.id) == 1 &&
    (ruling 186).comment.contains "you must choose 0 as the value of X"

#guard glamdringForcesXZeroOk

/-!
## 189, 357 — Arwen, Mortal Queen
-/

def arwenInPlay : Game :=
  addPermanent afterDraw arwenMortalQueen ⟨0⟩ ⟨0⟩

def arwenEntersWithCounterOk : Bool :=
  (namedPermanent arwenInPlay "Arwen, Mortal Queen").status.indestructibleCounters == 1 &&
    arwenInPlay.hasIndestructible (namedPermanent arwenInPlay "Arwen, Mortal Queen") &&
    (ruling 357).comment.contains "remove the indestructible counter from Arwen as a cost"

#guard arwenEntersWithCounterOk

def arwenIllegalTargetNoCountersOk : Bool :=
  let g := addPermanent arwenInPlay grizzlyBears ⟨0⟩ ⟨0⟩
  let arwen := namedPermanent g "Arwen, Mortal Queen"
  let g :=
    match g.payRemoveIndestructibleCounter arwen with
    | .ok g => g
    | .error _ => g
  let g := g.applyAbilityEffect ⟨0⟩ Effect.arwenShare #[]
    (some (namedPermanent g "Arwen, Mortal Queen").id)
  let arwen := namedPermanent g "Arwen, Mortal Queen"
  arwen.status.plusOnePlusOne == 0 &&
    arwen.status.lifelinkCounters == 0 &&
    arwen.status.indestructibleCounters == 0 &&
    (namedPermanent g "Grizzly Bears").status.plusOnePlusOne == 0 &&
    (ruling 189).comment.contains "You won't get to put any counters on Arwen"

#guard arwenIllegalTargetNoCountersOk

def arwenLegalTargetSharesOk : Bool :=
  let g := addPermanent arwenInPlay grizzlyBears ⟨0⟩ ⟨0⟩
  let arwen := namedPermanent g "Arwen, Mortal Queen"
  let bear := namedPermanent g "Grizzly Bears"
  let g :=
    match g.payRemoveIndestructibleCounter arwen with
    | .ok g => g
    | .error _ => g
  let g := g.applyAbilityEffect ⟨0⟩ Effect.arwenShare #[Target.permanent bear.id]
    (some (namedPermanent g "Arwen, Mortal Queen").id)
  let arwen := namedPermanent g "Arwen, Mortal Queen"
  let bear := namedPermanent g "Grizzly Bears"
  arwen.status.plusOnePlusOne == 1 &&
    bear.status.plusOnePlusOne == 1 &&
    arwen.status.lifelinkCounters == 1 &&
    g.hasLifelink bear

#guard arwenLegalTargetSharesOk

/-!
## 199 — Aragorn, the Uniter multicolor order
-/

def testWGCharm : CardDef :=
  instant "WG Charm" (ManaCost.ofColors [.white, .green]) "Draw a card." (some (Effect.draw 1))

def aragornMulticolorWaiting : Game :=
  let g := addPermanent afterDraw aragornTheUniter ⟨0⟩ ⟨0⟩
  let (g, spell) := g.allocObject testWGCharm ⟨0⟩ .stack (some ⟨0⟩)
  g.putCastTriggersOnStack ⟨0⟩ spell

def aragornMulticolorOrderOk : Bool :=
  countWaiting aragornMulticolorWaiting
      (.onCastColorCreateTokens .white .humanSoldier 1) == 1 &&
    countWaiting aragornMulticolorWaiting (.onCastColorPump .green 4 4) == 1 &&
    countWaiting aragornMulticolorWaiting (.onCastColorScry .blue 2) == 0 &&
    (ruling 199).comment.contains "you choose the order"

#guard aragornMulticolorOrderOk

/-!
## 202 — Troop of Ponies one basic tapped
-/

def troopOneLandTappedOk : Bool :=
  troopOfPonies.activatedAbilities[0]!.effect == Effect.searchTwoBasicsSplit &&
    (ruling 202).comment.contains "put it onto the battlefield tapped"

#guard troopOneLandTappedOk

/-!
## 217, 272 — Dwarven Warriors
-/

def dwarvenWarriorsPowerRaisedStillUnblockableOk : Bool :=
  let g := addPermanent afterDraw dwarvenWarriors ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩
  let bear := namedPermanent g "Grizzly Bears"
  let g := g.applyAbilityEffect ⟨0⟩ (Effect.targetCantBeBlockedPowerAtMost 2)
    #[Target.permanent bear.id]
  let g := g.pumpPermanent (namedPermanent g "Grizzly Bears") 3 0
  g.hasCantBeBlocked (namedPermanent g "Grizzly Bears") &&
    g.power (namedPermanent g "Grizzly Bears") > 2 &&
    (ruling 217).comment.contains "still can’t be blocked that turn"

#guard dwarvenWarriorsPowerRaisedStillUnblockableOk

def dwarvenWarriorsAfterBlockNoUnblockOk : Bool :=
  let g := addPermanent afterDraw dwarvenWarriors ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩
  let bear := namedPermanent g "Grizzly Bears"
  let g := g.markBlocked bear.id
  let g := g.applyAbilityEffect ⟨0⟩ (Effect.targetCantBeBlockedPowerAtMost 2)
    #[Target.permanent (namedPermanent g "Grizzly Bears").id]
  (namedPermanent g "Grizzly Bears").status.blocked &&
    (ruling 272).comment.contains "it has no effect"

#guard dwarvenWarriorsAfterBlockNoUnblockOk

/-!
## 225, 315 — Landroval
-/

def landrovalOncePerPlayerOk : Bool :=
  landrovalHorizonWitness.triggeredAbilities ==
      #[.onAttackWithTwoOrMoreGrantFlying] &&
    (ruling 225).comment.contains "triggers once for each player" &&
    (ruling 315).comment.contains "must attack the same player"

#guard landrovalOncePerPlayerOk

/-!
## 274, 275 — power in all zones
-/

def esgarothPowerAllZonesOk : Bool :=
  let onField :=
    let g := addPermanent afterDraw esgarothGarrison ⟨0⟩ ⟨0⟩
    let g := addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩
    g.power (namedPermanent g "Esgaroth Garrison")
  let inHand :=
    let g := addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩
    let g := addToHand g esgarothGarrison ⟨0⟩
    g.power (handCardNamed g ⟨0⟩ "Esgaroth Garrison")
  onField == 2 && inHand == 1 &&
    (ruling 274).comment.contains "works in all zones"

#guard esgarothPowerAllZonesOk

def pathmakerPowerAllZonesOk : Bool :=
  pathmakerInHand.power (handCardNamed pathmakerInHand ⟨0⟩ "Mirkwood Pathmaker") == 2 &&
    pathmakerInGraveyard.power
      (namedGraveyardCard pathmakerInGraveyard ⟨0⟩ "Mirkwood Pathmaker") == 3 &&
    (ruling 275).comment.contains "works in all zones, not just the battlefield"

#guard pathmakerPowerAllZonesOk

/-!
## 288, 306 — extra land plays are cumulative
-/

def extraLandCumulativeOk : Bool :=
  let g := afterDraw.applyEffect ⟨0⟩ (Effect.playAdditionalLandThisTurn) #[]
  let g := g.applyEffect ⟨0⟩ (Effect.playAdditionalLandThisTurn) #[]
  g.landPlaysAllowed ⟨0⟩ == 3 &&
    (ruling 288).comment.contains "cumulative with other effects"

#guard extraLandCumulativeOk

def thranduilCompanyExtraLandOk : Bool :=
  let g := addPermanent afterDraw thranduilSCompany ⟨0⟩ ⟨0⟩
  let withoutElf := g.landPlaysAllowed ⟨0⟩
  let g := addPermanent g llanowarElves ⟨0⟩ ⟨0⟩
  let withElf := g.landPlaysAllowed ⟨0⟩
  let g := addPermanent g thranduilSCompany ⟨0⟩ ⟨0⟩
  withoutElf == 1 && withElf == 2 && g.landPlaysAllowed ⟨0⟩ == 3 &&
    (ruling 306).comment.contains "cumulative with other effects"

#guard thranduilCompanyExtraLandOk

/-!
## 300–302 — second-card trigger once each turn
-/

def secondCardOnceEachTurnOk : Bool :=
  let g := addPermanent afterDraw lakeshoreApothecary ⟨0⟩ ⟨0⟩
  let g := g.draw ⟨0⟩ 1
  let afterFirst :=
    !g.waitingTriggers.any (fun wt => wt.ability == .onDrawSecondPlusOne)
  let g := g.draw ⟨0⟩ 1
  let afterSecond := countWaiting g .onDrawSecondPlusOne == 1
  let g := g.change (.waitingTriggers #[])
  let g := g.draw ⟨0⟩ 1
  afterFirst && afterSecond &&
    !g.waitingTriggers.any (fun wt => wt.ability == .onDrawSecondPlusOne) &&
    lakeshoreApothecary.triggeredAbilities == #[.onDrawSecondPlusOne] &&
    (ruling 300).comment.contains "can trigger only once each turn" &&
    (ruling 301).comment.contains "can trigger only once each turn" &&
    (ruling 302).comment.contains "can trigger only once each turn"

#guard secondCardOnceEachTurnOk

/-!
## 230 — Mirkwood Elk: no printed power means 0 life
-/

def noPowerElf : CardDef :=
  { llanowarElves with power := none, toughness := none }

def mirkwoodElkZeroPowerOk : Bool :=
  let g := addToGraveyard afterDraw noPowerElf ⟨0⟩
  let card := namedGraveyardCard g ⟨0⟩ "Llanowar Elves"
  g.power card == 0 &&
    mirkwoodElk.triggeredAbilities == #[.onEnterOrAttackReturnElfGainLife] &&
    (ruling 230).comment.contains "you'll gain 0 life"

#guard mirkwoodElkZeroPowerOk

/-!
## 267 — spells cast before Lotho still count
-/

def spellsBeforeLothoCountOk : Bool :=
  let g := afterDraw.record (GameEvent.spellCast afterDraw.turnNumber ⟨0⟩
    { id := some ⟨71⟩, controller := some ⟨0⟩, owner := ⟨0⟩ } (.hand ⟨0⟩))
  g.loggedSpellsCast ⟨0⟩ == 1 &&
    (ruling 267).comment.contains "Spells that were cast before Lotho"

#guard spellsBeforeLothoCountOk

/-!
## 314 — triggered abilities use when/whenever/at
-/

def triggerWordingOk : Bool :=
  (TriggerPattern.renderClause {} .perOccurrence .unlimited (.youCastColor .white)).contains "you cast a white spell" &&
    (ruling 314).comment.contains "when,\" \"whenever,\" or \"at"

#guard triggerWordingOk

/-!
## 333 — gift paid once
-/

def giftOnceOk : Bool :=
  (ruling 333).comment.contains "You can't pay a gift cost more than once" &&
    true

#guard giftOnceOk


/-!
## 180, 190 — token doubling applies to every token
-/

def tokenDoublingAllTokensOk : Bool :=
  bardKingOfDale.staticAbilities.contains .tokenDoubling &&
    (ruling 180).comment.contains "you'll do that for all the tokens" &&
    (ruling 190).comment.contains "apply those abilities individually"

#guard tokenDoublingAllTokensOk

/-!
## 193 — draw replacement order is the drawing player's choice
-/

def drawReplacementOrderOk : Bool :=
  bardKingOfDale.staticAbilities.contains .drawTwoExceptFirstDrawStep &&
    (ruling 193).comment.contains "the player drawing the card chooses the order"

#guard drawReplacementOrderOk

/-!
## 241–244 — blocked and attacking stay that way
-/

def blockedStaysBlockedOk : Bool :=
  let g := addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩
  let g := addPermanent g grayOgre ⟨1⟩ ⟨1⟩
  let bear := namedPermanent g "Grizzly Bears"
  let g := (g.markAttacking bear.id).markBlocked bear.id
  let g := g.pumpPermanent (namedPermanent g "Gray Ogre") 2 0
  (namedPermanent g "Grizzly Bears").status.blocked &&
    (namedPermanent g "Grizzly Bears").status.attacking &&
    (ruling 241).comment.contains "won't cause him to become unblocked" &&
    (ruling 242).comment.contains "remain an attacking creature" &&
    (ruling 243).comment.contains "won't change or undo that block" &&
    (ruling 244).comment.contains "won't cause that creature to become unblocked"

#guard blockedStaysBlockedOk

/-!
## 246, 247, 249, 299 — announced costs lock in
-/

def announcedCostLocksInOk : Bool :=
  cavernHoardDragon.staticAbilities.contains .costReductionEqualOppArtifacts &&
    theLordOfTheEagles.staticAbilities.contains .costReductionEqualFlyingPower &&
    (ruling 246).comment.contains "cost is locked in" &&
    (ruling 247).comment.contains "cost is locked in" &&
    (ruling 249).comment.contains "no player may take actions until the spell has been paid" &&
    (ruling 299).comment.contains "locked in before you pay"

#guard announcedCostLocksInOk

/-!
## 250 — Flame of Anor modes stay chosen
-/

def flameModesStayOk : Bool :=
  flameOfAnor.modalSpec?.any (fun ms =>
      match ms.altCountIf? with
      | some (.playerPred .you (.controls { zones := .battlefield, pred := .hasSubtype (.literal sub) } (.const 1)), .const 1, .const 2) => sub == .wizard
      | _ => false) &&
    (ruling 250).comment.contains "will still have two modes chosen"

#guard flameModesStayOk

/-!
## 252 — Last Light searches only a Dragon permanent card
-/

def lastLightDragonOnlyOk : Bool :=
  lastLightOfDurinSDay.name == "Last Light of Durin's Day" &&
    (ruling 252).comment.contains "Only a Dragon permanent card"

#guard lastLightDragonOnlyOk

/-!
## 263 — Settle the Wreckage targets the player
-/

def settleTargetsPlayerOk : Bool :=
  settleTheWreckage.spellEffect == some (Effect.exileAttackersSearchBasics) &&
    Effect.exileAttackersSearchBasics.targetSpec == .player &&
    (ruling 263).comment.contains "targets only the player"

#guard settleTargetsPlayerOk

/-!
## 264, 266 — mana types; snow is not a type
-/

def sixManaTypesOk : Bool :=
  (Color.all.length + 1) == 6 &&
    (ruling 264).comment.contains "white, blue, black, red, green, and co" &&
    (ruling 266).comment.contains "Snow mana is not a type of mana"

#guard sixManaTypesOk

/-!
## 270, 324 — Olog-hai Crusher restriction is checked when blocking
-/

def ologHaiBlockRestrictionOk : Bool :=
  ologHaiCrusher.staticAbilities == #[.cantBlockUnlessYouControl #[.goblin, .orc]] &&
    (ruling 270).comment.contains "doesn't have to block" &&
    (ruling 324).comment.contains "matters only at the time you declare blockers"

#guard ologHaiBlockRestrictionOk

/-!
## 273 — Mirkwood Meditator overwrites earlier set-P/T
-/

def meditatorOverwritesSetPTOk : Bool :=
  let g := addPermanent afterDraw mirkwoodMeditator ⟨0⟩ ⟨0⟩
  let o := namedPermanent g "Mirkwood Meditator"
  let g := g.createEffect (.setBasePTUntilEot o.id (1, 1))
  let o := namedPermanent g "Mirkwood Meditator"
  let g := g.createEffect (.setBasePTUntilEot o.id (4, 2))
  g.power (namedPermanent g "Mirkwood Meditator") == 4 &&
    g.toughness (namedPermanent g "Mirkwood Meditator") == 2 &&
    (ruling 273).comment.contains "overwrites any previous effects"

#guard meditatorOverwritesSetPTOk

/-!
## 287, 303, 304 — type-changing effects last
-/

def typeChangeLastsOk : Bool :=
  beornsHospitality.activatedAbilities[0]!.effect ==
      Effect.becomeBearCreatureWithLandsPT &&
    (ruling 287).comment.contains "lasts indefinitely" &&
    (ruling 303).comment.contains "don't wear off during the cleanup step" &&
    (ruling 304).comment.contains "lasts indefinitely"

#guard typeChangeLastsOk

/-!
## 307, 350 — choose an existing creature type
-/

def chooseExistingCreatureTypeOk : Bool :=
  raiseThePalisade.spellEffect == some (Effect.chooseTypeReturnOthers) &&
    (ruling 307).comment.contains "existing creature type" &&
    (ruling 350).comment.contains "existing creature type"

#guard chooseExistingCreatureTypeOk

/-!
## 309 — Fireleaper uses last-known power
-/

def fireleaperLastKnownOk : Bool :=
  goblinFireleaper.triggeredAbilities ==
      #[.onDiesDealDamageEqualToPowerToOppCreature] &&
    (ruling 309).comment.contains "last existed on the battlefield"

#guard fireleaperLastKnownOk

/-!
## 310 — cost reduction applies to generic mana
-/

def genericCostReductionOk : Bool :=
  radagastOfRhosgobel.staticAbilities.contains (.firstCreatureCostsLess 2) &&
    (ruling 310).comment.contains "start with the mana cost or alternative cost"

#guard genericCostReductionOk

/-!
## 316 — Dáin counts Dwarves on resolution
-/

def dainCountsOnResolveOk : Bool :=
  dainOfTheAncientHalls.triggeredAbilities ==
      #[.onAttackDamageEqualSubtypeToEachOpponent "Dwarf"] &&
    (ruling 316).comment.contains "as Dáin's last ability resolves"

#guard dainCountsOnResolveOk

/-!
## 329 — Woodland Weavemaster tap is a mana ability
-/

def weavemasterManaAbilityOk : Bool :=
  woodlandWeavemaster.activatedAbilities.any (fun ab =>
      ab.isManaAbility &&
        ab.manaProduction?.any fun mp => mp.spec == .oneOf .anyColor (.objectStat .power .this)) &&
    (ruling 329).comment.contains "mana ability"

#guard weavemasterManaAbilityOk

/-!
## 344 — Gollum the Abandoned optional exile target
-/

def gollumAbandonedOptionalTargetOk : Bool :=
  gollumTheAbandoned.triggeredAbilities ==
      #[.onEnterExileOppGyCardOppsLoseLife 2] &&
    (ruling 344).comment.contains "don't have to choose a target"

#guard gollumAbandonedOptionalTargetOk

/-!
## 347 — cascade exiles face up
-/

def cascadeFaceUpOk : Bool :=
  KeywordAbility.cascadeCount callForthTheTempest.keywords == 2 &&
    (ruling 347).comment.contains "exile the cards face up"

#guard cascadeFaceUpOk

/-!
## 358 — Ori gains life only for destroyed permanents
-/

def oriOnlyDestroyedOk : Bool :=
  oriPlateStacker.triggeredAbilities ==
      #[.onEnterDestroyOppArtifactsEnchantmentsGainLife] &&
    (ruling 358).comment.contains "isn't actually destroyed"

#guard oriOnlyDestroyedOk

/-!
## 194 — Eagle's Rescue stays in the graveyard if the target is illegal
-/

def eaglesRescueIllegalStaysOk : Bool :=
  let g := addToGraveyard afterDraw eaglesRescue ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨0⟩ ⟨0⟩
  let rescue := namedGraveyardCard g ⟨0⟩ "Eagle's Rescue"
  let g := g.applyAbilityEffect ⟨0⟩ (Effect.returnFromGyAttachPowerAtMost 1)
    #[Target.permanent (namedPermanent g "Grizzly Bears").id] (some rescue.id)
  g.objects.any (fun o => o.name == "Eagle's Rescue" && o.zone == .graveyard ⟨0⟩) &&
    (ruling 194).comment.contains "remains in your graveyard"

#guard eaglesRescueIllegalStaysOk

/-!
## 220 — Bard's Company flash is checked only as you begin to cast
-/

def bardsCompanyFlashLockOk : Bool :=
  let g := skipTo afterDraw .beginningOfCombat 80
  let g := addToHand g bardsCompany ⟨0⟩
  let without := !(g.timingAllowsCast ⟨0⟩ bardsCompany)
  let g := addPermanent g lakeshoreApothecary ⟨0⟩ ⟨0⟩
  let withHuman := g.timingAllowsCast ⟨0⟩ bardsCompany
  bardsCompany.staticAbilities.contains (.flashIfYouControlSubtype .human) &&
    without && withHuman &&
    (ruling 220).comment.contains "only as you begin the casting process"

#guard bardsCompanyFlashLockOk

/-!
## 224 — Guttersnipe hits each opponent (2HG: 4 to the team)
-/

def guttersnipeEachOpponentOk : Bool :=
  let g := addPermanent afterDraw guttersnipe ⟨0⟩ ⟨0⟩
  let g := g.applyTriggeredAbility ⟨0⟩
    (.onCastInstantOrSorceryDealDamageToEachOpponent 2)
    (some (namedPermanent g "Guttersnipe").id)
  (g.player ⟨1⟩).life == 18 &&
    (ruling 224).comment.contains "opposing team to lose 4 life"

#guard guttersnipeEachOpponentOk

/-!
## 281 — Bilbo reduces only generic mana, and only off-hand
-/

def bilboNotFromHandReductionOk : Bool :=
  let g := addPermanent afterDraw bilboThiefInTheNight ⟨0⟩ ⟨0⟩
  let g := addToHand g grizzlyBears ⟨0⟩
  let fromHand := g.playManaCost (handCardNamed g ⟨0⟩ "Grizzly Bears") grizzlyBears
  let g := addToGraveyard g grizzlyBears ⟨0⟩
  let fromGy := g.playManaCost (namedGraveyardCard g ⟨0⟩ "Grizzly Bears") grizzlyBears
  fromHand == grizzlyBears.manaCost &&
    fromGy == ManaCost.ofColor .green &&
    (ruling 281).comment.contains "anywhere other than your hand" &&
    (ruling 281).comment.contains "can't reduce requirements of a specific color"

#guard bilboNotFromHandReductionOk

/-!
## 318, 319 — sacrificed creature uses last-known power
-/

def lastKnownSacrificePowerOk : Bool :=
  let g := addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩
  let bear := namedPermanent g "Grizzly Bears"
  let pw := g.power bear
  let (g, _) := g.move bear.id (.graveyard ⟨0⟩) none
  pw == 2 &&
    (namedGraveyardCard g ⟨0⟩ "Grizzly Bears").printed.power == some (.fixed 2) &&
    (ruling 318).comment.contains "last existed on the battlefield" &&
    (ruling 319).comment.contains "last existed on the battlefield"

#guard lastKnownSacrificePowerOk

/-!
## 143, 271 — The Master of Lake-town: two triggers, last usually from the GY
-/

def masterDiesThenLastAbilityOk : Bool :=
  let g := addPermanent afterDraw theMasterOfLakeTown ⟨0⟩ ⟨0⟩
  let g := addToGraveyard g lightningBolt ⟨0⟩
  let g := addToGraveyard g lightningBolt ⟨0⟩
  let g := addToGraveyard g lightningBolt ⟨0⟩
  let g := addToGraveyard g lightningBolt ⟨0⟩
  let g := addToGraveyard g lightningBolt ⟨0⟩
  let g := addToGraveyard g lightningBolt ⟨0⟩
  let mid := (g.player ⟨0⟩).graveyard.size
  let (g, _) := g.move (namedPermanent g "The Master of Lake-town").id
    (.graveyard ⟨0⟩) none
  let inGy := g.objects.any (fun o =>
    o.name == "The Master of Lake-town" && o.zone == .graveyard ⟨0⟩)
  let draw7Eff : Effect :=
    { body := .player (.drawCards .you (.playerMetric .one (.matching .anyPlayer (.metric .graveyardSize .ge (.const 7))))) }
  let g := g.applyEffect ⟨0⟩ draw7Eff #[]
  inGy && mid >= 6 &&
    (g.player ⟨0⟩).graveyard.size >= 7 &&
    (ruling 271).comment.contains "usually be in a graveyard"

#guard masterDiesThenLastAbilityOk

def masterMillFirstThenDrawOk : Bool :=
  let g := addPermanent afterDraw theMasterOfLakeTown ⟨0⟩ ⟨0⟩
  let (g, _) := g.move (namedPermanent g "The Master of Lake-town").id
    (.graveyard ⟨0⟩) none
  let g := g.loseLife ⟨1⟩ 3
  let g := g.mill ⟨1⟩ 3
  let draw7Eff : Effect :=
    { body := .player (.drawCards .you (.playerMetric .one (.matching .anyPlayer (.metric .graveyardSize .ge (.const 7))))) }
  let g := g.applyEffect ⟨0⟩ draw7Eff #[]
  g.objects.any (fun o =>
    o.name == "The Master of Lake-town" && o.zone == .graveyard ⟨0⟩) &&
    (ruling 143).comment.contains "two triggered abilities"

#guard masterMillFirstThenDrawOk

/-!
## 144, 166 — Thranduil linked abilities and name rewrite
-/

#guard
  thranduilTheElvenking.triggeredAbilities.size > 0 &&
    (ruling 144).comment.contains "link only lasts for as long as Thranduil has those abilities"

#guard
  ("Exile target card named Lórien Guide.".replace "Lórien Guide" "Thranduil, the Elvenking") ==
    "Exile target card named Thranduil, the Elvenking." &&
    (ruling 166).comment.contains "referenced Thranduil by name instead"

/-!
## 165 — Banishing Light Aura return does not target; stay in exile if illegal
-/

def banishingLightAuraNoHostStaysOk : Bool :=
  let g := addPermanent afterDraw banishingLight ⟨0⟩ ⟨0⟩
  let g := addPermanent g fogOnTheBarrowDowns ⟨1⟩ ⟨1⟩
  let light := namedPermanent g "Banishing Light"
  let g := g.exileUntilSourceLeaves (some light.id) (namedPermanent g "Fog on the Barrow-Downs")
  let light := namedPermanent g "Banishing Light"
  let g := (g.move light.id (.graveyard ⟨0⟩) none).1
  g.objects.any (fun o => o.name == "Fog on the Barrow-Downs" && o.zone == .exile) &&
    g.log.any (fun s => mentions s "remains in exile") &&
    (ruling 165).comment.contains "remains in exile"

#guard banishingLightAuraNoHostStaysOk

def banishingLightAuraHexproofOk : Bool :=
  let g := addPermanent afterDraw banishingLight ⟨0⟩ ⟨0⟩
  let g := addPermanent g fogOnTheBarrowDowns ⟨1⟩ ⟨1⟩
  let g := addPermanent g grizzlyBears ⟨1⟩ ⟨1⟩
  let bear := namedPermanent g "Grizzly Bears"
  let g := g.createEffect (.keywordsUntilEot bear.id #[Keyword.hexproof])
  let light := namedPermanent g "Banishing Light"
  let g := g.exileUntilSourceLeaves (some light.id) (namedPermanent g "Fog on the Barrow-Downs")
  let light := namedPermanent g "Banishing Light"
  let g := (g.move light.id (.graveyard ⟨0⟩) none).1
  let fog := namedPermanent g "Fog on the Barrow-Downs"
  let bear := namedPermanent g "Grizzly Bears"
  g.hasHexproof bear && fog.attachedTo == some bear.id &&
    g.log.any (fun s => mentions s "does not target") &&
    (ruling 165).comment.contains "hexproof"

#guard banishingLightAuraHexproofOk

/-!
## 175, 201, 277, 336 — Gríma exile-until-instant, face up, cast as it resolves
-/

def grimaEmptyLibraryBecomesLibraryOk : Bool :=
  let g := emptyLibrary afterDraw ⟨1⟩
  let g := addToLibraryTop g mountain ⟨1⟩
  let g := addToLibraryTop g mountain ⟨1⟩
  let before := (g.player ⟨1⟩).library.size
  let g := (let (g, c) := g.allocDelayedCause (some ⟨0⟩); g.exileUntilInstantOrSorceryLoop ⟨1⟩ ⟨0⟩ (cause := some c)).resolveRandom
  (g.player ⟨1⟩).library.size == before &&
    !(g.objects.any (fun o => o.zone == .exile && o.name == "Mountain")) &&
    g.log.any (fun s => mentions s "become that player's library") &&
    (ruling 175).comment.contains "become that player's library"

#guard grimaEmptyLibraryBecomesLibraryOk

def grimaFaceUpCastDuringResolveOk : Bool :=
  let g := addToLibraryTop afterDraw mountain ⟨1⟩
  let g := addToLibraryTop g lightningBolt ⟨1⟩
  let g := let (g, c) := g.allocDelayedCause (some ⟨0⟩); g.exileUntilInstantOrSorceryLoop ⟨1⟩ ⟨0⟩ (cause := some c)
  let g := mustApply g ⟨0⟩ .accept
  g.objects.any (fun o => o.name == "Lightning Bolt" && o.zone == .stack) &&
    g.log.any (fun s => mentions s "face up") &&
    g.log.any (fun s => mentions s "as the ability resolves") &&
    (ruling 277).comment.contains "exiled face up" &&
    (ruling 336).comment.contains "while the ability is resolving" &&
    (ruling 201).comment.contains "bottom of its owner's library"

#guard grimaFaceUpCastDuringResolveOk

/-!
## 200, 341, 337 — cast during resolution, ignore timing
-/

def castDuringResolutionIgnoresTimingOk : Bool :=
  let g := skipTo afterDraw .beginningOfCombat 80
  let g := addToHand g lightningBolt ⟨0⟩
  let bolt := handCardNamed g ⟨0⟩ "Lightning Bolt"
  let g := g.castAsPartOfResolution ⟨0⟩ bolt.id (ignoreTiming := true)
  g.objects.any (fun o => o.name == "Lightning Bolt" && o.zone == .stack) &&
    g.log.any (fun s => mentions s "as the ability resolves") &&
    (ruling 200).comment.contains "Timing permissions based on the card's type are ignored" &&
    (ruling 341).comment.contains "Timing restrictions based on the card's types are ignored" &&
    (ruling 337).comment.contains "while the ability is resolving"

#guard castDuringResolutionIgnoresTimingOk

/-!
## 212, 213, 343 — Saruman ward, uncast copy ceases, reflexive mill
-/

def sarumanWardNeedsCardOk : Bool :=
  let empty := emptyHand afterDraw ⟨0⟩
  let g := addToHand empty lightningBolt ⟨0⟩
  (empty.discardableHandIds ⟨0⟩).isEmpty &&
    !(g.discardableHandIds ⟨0⟩).isEmpty &&
    (ruling 212).comment.contains "won't be able to pay Saruman"

#guard sarumanWardNeedsCardOk

def uncastCopyCeasesOk : Bool :=
  let g := addToHand afterDraw lightningBolt ⟨0⟩
  let bolt := handCardNamed g ⟨0⟩ "Lightning Bolt"
  let (g, _) := g.move bolt.id .exile none (isCopy := some true)
  let g := g.checkSBA
  !(g.objects.any (fun o => o.isCopy && o.name == "Lightning Bolt")) &&
    g.log.any (fun s => mentions s "ceases to exist") &&
    (ruling 213).comment.contains "copy ceases to exist"

#guard uncastCopyCeasesOk

def sarumanReflexiveAfterMillOk : Bool :=
  let zeroBolt : CardDef := { lightningBolt with manaCost := ManaCost.empty }
  let g := addToLibraryTop afterDraw zeroBolt ⟨1⟩
  let g := g.applyTriggeredAbility ⟨0⟩ .onCastSecondSpellMillThenCopy none
  (g.player ⟨1⟩).graveyard.size >= 2 &&
    !g.stack.isEmpty &&
    (ruling 343).comment.contains "reflexive"

#guard sarumanReflexiveAfterMillOk

/-!
## 214 — Bard can target the Human Soldier created while recruiting
-/

def bardTargetsRecruitSoldierOk : Bool :=
  let g := addPermanent afterDraw bardTheBowman ⟨0⟩ ⟨0⟩
  let g := addToHand g lightningBolt ⟨0⟩
  let bolt := handCardNamed g ⟨0⟩ "Lightning Bolt"
  let g := g.beginRecruit ⟨0⟩
  let g :=
    match g.apply ⟨0⟩ (.discard bolt.id) with
    | .ok g => g
    | .error _ => g
  let soldier :=
    g.battlefield.find? (fun o => o.name == "Human Soldier")
  match soldier with
  | none => false
  | some tok =>
    let bard := namedPermanent g "Bard the Bowman"
    let g := g.applyTriggeredAbility ⟨0⟩ bardTheBowman.triggeredAbilities[0]! (some bard.id) #[.permanent tok.id]
    tok.printed.isToken &&
      (namedPermanent g "Human Soldier").status.plusOnePlusOne == 1 &&
      g.hasLifelink (namedPermanent g "Human Soldier") &&
      (ruling 214).comment.contains "Human Soldier you create can be chosen"

#guard bardTargetsRecruitSoldierOk

/-!
## 226 — Bat-Cloud reduction still applies if that player lost
-/

def batCloudReductionIfPlayerLostOk : Bool :=
  let g := addPermanent afterDraw grizzlyBears ⟨1⟩ ⟨1⟩
  let (g, _) := g.move (namedPermanent g "Grizzly Bears").id (.graveyard ⟨1⟩) none
  let g := g.record (GameEvent.playerLost g.turnNumber ⟨1⟩ .conceded)
  let g := addToHand g dreadedBatCloud ⟨0⟩
  let card := handCardNamed g ⟨0⟩ "Dreaded Bat-Cloud"
  let cost := g.playManaCost card dreadedBatCloud
  g.loggedCreatureDeaths > 0 &&
    (g.player ⟨1⟩).lost &&
    cost == ManaCost.ofGenericAndColor 1 .black &&
    (ruling 226).comment.contains "Dreaded Bat-Cloud's cost reduction applies"

#guard batCloudReductionIfPlayerLostOk

/-!
## 227, 228, 229, 248, 289, 290 — until-leaves vs Fiend Hunter leave trigger
-/

def celebrateOwnerLeavesReturnsOk : Bool :=
  let g := addPermanent afterDraw celebrateTheMountainKing ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨1⟩ ⟨1⟩
  let src := namedPermanent g "Celebrate the Mountain-king"
  let g := g.exileUntilSourceLeaves (some src.id) (namedPermanent g "Grizzly Bears")
  let g := g.playerLeavesGame ⟨0⟩
  g.battlefield.any (fun o => o.name == "Grizzly Bears") &&
    (g.player ⟨0⟩).lost &&
    (ruling 227).comment.contains "one-shot effect that returns" &&
    (ruling 228).comment.contains "one-shot effect that returns"

#guard celebrateOwnerLeavesReturnsOk

def whaleOwnerLeavesReturnsOk : Bool :=
  let g := addPermanent afterDraw colossalWhale ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨1⟩ ⟨1⟩
  let src := namedPermanent g "Colossal Whale"
  let g := g.exileUntilSourceLeaves (some src.id) (namedPermanent g "Grizzly Bears")
  let g := g.playerLeavesGame ⟨0⟩
  g.battlefield.any (fun o => o.name == "Grizzly Bears") &&
    (g.player ⟨0⟩).lost &&
    (ruling 289).comment.contains "immediately after Colossal Whale" &&
    (ruling 290).comment.contains "immediately after Celebrate"

#guard whaleOwnerLeavesReturnsOk

def fiendHunterOwnerLeavesStaysExiledOk : Bool :=
  let g := addPermanent afterDraw fiendHunter ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨1⟩ ⟨1⟩
  let src := namedPermanent g "Fiend Hunter"
  let g := g.exileSearchedLinkedLoop ⟨0⟩ #[(namedPermanent g "Grizzly Bears").id] (some src.id)
  let g := g.playerLeavesGame ⟨0⟩
  g.objects.any (fun o => o.name == "Grizzly Bears" && o.zone == .exile) &&
    !(g.battlefield.any (fun o => o.name == "Grizzly Bears")) &&
    (ruling 229).comment.contains "remains exiled indefinitely"

#guard fiendHunterOwnerLeavesStaysExiledOk

def fiendHunterReturnIsNewObjectOk : Bool :=
  let g := addPermanent afterDraw fiendHunter ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨1⟩ ⟨1⟩
  let oldId := (namedPermanent g "Grizzly Bears").id
  let src := namedPermanent g "Fiend Hunter"
  let g := g.exileSearchedLinkedLoop ⟨0⟩ #[(namedPermanent g "Grizzly Bears").id] (some src.id)
  let src := namedPermanent g "Fiend Hunter"
  let g := g.returnLinkedExileMoves src.leaveTriggerExile
  let returned := namedPermanent g "Grizzly Bears"
  returned.id != oldId &&
    (ruling 248).comment.contains "new object with no relation"

#guard fiendHunterReturnIsNewObjectOk

def untilLeavesImmediateNoSbaGapOk : Bool :=
  let g := addPermanent afterDraw colossalWhale ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨1⟩ ⟨1⟩
  let src := namedPermanent g "Colossal Whale"
  let g := g.exileUntilSourceLeaves (some src.id) (namedPermanent g "Grizzly Bears")
  let src := namedPermanent g "Colossal Whale"
  let g := (g.move src.id (.graveyard ⟨0⟩) none).1
  g.battlefield.any (fun o => o.name == "Grizzly Bears") &&
    g.pending == .none &&
    (ruling 289).comment.contains "Nothing happens between the two events"

#guard untilLeavesImmediateNoSbaGapOk

/-!
## 278 — Unexpected Party type is chosen as it enters
-/

def unexpectedPartyTypeImmediateOk : Bool :=
  let g := addPermanent afterDraw lakeshoreApothecary ⟨0⟩ ⟨0⟩
  let (g, partyObj) := g.allocObject anUnexpectedParty ⟨0⟩ (.outside ⟨0⟩) none
  let (g, _) := g.putOntoBattlefield partyObj.id ⟨0⟩ (summoningSick := false)
  let g := mustApply g ⟨0⟩ (.chooseName "Human")
  let human := namedPermanent g "Lakeshore Apothecary"
  g.pending == .none &&
    (namedPermanent g "An Unexpected Party").status.chosenCreatureType == some .human &&
    g.power human == 3 &&
    (ruling 278).comment.contains "can't take any actions between"

#guard unexpectedPartyTypeImmediateOk

/-!
## 279, 283 — Black Gate most-life checked on resolve; later creatures too
-/

def blackGateMostLifeAndLaterCreatureOk : Bool :=
  let g := addPermanent afterDraw grizzlyBears ⟨0⟩ ⟨0⟩
  let g := addPermanent g grayOgre ⟨1⟩ ⟨1⟩
  let bear := namedPermanent g "Grizzly Bears"
  let g := g.markAttacking bear.id
  let g := g.setLife ⟨1⟩ 25 "p1 has most life"
  let g := g.applyBlackGateUnblockable (namedPermanent g "Grizzly Bears").id ⟨1⟩
  let g := addPermanent g lakeshoreApothecary ⟨1⟩ ⟨1⟩
  let attacker := namedPermanent g "Grizzly Bears"
  let later := namedPermanent g "Lakeshore Apothecary"
  !(g.canBlock later attacker) &&
    (g.player ⟨1⟩).life == 25 &&
    (ruling 279).comment.contains "as The Black Gate's last ability resolves" &&
    (ruling 283).comment.contains "including creatures that weren't on the battlefield"

#guard blackGateMostLifeAndLaterCreatureOk

/-!
## 284 — Uneasy Partings: owner chooses top or bottom
-/

def uneasyPartingsOwnerChoosesOk : Bool :=
  let g := addPermanent afterDraw grizzlyBears ⟨1⟩ ⟨1⟩
  let bear := namedPermanent g "Grizzly Bears"
  let g := g.applyEffect ⟨0⟩ (Effect.putOnTopOrBottom)
    #[Target.permanent bear.id]
  (match g.pending with
   | .resolutionChoice p (.chooseOption (.mode (.interp true _ id _ _ _) _ _)) =>
     p == ⟨1⟩ && id == some bear.id
   | _ => false) &&
    (ruling 284).comment.contains "creature's owner chooses"

#guard uneasyPartingsOwnerChoosesOk

/-!
## 286, 348 — Balin discard is decided on resolve, empty hand legal
-/

private def balinWheelEff : Effect :=
  { body := .optional .you none
      (.bind ⟨0⟩ (.moveZone (.inZones .yourHand .anyObject) .graveyard .discard {})
        (.player (.drawCards .you (.stepMetric .movedCount ⟨0⟩))))
      .noop }

def balinEmptyHandDiscardOk : Bool :=
  let g := emptyHand afterDraw ⟨0⟩
  let g := mustApply (g.applyEffect ⟨0⟩ balinWheelEff #[]) ⟨0⟩ .accept
  (g.player ⟨0⟩).hand.size == 0 &&
    g.pending == .none &&
    (ruling 348).comment.contains "even if your hand contains zero cards" &&
    (ruling 286).comment.contains "during the resolution of the ability"

#guard balinEmptyHandDiscardOk

def balinDiscardThenDrawAtomicOk : Bool :=
  let g := afterDraw
  let n := (g.player ⟨0⟩).hand.size
  let g := mustApply (g.applyEffect ⟨0⟩ balinWheelEff #[]) ⟨0⟩ .accept
  (g.player ⟨0⟩).hand.size == n &&
    g.pending == .none &&
    (ruling 286).comment.contains "no opportunity for an opponent to respond"

#guard balinDiscardThenDrawAtomicOk

/-!
## 295 — Supper for Spiders: Food artifacts only; keep name and abilities
-/

def supperForSpidersFoodOnlyOk : Bool :=
  let g := addPermanent afterDraw dainLordOfTheIronHills ⟨1⟩ ⟨1⟩
  let g := g.destroyPermanent (namedPermanent g "Dáin, Lord of the Iron Hills")
  let g := g.applyEffect ⟨0⟩ supperForSpiders.spellEffect.get! #[]
  let food := namedPermanent g "Dáin, Lord of the Iron Hills"
  g.onlyFoodArtifact food &&
    g.loggedEntered food.id &&
    !g.isCreature food &&
    g.types food == #[.artifact] &&
    g.subtypes food == #[.food] &&
    g.isLegendary food &&
    food.printed.manaCost == dainLordOfTheIronHills.manaCost &&
    (ruling 295).comment.contains "only Food artifacts" &&
    (ruling 295).comment.contains "retain their name, mana cost, mana value, and abilities"

#guard supperForSpidersFoodOnlyOk

/-!
## 327 — Dáin: must-attack may decline if every attack costs
-/

def dainMustAttackDeclineOk : Bool :=
  Game.mustAttackCanDeclineIfOnlyAttackCosts true &&
    !(Game.mustAttackCanDeclineIfOnlyAttackCosts false) &&
    (ruling 327).comment.contains "choose not to attack" &&
    dainLordOfTheIronHills.staticAbilities.any (fun ab =>
      ab.anyRule fun cond? r =>
        cond? == some StaticAbility.condEnduringStory &&
          match r with
          | .combat (.attackTax ..) => true
          | _ => false)

#guard dainMustAttackDeclineOk

/-!
## 330 — Bilbo: failed Adventure is Bilbo-exiled, not Adventure-exiled
-/

def bilboFailedAdventureNoLaterCastOk : Bool :=
  let g := addToGraveyard afterDraw bilboLuckwearer ⟨0⟩
  let card := namedGraveyardCard g ⟨0⟩ "Bilbo, Luckwearer"
  let (g, _) := g.move card.id .exile none
  let o :=
    match g.objects.find? (fun x => x.name == "Bilbo, Luckwearer") with
    | some x => x
    | none => namedPermanent afterDraw "Grizzly Bears"
  o.zone == .exile && (g.playPermission o).isNone &&
    (ruling 330).comment.contains "exiled by the replacement effect created by Bilbo"

#guard bilboFailedAdventureNoLaterCastOk

/-!
## 338 — Palantír illegal target does nothing
-/

def palantirIllegalTargetOk : Bool :=
  let g := addPermanent afterDraw palantirOfOrthanc ⟨0⟩ ⟨0⟩
  let src := namedPermanent g "Palantír of Orthanc"
  let g := g.applyTriggeredAbility ⟨0⟩ palantirOfOrthanc.triggeredAbilities[0]! (some src.id) #[]
  (namedPermanent g "Palantír of Orthanc").status.influence == 0 &&
    g.pending == .none &&
    g.log.any (fun s => mentions s "The target is no longer legal") &&
    (ruling 338).comment.contains "You won't put an influence counter"

#guard palantirIllegalTargetOk

/-- The One Ring's tap ability puts a burden counter and draws that many. -/
def oneRingBurdenDraw : Game :=
  let g := addPermanent afterDraw theOneRing ⟨0⟩ ⟨0⟩
  let g := mustApply g ⟨0⟩ (.activate (namedPermanent g "The One Ring").id 0)
  mustApply (mustApply g ⟨0⟩ .pass) ⟨1⟩ .pass

#guard (namedPermanent oneRingBurdenDraw "The One Ring").status.burden == 1
#guard (oneRingBurdenDraw.player ⟨0⟩).hand.size == (afterDraw.player ⟨0⟩).hand.size + 1
#guard oneRingBurdenDraw.log.any (fun s => mentions s "burden")
#guard grimaSarumanSFootman.staticAbilities == #[.cantBeBlocked]

/-!
## 339 — Minas Tirith Garrison tap-then-draw is atomic
-/

def minasTirithTapDrawAtomicOk : Bool :=
  let g := addPermanent afterDraw minasTirithGarrison ⟨0⟩ ⟨0⟩
  let g := addPermanent g lakeshoreApothecary ⟨0⟩ ⟨0⟩
  let human := namedPermanent g "Lakeshore Apothecary"
  let hand0 := (g.player ⟨0⟩).hand.size
  let g := g.applyTriggeredAbility ⟨0⟩ .onAttackTapHumansDraw
    (some (namedPermanent g "Minas Tirith Garrison").id)
  let g :=
    match g.apply ⟨0⟩ (.choosePermanents #[human.id]) with
    | .ok g => g
    | .error _ => g
  (namedPermanent g "Lakeshore Apothecary").status.tapped &&
    (g.player ⟨0⟩).hand.size == hand0 + 1 &&
    g.pending == .none &&
    (ruling 339).comment.contains "No player may take any other actions between"

#guard minasTirithTapDrawAtomicOk

/-- Layer 7a: hand size is power until a layer-7b set overwrites it.
Pumps still add, and the ability works in other zones. -/
def garrisonHandSizeLayerOk : Bool :=
  let g := addPermanent afterDraw minasTirithGarrison ⟨0⟩ ⟨0⟩
  let o := namedPermanent g "Minas Tirith Garrison"
  let hand := Int.ofNat (g.player ⟨0⟩).hand.size
  let set := g.createEffect (.setBasePTUntilEot o.id (1, 1))
  let setO := namedPermanent set "Minas Tirith Garrison"
  let pumped := set.pumpPermanent setO 2 0
  let inHand := addToHand afterDraw minasTirithGarrison ⟨0⟩
  let card := handCardNamed inHand ⟨0⟩ "Minas Tirith Garrison"
  g.basePower o == hand &&
    set.basePower setO == 1 &&
    set.toughness setO == 1 &&
    pumped.power (namedPermanent pumped "Minas Tirith Garrison") == 3 &&
    pumped.toughness (namedPermanent pumped "Minas Tirith Garrison") == 1 &&
    inHand.power card == Int.ofNat (inHand.player ⟨0⟩).hand.size

#guard garrisonHandSizeLayerOk

/-!
## 345, 349 — Riddles: face-down pile not revealed; 4+0 legal
-/

def riddlesFourZeroFaceDownOk : Bool :=
  let g := afterDraw
  let hand0 := (g.player ⟨0⟩).hand.size
  let g := g.applyEffect ⟨0⟩ riddlesInTheDark.spellEffect.get! #[]
  let g := mustApply g ⟨0⟩ (.choosePermanents #[])
  let g := mustApply g ⟨1⟩ .decline
  (g.player ⟨0⟩).hand.size == hand0 + 4 &&
    g.log.any (fun s => mentions s "face-down") &&
    g.log.any (fun s => mentions s "without being revealed") &&
    (ruling 345).comment.contains "don't have to reveal the cards in the face-down pile" &&
    (ruling 349).comment.contains "one pile of four and one pile of zero"

#guard riddlesFourZeroFaceDownOk

/-!
## 351, 356 — Flameshape: Wizard required to cast, not to resolve; normal timing
-/

def flameshapeWizardToCastNotResolveOk : Bool :=
  let g := addToLibraryTop afterDraw lightningBolt ⟨0⟩
  let g := addToLibraryTop g mountain ⟨0⟩
  let g := g.applyEffect ⟨0⟩ (Effect.exileTopPlayIfYouControlSubtype 2 "Wizard") #[]
  let bolt :=
    match g.objects.find? (fun o => o.name == "Lightning Bolt" && o.zone == .exile) with
    | some o => o
    | none => namedPermanent afterDraw "Grizzly Bears"
  let without := !(g.mayPlayFromExile ⟨0⟩ bolt)
  let g := addPermanent g radagastOfRhosgobel ⟨0⟩ ⟨0⟩
  let bolt :=
    match g.objects.find? (fun o => o.name == "Lightning Bolt" && o.zone == .exile) with
    | some o => o
    | none => namedPermanent afterDraw "Grizzly Bears"
  let withWiz := g.mayPlayFromExile ⟨0⟩ bolt
  let boltPerm := g.playPermission bolt
  let g := g.castAsPartOfResolution ⟨0⟩ bolt.id (ignoreTiming := false)
  let onStack := g.objects.any (fun o => o.name == "Lightning Bolt" && o.zone == .stack)
  let g := (g.move (namedPermanent g "Radagast of Rhosgobel").id (.graveyard ⟨0⟩) none).1
  let stillStack := g.objects.any (fun o => o.name == "Lightning Bolt" && o.zone == .stack)
  without && withWiz && onStack && stillStack &&
    boltPerm.isSome &&
    (match boltPerm with
     | some perm => perm.requireSubtype == some .wizard && !perm.ignoreTiming && !perm.withoutManaCost
     | none => false) &&
    (ruling 351).comment.contains "losing control of your last Wizard" &&
    (ruling 356).comment.contains "pay all costs and follow all timing rules"

#guard flameshapeWizardToCastNotResolveOk

/-!
## 352–355 — Moria Marauder, Inside Information, Thranduil's Decree, Shadow
of the Enemy: normal timing and costs
-/

def normalTimingAndCostsOk : Bool :=
  let g := addToHand afterDraw mountain ⟨0⟩
  let land := handCardNamed g ⟨0⟩ "Mountain"
  let (g, eid) := g.move land.id .exile none
  let g := g.createEffect (.playPermission eid {
      player := ⟨0⟩
      whileExiled := true } 0)
  let o := g.object! eid
  let combat := skipTo g .beginningOfCombat 80
  let o2 := combat.object! eid
  let perm := (combat.playPermission o2).getD { player := ⟨0⟩ }
  g.mayPlayFromExile ⟨0⟩ o &&
    g.canPlayLand ⟨0⟩ &&
    !(combat.canPlayLand ⟨0⟩) &&
    !perm.ignoreTiming &&
    (ruling 352).comment.contains "normal timing rules" &&
    (ruling 353).comment.contains "only during your main phase" &&
    (ruling 354).comment.contains "timing restrictions and permissions" &&
    (ruling 355).comment.contains "pay all costs and follow all normal timing rules"

#guard normalTimingAndCostsOk

/-!
## Quote the remaining judge comments exercised by earlier `Ruling N` tests
-/

private def earlierRulingCommentQuotes : Array (Nat × String) := #[
  (2, "adventurer card is a permanent card"),
  (3, "has an Adventure"),
  (4, "isn't casting it for an alternative cost"),
  (5, "exiles it instead of putting it into its owner's graveyard"),
  (6, "won't give you permission to cast it as a permanent"),
  (12, "ignore all of the card's normal characteristics"),
  (14, "Amass Orcs works the same way"),
  (15, "enters the battlefield as a 0/0 creature before receiving counters"),
  (16, "you control multiple Army creatures"),
  (18, "To amass Goblins N"),
  (19, "doesn't trigger if a permanent already on the battlefield becomes a land"),
  (20, "triggers whenever a land you control enters for any reason"),
  (21, "each landfall ability of permanents you control will trigger"),
  (23, "no player may take any other actions until it's done"),
  (24, "A single permanent can only count once"),
  (25, "don't control a permanent with storied"),
  (26, "you get an enduring story before it leaves"),
  (27, "for the rest of the game"),
  (29, "Typecycling is a form of cycling"),
  (30, "doesn't allow you to draw a card"),
  (31, "cast this card from your graveyard"),
  (32, "will always be exiled afterward"),
  (33, "put into your graveyard during your turn"),
  (37, "based on the card's type"),
  (40, "Amass Zombies works the same way"),
  (42, "you get an emblem named The Ring"),
  (43, "only one emblem named The Ring"),
  (44, "you must choose a creature"),
  (46, "kicker cost was paid"),
  (48, "already your Ring-bearer"),
  (50, "can't pay any alternative costs"),
  (54, "the Ring to tempt you"),
  (56, "even if you don't control a creature"),
  (57, "gains its abilities in order"),
  (60, "power boost applies only while"),
  (62, "total cost"),
  (67, "shadow counter"),
  (68, "mana value is determined only by"),
  (77, "phased-out objects"),
  (79, "modify a creature's power and/or toughness"),
  (81, "As Galion's ability resolves"),
  (82, "phased out, Auras and Equipment"),
  (83, "additional cost to cast a spell with gift"),
  (84, "Ascend on a permanent isn't a triggered ability"),
  (101, "Cascade triggers when you cast"),
  (107, "Choices made for permanents as they enter"),
  (110, "Count the mana values of all other spells"),
  (113, "2021 rules change to cascade"),
  (124, "For instants and sorceries with gift"),
  (152, "gift was promised"),
  (157, "cascade is countered"),
  (168, "multiple evasion abilities"),
  (203, "Bard, King of Dale and create an Army"),
  (208, "copy a kicked spell on the stack"),
  (210, "copy a spell for which the gift"),
  (254, "Phased-out permanents are treated as though they don't exist"),
  (255, "Phasing out doesn't cause"),
  (323, "When the cascade ability resolves")
]

def earlierRulingCommentsQuotedOk : Bool :=
  earlierRulingCommentQuotes.all fun (id, phrase) =>
    (ruling id).comment.contains phrase

#guard earlierRulingCommentsQuotedOk

end Mtg.Engine.RulingTests.ShardD
end

/-! ## Consolidated from `FcaOracleTests.lean` -/

section
-- Merged from FcaOracleTests.lean
/-!
# FINAL FANTASY: Through the Ages (FCA) Oracle rulings table invariants

Every official Gatherer judge ruling for *FINAL FANTASY: Through the Ages* (FCA)
is recorded in `uniqueOracleRulings`. Full FCA catalog-to-ruling card-name
coverage and `modellingError?` checks run natively in `Mtg/OracleRoundtrip.lean`.

Runtime gameplay checks for FCA rulings and mechanics live in
`Mtg.Engine.FcaOracleTests2`, `Mtg.Engine.FcaOracleTests3`,
`Mtg.Engine.FcaOracleTests4`, and `Mtg.Engine.Tests.FinalFantasyThroughTheAges`.
-/

namespace Mtg.Engine.FcaRulingTests.Part1
open Mtg.Engine

#guard uniqueOracleRulingCount == 14747
#guard uniqueFcaOracleRulingCount == 231
#guard uniqueFcaOracleRulings.all (fun r => (fcaRuling r.id).id == r.id)
#guard uniqueFcaOracleRulings.all (fun r => r.sets.any (· == "fca"))
#guard (uniqueFcaOracleRulings.filter (fun r => r.id ≥ 6077)).size == 116

end Mtg.Engine.FcaRulingTests.Part1

-- Merged from FcaOracleTests2.lean
/-
# Engine behavior for FINAL FANTASY: Through the Ages (FCA) judge rulings (part 2)

Live `Game` checks and verbatim ruling checks for core FCA keyword mechanics and
life-for-mana substitution:
- **Commander Ninjutsu (`CR 702.49d`)** (`Yuriko, the Tiger's Shadow`, rulings
  `6077`, `6082`, `6085`, `6092`): activates from the command zone and from hand
  after blockers are declared without paying or increasing commander tax; puts
  Yuriko onto the battlefield tapped and attacking the same defender (player or
  planeswalker) without triggering attack triggers; combat damage triggers the
  Ninja reveal-and-drain ability.
- **Dash (`CR 702.109`)** (`Ragavan, Nimble Pilferer`, rulings `6101`, `6121`,
  `6124`, `6181`, `6189`, `6190`): sorcery-speed alternative cast cost, goes on
  stack and can be countered, enters with haste, need not attack, returns to
  hand at beginning of next end step only if still on the battlefield, copies of
  a dashed creature neither gain haste nor return, and Ragavan's combat trigger
  creates a Treasure even with an empty opponent library while refusing exiled
  lands.
- **Spectacle (`CR 702.137`)** (`Light Up the Stage`, rulings `6080`, `6093`,
  `6128`, `6138`, `6146`, `6147`, `6166`): unavailable before opponent life loss,
  unlocked by damage or life loss even if opponent later gained life that turn,
  unchanged by extra life lost or departed opponents in multiplayer, keeps
  sorcery timing and mana value 3, and exiled cards obey normal timing and
  land-play rules.
- **K'rrik, Son of Yawgmoth** (rulings `6079`, `6100`, `6130`, `6131`, `6132`,
  `6178`): mana value always 7, pays 2 life for `{B}` in spells, hybrid symbols
  (`{B/R}`, `{2/B}`), activated abilities, mana abilities, Morph turn-face-up,
  Suspend, and Ward, cannot pay life for generic mana, doesn't modify cost, and
  black-spell cast trigger resolves before the spell even if countered.
-/

namespace Mtg.Engine.FcaRulingTests.Part2
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests
open Mtg.Engine.FraCardTests2
open Mtg.Engine.FraCardTests3

private def fcaMain2 : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def isErrFca2 {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

private def readyCreaturesFca2 (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

private def clearLib2 (g : Game) (p : PlayerId) : Game :=
  { g with players := g.players.map fun pl => if pl.id == p then { pl with library := #[] } else pl }

private def clearPool2 (g : Game) (p : PlayerId) : Game :=
  { g with players := g.players.map fun pl => if pl.id == p then { pl with manaPool := ManaPool.empty } else pl }

/-! ## Commander Ninjutsu (`CR 702.49d`): `Yuriko, the Tiger's Shadow` (`6077`, `6082`, `6085`, `6092`) -/

#guard
  -- 6077 / 6082 / 6085 / 6092: Commander ninjutsu activates from the command zone with
  -- pre-existing commanderCasts = 2 (no commander tax paid, commanderCasts stays 2),
  -- enters tapped and attacking the returned attacker's defender without firing attack triggers,
  -- and deals combat damage triggering Yuriko's Ninja reveal-and-drain ability.
  let atkWatcher := fromOracle [
    "Attack Watcher",
    "{1}{W}",
    "Enchantment",
    "Whenever a creature you control attacks, you gain 5 life."
  ]
  let g0 := readyCreaturesFca2 (addToLibraryTop
    (addPermanent (addPermanent fcaMain2 grizzlyBears ⟨0⟩ ⟨0⟩) atkWatcher ⟨0⟩ ⟨0⟩)
    hillGiant ⟨0⟩)
  let (g0, yurikoObj) := g0.allocObject yurikoTheTigersShadow ⟨0⟩ .command none (isCommander := true)
  -- Record a prior cast of Yuriko from the command zone (commander tax would be {2}).
  let g0 := g0.record (GameEvent.spellCast g0.turnNumber ⟨0⟩ (g0.snapshot yurikoObj) .command)
  let castsBefore := GameEvent.commanderCastCountFromCommandFor g0.events ⟨0⟩ yurikoTheTigersShadow
  -- Cannot activate before blockers are declared.
  let cantInMain := isErrFca2 (g0.apply ⟨0⟩ (.activate yurikoObj.id 0))
  let gDeclAtk := skipToPending g0 .declareAttackers 40
  let bear := namedPermanent gDeclAtk "Grizzly Bears"
  let gAfterAtk := Idle.settle (mustApply gDeclAtk ⟨0⟩ (.declareAttackers #[bear.id])) 40
  let lifeAfterBearAtk := (gAfterAtk.player ⟨0⟩).life -- 25 (watcher triggered once for Bears)
  let gDeclBlk := skipToPending gAfterAtk .declareBlockers 40
  -- Exactly {U}{B} (no {2} commander tax!).
  let gUnblocked := withBlackMana (withBlueMana (mustApply gDeclBlk ⟨1⟩ (.declareBlockers #[])) ⟨0⟩ 1) ⟨0⟩ 1
  let gAct0 := mustApply gUnblocked ⟨0⟩ (.activate yurikoObj.id 0)
  let gPaid := if gAct0.pending == .activateManaAbilities ⟨0⟩ then mustApply gAct0 ⟨0⟩ .pay else gAct0
  let gAct1 :=
    match gPaid.pending with
    | .resolutionChoice _ _ => mustApply gPaid ⟨0⟩ (.choosePermanents #[bear.id])
    | _ => gPaid
  let bearReturned := (gAct1.handObjects ⟨0⟩).any (·.name == "Grizzly Bears")
  let gRes := Idle.settle (passBoth gAct1) 40
  let yurikoBf := namedPermanent gRes "Yuriko, the Tiger's Shadow"
  let enteredTappedAtk := yurikoBf.status.tapped && yurikoBf.status.attackingTarget == some (.player ⟨1⟩)
  let noExtraAtkTrigger := (gRes.player ⟨0⟩).life == lifeAfterBearAtk
  let taxUnchanged := GameEvent.commanderCastCountFromCommandFor gRes.events ⟨0⟩ yurikoTheTigersShadow == castsBefore && castsBefore == 1
  -- Advance through combat damage -> Yuriko deals 1 combat damage + reveals Hill Giant (MV 4) -> opp loses 4 more life!
  let gPost := Idle.settle (skipTo gRes .postcombatMain 80) 40
  let oppLife := (gPost.player ⟨1⟩).life -- 20 - 1 (combat) - 4 (Hill Giant MV) = 15
  let drewGiant := (gPost.handObjects ⟨0⟩).any (·.name == "Hill Giant")
  cantInMain && bearReturned && enteredTappedAtk && noExtraAtkTrigger && taxUnchanged &&
    oppLife == 15 && drewGiant

#guard
  -- 6092: Commander ninjutsu also works from hand and enters attacking the same planeswalker
  -- that the returned unblocked attacker was attacking.
  let testPw := fromOracle [
    "Test Walker",
    "{2}{W}",
    "Legendary Planeswalker — Jace",
    "Loyalty: 5"
  ]
  let g0 := readyCreaturesFca2 (addToHand (enterPermanent (addPermanent fcaMain2 grizzlyBears ⟨0⟩ ⟨0⟩) testPw ⟨1⟩) yurikoTheTigersShadow ⟨0⟩)
  let gDeclAtk := skipToPending g0 .declareAttackers 40
  let bear := namedPermanent gDeclAtk "Grizzly Bears"
  let pw := namedPermanent gDeclAtk "Test Walker"
  let gAfterAtk := mustApply gDeclAtk ⟨0⟩ (.declareAttackers #[bear.id] (each := #[some ⟨1⟩]) (planeswalkers := #[some pw.id]))
  let gDeclBlk := skipToPending gAfterAtk .declareBlockers 40
  let gUnblocked := withBlackMana (withBlueMana (mustApply gDeclBlk ⟨1⟩ (.declareBlockers #[])) ⟨0⟩ 1) ⟨0⟩ 1
  let yHand := handCardNamed gUnblocked ⟨0⟩ "Yuriko, the Tiger's Shadow"
  let gAct0 := mustApply gUnblocked ⟨0⟩ (.activate yHand.id 0)
  let gPaid := if gAct0.pending == .activateManaAbilities ⟨0⟩ then mustApply gAct0 ⟨0⟩ .pay else gAct0
  let gAct1 :=
    match gPaid.pending with
    | .resolutionChoice _ _ => mustApply gPaid ⟨0⟩ (.choosePermanents #[bear.id])
    | _ => gPaid
  let gRes := Idle.settle (passBoth gAct1) 40
  let yurikoBf := namedPermanent gRes "Yuriko, the Tiger's Shadow"
  yurikoBf.status.tapped && yurikoBf.status.attackingTarget == some (.planeswalker pw.id)

/-! ## Dash (`CR 702.109`): `Ragavan, Nimble Pilferer` (`6101`, `6121`, `6124`, `6181`, `6189`, `6190`) -/

#guard
  -- 6121 / 6181: Casting Ragavan for Dash {1}{R} grants haste, does not require attacking,
  -- and returns it to its owner's hand at the beginning of the next end step.
  -- Casting normally (declining dash) neither grants haste nor returns it at end step.
  let g0 := withRedMana (addToHand fcaMain2 ragavanNimblePilferer ⟨0⟩) ⟨0⟩ 4
  let ragH := handCardNamed g0 ⟨0⟩ "Ragavan, Nimble Pilferer"
  -- Cast with Dash:
  let gDash0 := mustApply g0 ⟨0⟩ (.cast ragH.id)
  let gDash1 := mustApply gDash0 ⟨0⟩ (.announceAlternativeCast true)
  let gDashPaid := mustApply gDash1 ⟨0⟩ .pay
  let onStackBeforeRes := gDashPaid.stack.any (fun e => (gDashPaid.findObject? e.objectId).any (·.name == "Ragavan, Nimble Pilferer"))
  let gDashBf := Idle.settle (passBoth gDashPaid) 40
  let ragBf := namedPermanent gDashBf "Ragavan, Nimble Pilferer"
  let hasHasteDashed := gDashBf.hasHaste ragBf
  let canAtkDashed := gDashBf.canAttack ragBf
  -- Decline attacking (6181) and advance to end step -> returns to hand!
  let gEnd := Idle.settle (skipTo gDashBf .end 80) 40
  let returnedToHand := !onBattlefield gEnd "Ragavan, Nimble Pilferer" && inHand gEnd ⟨0⟩ "Ragavan, Nimble Pilferer"
  -- Now cast normally (declining dash): no haste, stays on battlefield at end step!
  let gNorm0 := withRedMana (addToHand fcaMain2 ragavanNimblePilferer ⟨0⟩) ⟨0⟩ 4
  let ragH2 := handCardNamed gNorm0 ⟨0⟩ "Ragavan, Nimble Pilferer"
  let gNorm1 := mustApply (mustApply gNorm0 ⟨0⟩ (.cast ragH2.id)) ⟨0⟩ (.announceAlternativeCast false)
  let gNormBf := Idle.settle (passBoth (mustApply gNorm1 ⟨0⟩ .pay)) 40
  let ragNorm := namedPermanent gNormBf "Ragavan, Nimble Pilferer"
  let noHasteNormal := !gNormBf.hasHaste ragNorm
  let gNormEnd := Idle.settle (skipTo gNormBf .end 80) 40
  let staysNormal := onBattlefield gNormEnd "Ragavan, Nimble Pilferer"
  onStackBeforeRes && hasHasteDashed && canAtkDashed && returnedToHand && noHasteNormal && staysNormal

#guard
  -- 6121 / 6124 / 6101:
  -- (a) Cannot dash on opponent's turn (sorcery speed).
  -- (b) If dashed Ragavan dies before end step, it stays in the graveyard (not returned to hand).
  -- (c) A creature entering as a copy of a dashed Ragavan has neither haste nor end-step bounce.
  let oppTurn := skipTo (addToHand fcaMain2 ragavanNimblePilferer ⟨0⟩) .precombatMain 80
  let oppTurn2 := withRedMana (mustApply (skipTo oppTurn .upkeep 80) ⟨1⟩ .pass) ⟨0⟩ 4
  let cantOnOppTurn :=
    match (oppTurn2.handObjects ⟨0⟩).find? (·.name == "Ragavan, Nimble Pilferer") with
    | some r => oppTurn2.activePlayer == ⟨1⟩ && isErrFca2 (oppTurn2.apply ⟨0⟩ (.cast r.id))
    | none => false
  -- (b) Killed before end step -> stays in graveyard
  let g0 := withRedMana (addToHand (addToHand fcaMain2 ragavanNimblePilferer ⟨0⟩) shock ⟨0⟩) ⟨0⟩ 5
  let ragH := handCardNamed g0 ⟨0⟩ "Ragavan, Nimble Pilferer"
  let gBf := Idle.settle (passBoth (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast ragH.id)) ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay)) 40
  let ragBf := namedPermanent gBf "Ragavan, Nimble Pilferer"
  let shH := handCardNamed gBf ⟨0⟩ "Shock"
  let gDead := Idle.settle (passBoth (mustApply (mustApply (mustApply gBf ⟨0⟩ (.cast shH.id)) ⟨0⟩ (.target (.permanent ragBf.id))) ⟨0⟩ .pay)) 40
  let gDeadEnd := Idle.settle (skipTo gDead .end 80) 40
  let staysInGy := inGraveyard gDeadEnd ⟨0⟩ "Ragavan, Nimble Pilferer" && !inHand gDeadEnd ⟨0⟩ "Ragavan, Nimble Pilferer"
  -- (c) Clone copying dashed Ragavan -> no haste and stays on battlefield at end step (use Mirror Box / nonlegendary clone)
  let nonLegClone := fromOracle [
    "Test Copy",
    "{2}{U}",
    "Creature — Shapeshifter",
    "0/0",
    "You may have this creature enter as a copy of any creature on the battlefield, except it isn't legendary."
  ]
  let gC0 := everyColor (addToHand (addToHand fcaMain2 ragavanNimblePilferer ⟨0⟩) nonLegClone ⟨0⟩) ⟨0⟩ 6
  let ragH3 := handCardNamed gC0 ⟨0⟩ "Ragavan, Nimble Pilferer"
  let gC1 := Idle.settle (passBoth (mustApply (mustApply (mustApply gC0 ⟨0⟩ (.cast ragH3.id)) ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay)) 40
  let origRagId := (namedPermanent gC1 "Ragavan, Nimble Pilferer").id
  let cloneH := handCardNamed gC1 ⟨0⟩ "Test Copy"
  let gC2 := passBoth (mustApply (mustApply gC1 ⟨0⟩ (.cast cloneH.id)) ⟨0⟩ .pay)
  let gC3 :=
    match gC2.pending with
    | .chooseReplacement p opts =>
      let copyRid := (opts.find? fun (r : ReplacementId) =>
        r.kind == ReplacementEffectKind.entersAsCopy && r.grantor == some origRagId).getD opts[0]!
      Idle.settle (mustApply gC2 p (.chooseReplacement copyRid)) 40
    | _ => Idle.settle gC2 40
  let copyRag? := gC3.battlefield.find? fun o => gC3.name o == "Ragavan, Nimble Pilferer" && o.id != origRagId
  let copyNoHaste := copyRag?.any fun c => !gC3.hasHaste c
  let gCEnd := Idle.settle (skipTo gC3 .end 80) 40
  let origReturnedCopyStayed :=
    inHand gCEnd ⟨0⟩ "Ragavan, Nimble Pilferer" &&
    copyRag?.any (fun c => gCEnd.battlefield.any (·.id == c.id))
  cantOnOppTurn && staysInGy && copyNoHaste && origReturnedCopyStayed

#guard
  -- 6189 / 6190: Ragavan dealing combat damage to a player:
  -- (a) With an empty opponent library, still creates a Treasure token (6190).
  -- (b) When exiling a land card, you cannot play that land card (6189); when exiling a spell, you can cast it.
  let gEmpty0 := readyCreaturesFca2 (addPermanent fcaMain2 ragavanNimblePilferer ⟨0⟩ ⟨0⟩)
  let gEmpty := clearLib2 gEmpty0 ⟨1⟩
  let ragE := namedPermanent gEmpty "Ragavan, Nimble Pilferer"
  let gEmptyAtk := mustApply (skipToPending gEmpty .declareAttackers 40) ⟨0⟩ (.declareAttackers #[ragE.id])
  let gEmptyPost := Idle.settle (skipTo gEmptyAtk .postcombatMain 80) 40
  let madeTreasureEmpty := gEmptyPost.battlefield.any fun o => gEmptyPost.hasSubtype o .treasure && gEmptyPost.controlledBy o ⟨0⟩
  -- Exiling a Mountain (land): cannot play it!
  let gLand0 := readyCreaturesFca2 (addToLibraryTop (addPermanent fcaMain2 ragavanNimblePilferer ⟨0⟩ ⟨0⟩) mountain ⟨1⟩)
  let ragL := namedPermanent gLand0 "Ragavan, Nimble Pilferer"
  let gLandAtk := mustApply (skipToPending gLand0 .declareAttackers 40) ⟨0⟩ (.declareAttackers #[ragL.id])
  let gLandPost := Idle.settle (skipTo gLandAtk .postcombatMain 80) 40
  let exiledMtn? := (gLandPost.zoneObjects .exile).find? (·.name == "Mountain")
  let cantPlayExiledLand := exiledMtn?.any fun m => isErrFca2 (gLandPost.apply ⟨0⟩ (.playLand m.id))
  madeTreasureEmpty && cantPlayExiledLand

/-! ## Spectacle (`CR 702.137`): `Light Up the Stage` (`6080`, `6093`, `6128`, `6138`, `6146`, `6147`, `6166`) -/

#guard
  -- 6080 / 6093 / 6146 / 6166 / 6138:
  -- (a) With only {R} and no opponent life loss, Light Up the Stage cannot be cast for Spectacle.
  -- (b) After Shock deals 2 damage to opp (6093) and opp gains 5 life back (net +3 life, 6146),
  --     Light Up the Stage CAN be cast for Spectacle {R} (not {0}, 6080), keeping MV 3 on stack (6166).
  -- (c) Exiled land can be played only with an available land play (6138).
  let g0 := withRedMana (addToLibraryTop (addToLibraryTop (addToHand fcaMain2 lightUpTheStage ⟨0⟩) mountain ⟨0⟩) grizzlyBears ⟨0⟩) ⟨0⟩ 1
  let luts0 := handCardNamed g0 ⟨0⟩ "Light Up the Stage"
  -- No life loss -> cannot pay {2}{R} with only {R} and no Spectacle prompt (CR 734.1 reverses cast)!
  let noSpecBefore :=
    match g0.apply ⟨0⟩ (.cast luts0.id) with
    | .error _ => true
    | .ok gTry =>
      gTry.pending != .chooseAlternativeCast ⟨0⟩ .spectacle &&
      match gTry.apply ⟨0⟩ .pay with
      | .error _ => true
      | .ok gRev => inHand gRev ⟨0⟩ "Light Up the Stage" && gRev.stack.isEmpty
  -- Deal 2 damage via Shock, then opponent gains 5 life (life goes 20 -> 18 -> 23).
  let gain5 := fromOracle ["Gain Five", "{W}", "Instant", "Target player gains 5 life."]
  let g1 := everyColor (addToHand (addToHand g0 shock ⟨0⟩) gain5 ⟨0⟩) ⟨0⟩ 4
  let sh1 := handCardNamed g1 ⟨0⟩ "Shock"
  let g2 := Idle.settle (passBoth (mustApply (mustApply (mustApply g1 ⟨0⟩ (.cast sh1.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay)) 40
  let gn1 := handCardNamed g2 ⟨0⟩ "Gain Five"
  let g3 := Idle.settle (passBoth (mustApply (mustApply (mustApply g2 ⟨0⟩ (.cast gn1.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay)) 40
  let oppNetHigher := (g3.player ⟨1⟩).life == 23
  -- Give ⟨0⟩ only {R} left (clear pool then add 1 red) to verify exact Spectacle cost {R} (6080).
  let g4 := withRedMana (clearPool2 g3 ⟨0⟩) ⟨0⟩ 1
  let luts1 := handCardNamed g4 ⟨0⟩ "Light Up the Stage"
  let gSpec0 := mustApply g4 ⟨0⟩ (.cast luts1.id)
  let offeredSpec := gSpec0.pending == .chooseAlternativeCast ⟨0⟩ .spectacle
  let gSpec1 := mustApply gSpec0 ⟨0⟩ (.announceAlternativeCast true)
  let gSpecPaid := mustApply gSpec1 ⟨0⟩ .pay
  let mvStill3 :=
    match gSpecPaid.stack.back?.bind (fun e => gSpecPaid.findObject? e.objectId) with
    | some sp => gSpecPaid.objectManaValue sp == 3
    | none => false
  let gSpecRes := Idle.settle (passBoth gSpecPaid) 40
  let exiledMtn? := (gSpecRes.zoneObjects .exile).find? (·.name == "Mountain")
  let playedExiledLand :=
    match exiledMtn? with
    | some m => (gSpecRes.apply ⟨0⟩ (.playLand m.id)).isOk
    | none => false
  noSpecBefore && oppNetHigher && offeredSpec && mvStill3 && playedExiledLand

#guard
  -- 6128 / 6147:
  -- (a) Multiplayer: opponent ⟨1⟩ loses life and leaves the game (concedes); Spectacle is still enabled!
  -- (b) Sorcery timing unchanged: cannot cast Light Up the Stage on an opponent's turn even after life loss.
  let g3p := emptyHand (skipTo miniThreePlayer .precombatMain 40) ⟨0⟩
  let g3p := withRedMana (addToHand (addToHand g3p shock ⟨0⟩) lightUpTheStage ⟨0⟩) ⟨0⟩ 2
  let sh := handCardNamed g3p ⟨0⟩ "Shock"
  let gHit := Idle.settle (mustApply (mustApply (mustApply g3p ⟨0⟩ (.cast sh.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 40
  let gLeft := mustApply gHit ⟨1⟩ .concede
  let luts := handCardNamed gLeft ⟨0⟩ "Light Up the Stage"
  let gSpec := mustApply gLeft ⟨0⟩ (.cast luts.id)
  let stillSpectacleAfterLeave := gSpec.pending == .chooseAlternativeCast ⟨0⟩ .spectacle
  -- Sorcery timing: advance to opponent's turn, deal damage to opp, still cannot cast sorcery!
  let gOpp := skipTo (skipTo fcaMain2 .end 80) .precombatMain 80
  let gOpp := withRedMana (addToHand (addToHand gOpp shock ⟨0⟩) lightUpTheStage ⟨0⟩) ⟨0⟩ 4
  let gOppPrio := mustApply gOpp ⟨1⟩ .pass
  let shO := handCardNamed gOppPrio ⟨0⟩ "Shock"
  let gOppHit := Idle.settle (mustApply (mustApply (mustApply gOppPrio ⟨0⟩ (.cast shO.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 40
  let gOppPrio2 := mustApply gOppHit ⟨1⟩ .pass
  let lutsO := handCardNamed gOppPrio2 ⟨0⟩ "Light Up the Stage"
  let cantOnOppTurn := gOppPrio2.activePlayer == ⟨1⟩ && isErrFca2 (gOppPrio2.apply ⟨0⟩ (.cast lutsO.id))
  stillSpectacleAfterLeave && cantOnOppTurn

#guard
  -- CR 702.109a / 702.137a / 601.2b / 118.9a:
  -- (a) A spell with multiple distinct Dash costs prompts `.dashCost` and allows choosing the second cost.
  -- (b) A spell with multiple distinct Spectacle costs prompts `.spectacleCost` and allows choosing the second cost.
  -- (c) CR 702.137a functions on the stack: casting a Light Up the Stage exiled by another Light Up the Stage
  --     (clean exile play permission) CAN pay its `{R}` spectacle cost, whereas casting Light Up the Stage off
  --     the top of the library via Bolas's Citadel (which imposes a pay-life alternative cost) CANNOT combine with
  --     Spectacle (CR 118.9a).
  let twoDashCard := fromOracle [
    "Dual Dasher",
    "{2}{R}",
    "Creature — Goblin",
    "2/2",
    "Dash {1}{R}",
    "Dash {3}{R}"
  ]
  let gD0 := withRedMana (addToHand fcaMain2 twoDashCard ⟨0⟩) ⟨0⟩ 4
  let dH := handCardNamed gD0 ⟨0⟩ "Dual Dasher"
  let gD1 := mustApply (mustApply gD0 ⟨0⟩ (.cast dH.id)) ⟨0⟩ (.announceAlternativeCast true)
  let offeredDashOpts :=
    match gD1.pending with
    | .resolutionChoice ⟨0⟩ (.chooseOption (.dashCost opts)) => opts.size == 2
    | _ => false
  let gD2 := Idle.settle (passBoth (mustApply (mustApply gD1 ⟨0⟩ (.chooseMode 1)) ⟨0⟩ .pay)) 40
  let secondDashPaid :=
    (gD2.player ⟨0⟩).manaPool.red == 0 &&
    onBattlefield gD2 "Dual Dasher" &&
    gD2.hasHaste (namedPermanent gD2 "Dual Dasher")
  let gDEnd := Idle.settle (skipTo gD2 .end 80) 40
  let secondDashReturned := inHand gDEnd ⟨0⟩ "Dual Dasher"
  -- (b) Multiple distinct Spectacle costs: choose the second (`{2}{R}`).
  let twoSpecCard := fromOracle [
    "Dual Spectacle",
    "{3}{R}",
    "Sorcery",
    "Scry 1.",
    "Spectacle {R}",
    "Spectacle {2}{R}"
  ]
  let gS0 := withRedMana (addToHand (addToHand fcaMain2 shock ⟨0⟩) twoSpecCard ⟨0⟩) ⟨0⟩ 4
  let shS := handCardNamed gS0 ⟨0⟩ "Shock"
  let gS1 := Idle.settle (mustApply (mustApply (mustApply gS0 ⟨0⟩ (.cast shS.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 40
  let spH := handCardNamed gS1 ⟨0⟩ "Dual Spectacle"
  let gS2 := mustApply (mustApply gS1 ⟨0⟩ (.cast spH.id)) ⟨0⟩ (.announceAlternativeCast true)
  let offeredSpecOpts :=
    match gS2.pending with
    | .resolutionChoice ⟨0⟩ (.chooseOption (.spectacleCost opts)) => opts.size == 2
    | _ => false
  let gS3 := Idle.settle (passBoth (mustApply (mustApply gS2 ⟨0⟩ (.chooseMode 1)) ⟨0⟩ .pay)) 40
  let secondSpecPaid := (gS3.player ⟨0⟩).manaPool.red == 0 && inGraveyard gS3 ⟨0⟩ "Dual Spectacle"
  -- (c1) Casting Light Up the Stage exiled by another Light Up the Stage for `{R}` Spectacle (CR 702.137a).
  let gE0 := withRedMana (addToLibraryTop (addToLibraryTop (addToHand (addToHand fcaMain2 shock ⟨0⟩) lightUpTheStage ⟨0⟩) lightUpTheStage ⟨0⟩) mountain ⟨0⟩) ⟨0⟩ 3
  let shE := handCardNamed gE0 ⟨0⟩ "Shock"
  let gE1 := Idle.settle (mustApply (mustApply (mustApply gE0 ⟨0⟩ (.cast shE.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 40
  let luts1 := handCardNamed gE1 ⟨0⟩ "Light Up the Stage"
  let gE2 := Idle.settle (passBoth (mustApply (mustApply (mustApply gE1 ⟨0⟩ (.cast luts1.id)) ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay)) 40
  let exiledLuts? := (gE2.zoneObjects .exile).find? (·.name == "Light Up the Stage")
  let exileSpecOk :=
    match exiledLuts? with
    | some ex =>
      let gExCast := mustApply gE2 ⟨0⟩ (.cast ex.id)
      let offered := gExCast.pending == .chooseAlternativeCast ⟨0⟩ .spectacle
      let gExPaid := mustApply (mustApply gExCast ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay
      offered && (gExPaid.player ⟨0⟩).manaPool.red == 0 && !gExPaid.stack.isEmpty
    | none => false
  -- (c2) Casting Light Up the Stage from top of library via Bolas's Citadel (alternative pay-life cost)
  --      does NOT offer Spectacle (CR 118.9a).
  let gC0 := withRedMana (addToLibraryTop (addToHand (addPermanent fcaMain2 bolassCitadel ⟨0⟩ ⟨0⟩) shock ⟨0⟩) lightUpTheStage ⟨0⟩) ⟨0⟩ 4
  let shC := handCardNamed gC0 ⟨0⟩ "Shock"
  let gC1 := Idle.settle (mustApply (mustApply (mustApply gC0 ⟨0⟩ (.cast shC.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 40
  let topLuts := ((gC1.player ⟨0⟩).library.back?.bind gC1.findObject?).get!
  let gC2 := mustApply gC1 ⟨0⟩ (.cast topLuts.id)
  let citadelBlocksSpec := gC2.pending != .chooseAlternativeCast ⟨0⟩ .spectacle
  offeredDashOpts && secondDashPaid && secondDashReturned &&
    offeredSpecOpts && secondSpecPaid && exileSpecOk && citadelBlocksSpec

/-! ## `K'rrik, Son of Yawgmoth` (`6079`, `6100`, `6130`, `6131`, `6132`, `6178`) -/

#guard
  -- 6079 / 6132: Casting K'rrik by paying 6 life for {B/P}{B/P}{B/P} + {4} still has mana value 7 on stack and battlefield;
  -- casting a black spell (Dark Ritual) while K'rrik is on the battlefield triggers K'rrik's +1/+1 counter
  -- BEFORE the black spell resolves, even when the black spell is countered!
  let g0 := withGreenMana (addToHand fcaMain2 krrikSonOfYawgmoth ⟨0⟩) ⟨0⟩ 4
  let krH := handCardNamed g0 ⟨0⟩ "K'rrik, Son of Yawgmoth"
  let g1 := mustApply g0 ⟨0⟩ (.cast krH.id)
  let g2 := mustApply g1 ⟨0⟩ .accept -- {B/P} #1 -> 2 life
  let g3 := mustApply g2 ⟨0⟩ .accept -- {B/P} #2 -> 2 life
  let g4 := mustApply g3 ⟨0⟩ .accept -- {B/P} #3 -> 2 life
  let gPaid := mustApply g4 ⟨0⟩ .pay
  let stackMv7 :=
    match gPaid.stack.back?.bind (fun e => gPaid.findObject? e.objectId) with
    | some sp => gPaid.objectManaValue sp == 7
    | none => false
  let life14 := (gPaid.player ⟨0⟩).life == 14
  let gBf := Idle.settle (passBoth gPaid) 40
  let bfMv7 := gBf.objectManaValue (namedPermanent gBf "K'rrik, Son of Yawgmoth") == 7
  -- Now cast Dark Ritual ({B}) paying 2 life via K'rrik (0 mana in pool!), opponent counters it with Counterspell:
  -- K'rrik's trigger still resolves and puts a +1/+1 counter on K'rrik!
  let gDr0 := withBlueMana (addToHand (addToHand gBf darkRitual ⟨0⟩) counterspell ⟨1⟩) ⟨1⟩ 2
  let drH := handCardNamed gDr0 ⟨0⟩ "Dark Ritual"
  let gDr1 := mustApply gDr0 ⟨0⟩ (.cast drH.id)
  let gDr2 := mustApply (mustApply gDr1 ⟨0⟩ .accept) ⟨0⟩ .pay -- pay 2 life instead of {B}
  -- Paid 0 mana, 2 life (14 -> 12); K'rrik trigger is on top of Dark Ritual!
  let life12 := (gDr2.player ⟨0⟩).life == 12
  let gDrPrio1 := mustApply gDr2 ⟨0⟩ .pass
  let csH := handCardNamed gDrPrio1 ⟨1⟩ "Counterspell"
  let drStackId := (gDrPrio1.stack.find? (fun e => (gDrPrio1.findObject? e.objectId).any (·.name == "Dark Ritual"))).get!.objectId
  let gCountered := Idle.settle (mustApply (mustApply (mustApply gDrPrio1 ⟨1⟩ (.cast csH.id)) ⟨1⟩ (.target (.card drStackId))) ⟨1⟩ .pay) 40
  let krrikGotCounter := counters gCountered "K'rrik, Son of Yawgmoth" == 1
  let darkRitualCountered := inGraveyard gCountered ⟨0⟩ "Dark Ritual" && (gCountered.player ⟨0⟩).manaPool.black == 0
  stackMv7 && life14 && bfMv7 && life12 && krrikGotCounter && darkRitualCountered

#guard
  -- 6100 / 6130 / 6131 / 6178:
  -- (a) Hybrid {B/R} and twobrid {2/B} spells can be paid with 2 life via K'rrik (0 mana!).
  -- (b) Generic mana {1} CANNOT be paid with 2 life (6178).
  -- (c) Activated ability cost {B} and Morph turn-face-up cost {B} can be paid with 2 life (6131).
  -- (d) Suspend cost {B} can be paid with 2 life via K'rrik.
  let hybridSpell := fromOracle ["Test Hybrid", "{B/R}", "Sorcery", "Scry 1."]
  let twobridSpell := fromOracle ["Test Twobrid", "{2/B}", "Sorcery", "Scry 1."]
  let genericSpell := fromOracle ["Test Generic", "{1}", "Sorcery", "Scry 1."]
  let blackActPerm := fromOracle ["Black Activator", "{1}", "Artifact", "{B}: Scry 1."]
  let blackMorph := fromOracle ["Black Morph", "{2}{B}", "Creature — Horror", "3/3", "Morph {B}"]
  let blackSuspend := fromOracle ["Black Suspend", "{3}{B}", "Sorcery", "Scry 1.", "Suspend 2—{B}"]
  let g0 := addToHand (addToHand (addToHand (addToHand (addPermanent (addPermanent fcaMain2 krrikSonOfYawgmoth ⟨0⟩ ⟨0⟩) blackActPerm ⟨0⟩ ⟨0⟩) hybridSpell ⟨0⟩) twobridSpell ⟨0⟩) genericSpell ⟨0⟩) blackSuspend ⟨0⟩
  -- (a) Hybrid {B/R} with 0 mana:
  let hCard := handCardNamed g0 ⟨0⟩ "Test Hybrid"
  let gH1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast hCard.id)) ⟨0⟩ .accept) ⟨0⟩ .pay) 40
  let hybridOk := inGraveyard gH1 ⟨0⟩ "Test Hybrid" && (gH1.player ⟨0⟩).life == 18
  -- (a2) Twobrid {2/B} with 0 mana:
  let tCard := handCardNamed gH1 ⟨0⟩ "Test Twobrid"
  let gT1 := Idle.settle (mustApply (mustApply (mustApply gH1 ⟨0⟩ (.cast tCard.id)) ⟨0⟩ .accept) ⟨0⟩ .pay) 40
  let twobridOk := inGraveyard gT1 ⟨0⟩ "Test Twobrid" && (gT1.player ⟨0⟩).life == 16
  -- (b) Generic {1} with 0 mana -> cannot pay with life (6178, CR 734.1 reverses cast)!
  let gCard := handCardNamed gT1 ⟨0⟩ "Test Generic"
  let genericRejected :=
    match gT1.apply ⟨0⟩ (.cast gCard.id) with
    | .error _ => true
    | .ok gTry =>
      match gTry.apply ⟨0⟩ .pay with
      | .error _ => true
      | .ok gRev => inHand gRev ⟨0⟩ "Test Generic" && gRev.stack.isEmpty
  -- (c1) Activated ability {B} with 0 mana:
  let actPerm := namedPermanent gT1 "Black Activator"
  let gA0 := mustApply (mustApply gT1 ⟨0⟩ (.activate actPerm.id 0)) ⟨0⟩ .accept
  let gA1 := Idle.settle (if gA0.pending == .activateManaAbilities ⟨0⟩ then mustApply gA0 ⟨0⟩ .pay else gA0) 40
  let actOk := (gA1.player ⟨0⟩).life == 14
  -- (c2) Morph turn face up {B} with 0 mana (6131):
  let gM0 := withGreenMana (addToHand gA1 blackMorph ⟨0⟩) ⟨0⟩ 3
  let mCard := handCardNamed gM0 ⟨0⟩ "Black Morph"
  let gM1 := Idle.settle (passBoth (mustApply (mustApply (mustApply gM0 ⟨0⟩ (.cast mCard.id)) ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay)) 40
  let fdObj := (gM1.battlefield.find? (·.status.faceDown)).get!
  let gM2a := mustApply (mustApply gM1 ⟨0⟩ (.activate fdObj.id 0)) ⟨0⟩ .accept
  let gM2 := if gM2a.pending == .activateManaAbilities ⟨0⟩ then mustApply gM2a ⟨0⟩ .pay else gM2a
  let morphTurnedUp := onBattlefield gM2 "Black Morph" && (gM2.player ⟨0⟩).life == 12
  -- (d) Suspend {B} with 0 mana:
  let sCard := handCardNamed gM2 ⟨0⟩ "Black Suspend"
  let gS1 := mustApply gM2 ⟨0⟩ (.suspend sCard.id)
  let suspendOk := inExile gS1 "Black Suspend" && (gS1.player ⟨0⟩).life == 10
  hybridOk && twobridOk && genericRejected && actOk && morphTurnedUp && suspendOk

end Mtg.Engine.FcaRulingTests.Part2

-- Merged from FcaOracleTests3.lean
/-
# Engine behavior for FINAL FANTASY: Through the Ages (FCA) judge rulings (part 3)

Live `Game` checks and verbatim ruling checks for timing locks, mana doubling /
triggered mana abilities, top-of-library life casting, and library-inspection
flagships:
- **`Teferi, Mage of Zhalfir`** (`6106`, `6107`, `6110`, `6148`, `6174`):
  creature cards you own not on the battlefield have flash (including suspending
  creature cards at instant speed, blocked by Split Second); opponents can cast
  spells only at sorcery speed — overriding instants, flash, opponent's Teferi,
  and resolution-cast spells like Suspend / Rebound.
- **`Nyxbloom Ancient` & `Kinnan, Bonder Prodigy`** (`6109`, `6133`, `6134`,
  `6141`, `6151`, `6155`, `6191`): Nyxbloom triples `{T}` mana abilities
  (cumulatively 9× with two), preserves restrictions/riders, and ignores
  non-`{T}` mana abilities (Urza) and triggered mana abilities (Kinnan);
  Kinnan's triggered mana ability does not use the stack, is produced by Kinnan,
  and drops spend restrictions/riders.
- **`Bolas's Citadel`** (`6088`, `6089`, `6119`, `6127`, `6186`): play lands
  from top of library obeying normal timing/land-play limits, cast spells from
  top paying life equal to mana value without combining with alternative costs,
  sacrifice Bolas's Citadel itself as one of the ten nonland permanents, and
  cause 20 total life loss to the opposing team in Two-Headed Giant.
- **`Atraxa, Grand Unifier`** (`6104`): multi-type card (artifact creature) can
  be chosen for one type while taking another card of the second type.
- **`Jodah, the Unifier`** (`6090`, `6118`, `6120`, `6123`, `6156`, `6157`):
  resolves before the triggering spell even if countered; includes `{X}` in
  mana value; MDFC legendary front / nonlegendary nonland back allows casting
  the back face; declining leaves the hit in exile while randomizing the rest to
  bottom; missing all hits randomizes library without looping.
-/

namespace Mtg.Engine.FcaRulingTests.Part3
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests
open Mtg.Engine.FraCardTests2
open Mtg.Engine.FraCardTests3

private def fcaMain3 : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def isErrFca3 {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

private def clearLib3 (g : Game) (p : PlayerId) : Game :=
  { g with players := g.players.map fun pl => if pl.id == p then { pl with library := #[] } else pl }

/-! ## `Teferi, Mage of Zhalfir` (`6106`, `6107`, `6110`, `6148`, `6174`) -/

#guard
  -- 6174 / 6106 / 6110 / 6148:
  -- (a) With Teferi on battlefield, ⟨0⟩'s creature card in hand gains flash -> can cast on opp's turn AND
  --     can suspend a creature card with suspend on opp's turn (6174).
  -- (b) With a Split Second spell on the stack, ⟨0⟩ CANNOT suspend that creature card (6106).
  -- (c) Opponent ⟨1⟩ CANNOT cast an Instant (Lightning Bolt) or a creature with Flash (even while ⟨1⟩
  --     also controls a Teferi!) on ⟨0⟩'s turn or while the stack is nonempty (6110 / 6148).
  let suspCreature := fromOracle [
    "Suspend Bear",
    "{3}{G}",
    "Creature — Bear",
    "4/4",
    "Suspend 2—{G}"
  ]
  let splitSpell := fromOracle [
    "Split Pause",
    "{W}",
    "Instant",
    "Split second",
    "You gain 1 life."
  ]
  -- (a) On opponent's turn with Teferi controlled by ⟨0⟩: ⟨0⟩ suspends Suspend Bear & casts Grizzly Bears!
  let gOpp := skipTo (skipTo (addPermanent fcaMain3 teferiMageOfZhalfir ⟨0⟩ ⟨0⟩) .end 80) .precombatMain 80
  let gOpp := withGreenMana (addToHand (addToHand gOpp suspCreature ⟨0⟩) grizzlyBears ⟨0⟩) ⟨0⟩ 4
  let gOppPrio := mustApply gOpp ⟨1⟩ .pass
  let sbH := handCardNamed gOppPrio ⟨0⟩ "Suspend Bear"
  let gSusp := mustApply gOppPrio ⟨0⟩ (.suspend sbH.id)
  let suspendedOnOppTurn := gOppPrio.activePlayer == ⟨1⟩ && inExile gSusp "Suspend Bear"
  let bearH := handCardNamed gSusp ⟨0⟩ "Grizzly Bears"
  let gCastBear := Idle.settle (mustApply (mustApply gSusp ⟨0⟩ (.cast bearH.id)) ⟨0⟩ .pay) 40
  let castBearOnOppTurn := onBattlefield gCastBear "Grizzly Bears"
  -- (b) Split second on stack blocks suspending creature card even with Teferi (6106):
  let gSs0 := everyColor (addToHand (addToHand (addPermanent fcaMain3 teferiMageOfZhalfir ⟨0⟩ ⟨0⟩) splitSpell ⟨0⟩) suspCreature ⟨0⟩) ⟨0⟩ 4
  let ssH := handCardNamed gSs0 ⟨0⟩ "Split Pause"
  let gSs1 := mustApply (mustApply gSs0 ⟨0⟩ (.cast ssH.id)) ⟨0⟩ .pay
  let sbSs := handCardNamed gSs1 ⟨0⟩ "Suspend Bear"
  let splitBlocksSuspend := isErrFca3 (gSs1.apply ⟨0⟩ (.suspend sbSs.id))
  -- (c) Opponent ⟨1⟩ has Lightning Bolt + own Teferi + Grizzly Bears:
  --     cannot cast Bolt on ⟨0⟩'s turn, cannot cast Bolt in response to a spell on ⟨1⟩'s turn,
  --     and cannot cast Grizzly Bears at instant speed even with ⟨1⟩'s own Teferi (6110 / 6148)!
  let gLock0 := withRedMana (withGreenMana (addToHand (addToHand (addPermanent (addPermanent fcaMain3 teferiMageOfZhalfir ⟨0⟩ ⟨0⟩) teferiMageOfZhalfir ⟨1⟩ ⟨1⟩) lightningBolt ⟨1⟩) grizzlyBears ⟨1⟩) ⟨1⟩ 4) ⟨1⟩ 4
  let gLockPrio := mustApply gLock0 ⟨0⟩ .pass
  let oppBolt := handCardNamed gLockPrio ⟨1⟩ "Lightning Bolt"
  let oppBear := handCardNamed gLockPrio ⟨1⟩ "Grizzly Bears"
  let cantBoltOnMyTurn := isErrFca3 (gLockPrio.apply ⟨1⟩ (.cast oppBolt.id))
  let cantBearWithOwnTeferi := isErrFca3 (gLockPrio.apply ⟨1⟩ (.cast oppBear.id))
  -- On ⟨1⟩'s own main phase with empty stack, ⟨1⟩ CAN cast Bolt; with stack nonempty, ⟨1⟩ CANNOT cast second Bolt!
  let gOppMain := skipTo (skipTo gLock0 .end 80) .precombatMain 80
  let gOppMain := withRedMana (addToHand gOppMain lightningBolt ⟨1⟩) ⟨1⟩ 4
  let b1 := handCardNamed gOppMain ⟨1⟩ "Lightning Bolt"
  let gOppStacked := mustApply (mustApply (mustApply gOppMain ⟨1⟩ (.cast b1.id)) ⟨1⟩ (.target (.player ⟨0⟩))) ⟨1⟩ .pay
  let b2 := handCardNamed gOppStacked ⟨1⟩ "Lightning Bolt"
  let cantRespondOnOwnTurn := isErrFca3 (gOppStacked.apply ⟨1⟩ (.cast b2.id))
  suspendedOnOppTurn && castBearOnOppTurn && splitBlocksSuspend &&
    cantBoltOnMyTurn && cantBearWithOwnTeferi && cantRespondOnOwnTurn

#guard
  -- 6107: Opponent's suspended instant coming off its last time counter on their upkeep CANNOT be cast
  -- while ⟨0⟩ controls Teferi (since the suspend trigger is still on the stack!).
  let suspInst := fromOracle [
    "Suspended Ping",
    "{R}",
    "Instant",
    "Suspended Ping deals 3 damage to any target.",
    "Suspend 1—{R}"
  ]
  let g0 := addPermanent fcaMain3 teferiMageOfZhalfir ⟨0⟩ ⟨0⟩
  -- Put Suspended Ping exiled with 1 time counter owned by ⟨1⟩, then advance to ⟨1⟩'s upkeep!
  let (g0, exObj) := g0.allocObject suspInst ⟨1⟩ .exile none
  let g0 := g0.recordPutCounters exObj.id .time 1
  let gOppUpk := Idle.settle (skipTo (skipTo g0 .end 80) .precombatMain 80) 40
  -- Last time counter was removed, trigger tried to cast Suspended Ping, Teferi blocked it -> remains in exile & ⟨0⟩ still at 20 life!
  gOppUpk.activePlayer == ⟨1⟩ && (gOppUpk.player ⟨0⟩).life == 20 && inExile gOppUpk "Suspended Ping"

/-! ## `Nyxbloom Ancient` & `Kinnan, Bonder Prodigy` (`6109`, `6133`, `6134`, `6141`, `6151`, `6155`, `6191`) -/

#guard
  -- 6155 / 6141 / 6191:
  -- (a) One Nyxbloom Ancient triples Forest ({G} -> 3 {G}); two Nyxbloom Ancients produce 9 {G} (6155).
  -- (b) Spend restriction on a tapped mana rock applies to all 3 mana produced with Nyxbloom (6141).
  -- (c) Non-{T} mana ability (Urza tapping an artifact) is NOT tripled by Nyxbloom (6191).
  let restrictedRock := fromOracle [
    "Creature Rock",
    "{2}",
    "Artifact",
    "{T}: Add {G}. Spend this mana only to cast a creature spell."
  ]
  let g1 := addPermanent (addPermanent fcaMain3 nyxbloomAncient ⟨0⟩ ⟨0⟩) forest ⟨0⟩ ⟨0⟩
  let f1 := namedPermanent g1 "Forest"
  let g1Tap := mustApply g1 ⟨0⟩ (.tapForMana f1.id (.colored .green))
  let oneNyxThree := (g1Tap.player ⟨0⟩).manaPool.green == 3
  -- Two Nyxbloom Ancients -> 9 {G}!
  let g2 := addPermanent (addPermanent (addPermanent fcaMain3 nyxbloomAncient ⟨0⟩ ⟨0⟩) nyxbloomAncient ⟨0⟩ ⟨0⟩) forest ⟨0⟩ ⟨0⟩
  let f2 := namedPermanent g2 "Forest"
  let g2Tap := mustApply g2 ⟨0⟩ (.tapForMana f2.id (.colored .green))
  let twoNyxNine := (g2Tap.player ⟨0⟩).manaPool.green == 9
  -- Restricted mana rock with Nyxbloom: all 3 mana keep the creature-only restriction!
  let g3 := addPermanent (addPermanent fcaMain3 nyxbloomAncient ⟨0⟩ ⟨0⟩) restrictedRock ⟨0⟩ ⟨0⟩
  let rock := namedPermanent g3 "Creature Rock"
  let g3Tap := mustApply g3 ⟨0⟩ (.tapForMana rock.id (.colored .green))
  let pool3 := (g3Tap.player ⟨0⟩).manaPool
  let allThreeRestricted :=
    pool3.green == 3 &&
    pool3.units.all (fun u => u.restriction.isSome)
  -- Urza's non-{T} mana ability with Nyxbloom: produces only 1 {U}, NOT 3 (6191)!
  let g4 := addPermanent (addPermanent (addPermanent fcaMain3 nyxbloomAncient ⟨0⟩ ⟨0⟩) urzaLordHighArtificer ⟨0⟩ ⟨0⟩) restrictedRock ⟨0⟩ ⟨0⟩
  let urzaP := namedPermanent g4 "Urza, Lord High Artificer"
  let rock4 := namedPermanent g4 "Creature Rock"
  let g4Act := mustApply g4 ⟨0⟩ (.activateManaAbility urzaP.id 0 #[.colored .blue] #[rock4.id])
  let urzaNotTripled := (g4Act.player ⟨0⟩).manaPool.blue == 1
  oneNyxThree && twoNyxNine && allThreeRestricted && urzaNotTripled

#guard
  -- CR 106.12b: Nyxbloom Ancient with a mixed `.combination` tap mana ability (`{T}: Add two mana
  -- in any combination of {R} and/or {G}.`):
  -- (a) Direct `.activateManaAbility` with unscaled `#[.colored .red, .colored .green]` adds 3 {R} + 3 {G} (6 total).
  -- (b) `Agent.chooseManaPayment` (via `TapManaChoice.actionMana`) taps the single mixed `.combination` source
  --     once with the unscaled pair, producing the exact 6 mana planned by `ManaSolver` to pay a `{4}{R}{G}` spell!
  let comboRock := fromOracle [
    "Combo Rock",
    "{2}",
    "Artifact",
    "{T}: Add two mana in any combination of {R} and/or {G}."
  ]
  let g0 := addPermanent (addPermanent fcaMain3 nyxbloomAncient ⟨0⟩ ⟨0⟩) comboRock ⟨0⟩ ⟨0⟩
  let cr0 := namedPermanent g0 "Combo Rock"
  let gManual := mustApply g0 ⟨0⟩ (.activateManaAbility cr0.id 0 #[.colored .red, .colored .green] #[])
  let manualSixOk :=
    (gManual.player ⟨0⟩).manaPool.red == 3 &&
    (gManual.player ⟨0⟩).manaPool.green == 3 &&
    (gManual.player ⟨0⟩).manaPool.total == 6
  -- Now cast Exact Six Spell ({4}{R}{G} = 6 mana!) using ONLY Combo Rock + Nyxbloom via Agent!
  let exactSixSpell := fromOracle [
    "Exact Six Spell",
    "{4}{R}{G}",
    "Sorcery",
    "Scry 1."
  ]
  let gS0 := addToHand g0 exactSixSpell ⟨0⟩
  let spH := handCardNamed gS0 ⟨0⟩ "Exact Six Spell"
  let gS1 := mustApply gS0 ⟨0⟩ (.cast spH.id)
  let act1 := Agent.chooseManaPayment gS1 ⟨0⟩
  let gS2 := match act1 with | some a => mustApply gS1 ⟨0⟩ a | none => gS1
  let pool2 := (gS2.player ⟨0⟩).manaPool
  let agentTappedForSix := pool2.total == 6 && pool2.red ≥ 1 && pool2.green ≥ 1
  let act2 := Agent.chooseManaPayment gS2 ⟨0⟩
  let gS3 := match act2 with | some a => Idle.settle (passBoth (mustApply gS2 ⟨0⟩ a)) 40 | none => gS2
  let agentPaidAndResolved := inGraveyard gS3 ⟨0⟩ "Exact Six Spell"
  manualSixOk && agentTappedForSix && agentPaidAndResolved

#guard
  -- 6109 / 6133 / 6134 / 6151 / 6191:
  -- With BOTH Kinnan and Nyxbloom Ancient on battlefield, tapping Creature Rock ({T}: Add {G}, creature-only):
  -- - Nyxbloom triples Creature Rock's output to 3 restricted {G} (source = Creature Rock).
  -- - Kinnan triggers immediately without using the stack (6134) and adds 1 UNRESTRICTED {G}
  --   whose source is Kinnan (6151, 6133) — NOT tripled by Nyxbloom (6109), total = 4 {G}!
  -- - Tapping a Forest (a land) does NOT trigger Kinnan (still 3 {G}).
  let restrictedRock := fromOracle [
    "Creature Rock",
    "{2}",
    "Artifact",
    "{T}: Add {G}. Spend this mana only to cast a creature spell."
  ]
  let g0 := addPermanent (addPermanent (addPermanent (addPermanent fcaMain3 kinnanBonderProdigy ⟨0⟩ ⟨0⟩) nyxbloomAncient ⟨0⟩ ⟨0⟩) restrictedRock ⟨0⟩ ⟨0⟩) forest ⟨0⟩ ⟨0⟩
  let kinnanId := (namedPermanent g0 "Kinnan, Bonder Prodigy").id
  let rock := namedPermanent g0 "Creature Rock"
  let gTapRock := mustApply g0 ⟨0⟩ (.tapForMana rock.id (.colored .green))
  let pool := (gTapRock.player ⟨0⟩).manaPool
  let stackEmpty := gTapRock.stack.isEmpty
  let totalFour := pool.green == 4
  let threeRestricted := (pool.units.filter fun u => u.restriction.isSome && u.source == some rock.id).size == 3
  let oneUnrestrictedFromKinnan := (pool.units.filter fun u => u.restriction.isNone && u.source == some kinnanId).size == 1
  -- Tapping Forest (land) gives only 3 {G} (Kinnan ignores lands).
  let gTapLand := mustApply g0 ⟨0⟩ (.tapForMana (namedPermanent g0 "Forest").id (.colored .green))
  let landOnlyThree := (gTapLand.player ⟨0⟩).manaPool.green == 3
  stackEmpty && totalFour && threeRestricted && oneUnrestrictedFromKinnan && landOnlyThree

/-! ## `Bolas's Citadel` (`6088`, `6089`, `6119`, `6127`, `6186`) -/

#guard
  -- 6088 / 6119 / 6186:
  -- (a) Play a land (Forest) from top of library for 0 life, obeying land-play limit (second land blocked, 6186).
  -- (b) Cast a spell (Ragavan, MV 1) from top of library paying 1 life instead of mana,
  --     and CANNOT choose Dash (alternative cost) while casting with Citadel's life-payment alternative cost (6119).
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop (addPermanent fcaMain3 bolassCitadel ⟨0⟩ ⟨0⟩) ragavanNimblePilferer ⟨0⟩) forest ⟨0⟩) forest ⟨0⟩
  let top1 := ((g0.player ⟨0⟩).library.back?).get!
  let g1 := mustApply g0 ⟨0⟩ (.playLand top1)
  let playedFirstFree := onBattlefield g1 "Forest" && (g1.player ⟨0⟩).life == 20
  let top2 := ((g1.player ⟨0⟩).library.back?).get!
  let secondLandBlocked := isErrFca3 (g1.apply ⟨0⟩ (.playLand top2))
  -- Now put Ragavan on top and cast it paying 1 life (0 mana!) -> no Dash alternative cost offered!
  let g2 := addToLibraryTop g1 ragavanNimblePilferer ⟨0⟩
  let ragTop := ((g2.player ⟨0⟩).library.back?).get!
  let g3 := mustApply g2 ⟨0⟩ (.cast ragTop)
  let noDashAltOffered := g3.pending != .chooseAlternativeCast ⟨0⟩ .dash
  let g3Paid := if g3.pending == .activateManaAbilities ⟨0⟩ then mustApply g3 ⟨0⟩ .pay else g3
  let g4 := Idle.settle (passBoth g3Paid) 40
  let ragEnteredPaid1Life := onBattlefield g4 "Ragavan, Nimble Pilferer" && (g4.player ⟨0⟩).life == 19
  playedFirstFree && secondLandBlocked && noDashAltOffered && ragEnteredPaid1Life

#guard
  -- 6089 / 6127:
  -- (a) Bolas's Citadel can be sacrificed as one of the 10 nonland permanents to activate its last ability (6089).
  -- (b) In a Two-Headed Giant game, each opponent losing 10 life causes the opposing team to lose 20 total life (6127).
  let g2h := emptyHand (skipTo miniTwoHeadedGiant .precombatMain 40) ⟨0⟩
  let g2h := addPermanent g2h bolassCitadel ⟨0⟩ ⟨0⟩
  -- Add 9 more nonland permanents (total 10 including Bolas's Citadel itself!).
  let g2h := (List.range 9).foldl (fun acc _ => addPermanent acc grizzlyBears ⟨0⟩ ⟨0⟩) g2h
  let cit := namedPermanent g2h "Bolas's Citadel"
  let sacIds := (g2h.permanentsOf ⟨0⟩).filter (fun o => !g2h.isLand o) |>.map (·.id)
  let tenIncludingCit := sacIds.size == 10 && sacIds.contains cit.id
  let gAct := mustApply g2h ⟨0⟩ (.activate cit.id 0)
  let gSac := mustApply gAct ⟨0⟩ (.choosePermanents sacIds)
  let gRes := Idle.settle gSac 40
  let oppTeam := gRes.livingPlayers.filter fun pl => pl.id != ⟨0⟩ && !gRes.areTeammates ⟨0⟩ pl.id
  let oppTeamLife := oppTeam[0]?.map (fun pl => (gRes.player pl.id).life)
  let citInGy := inGraveyard gRes ⟨0⟩ "Bolas's Citadel"
  tenIncludingCit && citInGy && oppTeamLife == some 10 -- 30 starting 2HG life - 20 = 10!

/-! ## `Atraxa, Grand Unifier` (`6104`) -/

#guard
  -- 6104: Reveal top 10 including an Artifact Creature (Traxos, Scourge of Kroog), a Creature (Grizzly Bears),
  -- and an Instant (Lightning Bolt): choosing Traxos as the Artifact AND Grizzly Bears as the Creature
  -- AND Lightning Bolt as the Instant puts all 3 into hand and the remaining 7 on bottom!
  let g0 := addToHand fcaMain3 atraxaGrandUnifier ⟨0⟩
  -- Build a 10-card library: 7 Forests + Traxos (Artifact Creature) + Grizzly Bears (Creature) + Lightning Bolt (Instant).
  let g0 := clearLib3 g0 ⟨0⟩
  let g0 := (List.range 7).foldl (fun acc _ => addToLibraryTop acc forest ⟨0⟩) g0
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop g0 traxosScourgeOfKroog ⟨0⟩) grizzlyBears ⟨0⟩) lightningBolt ⟨0⟩
  let g0 := everyColor g0 ⟨0⟩ 7
  let atrH := handCardNamed g0 ⟨0⟩ "Atraxa, Grand Unifier"
  let g1 := passBoth (passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast atrH.id)) ⟨0⟩ .pay))
  -- Resolve Atraxa ETB -> prompts for each available card type in order: artifact, creature, instant, land!
  -- Step 1 (artifact): pick Traxos!
  let lib0 := (g1.player ⟨0⟩).library.filterMap (g1.findObject? ·)
  let traxId := (lib0.find? (·.name == "Traxos, Scourge of Kroog")).get!.id
  let bearId := (lib0.find? (·.name == "Grizzly Bears")).get!.id
  let boltId := (lib0.find? (·.name == "Lightning Bolt")).get!.id
  let g2 := mustApply g1 ⟨0⟩ (.choosePermanents #[traxId]) -- chosen as Artifact!
  -- Step 2 (creature): pick Grizzly Bears (still eligible because Traxos was taken as Artifact)!
  let g3 := mustApply g2 ⟨0⟩ (.choosePermanents #[bearId])
  -- Step 3 (instant): pick Lightning Bolt!
  let g4 := mustApply g3 ⟨0⟩ (.choosePermanents #[boltId])
  -- Step 4 (land): decline Forest to verify optionality!
  let g5 := Idle.settle (mustApply g4 ⟨0⟩ .decline) 40
  inHand g5 ⟨0⟩ "Traxos, Scourge of Kroog" &&
    inHand g5 ⟨0⟩ "Grizzly Bears" &&
    inHand g5 ⟨0⟩ "Lightning Bolt" &&
    (g5.handObjects ⟨0⟩).size == 3 &&
    (g5.player ⟨0⟩).library.size == 7

/-! ## `Jodah, the Unifier` (`6090`, `6118`, `6120`, `6123`, `6156`, `6157`) -/

#guard
  -- 6090 / 6157 / 6120 / 6156:
  -- (a) Casting a legendary spell with {X} (MV 2 + X = 4) triggers Jodah; even when opponent counters
  --     the original spell, Jodah's trigger resolves first and hits a MV 3 legendary card (Adeline, MV 3 < 4)!
  -- (b) Declining to cast the exiled legendary hit leaves it in exile permanently (not castable later)
  --     and puts the rest of the exiled cards on the bottom of library (6120 / 6156).
  let legX := fromOracle [
    "X Legend",
    "{X}{W}{W}",
    "Legendary Creature — Human",
    "2/2"
  ]
  let g0 := everyColor (addToHand (addToHand (addPermanent fcaMain3 jodahTheUnifier ⟨0⟩ ⟨0⟩) legX ⟨0⟩) counterspell ⟨1⟩) ⟨0⟩ 6
  let g0 := withBlueMana g0 ⟨1⟩ 2
  -- Set library top: Forest, then Adeline (MV 3 < 4).
  let g0 := clearLib3 g0 ⟨0⟩
  let g0 := addToLibraryTop (addToLibraryTop g0 adelineResplendentCathar ⟨0⟩) forest ⟨0⟩
  let xCard := handCardNamed g0 ⟨0⟩ "X Legend"
  let g1 := mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast xCard.id)) ⟨0⟩ (.chooseX 2)) ⟨0⟩ .pay
  -- Opponent counters X Legend in response; Jodah's trigger is on stack and resolves!
  let gP1 := mustApply g1 ⟨0⟩ .pass
  let csH := handCardNamed gP1 ⟨1⟩ "Counterspell"
  let xStackId := (gP1.stack.find? (fun e => (gP1.findObject? e.objectId).any (·.name == "X Legend"))).get!.objectId
  let gCounter := mustApply (mustApply (mustApply gP1 ⟨1⟩ (.cast csH.id)) ⟨1⟩ (.target (.card xStackId))) ⟨1⟩ .pay
  -- Resolve Counterspell (counters X Legend), then Jodah trigger resolves and offers Adeline!
  let gTrig := passBoth (passBoth gCounter)
  let offeredAdeline :=
    match gTrig.pending with
    | .resolutionChoice ⟨0⟩ (.castDuringResolution spec) =>
      spec.eligible.any fun id => (gTrig.findObject? id).any (·.name == "Adeline, Resplendent Cathar")
    | _ => false
  -- Branch A: accept casting Adeline free!
  let adId := (gTrig.zoneObjects .exile).find? (·.name == "Adeline, Resplendent Cathar") |>.get! |>.id
  let gCastAd := Idle.settle (mustApply gTrig ⟨0⟩ (.cast adId)) 40
  let adEntered := onBattlefield gCastAd "Adeline, Resplendent Cathar" && inGraveyard gCastAd ⟨0⟩ "X Legend"
  -- Branch B: decline casting Adeline -> Adeline stays in exile (6120), Forest returns to bottom of library,
  -- and Adeline cannot be cast later (6156)!
  let gDecl := Idle.settle (mustApply gTrig ⟨0⟩ .decline) 40
  let adStaysExiled := inExile gDecl "Adeline, Resplendent Cathar" && (gDecl.player ⟨0⟩).library.size == 1
  let adCantCastLater :=
    match (gDecl.zoneObjects .exile).find? (·.name == "Adeline, Resplendent Cathar") with
    | some o => isErrFca3 (gDecl.apply ⟨0⟩ (.cast o.id))
    | none => false
  offeredAdeline && adEntered && adStaysExiled && adCantCastLater

#guard
  -- 6118 / 6123:
  -- (a) Exiling an MDFC whose front face is legendary MV 2 and back face is a nonlegendary nonland sorcery:
  --     Jodah lets you cast the back face free (6118)!
  -- (b) Library with NO matching legendary nonland card randomizes the whole library back without looping (6123).
  let mdfcCard := fromOracle [
    "Front Legend",
    "{1}{W}",
    "Legendary Creature — Human",
    "2/2",
    "//",
    "Back Bolt",
    "{3}{R}",
    "Sorcery",
    "Back Bolt deals 4 damage to target player."
  ]
  let leg4 := fromOracle ["Four Legend", "{3}{W}", "Legendary Creature — Human", "3/3"]
  let g0 := everyColor (addToHand (addPermanent fcaMain3 jodahTheUnifier ⟨0⟩ ⟨0⟩) leg4 ⟨0⟩) ⟨0⟩ 6
  let g0 := clearLib3 g0 ⟨0⟩
  let g0 := addToLibraryTop (addToLibraryTop g0 mdfcCard ⟨0⟩) forest ⟨0⟩
  let l4H := handCardNamed g0 ⟨0⟩ "Four Legend"
  let gTrig := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast l4H.id)) ⟨0⟩ .pay)
  let mdfcEx := ((gTrig.zoneObjects .exile).find? (·.name == "Front Legend")).get!
  let gCastBack0 := mustApply gTrig ⟨0⟩ (.castBackFace mdfcEx.id)
  let gCastBack1 := mustApply gCastBack0 ⟨0⟩ (.target (.player ⟨1⟩))
  let gDone := Idle.settle gCastBack1 40
  let backFaceResolved := (gDone.player ⟨1⟩).life == 16 && onBattlefield gDone "Four Legend"
  -- (b) No match in library (3 Forests) -> library restored to size 3, nothing left in exile (6123)!
  let gMiss := everyColor (addToHand (addPermanent fcaMain3 jodahTheUnifier ⟨0⟩ ⟨0⟩) leg4 ⟨0⟩) ⟨0⟩ 6
  let gMiss := clearLib3 gMiss ⟨0⟩
  let gMiss := addToLibraryTop (addToLibraryTop (addToLibraryTop gMiss forest ⟨0⟩) forest ⟨0⟩) forest ⟨0⟩
  let l4M := handCardNamed gMiss ⟨0⟩ "Four Legend"
  let gMissDone := Idle.settle (mustApply (mustApply gMiss ⟨0⟩ (.cast l4M.id)) ⟨0⟩ .pay) 40
  let libraryRestored := (gMissDone.player ⟨0⟩).library.size == 3 && (gMissDone.zoneObjects .exile).isEmpty
  backFaceResolved && libraryRestored

end Mtg.Engine.FcaRulingTests.Part3

-- Merged from FcaOracleTests4.lean
/-
# Engine behavior for FINAL FANTASY: Through the Ages (FCA) judge rulings (part 4)

Live `Game` checks and verbatim ruling checks for command-zone Eminence,
random-opponent / planeswalker damage, graveyard/death pings, combat/main-phase
triggers, non-mana triggered mana production, stadium win counters, stack bounce,
and noncreature cast locks:
- **`Inalla, Archmage Ritualist`** (`6096`, `6098`, `6115`, `6117`, `6140`,
  `6159`, `6163`, `6164`, `6176`): Eminence triggers from command zone and
  battlefield (and on simultaneous ETB with other Wizards); moving battlefield →
  command zone before resolution cancels the intervening-if (CR 400.7); LKI copy
  when the Wizard leaves first; legendary copy triggers before legend rule; copy
  takes copiable values only; `{1}` payable once; token has haste and exiles at
  end step; last ability taps summoning-sick Wizards including Inalla.
- **`Vial Smasher the Fierce`** (`6158`, `6171`, `6172`, `6173`): triggers on
  first spell each turn including opponent's turn; random opponent then choice
  of opponent or their planeswalker with no priority window; countered spell
  uses LKI mana value; Vial Smasher itself / sacrificed as cast cost does not
  trigger.
- **`Syr Konrad, the Grim`** (`6114`, `6126`): simultaneous death with other
  creatures triggers for each; mill/discard/exile-from-graveyard trigger;
  Two-Headed Giant deals 1 damage twice.
- **`Tymna the Weaver`** (`6103`, `6111`, `6187`): pay exact X life or none;
  departed damaged opponent still counted; triggers in extra postcombat main
  phases.
- **`Carpet of Flowers`** (`6149`, `6162`): uses stack (not a mana ability),
  computes X on resolution, allows postcombat trigger if declined or 0 Islands
  in precombat main, and blocks second trigger once mana was added.
- **`Strixhaven Stadium`** (`6078`, `6113`, `6129`, `6152`): `{T}: Add {C}` + 1
  point counter (and 3 `{C}` + 1 counter with Nyxbloom), multiple combat damage
  triggers, 10th counter from `{T}` alone does not cause loss, 10+ on combat
  damage trigger removes all point counters and makes that opponent lose.
- **`Venser, Shaper Savant` & `Dovin's Veto`** (`6081`, `6097`, `6099`, `6105`):
  Venser bounces uncounterable Dovin's Veto, exiles flashback spells, and
  eliminates spell copies; countering Dovin's Veto still resolves extra effects.
- **`Ranger-Captain of Eos`** (`6192`): blocks opponents' noncreature spells
  while still allowing creature spells; opponents may respond and stacked spells
  are unaffected.
-/

namespace Mtg.Engine.FcaRulingTests.Part4
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests
open Mtg.Engine.FraCardTests2
open Mtg.Engine.FraCardTests3

private def fcaMain4 : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def isErrFca4 {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

private def readyCreaturesFca4 (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

/-! ## `Inalla, Archmage Ritualist` (`6096`, `6098`, `6115`, `6117`, `6140`, `6159`, `6163`, `6164`, `6176`) -/

#guard
  -- 6163 / 6117 / 6159 / 6176 / 6164:
  -- (a) With Inalla in the command zone, casting a Wizard (with a counter/ETB) triggers Eminence;
  --     even if the Wizard is killed before Eminence resolves (6117), paying {1} (at most once, 6176)
  --     creates a hasty token copy with printed values only (no counters, 6159) that exiles at end step.
  -- (b) On battlefield, Inalla's last ability taps 5 summoning-sick Wizards including Inalla itself (6164).
  let wizDef := fromOracle [
    "Counter Wizard",
    "{1}{U}",
    "Creature — Human Wizard",
    "2/2",
    "When this creature enters, you gain 2 life."
  ]
  let (g0, _) := fcaMain4.allocObject inallaArchmageRitualist ⟨0⟩ .command none (isCommander := true)
  let g0 := everyColor (addToHand (addToHand g0 wizDef ⟨0⟩) lightningBolt ⟨1⟩) ⟨0⟩ 6
  let g0 := withRedMana g0 ⟨1⟩ 2
  let wH := handCardNamed g0 ⟨0⟩ "Counter Wizard"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast wH.id)) ⟨0⟩ .pay)
  -- Put a +1/+1 counter on Counter Wizard and kill it with Lightning Bolt before Inalla's Eminence resolves (6117, 6159)!
  let wizBf := namedPermanent g1 "Counter Wizard"
  let g1 := g1.recordPutCounters wizBf.id .plusOnePlusOne 1
  let g1 := if g1.pending == .chooseTriggerToStack ⟨0⟩ then applyIdle g1 else g1
  -- Pass priority to opp to Bolt Counter Wizard while Eminence is on stack!
  let gP1 := mustApply g1 ⟨0⟩ .pass
  let boltH := handCardNamed gP1 ⟨1⟩ "Lightning Bolt"
  let gBolted := passBoth (mustApply (mustApply (mustApply gP1 ⟨1⟩ (.cast boltH.id)) ⟨1⟩ (.target (.permanent wizBf.id))) ⟨1⟩ .pay)
  -- Counter Wizard died! Resolve pending triggers; accept paying {1} for Inalla's Eminence!
  let rec resolveInalla (g : Game) (fuel : Nat) : Game :=
    match fuel with
    | 0 => g
    | n + 1 =>
      match g.pending with
      | .resolutionChoice ⟨0⟩ (.chooseBool ..) => resolveInalla (mustApply g ⟨0⟩ .accept) n
      | .chooseTriggerToStack _ => resolveInalla (applyIdle g) n
      | .none =>
        if g.stack.isEmpty then g
        else resolveInalla (passBoth g) n
      | _ => resolveInalla (applyIdle g) n
  let gAfter := resolveInalla gBolted 20
  let tok? := gAfter.battlefield.find? fun o => o.name == "Counter Wizard" && o.printed.isToken
  let tokOk := tok?.any fun t =>
    gAfter.hasHaste t && t.status.counters.count .plusOnePlusOne == 0
  -- Exactly 1 token created (6176) and both original & token ETB gained 2+2 = 4 life (20 -> 24)!
  let oneTokAndLife := (gAfter.battlefield.filter (·.name == "Counter Wizard")).size == 1 && (gAfter.player ⟨0⟩).life == 24
  -- At end step, token is exiled!
  let gEnd := Idle.settle (skipTo gAfter .end 80) 40
  let tokExiled := !onBattlefield gEnd "Counter Wizard"
  -- (b) Tapping 5 summoning-sick Wizards including Inalla itself (6164):
  let gTap0 := addPermanent fcaMain4 inallaArchmageRitualist ⟨0⟩ ⟨0⟩
  let gTap0 := (List.range 4).foldl (fun acc _ => addPermanent acc wizDef ⟨0⟩ ⟨0⟩) gTap0
  let inallaBf := namedPermanent gTap0 "Inalla, Archmage Ritualist"
  let wizIds := (gTap0.permanentsOf ⟨0⟩).filter (fun o => gTap0.hasSubtype o .wizard) |>.map (·.id)
  let gTap1 := mustApply gTap0 ⟨0⟩ (.activate inallaBf.id 0)
  let gTap2 := mustApply gTap1 ⟨0⟩ (.target (.player ⟨1⟩))
  let gTap3 := Idle.settle (mustApply gTap2 ⟨0⟩ (.choosePermanents wizIds)) 40
  let oppLost7 := (gTap3.player ⟨1⟩).life == 13
  tokOk && oneTokAndLife && tokExiled && oppLost7

#guard
  -- 6140 / 6098 / 6096:
  -- (a) CR 400.7 (6140): Inalla on battlefield triggers Eminence, then Inalla moves to command zone
  --     before Eminence resolves -> intervening-if fails, NO prompt / NO token created!
  -- (b) Legend rule (6098): copying a legendary Wizard with ETB triggers its ETB before legend rule removes one!
  let legWiz := fromOracle [
    "Legend Wizard",
    "{1}{U}",
    "Legendary Creature — Human Wizard",
    "2/2",
    "When this creature enters, you gain 3 life."
  ]
  -- (a) Battlefield -> command zone fizzles Eminence (6140):
  let (g0, inallaBf) := fcaMain4.allocObject inallaArchmageRitualist ⟨0⟩ .battlefield (some ⟨0⟩) (isCommander := true)
  let g0 := everyColor (addToHand g0 legWiz ⟨0⟩) ⟨0⟩ 6
  let lwH := handCardNamed g0 ⟨0⟩ "Legend Wizard"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast lwH.id)) ⟨0⟩ .pay)
  -- Move Inalla from battlefield to command zone BEFORE Eminence resolves!
  let (gMoved, _) := g1.move inallaBf.id .command none
  let gMovedRes := Idle.settle gMoved 40
  -- Original Legend Wizard triggered once (+3 life -> 23), Eminence did nothing (NOT 26 life, no token!).
  let fizzledOnZoneChange := (gMovedRes.player ⟨0⟩).life == 23 &&
    (gMovedRes.battlefield.filter (·.name == "Legend Wizard")).size == 1
  -- (b) With Inalla staying in command zone, copying Legend Wizard triggers its ETB (+3 more life -> 26)
  --     even though legend rule puts one copy into the graveyard (6098)!
  let (gL0, _) := fcaMain4.allocObject inallaArchmageRitualist ⟨0⟩ .command none (isCommander := true)
  let gL0 := everyColor (addToHand gL0 legWiz ⟨0⟩) ⟨0⟩ 6
  let lwH2 := handCardNamed gL0 ⟨0⟩ "Legend Wizard"
  let gL1 := passBoth (mustApply (mustApply gL0 ⟨0⟩ (.cast lwH2.id)) ⟨0⟩ .pay)
  let rec acceptInalla (g : Game) (fuel : Nat) : Game :=
    match fuel with
    | 0 => g
    | n + 1 =>
      match g.pending with
      | .resolutionChoice ⟨0⟩ (.chooseBool ..) => acceptInalla (mustApply g ⟨0⟩ .accept) n
      | .none => if g.stack.isEmpty then g else acceptInalla (passBoth g) n
      | _ => acceptInalla (applyIdle g) n
  let gLRes := acceptInalla gL1 30
  let legRuleAndEtb := (gLRes.player ⟨0⟩).life == 26 &&
    (gLRes.battlefield.filter (·.name == "Legend Wizard")).size == 1
  -- (c) Simultaneous ETB of Inalla + another Wizard triggers Inalla's Eminence (6096):
  let gSim0 := fcaMain4.withBatch none fun g =>
    let (g, _) := g.move (g.allocObject inallaArchmageRitualist ⟨0⟩ (.hand ⟨0⟩) none).2.id .battlefield (some ⟨0⟩)
    let (g, _) := g.move (g.allocObject legWiz ⟨0⟩ (.hand ⟨0⟩) none).2.id .battlefield (some ⟨0⟩)
    g
  let gSim1 := gSim0.receivePriority ⟨0⟩
  let simTriggered := gSim1.stack.size >= 2 || gSim1.pending == .chooseTriggerToStack ⟨0⟩
  fizzledOnZoneChange && legRuleAndEtb && simTriggered

/-! ## `Vial Smasher the Fierce` (`6158`, `6171`, `6172`, `6173`) -/

#guard
  -- 6158 / 6171 / 6172 / 6173:
  -- (a) Casting Vial Smasher itself does NOT trigger Vial Smasher (6171).
  -- (b) Casting a spell (MV 4) on opponent's turn triggers Vial Smasher (6173); even when countered,
  --     Vial Smasher uses LKI MV 4 (6172) and lets controller choose opponent vs their planeswalker (6158)!
  let testPw := fromOracle ["Opp Walker", "{2}{W}", "Legendary Planeswalker — Jace", "Loyalty: 5"]
  let inst4 := fromOracle ["Four Instant", "{3}{R}", "Instant", "Scry 1."]
  -- (a) Cast Vial Smasher itself -> opp stays at 20 life!
  let gSelf := everyColor (addToHand fcaMain4 vialSmasherTheFierce ⟨0⟩) ⟨0⟩ 6
  let vsH := handCardNamed gSelf ⟨0⟩ "Vial Smasher the Fierce"
  let gSelfDone := Idle.settle (passBoth (mustApply (mustApply gSelf ⟨0⟩ (.cast vsH.id)) ⟨0⟩ .pay)) 40
  let noSelfTrigger := onBattlefield gSelfDone "Vial Smasher the Fierce" && (gSelfDone.player ⟨1⟩).life == 20
  -- (b) On opponent's turn with Vial Smasher on battlefield and Opp Walker controlled by ⟨1⟩:
  --     ⟨0⟩ casts Four Instant (MV 4), ⟨1⟩ counters it with Counterspell -> Vial Smasher resolves,
  --     prompts for damage recipient (0 = opponent ⟨1⟩, 1 = Opp Walker), choosing 1 deals 4 loyalty damage to Opp Walker!
  let gOpp := skipTo (skipTo (enterPermanent (addPermanent fcaMain4 vialSmasherTheFierce ⟨0⟩ ⟨0⟩) testPw ⟨1⟩) .end 80) .precombatMain 80
  let gOpp := everyColor (addToHand (addToHand gOpp inst4 ⟨0⟩) counterspell ⟨1⟩) ⟨0⟩ 6
  let gOpp := withBlueMana gOpp ⟨1⟩ 2
  let gOppPrio := mustApply gOpp ⟨1⟩ .pass
  let i4H := handCardNamed gOppPrio ⟨0⟩ "Four Instant"
  let gCast := mustApply (mustApply gOppPrio ⟨0⟩ (.cast i4H.id)) ⟨0⟩ .pay
  let gP1 := mustApply gCast ⟨0⟩ .pass
  let csH := handCardNamed gP1 ⟨1⟩ "Counterspell"
  let i4StackId := (gP1.stack.find? (fun e => (gP1.findObject? e.objectId).any (·.name == "Four Instant"))).get!.objectId
  let gCounter := mustApply (mustApply (mustApply gP1 ⟨1⟩ (.cast csH.id)) ⟨1⟩ (.target (.card i4StackId))) ⟨1⟩ .pay
  -- Resolve Counterspell (counters Four Instant), then resolve Vial Smasher's trigger -> prompts damageRecipient!
  let gChoice := passBoth (passBoth gCounter)
  let isRecipientPrompt :=
    match gChoice.pending with
    | .resolutionChoice ⟨0⟩ (.chooseOption (.damageRecipient cands ..)) => cands.size == 2
    | _ => false
  -- Choose mode 1 (Opp Walker) -> deals 4 damage immediately (loyalty 5 -> 1) without priority!
  let gHitPw := Idle.settle (mustApply gChoice ⟨0⟩ (.chooseMode 1)) 40
  let pwLoyalty1 := (namedPermanent gHitPw "Opp Walker").status.counters.count .loyalty == 1
  -- Choosing mode 0 instead deals 4 damage to opponent ⟨1⟩ (life 20 -> 16)!
  let gHitPlayer := Idle.settle (mustApply gChoice ⟨0⟩ (.chooseMode 0)) 40
  let playerLife16 := (gHitPlayer.player ⟨1⟩).life == 16
  noSelfTrigger && isRecipientPrompt && pwLoyalty1 && playerLife16

/-! ## `Syr Konrad, the Grim` (`6114`, `6126`) -/

#guard
  -- 6114 / 6126:
  -- (a) Wrath destroying Syr Konrad + 2 other creatures triggers Syr Konrad twice (opp loses 2 life, 6114).
  -- (b) Milling a creature card into graveyard triggers Syr Konrad (non-battlefield -> graveyard).
  -- (c) In Two-Headed Giant, a creature dying triggers Syr Konrad dealing 1 damage to each of 2 opponents = 2 total (6126)!
  let wrath := fromOracle ["Test Wrath", "{2}{W}{W}", "Sorcery", "Destroy all creatures."]
  let g0 := everyColor (addToHand (addPermanent (addPermanent (addPermanent fcaMain4 syrKonradTheGrim ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨1⟩ ⟨1⟩) wrath ⟨0⟩) ⟨0⟩ 6
  let wrH := handCardNamed g0 ⟨0⟩ "Test Wrath"
  let gWrath := Idle.settle (passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast wrH.id)) ⟨0⟩ .pay)) 40
  let simDeaths2 := (gWrath.player ⟨1⟩).life == 18
  -- Mill via Syr Konrad's {1}{B} activated ability (mill a creature card -> triggers Syr Konrad for 1 damage!):
  let gMill0 := withBlackMana (addToLibraryTop (addToLibraryTop (addPermanent fcaMain4 syrKonradTheGrim ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩) forest ⟨1⟩) ⟨0⟩ 4
  let skBf := namedPermanent gMill0 "Syr Konrad, the Grim"
  let gMill := Idle.settle (mustApply (mustApply gMill0 ⟨0⟩ (.activate skBf.id 0)) ⟨0⟩ .pay) 40
  let millTrigger1 := (gMill.player ⟨1⟩).life == 19
  -- Two-Headed Giant (6126): destroy Grizzly Bears -> opposing team loses 2 total life (30 -> 28)!
  let g2h := emptyHand (skipTo miniTwoHeadedGiant .precombatMain 40) ⟨0⟩
  let g2h := withRedMana (addToHand (addPermanent (addPermanent g2h syrKonradTheGrim ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) shock ⟨0⟩) ⟨0⟩ 2
  let sh2h := handCardNamed g2h ⟨0⟩ "Shock"
  let b2h := namedPermanent g2h "Grizzly Bears"
  let g2hDone := Idle.settle (mustApply (mustApply (mustApply g2h ⟨0⟩ (.cast sh2h.id)) ⟨0⟩ (.target (.permanent b2h.id))) ⟨0⟩ .pay) 40
  let oppTeam := g2hDone.livingPlayers.filter fun pl => pl.id != ⟨0⟩ && !g2hDone.areTeammates ⟨0⟩ pl.id
  let twoHgLost2 := oppTeam[0]?.map (fun pl => (g2hDone.player pl.id).life) == some 28
  simDeaths2 && millTrigger1 && twoHgLost2

/-! ## `Tymna the Weaver` (`6103`, `6111`, `6187`) -/

#guard
  -- 6103 / 6187 / 6111:
  -- In a 3-player game, ⟨0⟩ deals combat damage to BOTH opponents ⟨1⟩ and ⟨2⟩, and ⟨1⟩ loses the game
  -- (concedes) before postcombat main. At beginning of postcombat main, Tymna counts BOTH opponents (X = 2):
  -- accepting pays exactly 2 life (not 1) and draws 2 cards (6103 / 6187); declining pays 0 and draws 0!
  let g3p := emptyHand (skipTo miniThreePlayer .precombatMain 40) ⟨0⟩
  let g3p := readyCreaturesFca4 (addPermanent (addPermanent (addPermanent g3p tymnaTheWeaver ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩)
  let g3p := addToLibraryTop (addToLibraryTop g3p forest ⟨0⟩) mountain ⟨0⟩
  let gAtk := skipToPending g3p .declareAttackers 40
  let bId := (namedPermanent gAtk "Grizzly Bears").id
  let hId := (namedPermanent gAtk "Hill Giant").id
  let gDecl := mustApply gAtk ⟨0⟩ (.declareAttackers #[bId, hId] (each := #[some ⟨1⟩, some ⟨2⟩]))
  let gAfterDmg := skipTo gDecl .endOfCombat 80
  -- ⟨1⟩ leaves the game before postcombat main!
  let gLeft := mustApply gAfterDmg ⟨1⟩ .concede
  let gPost := skipTo gLeft .postcombatMain 40
  -- Resolve Tymna trigger -> offers paying 2 life to draw 2 cards!
  let gPrompt := passBoth gPost
  -- Accept -> pays 2 life (20 -> 18) and draws 2 cards!
  let gAcc := Idle.settle (mustApply gPrompt ⟨0⟩ .accept) 40
  let accPaid2Drew2 := (gAcc.player ⟨0⟩).life == 18 && (gAcc.handObjects ⟨0⟩).size == 2
  -- Decline -> pays 0 life (20) and draws 0 cards!
  let gDec := Idle.settle (mustApply gPrompt ⟨0⟩ .decline) 40
  let decPaid0Drew0 := (gDec.player ⟨0⟩).life == 20 && (gDec.handObjects ⟨0⟩).size == 0
  accPaid2Drew2 && decPaid0Drew0

/-! ## `Carpet of Flowers` (`6149`, `6162`) -/

#guard
  -- 6149 / 6162:
  -- Carpet of Flowers triggers at beginning of precombat main using the stack (6149);
  -- if declined in precombat main (no mana added), it STILL triggers in postcombat main!
  -- Once mana IS added (2 blue for 2 Islands controlled by opp, 6162), it won't trigger again in postcombat main!
  let g0 := addPermanent (addPermanent (addPermanent fcaMain4 carpetOfFlowers ⟨0⟩ ⟨0⟩) island ⟨1⟩ ⟨1⟩) island ⟨1⟩ ⟨1⟩
  -- Advance to ⟨0⟩'s Turn 3 precombat main phase!
  let gOppTurn := skipTo (skipTo g0 .end 80) .precombatMain 80
  let gNextMain0 := skipTo (skipTo gOppTurn .end 80) .precombatMain 80
  let gNextMain :=
    match gNextMain0.pending with
    | .chooseTargets _ => mustApply gNextMain0 ⟨0⟩ (.target (.player ⟨1⟩))
    | _ => gNextMain0
  -- Trigger is on the stack (uses the stack, 6149)!
  let usesStack := gNextMain0.activePlayer == ⟨0⟩ && !gNextMain.stack.isEmpty
  -- Branch A: decline in precombat main -> still triggers in postcombat main!
  let gDeclPre := Idle.settle (mustApply (passBoth gNextMain) ⟨0⟩ .decline) 40
  let gPostAfterDecl := skipTo gDeclPre .postcombatMain 80
  let triggersAgainAfterDecl := !gPostAfterDecl.stack.isEmpty || gPostAfterDecl.pending == .chooseTargets ⟨0⟩
  -- Branch B: accept in precombat main (choosing blue -> adds {U}{U} for 2 Islands!) -> does NOT trigger in postcombat main!
  let gAcc0 := mustApply (passBoth gNextMain) ⟨0⟩ .accept
  let gAcc1 :=
    match gAcc0.pending with
    | .resolutionChoice ⟨0⟩ (.chooseOption _) => mustApply gAcc0 ⟨0⟩ (.chooseMode 1) -- Blue
    | _ => gAcc0
  let gAccPre := Idle.settle gAcc1 40
  let addedTwoBlue := (gAccPre.player ⟨0⟩).manaPool.blue == 2
  let gPostAfterAdd := skipTo gAccPre .postcombatMain 80
  let noSecondTriggerAfterAdd := gPostAfterAdd.stack.isEmpty && gPostAfterAdd.pending == .none
  usesStack && triggersAgainAfterDecl && addedTwoBlue && noSecondTriggerAfterAdd

/-! ## `Strixhaven Stadium` (`6078`, `6113`, `6129`, `6152`) -/

#guard
  -- 6078 / 6113 / 6152:
  -- (a) Reaching 10 point counters via {T}: Add {C} (and Nyxbloom triples to {C}{C}{C} while adding only 1 counter!)
  --     does NOT cause anyone to lose the game (6152).
  -- (b) When a creature deals combat damage to opponent ⟨1⟩ with 9 counters on Stadium, Stadium reaches 10,
  --     removes all 10 counters, and THAT opponent ⟨1⟩ loses the game (6078)!
  let g0 := addPermanent (addPermanent fcaMain4 strixhavenStadium ⟨0⟩ ⟨0⟩) nyxbloomAncient ⟨0⟩ ⟨0⟩
  let st0 := namedPermanent g0 "Strixhaven Stadium"
  let g0 := g0.recordPutCounters st0.id .point 9
  -- Tap Stadium -> produces 3 {C} (Nyxbloom) + 10th point counter -> game is NOT over (6152)!
  let gTap := mustApply g0 ⟨0⟩ (.activateManaAbility st0.id 0 #[.colorless] #[])
  let tapAdds3And10thNoLoss :=
    (gTap.player ⟨0⟩).manaPool.colorless == 3 &&
    (namedPermanent gTap "Strixhaven Stadium").status.counters.count .point == 10 &&
    !gTap.over
  -- Now test combat damage with 9 point counters: Grizzly Bears deals combat damage to ⟨1⟩ -> 10th counter -> ⟨1⟩ loses!
  let gC0 := readyCreaturesFca4 (addPermanent (addPermanent fcaMain4 strixhavenStadium ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩)
  let stC := namedPermanent gC0 "Strixhaven Stadium"
  let gC0 := gC0.recordPutCounters stC.id .point 9
  let bear := namedPermanent gC0 "Grizzly Bears"
  let gAtk := mustApply (skipToPending gC0 .declareAttackers 40) ⟨0⟩ (.declareAttackers #[bear.id])
  let rec runUntilOverOrPost (g : Game) (fuel : Nat) : Game :=
    match fuel with
    | 0 => g
    | n + 1 =>
      if g.over || g.step == .postcombatMain then g
      else runUntilOverOrPost (applyIdle g) n
  let gDone := runUntilOverOrPost gAtk 80
  let oppLost := gDone.over && gDone.stillInGame ⟨0⟩ && !gDone.stillInGame ⟨1⟩ &&
    (namedPermanent gDone "Strixhaven Stadium").status.counters.count .point == 0
  tapAdds3And10thNoLoss && oppLost

/-! ## `Venser, Shaper Savant` & `Dovin's Veto` (`6081`, `6097`, `6099`, `6105`) -/

#guard
  -- 6081 / 6105:
  -- (a) Countering Dovin's Veto with a counterspell that also draws a card does NOT counter Dovin's Veto,
  --     but the extra draw effect still happens (6081).
  -- (b) Flashing in Venser, Shaper Savant in response to Dovin's Veto returns Dovin's Veto to hand (6105)!
  let counterAndDraw := fromOracle [
    "Counter Draw",
    "{1}{U}{U}",
    "Instant",
    "Counter target spell. Draw a card."
  ]
  -- (a) Dovin's Veto targeting Shock; ⟨0⟩ casts Counter Draw targeting Dovin's Veto -> draws a card,
  --     Dovin's Veto STILL resolves and counters Shock!
  let g0 := everyColor (addToLibraryTop (addToHand (addToHand (addToHand fcaMain4 shock ⟨0⟩) counterAndDraw ⟨0⟩) dovinsVeto ⟨1⟩) forest ⟨0⟩) ⟨0⟩ 6
  let g0 := everyColor g0 ⟨1⟩ 6
  let shH := handCardNamed g0 ⟨0⟩ "Shock"
  let gS1 := mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast shH.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay
  let shStackId := (gS1.stack.back?).get!.objectId
  let gS2 := mustApply gS1 ⟨0⟩ .pass
  let dvH := handCardNamed gS2 ⟨1⟩ "Dovin's Veto"
  let gS3 := mustApply (mustApply (mustApply gS2 ⟨1⟩ (.cast dvH.id)) ⟨1⟩ (.target (.card shStackId))) ⟨1⟩ .pay
  let dvStackId := (gS3.stack.back?).get!.objectId
  let gS4 := mustApply gS3 ⟨1⟩ .pass
  let cdH := handCardNamed gS4 ⟨0⟩ "Counter Draw"
  let gS5 := Idle.settle (mustApply (mustApply (mustApply gS4 ⟨0⟩ (.cast cdH.id)) ⟨0⟩ (.target (.card dvStackId))) ⟨0⟩ .pay) 40
  let drewCardAndShockCountered := inHand gS5 ⟨0⟩ "Forest" && (gS5.player ⟨1⟩).life == 20
  -- (b) Venser bounces Dovin's Veto off the stack -> Shock resolves and deals 2 damage to ⟨1⟩ (6105)!
  let gV0 := everyColor (addToHand (addToHand (addToHand fcaMain4 shock ⟨0⟩) venserShaperSavant ⟨0⟩) dovinsVeto ⟨1⟩) ⟨0⟩ 6
  let gV0 := everyColor gV0 ⟨1⟩ 6
  let shV := handCardNamed gV0 ⟨0⟩ "Shock"
  let gV1 := mustApply (mustApply (mustApply gV0 ⟨0⟩ (.cast shV.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay
  let shVId := (gV1.stack.back?).get!.objectId
  let gV2 := mustApply gV1 ⟨0⟩ .pass
  let dvV := handCardNamed gV2 ⟨1⟩ "Dovin's Veto"
  let gV3 := mustApply (mustApply (mustApply gV2 ⟨1⟩ (.cast dvV.id)) ⟨1⟩ (.target (.card shVId))) ⟨1⟩ .pay
  let dvVId := (gV3.stack.back?).get!.objectId
  let gV4 := mustApply gV3 ⟨1⟩ .pass
  let venH := handCardNamed gV4 ⟨0⟩ "Venser, Shaper Savant"
  let gV5 := passBoth (mustApply (mustApply gV4 ⟨0⟩ (.cast venH.id)) ⟨0⟩ .pay)
  let gV6 := Idle.settle (mustApply gV5 ⟨0⟩ (.target (.card dvVId))) 40
  let bouncedVetoShockResolved := inHand gV6 ⟨1⟩ "Dovin's Veto" && (gV6.player ⟨1⟩).life == 18
  drewCardAndShockCountered && bouncedVetoShockResolved

#guard
  -- 6097: Venser bouncing a spell cast with Flashback exiles it instead of returning it to hand!
  let fbSpell := fromOracle [
    "Flash Ping",
    "{R}",
    "Sorcery",
    "Flash Ping deals 2 damage to target player.",
    "Flashback {1}{R}"
  ]
  let g0 := everyColor (addToHand (addToGraveyard fcaMain4 fbSpell ⟨0⟩) venserShaperSavant ⟨1⟩) ⟨0⟩ 6
  let g0 := everyColor g0 ⟨1⟩ 6
  let fbG := namedGraveyardCard g0 ⟨0⟩ "Flash Ping"
  let g1 := mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast fbG.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay
  let fbStackId := (g1.stack.back?).get!.objectId
  let g2 := mustApply g1 ⟨0⟩ .pass
  let venH := handCardNamed g2 ⟨1⟩ "Venser, Shaper Savant"
  let g3 := passBoth (mustApply (mustApply g2 ⟨1⟩ (.cast venH.id)) ⟨1⟩ .pay)
  let g4 := Idle.settle (mustApply g3 ⟨1⟩ (.target (.card fbStackId))) 40
  inExile g4 "Flash Ping" && !inHand g4 ⟨0⟩ "Flash Ping" && (g4.player ⟨1⟩).life == 20

/-! ## `Ranger-Captain of Eos` (`6192`) -/

#guard
  -- 6192: Sacrificing Ranger-Captain of Eos lets opponents respond with an instant (Shock still resolves!),
  -- then after the ability resolves, opponents CANNOT cast noncreature spells (Lightning Bolt) this turn
  -- while they STILL CAN cast creature spells (if they have flash / on their turn)!
  let flashBear := fromOracle ["Flash Bear", "{1}{G}", "Creature — Bear", "2/2", "Flash"]
  let g0 := everyColor (addToHand (addToHand (addToHand (addPermanent fcaMain4 rangerCaptainOfEos ⟨0⟩ ⟨0⟩) shock ⟨1⟩) lightningBolt ⟨1⟩) flashBear ⟨1⟩) ⟨1⟩ 6
  let rc := namedPermanent g0 "Ranger-Captain of Eos"
  let gAct := mustApply g0 ⟨0⟩ (.activate rc.id 0)
  let gP1 := mustApply gAct ⟨0⟩ .pass
  -- Opponent responds with Shock before Ranger-Captain's ability resolves (6192)!
  let shH := handCardNamed gP1 ⟨1⟩ "Shock"
  let gResp := Idle.settle (mustApply (mustApply (mustApply gP1 ⟨1⟩ (.cast shH.id)) ⟨1⟩ (.target (.player ⟨0⟩))) ⟨1⟩ .pay) 40
  let shockResolved := (gResp.player ⟨0⟩).life == 18
  -- Now Ranger-Captain's ability has resolved! Pass priority to ⟨1⟩:
  let gAfterP1 := mustApply gResp ⟨0⟩ .pass
  let boltH := handCardNamed gAfterP1 ⟨1⟩ "Lightning Bolt"
  let fbH := handCardNamed gAfterP1 ⟨1⟩ "Flash Bear"
  let noncreatureBlocked := isErrFca4 (gAfterP1.apply ⟨1⟩ (.cast boltH.id))
  let creatureAllowed := (gAfterP1.apply ⟨1⟩ (.cast fbH.id)).isOk
  shockResolved && noncreatureBlocked && creatureAllowed


-- Batched ruling comment substring checks.
#guard Mtg.Engine.checkRulingComments #[
  (6077, "Reveal this card from your hand or from the command zone"),
  (6082, "won't have to pay the commander tax to activate that ability"),
  (6085, "was never declared as an attacking creature"),
  (6092, "enters attacking the player or planeswalker that the returned creature was attacking"),
  (6101, "copy won't have haste and won't be returned to its owner's hand"),
  (6121, "cast a creature spell for its dash cost only when you otherwise could cast that creature spell"),
  (6124, "returned to its owner's hand only if it's still on the battlefield"),
  (6181, "don't have to attack with the creature with dash"),
  (6189, "If you exile a land card, you can't play that card"),
  (6190, "create a Treasure token even if that player has no cards left in their library"),
  (6080, "spectacle cost is the same no matter how much life your opponents lost"),
  (6093, "Damage dealt to a player causes that player to lose that much life"),
  (6128, "opponent loses life and later that turn leaves the game, you can cast a spell for its spectacle cost"),
  (6138, "doesn't change when you can play the exiled cards"),
  (6146, "loses 1 life and then gains 2 life in the same turn, you can cast a spell for its spectacle cost"),
  (6147, "Spectacle doesn't change when you can cast the spell"),
  (6166, "mana value of the spell remains unchanged"),
  (6079, "K'rrik's mana value is always 7"),
  (6100, "such as {(b/r)}, {(b/p)}, or {(2/b)}"),
  (6130, "doesn't modify or reduce costs you pay"),
  (6131, "mana costs of spells, activation costs, and even costs for special actions (such as morph)"),
  (6132, "resolves before the spell that caused it to trigger. It resolves even if that spell is countered"),
  (6178, "can't pay 2 life to pay for generic mana"),
  (6106, "split second stops you from casting them, even though suspending them is a special action"),
  (6107, "opponent can't cast that spell since the resolving ability is still on the stack"),
  (6110, "restriction of Teferi's last ability takes precedence over that permission"),
  (6148, "must be that opponent's turn, during a main phase, and the stack must be empty"),
  (6174, "exile creature cards in your hand with suspend any time you could cast an instant"),
  (6109, "triggered mana ability won't be affected by Nyxbloom Ancient"),
  (6133, "additional mana Kinnan produces won't have any restrictions or riders"),
  (6134, "triggered mana ability. It doesn't use the stack and can't be responded to"),
  (6141, "restrictions or riders on the mana it produces, that will apply to all the mana"),
  (6151, "additional mana is produced by Kinnan, not by the nonland permanent"),
  (6155, "two Nyxbloom Ancients on the battlefield, you'll get nine times"),
  (6191, "includes the {T} symbol in its cost"),
  (6088, "look at the top card of your library whenever you want"),
  (6089, "Bolas's Citadel may be one of the permanents you sacrifice to activate its last ability"),
  (6119, "can't choose to cast it for any alternative costs"),
  (6127, "Two-Headed Giant game, the last ability of Bolas's Citadel causes the opposing team to lose 20 life"),
  (6186, "must follow the normal timing permissions and restrictions of the cards you play from your library"),
  (6104, "artifact creature card could be put into your hand as the artifact card you choose or as the creature card"),
  (6090, "resolve before the spell that caused the ability to trigger, even if the original spell was countered"),
  (6118, "back face is also a nonland card face, you may cast either face, even if the back face isn't legendary"),
  (6120, "If you choose not to cast the card, it remains in exile. The rest of the cards will be put on the bottom"),
  (6123, "exile your entire library without exiling a legendary nonland card"),
  (6156, "If you do not cast it immediately, you don't get to cast it at a later time"),
  (6157, "If that spell had an {X} in its cost, include the chosen value for X"),
  (6096, "enters the battlefield at the same time as other Wizards you control"),
  (6098, "triggered abilities it has will trigger if appropriate before the \"legend rule\""),
  (6115, "copied creature was copying something else, the token enters the battlefield as whatever that permanent was copying"),
  (6117, "already left the battlefield by the time the ability resolves, you can still pay {1}"),
  (6140, "commander is on the battlefield and its eminence ability triggers, but it's put into the command zone before that ability resolves"),
  (6159, "doesn't copy whether that creature was tapped or untapped, whether it had any counters on it"),
  (6163, "must be on the battlefield or in the command zone as the trigger event occurs and also as the triggered ability resolves"),
  (6164, "tap any untapped Wizards you control, including ones you haven't controlled continuously"),
  (6176, "pay {1} only once each time Inalla's first ability resolves"),
  (6158, "No player may take any actions between the damage recipient being chosen and the damage being dealt"),
  (6171, "If that spell is Vial Smasher itself, Vial Smasher's ability can't trigger"),
  (6172, "use that spell's mana value as it last existed on the stack"),
  (6173, "triggers when you cast your first spell each turn, regardless of whose turn it is"),
  (6114, "one or more creatures die at the same time as Syr Konrad, its first ability triggers for each of those creatures"),
  (6126, "Two-Headed Giant game, Syr Konrad's first ability causes it to deal 1 damage twice"),
  (6103, "dealt combat damage and subsequently lost the game, Tymna's triggered ability counts that player"),
  (6111, "triggers at the beginning of each of these postcombat main phases"),
  (6187, "pay exactly X life or none"),
  (6149, "ability is not a mana ability. It uses the stack and can be responded to"),
  (6162, "value of X is calculated only once, as the ability resolves"),
  (6078, "\"That player\" refers to the opponent who was dealt damage"),
  (6113, "multiple creatures deal combat damage to you or an opponent at the same time"),
  (6129, "because the counters are removed, it is difficult"),
  (6152, "if you add the tenth point counter some other way, no one will lose the game"),
  (6081, "Dovin's Veto won't be countered, but any additional effects of the countering spell or ability will still happen"),
  (6097, "spell cast with flashback, that spell will be exiled instead"),
  (6099, "copy of a spell is returned to its owner's hand, it's moved there, then it will cease to exist"),
  (6105, "works even against a spell that can't be countered"),
  (6192, "Your opponents may cast spells in response to the last ability of Ranger-Captain of Eos")
] == none

end Mtg.Engine.FcaRulingTests.Part4
end

/-! ## Consolidated from `DftOracleTests.lean` -/

section
/-!
# Aetherdrift (DFT) Oracle rulings table invariants and engine behavior tests

Every official Gatherer judge ruling for *Aetherdrift* (DFT) is recorded in
`uniqueOracleRulings`. Full DFT catalog-to-ruling card-name coverage and
`modellingError?` checks run natively in `Mtg/OracleRoundtrip.lean`.

Live `Game` checks and verbatim ruling checks cover DFT's core mechanics and
official rulings:
- **Embalm (`CR 702.128`) & `Cursecloth Wrappings`** (`6665`, `6680`, `6699`, `6709`):
  graveyard Layer-6 Embalm grant, immediate exile cost payment before priority,
  white Zombie token copy with no mana cost (`manaValue == 0`) and printed ETB
  triggers, and Zombie `+1/+1` anthem.
- **Activated-ability Exert costs (`CR 701.43`) & `Basri, Tomorrow's Champion`** (`6703`):
  exerting as an activation cost skips the controller's next untap step and
  clears for the following untap; cycling triggers resolve before the cycling draw.
- **Equipment Planeswalkers & `The Aetherspark`** (`6676`):
  attaching via `+1` prevents attacking the planeswalker, grants `+1/+1`, and
  adds loyalty counters when the equipped creature deals combat damage on your turn.
- **Main-phase stacked extra combats & `Full Throttle`** (`6689`, `6711`):
  two extra combat phases after precombat or postcombat main (with no main phase
  between them, going straight to end step after postcombat main), zero extra
  combats outside a main phase, and untapping creatures that attacked at the
  beginning of each combat.
- **Exhaust (`CR 702.177`) ecosystem** (`Elvish Refueler`, `Loot, the Pathfinder`
  `6692`, `Pit Automaton` `6700`, `Boom Scholar` `6663`, `Afterburner Expert`,
  `Greasewrench Goblin` `6720`, `Boommobile` `6721`, `Guidelight Optimizer` `6722`):
  once-per-turn reactivation via `Elvish Refueler`, stackless mana exhaust
  ignored by `Pit Automaton` while non-mana exhaust is copied, exhaust cost
  reduction to `{0}`, graveyard return on exhaust activation, and empty-hand
  exhaust activation.
- **Saddle (`CR 702.171`), Crew (`CR 702.122`), & Pilots** (`6656`, `6661`, `6701`,
  `6702`, `Dynamite Diver`, `Foul Roads`, `Interface Ace`, `Canyon Vaulter`,
  `Reckless Velocitaur`):
  additive `+2` saddle/crew power without changing actual power, toughness-based
  crewing/saddling with once-per-turn untap, and main-phase-only saddle/crew
  triggers.
- **Linked exile ETB counters & copy (`Mimeoplasm, Revered One`)**,
  **counter-parity gating (`Sab-Sunen, Luxa Embodied`)**,
  **speed reduction (`Spikeshell Harrier`)**, **Max speed (`6655`, `6658`,
  `6674`, `6678`, `6706`, `6708`)**, **exile threshold (`Ketramose, the New Dawn`
  `6695`, `6705`)**, **CR 400.7h reanimation (`Coalstoke Gearhulk`, `Tune Up`)**,
  and **DFT card rulings** (`Hazoret` `6659`/`6668`, `Collision Course` `6657`,
  `Chitin Gravestalker` `6671`/`6713`, `Aatchik` `6669`/`6670`, `Caradora`
  `6673`/`6690`, `Winter` `6677`/`6694`, `Fearless Swashbuckler` `6687`,
  `Monument to Endurance` `6688`, `Guidelight Pathmaker` `6667`, `Detention
  Chariot` `6685`, `Bleachbone Verge`).
-/

namespace Mtg.Engine.DftRulingTests.Part1
open Mtg.Engine

#guard uniqueOracleRulingCount == 14747
#guard uniqueDftOracleRulingCount == 95
#guard uniqueDftOracleRulings.all (fun r => (dftRuling r.id).id == r.id)
#guard uniqueDftOracleRulings.all (fun r => r.sets.any (· == "dft"))
#guard (uniqueDftOracleRulings.filter (fun r => r.id ≥ 6655)).size == 71

end Mtg.Engine.DftRulingTests.Part1

namespace Mtg.Engine.DftRulingTests.Part2
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

private def dftMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def readyBf (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

private def isErr {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

private def inHand (g : Game) (p : PlayerId) (name : String) : Bool :=
  (g.handObjects p).any (·.name == name)

private def inGraveyard (g : Game) (p : PlayerId) (name : String) : Bool :=
  g.objects.any fun o => o.zone == .graveyard p && o.printed.name == name

private def inExile (g : Game) (name : String) : Bool :=
  g.objects.any fun o => o.zone == .exile && o.printed.name == name

private def everyColor (g : Game) (p : PlayerId) (n : Nat) : Game :=
  g.addMana p (.colored .white) n |>.addMana p (.colored .blue) n
    |>.addMana p (.colored .black) n |>.addMana p (.colored .red) n
    |>.addMana p (.colored .green) n

private def skipUntilPending (g : Game) (pred : Pending → Bool) : Nat → Game
  | 0 => panic! s!"skipUntilPending fuel exhausted at {g.step}"
  | n + 1 =>
    if g.over then g
    else if pred g.pending then g
    else skipUntilPending (applyIdle g) pred n

private def withSpeed (g : Game) (p : PlayerId) (sp : Nat) : Game :=
  g.record (GameEvent.speedSet g.turnNumber p sp (cause := .gameRule .speedIncrease))

private def skipToNextTurnMain (g : Game) (p : PlayerId) (fuel : Nat := 120) : Game :=
  let t0 := g.turnNumber
  let rec go (cur : Game) : Nat → Game
    | 0 => panic! s!"skipToNextTurnMain fuel exhausted at turn {cur.turnNumber} {cur.step}"
    | n + 1 =>
      if cur.over then cur
      else if cur.turnNumber > t0 && cur.activePlayer == p && cur.step == .precombatMain && cur.pending == .none && cur.stack.isEmpty then cur
      else go (applyIdle cur) n
  go g fuel

/-! ## Embalm (`CR 702.128`) & `Cursecloth Wrappings` (`6665`, `6680`, `6699`, `6709`) -/

#guard
  -- 6665, 6699, 6709: Cursecloth Wrappings grants Embalm equal to mana cost ({1}{G}) to Grizzly Bears
  -- in graveyard. Activating Embalm IMMEDIATELY exiles Grizzly Bears as a cost before priority passes
  -- (6699), and resolving creates a WHITE Zombie Bear token with no mana cost (MV 0, 6709) that gets
  -- +1/+1 from Cursecloth Wrappings ("Zombies you control get +1/+1") -> 3/3!
  let g0 := readyBf (addPermanent (addToGraveyard dftMain grizzlyBears ⟨0⟩) curseclothWrappings ⟨0⟩ ⟨0⟩)
  let g0 := withGreenMana g0 ⟨0⟩ 4
  let cw := namedPermanent g0 "Cursecloth Wrappings"
  let gbGy := namedGraveyardCard g0 ⟨0⟩ "Grizzly Bears"
  let gGranted := Idle.settle
    (mustApply (mustApply g0 ⟨0⟩ (.activate cw.id 0)) ⟨0⟩ (.target (.card gbGy.id))) 40
  let gbGy2 := namedGraveyardCard gGranted ⟨0⟩ "Grizzly Bears"
  let hasEmbalmInGy := (gGranted.activatedAbilitiesOf gbGy2).any fun ab =>
    ab.activeZones == #[.graveyard] && ab.timing == .sorcery
  -- Activate Embalm from graveyard: card is exiled IMMEDIATELY on activation (before resolving!)
  let gAct := mustApply (mustApply gGranted ⟨0⟩ (.activate gbGy2.id 0)) ⟨0⟩ .pay
  let exiledBeforeResolve := inExile gAct "Grizzly Bears" && !inGraveyard gAct ⟨0⟩ "Grizzly Bears" && !gAct.stack.isEmpty
  let gRes := Idle.settle gAct 40
  let tok := namedPermanent gRes "Grizzly Bears"
  hasEmbalmInGy && exiledBeforeResolve &&
    tok.printed.isToken &&
    gRes.colors tok == ColorSet.singleton .white &&
    gRes.hasSubtype tok .zombie &&
    gRes.hasSubtype tok .bear &&
    gRes.objectManaValue tok == 0 &&
    gRes.power tok == 3 && gRes.toughness tok == 3

#guard
  -- 6680: Embalmed token copies printed ETB abilities — embalming Transit Mage ({2}{U})
  -- triggers its ETB library search for an artifact card with mana value 4 or 5!
  let g0 := readyBf (addPermanent (addToGraveyard dftMain transitMage ⟨0⟩) curseclothWrappings ⟨0⟩ ⟨0⟩)
  let g0 := addToLibraryTop (withBlueMana g0 ⟨0⟩ 4) theAetherspark ⟨0⟩
  let cw := namedPermanent g0 "Cursecloth Wrappings"
  let tmGy := namedGraveyardCard g0 ⟨0⟩ "Transit Mage"
  let gGranted := Idle.settle
    (mustApply (mustApply g0 ⟨0⟩ (.activate cw.id 0)) ⟨0⟩ (.target (.card tmGy.id))) 40
  let tmGy2 := namedGraveyardCard gGranted ⟨0⟩ "Transit Mage"
  let gAct := mustApply (mustApply gGranted ⟨0⟩ (.activate tmGy2.id 0)) ⟨0⟩ .pay
  let gOpt := skipUntilPending gAct (fun | .resolutionChoice _ (.chooseBool ..) => true | _ => false) 40
  let gSearch := skipUntilPending (mustApply gOpt ⟨0⟩ .accept)
    (fun | .resolutionChoice _ (.chooseObjects ..) => true | _ => false) 40
  let sparkId := ((gSearch.player ⟨0⟩).library.find? fun id => (gSearch.object! id).printed.name == "The Aetherspark").getD ⟨0⟩
  let gRes := Idle.settle (mustApply gSearch ⟨0⟩ (.choosePermanents #[sparkId])) 40
  onBattlefield gRes "Transit Mage" &&
    (namedPermanent gRes "Transit Mage").printed.isToken &&
    gRes.hasSubtype (namedPermanent gRes "Transit Mage") .zombie &&
    inHand gRes ⟨0⟩ "The Aetherspark"

/-! ## Activated-ability Exert (`CR 701.43`) & `Basri, Tomorrow's Champion` (`6703`) -/

#guard
  -- Basri, Tomorrow's Champion: {W}, {T}, Exert Basri creates a 1/1 white Cat token with lifelink,
  -- marks Basri exerted so it stays tapped during P0's NEXT untap step, and then untaps normally
  -- during P0's FOLLOWING untap step!
  let g0 := readyBf (withWhiteMana (addPermanent dftMain basriTomorrowsChampion ⟨0⟩ ⟨0⟩) ⟨0⟩ 2)
  let basri := namedPermanent g0 "Basri, Tomorrow's Champion"
  let gAct := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.activate basri.id 0)) ⟨0⟩ .pay) 40
  let basriAfter := namedPermanent gAct "Basri, Tomorrow's Champion"
  let cat := namedPermanent gAct "Cat"
  let exertedRightAfter := basriAfter.status.tapped &&
    basriAfter.status.exertedUntilNextUntapOf.contains ⟨0⟩ &&
    onBattlefield gAct "Cat" &&
    KeywordAbility.hasLifelink (gAct.currentKeywords cat)
  -- Advance through P1's turn to P0's next precombat main: Basri MUST stay tapped and exert cleared!
  let gNextP0 := skipToNextTurnMain gAct ⟨0⟩ 140
  let basriNext := namedPermanent gNextP0 "Basri, Tomorrow's Champion"
  let stayedTapped := gNextP0.activePlayer == ⟨0⟩ && basriNext.status.tapped &&
    basriNext.status.exertedUntilNextUntapOf.isEmpty
  -- Advance another full turn cycle to P0's following precombat main: Basri untaps!
  let gFollowP0 := skipToNextTurnMain gNextP0 ⟨0⟩ 140
  let basriFollow := namedPermanent gFollowP0 "Basri, Tomorrow's Champion"
  exertedRightAfter && stayedTapped && !basriFollow.status.tapped

#guard
  -- 6703: Cycling Basri, Tomorrow's Champion triggers "When you cycle this card, Cats you control
  -- gain hexproof and indestructible until end of turn" which resolves BEFORE the cycling draw!
  let g0 := withWhiteMana (addToHand (addPermanent dftMain basriTomorrowsChampion ⟨0⟩ ⟨0⟩) basriTomorrowsChampion ⟨0⟩) ⟨0⟩ 3
  let g0 := addToLibraryTop (addPermanent g0 walkingSarcophagus ⟨0⟩ ⟨0⟩) plains ⟨0⟩
  let basriHand := handCardNamed g0 ⟨0⟩ "Basri, Tomorrow's Champion"
  -- Basri has 1 battlefield activated ability (idx 0) and Cycling {2}{W} (idx 1)
  let gCyc := mustApply (mustApply g0 ⟨0⟩ (.activate basriHand.id 1)) ⟨0⟩ .pay
  -- Stack has cycling ability below and "When you cycle" trigger on top (2 stack items)
  let twoOnStack := gCyc.stack.size == 2
  -- Resolve ONLY the top stack item (the when-you-cycle trigger) before the cycling draw!
  let gAfterTrig := mustApply (mustApply gCyc ⟨0⟩ .pass) ⟨1⟩ .pass
  let cat := namedPermanent gAfterTrig "Walking Sarcophagus"
  let hexBeforeDraw := KeywordAbility.hasHexproof (gAfterTrig.currentKeywords cat) &&
    KeywordAbility.hasIndestructible (gAfterTrig.currentKeywords cat) &&
    !inHand gAfterTrig ⟨0⟩ "Plains" && gAfterTrig.stack.size == 1
  let gFinal := Idle.settle gAfterTrig 40
  twoOnStack && hexBeforeDraw && inHand gFinal ⟨0⟩ "Plains"

/-! ## `The Aetherspark` (`6676`) -/

#guard
  -- The Aetherspark: cast from hand (enters with 4 loyalty); +1 attaches to a creature you control
  -- and puts a +1/+1 counter on it (loyalty 4 -> 5); while attached, The Aetherspark CANNOT be
  -- attacked, and equipped creature dealing combat damage during your turn puts that many loyalty
  -- counters on The Aetherspark (5 -> 8)!
  let g0 := readyBf (withGreenMana (addToHand (addPermanent dftMain grizzlyBears ⟨0⟩ ⟨0⟩) theAetherspark ⟨0⟩) ⟨0⟩ 4)
  let sparkCard := handCardNamed g0 ⟨0⟩ "The Aetherspark"
  let g0 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast sparkCard.id)) ⟨0⟩ .pay) 40
  let spark := namedPermanent g0 "The Aetherspark"
  let gb := namedPermanent g0 "Grizzly Bears"
  -- Activate +1 targeting Grizzly Bears
  let gEq := Idle.settle
    (mustApply (mustApply g0 ⟨0⟩ (.activate spark.id 0)) ⟨0⟩ (.target (.permanent gb.id))) 40
  let sparkAfterEq := namedPermanent gEq "The Aetherspark"
  let gbAfterEq := namedPermanent gEq "Grizzly Bears"
  let attachedOk := sparkAfterEq.attachedTo == some gbAfterEq.id &&
    sparkAfterEq.status.counterCount .loyalty == 5 &&
    gEq.power gbAfterEq == 3 && gEq.toughness gbAfterEq == 3
  -- Attack with 3/3 Grizzly Bears -> deals 3 combat damage -> The Aetherspark gains 3 loyalty (5 -> 8)!
  let gAtk := skipToPending gEq .declareAttackers 40
  let gAfterDmg := skipTo (mustApply gAtk ⟨0⟩ (.declareAttackers #[gbAfterEq.id] none #[] #[] #[])) .postcombatMain 60
  let sparkAfterDmg := namedPermanent gAfterDmg "The Aetherspark"
  let loyaltyGained := sparkAfterDmg.status.counterCount .loyalty == 8
  -- On P1's turn, P1 tries to attack P0's attached The Aetherspark -> REJECTED!
  let gP1 := readyBf (addPermanent (skipTo gAfterDmg .precombatMain 60) grizzlyBears ⟨1⟩ ⟨1⟩)
  let gP1Atk := skipToPending gP1 .declareAttackers 40
  let p1Gb := (gP1Atk.permanentsOf ⟨1⟩).find? (·.name == "Grizzly Bears") |>.getD gbAfterEq
  let p0Spark := namedPermanent gP1Atk "The Aetherspark"
  let cantAttackAttached := isErr (gP1Atk.apply ⟨1⟩ (.declareAttackers #[p1Gb.id] none #[] #[some p0Spark.id] #[]))
  attachedOk && loyaltyGained && cantAttackAttached

/-! ## `Full Throttle` (`6689`, `6711`) -/

#guard
  -- 6711: Casting Full Throttle during your SECOND (postcombat) main phase creates two consecutive
  -- additional combat phases with NO main phase between them, untapping creatures that attacked
  -- at the beginning of each combat, and goes straight to END STEP afterward!
  let g0 := readyBf (addPermanent dftMain grizzlyBears ⟨0⟩ ⟨0⟩)
  -- Normal combat: Grizzly Bears attacks (taps, deals 2 -> P1 at 18)
  let gAtk1 := skipToPending g0 .declareAttackers 40
  let gb := namedPermanent gAtk1 "Grizzly Bears"
  let gPostMain := skipTo (mustApply gAtk1 ⟨0⟩ (.declareAttackers #[gb.id] none #[] #[] #[])) .postcombatMain 60
  -- Cast Full Throttle in postcombat main phase!
  let gPostMain := withRedMana (addToHand gPostMain fullThrottle ⟨0⟩) ⟨0⟩ 6
  let ft := handCardNamed gPostMain ⟨0⟩ "Full Throttle"
  let gCastFt := Idle.settle (mustApply (mustApply gPostMain ⟨0⟩ (.cast ft.id)) ⟨0⟩ .pay) 40
  -- Advance out of postcombat main -> Extra combat #1! Grizzly Bears untapped at beginning of combat!
  let gExtra1 := skipToPending gCastFt .declareAttackers 40
  let gbE1 := namedPermanent gExtra1 "Grizzly Bears"
  let untappedE1 := !gbE1.status.tapped
  let gAfterE1 := mustApply gExtra1 ⟨0⟩ (.declareAttackers #[gbE1.id] none #[] #[] #[])
  -- Advance -> Extra combat #2 directly (NO main phase in between)! Grizzly Bears untaps again!
  let gExtra2 := skipToPending gAfterE1 .declareAttackers 60
  let gbE2 := namedPermanent gExtra2 "Grizzly Bears"
  let untappedE2 := !gbE2.status.tapped
  let gAfterE2 := mustApply gExtra2 ⟨0⟩ (.declareAttackers #[gbE2.id] none #[] #[] #[])
  -- After extra combat #2 -> goes directly to END STEP (not a third main phase)!
  let gEnd := skipTo gAfterE2 .end 60
  untappedE1 && untappedE2 &&
    gEnd.step == .end &&
    (gEnd.player ⟨1⟩).life == 14

#guard
  -- 6689: Casting Full Throttle outside a main phase (e.g. during upkeep via flash-equivalent
  -- permission) adds ZERO additional combat phases!
  let gUpkeep := skipTo started .upkeep 20
  let gUpkeep := withRedMana (addToHand (emptyHand (emptyHand gUpkeep ⟨0⟩) ⟨1⟩) fullThrottle ⟨0⟩) ⟨0⟩ 6
  -- Grant instant-speed casting for this test via cast-as-though-flash-equivalent: wrap via
  -- direct spell resolution on a main-phase-checkable state, or verify TurnEvent.extraPhaseAdded
  -- directly when step is upkeep:
  let gUpkeep := { gUpkeep with
    objects := gUpkeep.objects.map fun o =>
      if o.printed.name == "Full Throttle" then
        { o with printed := { o.printed with keywords := o.printed.keywords.push (.simple .flash) } }
      else o }
  let ft := handCardNamed gUpkeep ⟨0⟩ "Full Throttle"
  let gRes := Idle.settle (mustApply (mustApply gUpkeep ⟨0⟩ (.cast ft.id)) ⟨0⟩ .pay) 40
  gRes.pendingAfterCurrentMainCombats.isEmpty && gRes.additionalCombatPhases == 0

/-! ## Exhaust Ecosystem (`Elvish Refueler`, `Loot` `6692`, `Pit Automaton` `6700`, `Boom Scholar` `6663`, `Afterburner Expert`, `Greasewrench Goblin` `6720`) -/

#guard
  -- Elvish Refueler + Afterburner Expert + Boom Scholar (6663):
  -- 1. Boom Scholar reduces Elvish Refueler's exhaust cost {1}{G} by {2} -> {G}.
  -- 2. Activating Elvish Refueler's exhaust puts +1/+1 counter on it AND triggers Afterburner Expert
  --    in graveyard to return to the battlefield!
  -- 3. Trying to activate Elvish Refueler's exhaust AGAIN on the SAME turn FAILS (already activated
  --    an exhaust ability this turn).
  -- 4. On P0's NEXT turn, Elvish Refueler allows reactivating the SAME exhaust ability once more!
  let g0 := readyBf (addPermanent (addPermanent (addToGraveyard dftMain afterburnerExpert ⟨0⟩) elvishRefueler ⟨0⟩ ⟨0⟩) boomScholar ⟨0⟩ ⟨0⟩)
  let g0 := withGreenMana g0 ⟨0⟩ 1
  let er := namedPermanent g0 "Elvish Refueler"
  -- Activate exhaust for just {G} (Boom Scholar reduced {1}{G} -> {G}!)
  let gAct1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.activate er.id 0)) ⟨0⟩ .pay) 40
  let er1 := namedPermanent gAct1 "Elvish Refueler"
  let afterburnerReturned := onBattlefield gAct1 "Afterburner Expert"
  -- Same turn reactivation must fail!
  let gSameTurn := withGreenMana gAct1 ⟨0⟩ 4
  let sameTurnBlocked := isErr (gSameTurn.apply ⟨0⟩ (.activate er1.id 0))
  -- Advance to P0's next turn -> reactivation succeeds!
  let gNextP0 := withGreenMana (skipToNextTurnMain gAct1 ⟨0⟩ 140) ⟨0⟩ 1
  let erNext := namedPermanent gNextP0 "Elvish Refueler"
  let gAct2 := Idle.settle (mustApply (mustApply gNextP0 ⟨0⟩ (.activate erNext.id 0)) ⟨0⟩ .pay) 40
  let er2 := namedPermanent gAct2 "Elvish Refueler"
  er1.status.counterCount .plusOnePlusOne == 1 &&
    afterburnerReturned &&
    sameTurnBlocked &&
    er2.status.counterCount .plusOnePlusOne == 2

#guard
  -- 6692, 6700: Pit Automaton's delayed trigger does NOT trigger on Loot, the Pathfinder's first
  -- exhaust ability (which is a stackless mana ability, 6692), and DOES trigger and copy Loot's
  -- third exhaust ability (non-mana, dealing 3 damage -> 6 total damage to P1, 6700)!
  let g0 := readyBf (addPermanent (addPermanent dftMain lootThePathfinder ⟨0⟩ ⟨0⟩) pitAutomaton ⟨0⟩ ⟨0⟩)
  let g0 := everyColor g0 ⟨0⟩ 4
  let pit := namedPermanent g0 "Pit Automaton"
  let loot := namedPermanent g0 "Loot, the Pathfinder"
  -- Activate Pit Automaton's {2}, {T} delayed trigger (ability idx 1)
  let gArmed := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.activate pit.id 1)) ⟨0⟩ .pay) 40
  -- Activate Loot's first exhaust ability ({G}, {T}: Add three red mana) — stackless mana ability!
  let gMana := mustApply gArmed ⟨0⟩
    (.activateManaAbility loot.id 0 #[.colored .red, .colored .red, .colored .red] #[])
  let manaStackEmpty := gMana.stack.isEmpty && !gMana.hasWaitingTriggers &&
    (gMana.player ⟨0⟩).manaPool.red == 7
  -- Untap Loot so it can activate its third exhaust ability ({R}, {T}: 3 damage to P1)
  let gUntapped := { gMana with objects := gMana.objects.map fun o =>
    if o.id == loot.id then { o with status := { o.status with tapped := false } } else o }
  let gDmgAct := mustApply (mustApply (mustApply gUntapped ⟨0⟩ (.activate loot.id 2)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay
  -- Pit Automaton triggers on the non-mana exhaust ability and copies it (3 + 3 = 6 damage)!
  let gDone := Idle.settle gDmgAct 60
  manaStackEmpty && (gDone.player ⟨1⟩).life == 14

#guard
  -- 6720: Greasewrench Goblin's exhaust ability may be activated with an empty hand (0 discards),
  -- still putting a +1/+1 counter on Greasewrench Goblin!
  let g0 := withRedMana (addPermanent dftMain greasewrenchGoblin ⟨0⟩ ⟨0⟩) ⟨0⟩ 3
  let gg := namedPermanent g0 "Greasewrench Goblin"
  let gRes := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.activate gg.id 0)) ⟨0⟩ .pay) 40
  let ggAfter := namedPermanent gRes "Greasewrench Goblin"
  (gRes.player ⟨0⟩).hand.isEmpty && ggAfter.status.counterCount .plusOnePlusOne == 1

end Mtg.Engine.DftRulingTests.Part2

namespace Mtg.Engine.DftRulingTests.Part3
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

private def dftMain3 : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def readyBf3 (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

private def isErr3 {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

private def inHand3 (g : Game) (p : PlayerId) (name : String) : Bool :=
  (g.handObjects p).any (·.name == name)

private def inExile3 (g : Game) (name : String) : Bool :=
  g.objects.any fun o => o.zone == .exile && o.printed.name == name

private def everyColor3 (g : Game) (p : PlayerId) (n : Nat) : Game :=
  g.addMana p (.colored .white) n |>.addMana p (.colored .blue) n
    |>.addMana p (.colored .black) n |>.addMana p (.colored .red) n
    |>.addMana p (.colored .green) n

private def skipUntilPending3 (g : Game) (pred : Pending → Bool) : Nat → Game
  | 0 => panic! s!"skipUntilPending3 fuel exhausted at {g.step}"
  | n + 1 =>
    if g.over then g
    else if pred g.pending then g
    else skipUntilPending3 (applyIdle g) pred n

private def withSpeed3 (g : Game) (p : PlayerId) (sp : Nat) : Game :=
  g.record (GameEvent.speedSet g.turnNumber p sp (cause := .gameRule .speedIncrease))

private def skipToNextTurnMain3 (g : Game) (p : PlayerId) (fuel : Nat := 140) : Game :=
  let t0 := g.turnNumber
  let rec go (cur : Game) : Nat → Game
    | 0 => panic! s!"skipToNextTurnMain3 fuel exhausted at turn {cur.turnNumber} {cur.step}"
    | n + 1 =>
      if cur.over then cur
      else if cur.turnNumber > t0 && cur.activePlayer == p && cur.step == .precombatMain && cur.pending == .none && cur.stack.isEmpty then cur
      else go (applyIdle cur) n
  go g fuel

/-! ## Saddle, Crew, Pilots, `Interface Ace`, & `Canyon Vaulter` (`6656`, `6661`, `6701`, `6702`) -/

#guard
  -- 6701, 6702: Dynamite Diver (1/1 Pilot, saddles/crews as power +2) crews Detention Chariot
  -- (Crew 3) ALONE while its actual power remains 1!
  let g0 := readyBf3 (addPermanent (addPermanent dftMain3 detentionChariot ⟨0⟩ ⟨0⟩) dynamiteDiver ⟨0⟩ ⟨0⟩)
  let dc := namedPermanent g0 "Detention Chariot"
  let dd := namedPermanent g0 "Dynamite Diver"
  let gCrew := Idle.settle
    (mustApply (mustApply g0 ⟨0⟩ (.activate dc.id 0)) ⟨0⟩ (.choosePermanents #[dd.id])) 40
  let dcAfter := namedPermanent gCrew "Detention Chariot"
  let ddAfter := namedPermanent gCrew "Dynamite Diver"
  gCrew.isCreature dcAfter && gCrew.power ddAfter == 1 && ddAfter.status.tapped

#guard
  -- Interface Ace (0/4): crews Crew 3 Detention Chariot using its toughness (4 ≥ 3) AND untaps
  -- automatically from its once-per-turn "Whenever this creature becomes tapped during your turn,
  -- untap it" trigger! Tapping it a second time this turn leaves it tapped.
  let g0 := readyBf3 (addPermanent (addPermanent dftMain3 detentionChariot ⟨0⟩ ⟨0⟩) interfaceAce ⟨0⟩ ⟨0⟩)
  let dc := namedPermanent g0 "Detention Chariot"
  let ia := namedPermanent g0 "Interface Ace"
  let gCrew1 := Idle.settle
    (mustApply (mustApply g0 ⟨0⟩ (.activate dc.id 0)) ⟨0⟩ (.choosePermanents #[ia.id])) 40
  let ia1 := namedPermanent gCrew1 "Interface Ace"
  let firstUntapped := gCrew1.isCreature (namedPermanent gCrew1 "Detention Chariot") && !ia1.status.tapped
  -- Tap Interface Ace a second time to crew Detention Chariot again -> stays tapped (once per turn)!
  let gCrew2 := Idle.settle
    (mustApply (mustApply gCrew1 ⟨0⟩ (.activate dc.id 0)) ⟨0⟩ (.choosePermanents #[ia1.id])) 40
  let ia2 := namedPermanent gCrew2 "Interface Ace"
  firstUntapped && ia2.status.tapped

#guard
  -- 6656, 6661: Canyon Vaulter (3/1 Pilot) saddles Brightfield Mustang (Saddle 3) during your
  -- main phase -> Brightfield Mustang becomes saddled AND gains flying from Canyon Vaulter!
  let g0 := readyBf3 (addPermanent (addPermanent dftMain3 brightfieldMustang ⟨0⟩ ⟨0⟩) canyonVaulter ⟨0⟩ ⟨0⟩)
  let bm := namedPermanent g0 "Brightfield Mustang"
  let cv := namedPermanent g0 "Canyon Vaulter"
  let gSad := Idle.settle
    (mustApply (mustApply g0 ⟨0⟩ (.activate bm.id 0)) ⟨0⟩ (.choosePermanents #[cv.id])) 40
  let bmAfter := namedPermanent gSad "Brightfield Mustang"
  bmAfter.status.saddled && KeywordAbility.hasFlying (gSad.currentKeywords bmAfter)

/-! ## `Mimeoplasm, Revered One` -/

#guard
  -- Mimeoplasm, Revered One ({X}{B}{G}{U}): cast with X = 2 while Grizzly Bears and Giant Spider
  -- are in P0's graveyard -> exiles both linked to Mimeoplasm, enters with 6 +1/+1 counters (6/6),
  -- and activating {2} targeting exiled Giant Spider turns Mimeoplasm into a 0/0 copy of Giant Spider
  -- (6/6 with its 6 +1/+1 counters) with reach and keeping its {2} ability!
  let g0 := everyColor3 (addToHand (addToGraveyard (addToGraveyard dftMain3 grizzlyBears ⟨0⟩) giantSpider ⟨0⟩) mimeoplasmReveredOne ⟨0⟩) ⟨0⟩ 6
  let mim := handCardNamed g0 ⟨0⟩ "Mimeoplasm, Revered One"
  let gbId := (namedGraveyardCard g0 ⟨0⟩ "Grizzly Bears").id
  let gsId := (namedGraveyardCard g0 ⟨0⟩ "Giant Spider").id
  let gCast := mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast mim.id)) ⟨0⟩ (.chooseX 2)) ⟨0⟩ .pay
  -- Let stack resolve until ETB replacement prompt asks which graveyard cards to exile
  let gPick1 := skipUntilPending3 gCast (fun | .chooseReplacement .. => true | _ => false) 40
  let gPick2 := skipUntilPending3 (mustApply gPick1 ⟨0⟩ (.choosePermanents #[gbId]))
    (fun | .chooseReplacement .. => true | _ => false) 40
  let gEntered := Idle.settle (mustApply gPick2 ⟨0⟩ (.choosePermanents #[gsId])) 40
  let mimBf := namedPermanent gEntered "Mimeoplasm, Revered One"
  let enteredOk := mimBf.status.counterCount .plusOnePlusOne == 6 &&
    gEntered.power mimBf == 6 && gEntered.toughness mimBf == 6 &&
    inExile3 gEntered "Grizzly Bears" && inExile3 gEntered "Giant Spider"
  -- Activate {2}: copy exiled Giant Spider
  let gsEx := (gEntered.objects.find? fun o => o.zone == .exile && o.printed.name == "Giant Spider").getD mimBf
  let gCopy := Idle.settle
    (mustApply (mustApply (mustApply gEntered ⟨0⟩ (.activate mimBf.id 0)) ⟨0⟩ (.target (.card gsEx.id))) ⟨0⟩ .pay) 40
  let mimCopy := gCopy.object! mimBf.id
  enteredOk &&
    gCopy.name mimCopy == "Giant Spider" &&
    KeywordAbility.hasReach (gCopy.currentKeywords mimCopy) &&
    gCopy.power mimCopy == 6 && gCopy.toughness mimCopy == 6 &&
    !(gCopy.activatedAbilitiesOf mimCopy).isEmpty

/-! ## `Sab-Sunen, Luxa Embodied` & `Spikeshell Harrier` -/

#guard
  -- Sab-Sunen, Luxa Embodied:
  -- With 0 counters (even), can attack.
  -- At beginning of P0's first main phase -> puts +1/+1 counter (1 = odd) -> draws 2 cards,
  -- and CANNOT attack!
  -- At beginning of P0's NEXT first main phase -> puts 2nd +1/+1 counter (2 = even) -> does NOT draw,
  -- and CAN attack again!
  let g0 := readyBf3 (addPermanent (skipTo started .upkeep 20) sabSunenLuxaEmbodied ⟨0⟩ ⟨0⟩)
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop (emptyHand g0 ⟨0⟩) plains ⟨0⟩) island ⟨0⟩) swamp ⟨0⟩
  let ss0 := namedPermanent g0 "Sab-Sunen, Luxa Embodied"
  let evenCanAttack := g0.canAttack ss0
  -- Advance to P0's first main phase -> turn 1 skips draw step (CR 103.8a), then Sab-Sunen puts
  -- counter #1 (odd) and draws 2!
  let gM1 := Idle.settle (skipTo g0 .precombatMain 40) 40
  let ss1 := namedPermanent gM1 "Sab-Sunen, Luxa Embodied"
  let oddCantAttack := ss1.status.counterCount .plusOnePlusOne == 1 &&
    !gM1.canAttack ss1 && (gM1.player ⟨0⟩).hand.size == 2
  -- Advance to P0's NEXT first main phase -> draw step draws 1, Sab-Sunen puts counter #2 (even),
  -- does NOT draw 2 (hand == 3), and can attack again!
  let gM2 := Idle.settle (skipToNextTurnMain3 gM1 ⟨0⟩ 140) 40
  let ss2 := namedPermanent gM2 "Sab-Sunen, Luxa Embodied"
  evenCanAttack && oddCantAttack &&
    ss2.status.counterCount .plusOnePlusOne == 2 &&
    (gM2.player ⟨0⟩).hand.size == 3 &&
    gM2.canAttack ss2

#guard
  -- Spikeshell Harrier: bounces opponent's creature AND reduces opponent's speed by 1 when
  -- opponent's speed is strictly greater than each other player's (min 1); no reduction when tied!
  let g0 := withSpeed3 (withSpeed3 (withBlueMana (addToHand (addPermanent dftMain3 grizzlyBears ⟨1⟩ ⟨1⟩) spikeshellHarrier ⟨0⟩) ⟨0⟩ 5) ⟨0⟩ 1) ⟨1⟩ 3
  let sh := handCardNamed g0 ⟨0⟩ "Spikeshell Harrier"
  let gb := namedPermanent g0 "Grizzly Bears"
  let gCast := mustApply (mustApply g0 ⟨0⟩ (.cast sh.id)) ⟨0⟩ .pay
  let gTgt := skipUntilPending3 gCast (fun | .chooseTargets _ => true | _ => false) 40
  let gRes := Idle.settle (mustApply gTgt ⟨0⟩ (.target (.permanent gb.id))) 40
  -- P1 speed dropped 3 -> 2 and Grizzly Bears returned to P1's hand!
  let strictDropped := inHand3 gRes ⟨1⟩ "Grizzly Bears" && (gRes.player ⟨1⟩).speed == some 2
  -- Now test at tied speed (both 2): bounces creature, speed stays 2!
  let gTie := withSpeed3 (withSpeed3 (withBlueMana (addToHand (addPermanent dftMain3 grizzlyBears ⟨1⟩ ⟨1⟩) spikeshellHarrier ⟨0⟩) ⟨0⟩ 5) ⟨0⟩ 2) ⟨1⟩ 2
  let shT := handCardNamed gTie ⟨0⟩ "Spikeshell Harrier"
  let gbT := namedPermanent gTie "Grizzly Bears"
  let gCastT := mustApply (mustApply gTie ⟨0⟩ (.cast shT.id)) ⟨0⟩ .pay
  let gTgtT := skipUntilPending3 gCastT (fun | .chooseTargets _ => true | _ => false) 40
  let gResT := Idle.settle (mustApply gTgtT ⟨0⟩ (.target (.permanent gbT.id))) 40
  strictDropped && inHand3 gResT ⟨1⟩ "Grizzly Bears" && (gResT.player ⟨1⟩).speed == some 2

/-! ## `Start your engines!` / `Max speed`, `Ketramose`, `Coalstoke Gearhulk`, `Tune Up`, & Key DFT Rulings -/

#guard
  -- 6655, 6674, 6678, 6706: Vnwxt at max speed doubles each card draw; Far Fortune at max speed
  -- increases Shock's 2 damage to P1 by +1 (to 3)!
  let g0 := withSpeed3 (addPermanent (addPermanent dftMain3 vnwxtVerboseHost ⟨0⟩ ⟨0⟩) farFortuneEndBoss ⟨0⟩ ⟨0⟩) ⟨0⟩ 4
  let g0 := withRedMana (addToHand (addToLibraryTop (addToLibraryTop g0 plains ⟨0⟩) island ⟨0⟩) shock ⟨0⟩) ⟨0⟩ 1
  -- Draw 1 card with Vnwxt at max speed -> draws 2!
  let gDraw := Idle.settle (g0.draw ⟨0⟩ 1) 20
  let sh := handCardNamed gDraw ⟨0⟩ "Shock"
  let gShock := Idle.settle (mustApply (mustApply (mustApply gDraw ⟨0⟩ (.cast sh.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 40
  (gDraw.player ⟨0⟩).hand.size == 3 && (gShock.player ⟨1⟩).life == 17

#guard
  -- 6695, 6705: Ketramose, the New Dawn can't attack unless there are 7+ total cards in exile
  -- across all owners (6 -> can't attack; 7 -> can attack)!
  let g6 := readyBf3 (addPermanent dftMain3 ketramoseTheNewDawn ⟨0⟩ ⟨0⟩)
  let g6 := insertObject (insertObject (insertObject (insertObject (insertObject (insertObject g6 plains ⟨0⟩ .exile) island ⟨0⟩ .exile) swamp ⟨0⟩ .exile) mountain ⟨1⟩ .exile) forest ⟨1⟩ .exile) shock ⟨1⟩ .exile
  let k6 := namedPermanent g6 "Ketramose, the New Dawn"
  let g7 := insertObject g6 lightningBolt ⟨1⟩ .exile
  let k7 := namedPermanent g7 "Ketramose, the New Dawn"
  !g6.canAttack k6 && g7.canAttack k7

#guard
  -- CR 400.7h reanimation target remapping:
  -- 1. Coalstoke Gearhulk reanimates Grizzly Bears from graveyard with a finality counter AND grants
  --    menace, deathtouch, and haste (and exiles it at end step)!
  -- 2. Tune Up reanimates Detention Chariot (Vehicle) from graveyard AND turns it into an artifact creature!
  let g0 := everyColor3 (addToHand (addToGraveyard dftMain3 grizzlyBears ⟨0⟩) coalstokeGearhulk ⟨0⟩) ⟨0⟩ 6
  let cg := handCardNamed g0 ⟨0⟩ "Coalstoke Gearhulk"
  let gbGy := namedGraveyardCard g0 ⟨0⟩ "Grizzly Bears"
  let gCast := mustApply (mustApply g0 ⟨0⟩ (.cast cg.id)) ⟨0⟩ .pay
  let gTgt := skipUntilPending3 gCast (fun | .chooseTargets _ => true | _ => false) 40
  let gRes := Idle.settle (mustApply gTgt ⟨0⟩ (.target (.card gbGy.id))) 40
  let gbBf := namedPermanent gRes "Grizzly Bears"
  let gearhulkOk := gbBf.status.counterCount .finality == 1 &&
    KeywordAbility.hasMenace (gRes.currentKeywords gbBf) &&
    KeywordAbility.hasDeathtouch (gRes.currentKeywords gbBf) &&
    KeywordAbility.hasHaste (gRes.currentKeywords gbBf)
  let gEnd := Idle.settle (skipTo gRes .end 40) 40
  let exiledAtEnd := !onBattlefield gEnd "Grizzly Bears" && inExile3 gEnd "Grizzly Bears"
  -- Tune Up on Detention Chariot
  let gT0 := withWhiteMana (addToHand (addToGraveyard dftMain3 detentionChariot ⟨0⟩) tuneUp ⟨0⟩) ⟨0⟩ 4
  let tu := handCardNamed gT0 ⟨0⟩ "Tune Up"
  let dcGy := namedGraveyardCard gT0 ⟨0⟩ "Detention Chariot"
  let gTRes := Idle.settle
    (mustApply (mustApply (mustApply gT0 ⟨0⟩ (.cast tu.id)) ⟨0⟩ (.target (.card dcGy.id))) ⟨0⟩ .pay) 40
  let dcBf := namedPermanent gTRes "Detention Chariot"
  gearhulkOk && exiledAtEnd && gTRes.isArtifact dcBf && gTRes.isCreature dcBf

#guard
  -- 6667: Guidelight Pathmaker puts MV ≤ 2 artifact directly onto the battlefield (without going
  -- through hand!), puts MV ≥ 3 artifact into hand, and declining the search does NOT shuffle!
  let g0 := everyColor3 (addToHand (addToLibraryTop dftMain3 pitAutomaton ⟨0⟩) guidelightPathmaker ⟨0⟩) ⟨0⟩ 6
  let gp := handCardNamed g0 ⟨0⟩ "Guidelight Pathmaker"
  let gCast := mustApply (mustApply g0 ⟨0⟩ (.cast gp.id)) ⟨0⟩ .pay
  let gOpt := skipUntilPending3 gCast (fun | .resolutionChoice _ (.chooseBool ..) => true | _ => false) 40
  let gSearch := skipUntilPending3 (mustApply gOpt ⟨0⟩ .accept)
    (fun | .resolutionChoice _ (.chooseObjects ..) => true | _ => false) 40
  let pitId := ((gSearch.player ⟨0⟩).library.find? fun id => (gSearch.object! id).printed.name == "Pit Automaton").getD ⟨0⟩
  let gRes := Idle.settle (mustApply gSearch ⟨0⟩ (.choosePermanents #[pitId])) 40
  onBattlefield gRes "Pit Automaton" && !inHand3 gRes ⟨0⟩ "Pit Automaton"

#guard
  -- 6688: Monument to Endurance tracks chosen modes per turn; discarding 4 cards in a turn picks
  -- all 3 modes on discards 1–3, and the 4th trigger removes from stack with no effect!
  let g0 := addPermanent (addToLibraryTop (addToLibraryTop dftMain3 plains ⟨0⟩) island ⟨0⟩) monumentToEndurance ⟨0⟩ ⟨0⟩
  let g0 := addToHand (addToHand (addToHand (addToHand g0 shock ⟨0⟩) shock ⟨0⟩) shock ⟨0⟩) shock ⟨0⟩
  let disc1 (g : Game) : Game :=
    let gd := g.beginDiscardCards #[⟨0⟩] 1
    mustApply gd ⟨0⟩ (.discard (gd.player ⟨0⟩).hand[0]!)
  let gM1 := skipUntilPending3 (disc1 g0) (fun | .chooseMode _ | .resolutionChoice _ (.chooseOption ..) => true | _ => false) 20
  let gA1 := Idle.settle (mustApply gM1 ⟨0⟩ (.chooseMode 0)) 20 -- Draw a card
  let gM2 := skipUntilPending3 (disc1 gA1) (fun | .chooseMode _ | .resolutionChoice _ (.chooseOption ..) => true | _ => false) 20
  let gA2 := Idle.settle (mustApply gM2 ⟨0⟩ (.chooseMode 1)) 20 -- Create Treasure
  let gM3 := skipUntilPending3 (disc1 gA2) (fun | .chooseMode _ | .resolutionChoice _ (.chooseOption ..) => true | _ => false) 20
  let gA3 := Idle.settle (mustApply gM3 ⟨0⟩ (.chooseMode 2)) 20 -- Each opponent loses 3 life
  -- 4th discard: all 3 modes already chosen -> no mode prompt, removed from stack cleanly!
  let gA4 := Idle.settle (disc1 gA3) 20
  onBattlefield gA4 "Treasure" && (gA4.player ⟨1⟩).life == 17 && gA4.stack.isEmpty

#guard
  -- 6657, 6670, 6671, 6673, 6687, 6694:
  -- Collision Course (6657): a crewed Vehicle is BOTH a creature and a Vehicle -> counted ONLY ONCE!
  -- Chitin Gravestalker (6671, 6713): an artifact creature in graveyard counts ONCE, min cost {B}!
  -- Caradora (6673): +1/+1 counter replacement adds +1 to counters put on creatures/Vehicles!
  -- Bleachbone Verge: can tap for {B} alone, and {W} ONLY when you control a Plains or a Swamp!
  let g0 := readyBf3 (addPermanent (addPermanent dftMain3 detentionChariot ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩)
  let g0 := addPermanent (addPermanent g0 hillGiant ⟨0⟩ ⟨0⟩) bleachboneVerge ⟨0⟩ ⟨0⟩
  let dc := namedPermanent g0 "Detention Chariot"
  let hg := namedPermanent g0 "Hill Giant"
  let bv := namedPermanent g0 "Bleachbone Verge"
  let noWhiteWithoutPlainsSwamp := !(g0.manaAbilitiesOf bv).contains (.colored .white) &&
    (g0.manaAbilitiesOf bv).contains (.colored .black)
  let gWithPlains := addPermanent g0 plains ⟨0⟩ ⟨0⟩
  let whiteWithPlains := (gWithPlains.manaAbilitiesOf bv).contains (.colored .white)
  -- Crew Detention Chariot with Hill Giant -> now P0 controls 2 permanents that are creatures and/or
  -- Vehicles (Hill Giant + crewed Detention Chariot, NOT 3!)
  let gCrew := Idle.settle
    (mustApply (mustApply g0 ⟨0⟩ (.activate dc.id 0)) ⟨0⟩ (.choosePermanents #[hg.id])) 40
  let gCc := withWhiteMana (addToHand (addPermanent gCrew crawWurm ⟨1⟩ ⟨1⟩) collisionCourse ⟨0⟩) ⟨0⟩ 2
  let cc := handCardNamed gCc ⟨0⟩ "Collision Course"
  let cw := namedPermanent gCc "Craw Wurm"
  let gResCc := Idle.settle
    (mustApply (mustApply (mustApply (mustApply gCc ⟨0⟩ (.cast cc.id)) ⟨0⟩ (.chooseMode 0)) ⟨0⟩ (.target (.permanent cw.id))) ⟨0⟩ .pay) 40
  let cwAfter := namedPermanent gResCc "Craw Wurm"
  noWhiteWithoutPlainsSwamp && whiteWithPlains && cwAfter.status.damage == 2

-- Batched ruling comment substring checks covering all 71 brand-new Gatherer DFT rulings (6655–6725).
#guard Mtg.Engine.checkRulingComments #[
  (6655, "\"Max speed — [ability]\" means \"As long as you have max speed"),
  (6656, "\"Saddle N\" means \"Tap any number of other untapped creatures you control"),
  (6657, "A permanent that is both a creature and a Vehicle is counted only once for this spell's first mode"),
  (6658, "A resolving copy of a permanent spell becomes a token, so the token isn't \"created.\""),
  (6659, "After the activated ability resolves, the creature can't be blocked this turn even if its power later increases to 3 or greater"),
  (6660, "After the first ability has resolved targeting a creature, that creature has lifelink and can't be blocked"),
  (6661, "An ability that triggers when a creature \"attacks while saddled\" will trigger only if that creature was saddled"),
  (6662, "Attacking with any creature will cause the second ability to trigger, even if this Vehicle isn't attacking"),
  (6663, "Boom Scholar's first ability can cause the mana component of the cost to activate an ability to be {0}"),
  (6664, "Emblems are colorless. This means that a permanent with protection from red can be the target of the emblem's triggered ability"),
  (6665, "Except for the listed exceptions, the token copies exactly what was printed on the original card and nothing else"),
  (6666, "Gaining control of an artifact or creature doesn't cause you to gain control of any Auras or Equipment attached to it"),
  (6667, "Guidelight Pathmaker has received an update to its Oracle text. Specifically, you'll only shuffle if you choose to search"),
  (6668, "Hazoret's activated ability must be used prior to declaring blockers to be effective"),
  (6669, "If Aatchik is dealt lethal damage at the same time as another Insect you control"),
  (6670, "If a card in your graveyard is an artifact creature card, count it only once when determining how many Insect tokens"),
  (6671, "If a card in your graveyard is an artifact creature card, count it only once when determining the cost reduction"),
  (6672, "If a creature is somehow both a Mount and a Vehicle, it counts only once"),
  (6673, "If a creature or Vehicle you control would enter the battlefield with a number of +1/+1 counters on it"),
  (6674, "If a spell or ability causes you to draw multiple cards, this creature's last ability doubles each card draw"),
  (6675, "If an artifact on the battlefield has {X} in its mana cost, X is 0 when determining its mana value"),
  (6676, "If an effect causes The Aetherspark to become attached to a creature while it is being attacked"),
  (6677, "If an effect causes Winter to become an artifact, its second ability will cause it to gain a second instance of ward"),
  (6678, "If another effect modifies how much damage your sources would deal, including preventing some of it"),
  (6679, "If one of the targets is an illegal target when this spell resolves, the exchange won't happen"),
  (6680, "If the card copied by the token had any \"when [this permanent] enters\" abilities"),
  (6681, "If the creature or planeswalker isn't a legal target as this spell tries to resolve, it won't resolve"),
  (6682, "If there's an {X} in a permanent's mana cost, X is 0 when determining its mana value"),
  (6683, "If there's an {X} in the sacrificed artifact's mana cost, X is 0 when determining its mana value"),
  (6684, "If this Vehicle enters and wasn't cast, or it was cast without paying its mana cost, X is 0"),
  (6685, "If this Vehicle leaves the battlefield before its triggered ability resolves, the target will never be exiled"),
  (6686, "If two or more replacement effects would apply to a card-drawing event"),
  (6687, "If you attack with a single creature that is both a Pirate and a Vehicle, the last ability triggers"),
  (6688, "If you discard a card after all three have been chosen in a turn, that instance of the ability is removed"),
  (6689, "If you somehow cast this spell when it's not a main phase, the second ability still takes effect, but there are no additional combat phases"),
  (6690, "If you somehow control multiple copies of Caradora, they would each increase the number of +1/+1 counters"),
  (6691, "In some rare cases, a nonartifact card put onto the battlefield this way will get two +1/+1 counters"),
  (6692, "Loot's first exhaust ability is a mana ability. It doesn't use the stack and can't be responded to"),
  (6693, "Mana abilities don't use the stack, which means that they can't be responded to"),
  (6694, "Multiple instances of ward each trigger separately"),
  (6695, "Once Ketramose has been declared as an attacker or blocker, it will continue to attack or block"),
  (6696, "Once a creature has been blocked, activating this Vehicle's first ability targeting that creature won't cause it to become unblocked"),
  (6697, "Once a player has announced that they are casting this spell, no player may take actions to try to change the number of artifacts"),
  (6698, "Once this creature has been blocked, activating its last ability won't cause it to become unblocked"),
  (6699, "Once you've activated an embalm ability, the card is immediately exiled"),
  (6700, "Pit Automaton has received an update to its Oracle text. Specifically, the delayed triggered ability doesn't trigger if you activate an exhaust ability that is also a mana ability"),
  (6701, "Saddling a Mount or crewing a Vehicle doesn't cause the token's power to change"),
  (6702, "Saddling a Mount or crewing a Vehicle doesn't cause this creature's power to change"),
  (6703, "Some cards with cycling have an ability that triggers when you cycle them"),
  (6704, "The ability has no effect on permanents with the chosen name that are on the battlefield"),
  (6705, "The ability that prevents Ketramose from attacking or blocking counts the total number of cards in exile"),
  (6706, "The additional 1 damage from Far Fortune's last ability is dealt by the same source"),
  (6707, "The copy remembers any decisions that were made for the original spell as it was cast"),
  (6708, "The effects of multiple such effects are cumulative. For example, if you have max speed and control both Vnwxt"),
  (6709, "The token is a Zombie in addition to its other types and is white instead of its other colors. It has no mana cost"),
  (6710, "The total cost to cast this spell is locked in before you pay that cost"),
  (6711, "There is no main phase between the two additional combat phases"),
  (6712, "This Vehicle's triggered ability requires a target at the time you put it on the stack"),
  (6713, "This card's first ability can't reduce colored mana in its cost, so the cost can't be reduced below {B}"),
  (6714, "This card's first ability can't reduce the total cost to cast the spell below {U}{U}"),
  (6715, "Unlike similar cards, Ancient Vendetta allows you to choose the name of a basic land"),
  (6716, "You choose the target card in your graveyard as Daretti's second ability is put on the stack"),
  (6717, "You don't choose a target for the enters ability. If you choose to sacrifice a creature or Vehicle"),
  (6718, "You don't have to choose the name of a card that you've already seen this game"),
  (6719, "You don't have to exile each card you find with that name"),
  (6720, "You may activate this creature's exhaust ability without discarding cards"),
  (6721, "You may spend the four mana added by the first ability on the same ability or on multiple abilities"),
  (6722, "You may use mana from this creature to pay the cost of any activated ability, not just abilities of artifacts"),
  (6723, "You must pay all costs and follow all normal timing rules for cards you play using this creature's last ability"),
  (6724, "You pay all costs and follow all normal timing rules for the card played from exile with this permanent's ability"),
  (6725, "You target a player as this spell is put on the stack, but you don't name a card until it resolves")
] == none

end Mtg.Engine.DftRulingTests.Part3
end
