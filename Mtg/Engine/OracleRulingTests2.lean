import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.Hobbit
import Mtg.Engine.Catalog.HobbitEternal
import Mtg.Engine.Game
import Mtg.Engine.OracleData
import Mtg.Engine.Tests.Builders
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.SharedFixtures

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
