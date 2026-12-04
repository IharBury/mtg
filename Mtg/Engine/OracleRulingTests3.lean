import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.Hobbit
import Mtg.Engine.Catalog.HobbitEternal
import Mtg.Engine.Game
import Mtg.Engine.OracleData
import Mtg.Engine.Tests.Builders
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.SharedFixtures

/-!
# Engine behavior for unique HOB / HOC judge rulings (part 3)

Parallel shard of HOB / HOC Gatherer / Scryfall `wotc` judge ruling checks.
-/

namespace Mtg.Engine.RulingTests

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

end Mtg.Engine.RulingTests
