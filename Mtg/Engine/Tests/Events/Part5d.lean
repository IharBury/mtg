import Mtg.Engine.Catalog.RealityFractureCommander
import Mtg.Engine.Tests.Builders
import Mtg.Engine.Tests.Events.Common

namespace Mtg.Engine.EventTests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

private def mkTwoHeadedGiant24i4 (_seed : UInt64 := 0) : Game := miniTwoHeadedGiant

private def mkThreePlayer24i4 (_seed : UInt64 := 0) : Game := miniThreePlayer

section Phase25Item3EventAlignment

-- 1. Wildcard `consumeReplacementOrder` cleanup, `ZoneEvent.created` creator-vs-controller
--    matching, `.wouldPutCounter` watching on counter-bearing created tokens, and
--    Andúril `triggerIfHolds` failure-arm log cleanup:
namespace Part5G13

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def g0 := addPermanent (addPermanent miniAfterDraw bear p0 p0) bear p1 p1

private def p0Bear := (g0.permanentsOf p0).find? (·.name == bear.name) |>.get!

-- 1b. `ZoneEvent.created` creator `ctrl` vs entering battlefield controller `enterCtrl`,
--     `Tokens.logCreatedTokensSummary` creator filter, and `.wouldPutCounter` watching:
private def creatorWatcher : CardDef := {
  name := "P25i3 Creator Watcher", types := #[.enchantment]
  triggeredAbilities := #[TriggeredAbility.ofPattern (.createTokens .you (.hasType .creature))
    (Instruction.drawFixed 1) (grouping := .oncePerBatch)]
}

private def mrFantasticWatcher : CardDef := {
  name := "P25i3 Tokens Enter Watcher", types := #[.enchantment]
  triggeredAbilities := #[TriggeredAbility.watchTokensEnterMayDraw]
}

private def plusOneWatcher : CardDef := {
  name := "P25i3 PlusOne Watcher", types := #[.enchantment]
  triggeredAbilities := #[TriggeredAbility.resourcePlusOneCreateInsectOnce]
}

private def gWatch0__s13 :=
  addPermanent
    (addPermanent
      (addPermanent
        (addPermanent
          (addPermanent
            (addPermanent g0 creatorWatcher p0 p0)
            creatorWatcher p1 p1)
          mrFantasticWatcher p0 p0)
        mrFantasticWatcher p1 p1)
      plusOneWatcher p0 p0)
    plusOneWatcher p1 p1

private def armyTokDef : CardDef := {
  name := "Orc Army"
  types := #[.creature, .artifact]
  subtypes := #[.orc, .army]
  power := some (.fixed 0)
  toughness := some (.fixed 0)
  isToken := true
}

private def armySnap : EventObject := {
  id := some ⟨gWatch0__s13.nextObjectId⟩
  name := armyTokDef.name
  owner := p1
  controller := some p1
  zone := .battlefield
  types := armyTokDef.types
  subtypes := #[.orc, .army]
  power := some 0
  toughness := some 0
  counters := #[(.plusOnePlusOne, 2)]
  token := true
  printed := some armyTokDef
}

private def _h16 := gWatch0__s13.allocDelayedCause (some p0)
private def gWatch0 := _h16.1
private def createCause := _h16.2

private def createdRaw := GameEvent.created gWatch0.turnNumber p0 armySnap (cause := createCause)

#guard
  -- 1a. Pre-seeded unstamped wildcard `ReplacementId` (`counterKind := none`) is stripped
  --     by `consumeReplacementOrder` when `applied` contains a stamped `cid` with
  --     `{ cid with counterKind := none } == prefId` (CR 616.1 / 616.1g):
  let wildPref : ReplacementId := { kind := .extraCounterOnPermanents, object := some p0Bear.id, counterKind := none }
  let stampedApp : ReplacementId := { kind := .extraCounterOnPermanents, object := some p0Bear.id, counterKind := some .plusOnePlusOne }
  let otherPref : ReplacementId := { kind := .multiplyDamage, object := some p0Bear.id, counterKind := none }
  let gSeeded := g0.change (.replacementOrder #[wildPref, otherPref])
  let gConsumed := gSeeded.consumeReplacementOrder #[stampedApp]
  let wildcardStrippedOk := gConsumed.replacementOrder == #[otherPref]
  let watchesCounterOk := createdRaw.watches .wouldPutCounter
  let matchesDirectOk :=
    eventMatchesViaCore gWatch0 createdRaw p0 none (.createTokens .you (.hasType .creature)) &&
    !eventMatchesViaCore gWatch0 createdRaw p1 none (.createTokens .you (.hasType .creature)) &&
    eventMatchesViaCore gWatch0 createdRaw p1 none .tokenYouControlEnters &&
    !eventMatchesViaCore gWatch0 createdRaw p0 none .tokenYouControlEnters &&
    eventMatchesViaCore gWatch0 createdRaw p1 none .youPutPlusOneOnCreature &&
    !eventMatchesViaCore gWatch0 createdRaw p0 none .youPutPlusOneOnCreature &&
    eventMatchesViaCore gWatch0 createdRaw p1 none .youPutCountersOnGoblinOrcArmy &&
    !eventMatchesViaCore gWatch0 createdRaw p0 none .youPutCountersOnGoblinOrcArmy
  mustHold "1a.wildcardConsume" wildcardStrippedOk &&
  mustHold "1.replay" (replayOk #[gConsumed]) &&
  mustHold "1b.watchesAndDirect" watchesCounterOk &&
  mustHold "1b.watchesAndDirect" matchesDirectOk

#guard
  let preCreateIdx := gWatch0.events.size
  let gWatch1 := gWatch0.record createdRaw
  let putInEv := gWatch1.events[preCreateIdx]!.countersPutInEvent
  let enterTriggerRoutingOk :=
    putInEv.size == 1 && putInEv[0]!.2.2.2 == some p1 &&
    GameEvent.artifactEntered gWatch1.events gWatch1.turnNumber p1 &&
    !GameEvent.artifactEntered gWatch1.events gWatch1.turnNumber p0 &&
    GameEvent.subtypeEntered gWatch1.events gWatch1.turnNumber p1 .orc &&
    !GameEvent.subtypeEntered gWatch1.events gWatch1.turnNumber p0 .orc &&
    gWatch1.waitingTriggers.any (fun wt => wt.controller == p0 && wt.source.name == "P25i3 Creator Watcher") &&
    !gWatch1.waitingTriggers.any (fun wt => wt.controller == p1 && wt.source.name == "P25i3 Creator Watcher") &&
    gWatch1.waitingTriggers.any (fun wt => wt.controller == p1 && wt.source.name == "P25i3 Tokens Enter Watcher") &&
    !gWatch1.waitingTriggers.any (fun wt => wt.controller == p0 && wt.source.name == "P25i3 Tokens Enter Watcher") &&
    gWatch1.waitingTriggers.any (fun wt => wt.controller == p1 && wt.source.name == "P25i3 PlusOne Watcher") &&
    !gWatch1.waitingTriggers.any (fun wt => wt.controller == p0 && wt.source.name == "P25i3 PlusOne Watcher")
  let logStart0 := gWatch1.log.size
  let gLoggedP0 := gWatch1.logCreatedTokensSummary p0 preCreateIdx
  let gLoggedP1 := gWatch1.logCreatedTokensSummary p1 preCreateIdx
  let creatorSummaryOk :=
    gLoggedP0.log.size == logStart0 + 1 &&
    gLoggedP1.log.size == logStart0
  -- 1c. Andúril `triggerIfHolds` failure arm emits no premature Spirit-tokens log:
  let swordDef : CardDef := { name := "P25i3 Sword", types := #[.artifact], subtypes := #[.equipment] }
  let gAnd0 := addPermanent g0 swordDef p0 p0
  let swordObj := (gAnd0.permanentsOf p0).find? (·.name == "P25i3 Sword") |>.get!
  let gAnd1 := gAnd0.attachSourceTo swordObj p0Bear
  let andLogBefore := gAnd1.log.size
  let andEnv : EvalEnv := { controller := p0, sourceId := some swordObj.id }
  let holdsNonLegend :=
    EvalExpr.evalCondition gAnd1 andEnv
      (.exists (.filter .attachedHost (.all #[.hasSupertype .legendary, .hasType .creature, .controlledBy .you])))
  let gAnd2 := gAnd1
  let andurilNoPrematureLog := !holdsNonLegend && gAnd2.log.size == andLogBefore
  mustHold "1b.enterTriggerRouting" enterTriggerRoutingOk &&
  mustHold "1b.enterTriggerRouting" creatorSummaryOk &&
  mustHold "1.replay" (replayOk #[gWatch1]) &&
  mustHold "1.replay" (replayOk #[gLoggedP0]) &&
  mustHold "1c.andurilLog" andurilNoPrematureLog &&
  mustHold "1.replay" (replayOk #[gAnd2])

end Part5G13

-- 2. Unbatched CR 121.2 / 101.4 APNAP `Instruction.draw` & `.checkDrawThenOpponentsDraw`:
#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let p2 : PlayerId := ⟨2⟩
  let p3 : PlayerId := ⟨3⟩
  let g4 :=
    match Start.start {
      seats := #[{ name := "P0", deck := testRedDeck },
                 { name := "P1", deck := testRedDeck },
                 { name := "P2", deck := testRedDeck },
                 { name := "P3", deck := testRedDeck }]
      startingPlayer := some 2
      seed := 19 } with
    | .ok g => keepOpeningHands g 24
    | .error e => panic! e
  let g4 := g4.change (.pushContinuationFrame {})
  -- Active player is `p2`, so APNAP order of `p0`'s opponents is `[p2, p3, p1]`!
  let idxFixed := g4.events.size
  let gFixed := g4.applyAbilityEffect p0 { body := Instruction.drawFixed 1 .opponents } #[]
  let fixedDraws := (gFixed.events.extract idxFixed gFixed.events.size).filter fun e =>
    match e.change with
    | .rules (.zone (.moved _ _ _ _ (.draw _ _) _ _ _)) => true
    | _ => false
  let fixedDrawers := fixedDraws.filterMap fun e =>
    match e.change with
    | .rules (.zone (.moved _ _ _ _ (.draw _ _) q _ _)) => q
    | _ => none
  let fixedBatches := fixedDraws.filterMap (·.batch)
  let fixedCauses := fixedDraws.filterMap (·.cause?)
  let fixedOk :=
    fixedDrawers == #[p2, p3, p1] &&
    fixedBatches.size == 3 &&
    fixedBatches[0]! != fixedBatches[1]! &&
    fixedBatches[1]! != fixedBatches[2]! &&
    fixedCauses.size == 3 &&
    fixedCauses.all (· == fixedCauses[0]!)

  -- Catch-all `(who, amount)` arm (`perControlled` for `.opponents`) also unbatches & follows APNAP:
  let gWithArt := addPermanent g4 { name := "P25i3 Relic", types := #[.artifact] } p0 p0
  let idxCatch := gWithArt.events.size
  let gCatch := gWithArt.applyAbilityEffect p0
    { body := Instruction.draw (.count (.inZones .battlefield (.all #[.hasType .artifact, .controlledBy .you]))) .opponents } #[]
  let catchDraws := (gCatch.events.extract idxCatch gCatch.events.size).filter fun e =>
    match e.change with
    | .rules (.zone (.moved _ _ _ _ (.draw _ _) _ _ _)) => true
    | _ => false
  let catchDrawers := catchDraws.filterMap fun e =>
    match e.change with
    | .rules (.zone (.moved _ _ _ _ (.draw _ _) q _ _)) => q
    | _ => none
  let catchBatches := catchDraws.filterMap (·.batch)
  let catchCauses := catchDraws.filterMap (·.cause?)
  let catchOk :=
    catchDrawers == #[p2, p3, p1] &&
    catchBatches.size == 3 &&
    catchBatches[0]! != catchBatches[1]! &&
    catchBatches[1]! != catchBatches[2]! &&
    catchCauses.size == 3 &&
    catchCauses.all (· == catchCauses[0]!)

  -- Optional "you may draw a card, then each opponent draws a card" also draws in APNAP order `[p2, p3, p1]`:
  let armorEff : Effect := {
    body := .optional .you none (.seq #[Instruction.drawFixed 1, Instruction.drawFixed 1 .opponents]) .noop
  }
  let gBeforeDraw := g4.applyAbilityEffect p0 armorEff #[]
  let idxOppLoop := gBeforeDraw.events.size
  let gOppLoop := mustApply gBeforeDraw p0 .accept
  let loopDraws := (gOppLoop.events.extract idxOppLoop gOppLoop.events.size).filter fun e =>
    match e.change with
    | .rules (.zone (.moved _ _ _ _ (.draw _ _) q _ _)) => q != some p0
    | _ => false
  let loopDrawers := loopDraws.filterMap fun e =>
    match e.change with
    | .rules (.zone (.moved _ _ _ _ (.draw _ _) q _ _)) => q
    | _ => none
  let loopBatches := loopDraws.filterMap (·.batch)
  let loopCauses := loopDraws.filterMap (·.cause?)
  let oppLoopOk :=
    loopDrawers == #[p2, p3, p1] &&
    loopBatches.size == 3 &&
    loopBatches[0]! != loopBatches[1]! &&
    loopBatches[1]! != loopBatches[2]! &&
    loopCauses.size == 3 &&
    loopCauses.all (· == loopCauses[0]!)

  mustHold "2a.fixedEachOppUnbatchedApnap" fixedOk &&
  mustHold "2b.catchAllUnbatchedApnap" catchOk &&
  mustHold "2c.checkDrawThenOpponentsDrawApnap" oppLoopOk &&
  mustHold "2.replay" (replayOk #[gFixed, gCatch, gOppLoop])

-- 3. CR 702.15b lifelink aggregation & `Pending.chooseReplacement` pause-safety across
--    remaining multi-recipient noncombat damage sites + `dealDamageLoseIndestructibleExileTo`:
namespace Part5G15

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def llSourceDef : CardDef := {
  bear with
  name := "P25i3 Lifelink Source"
  keywords := #[Keyword.lifelink]
}

private def toughVictimDef : CardDef := {
  bear with
  name := "P25i3 Tough Victim"
  power := some (.fixed 1)
  toughness := some (.fixed 6)
}

private def g3 :=
  match Start.start {
    seats := #[{ name := "P0", deck := testRedDeck },
               { name := "P1", deck := testRedDeck },
               { name := "P2", deck := testRedDeck }]
    startingPlayer := some 0
    seed := 23 } with
  | .ok g => keepOpeningHands g 16
  | .error e => panic! e

private def gBase :=
  (addPermanent
    (addPermanent
      (addPermanent g3 llSourceDef p0 p0)
      toughVictimDef p1 p1)
    toughVictimDef p2 p2).change (.pushContinuationFrame {})

private def llSrc := (gBase.permanentsOf p0).find? (·.name == "P25i3 Lifelink Source") |>.get!

private def v1 := (gBase.permanentsOf p1).find? (·.name == "P25i3 Tough Victim") |>.get!

-- Helper: install two competing non-commuting damage replacement effects (+1 vs ×2)
-- controlled by `p0` on `llSrc` so every noncombat damage packet opens `Pending.chooseReplacement`!
private def addTwoDmgReps (g : Game) : Game :=
  let add1 : ReplacementSpec := {
    id := { kind := .addNoncombatDamage, object := some llSrc.id }
    source := some llSrc.id, controller := some p0, affectedPlayer := p0
    kind := .addNoncombatDamage (some llSrc.id) 1 }
  let dbl : ReplacementSpec := {
    id := { kind := .multiplyDamage, object := some v1.id }
    source := some v1.id, controller := some p0, affectedPlayer := p0
    kind := .multiplyDamage (some llSrc.id) 2 }
  (g.createEffect (.replacement add1) (cause := some testCause)).createEffect
    (.replacement dbl) (cause := some testCause)

private def resolveAllRepChoices (g : Game) : Game := Id.run do
  let mut cur := g
  let mut fuel := 16
  while fuel > 0 do
    fuel := fuel - 1
    match cur.pending with
    | .chooseReplacement chooser choices =>
      cur := mustApply cur chooser (.chooseReplacement choices[0]!)
    | _ => fuel := 0
  return cur

private def countLifeGainsSince (g : Game) (sIdx : Nat) : Array (PlayerId × Nat × Option BatchId) :=
  (g.events.extract sIdx g.events.size).filterMap fun e =>
    match e.change with
    | .rules (.life (.gained q amt)) => some (q, amt, e.batch)
    | _ => none

#guard
  -- 3a. Unified `Instruction.dealDamageFixed` to each player:
  let gEachPl0 := addTwoDmgReps gBase
  let sEachPl := gEachPl0.events.size
  let gEachPlPaused :=
    gEachPl0.applyAbilityEffect p0 { body := Instruction.dealDamageFixed (.players .eachPlayer) 1 } #[] (some llSrc.id)
  let eachPlPausedOk := match gEachPlPaused.pending with | .chooseReplacement .. => true | _ => false
  let gEachPlDone := resolveAllRepChoices gEachPlPaused
  let eachPlGains := countLifeGainsSince gEachPlDone sEachPl
  -- Selecting `+1` then `×2` deals `(1 + 1) * 2 = 4` to each of the 3 players => single `12` life gain!
  let eachPlOk := eachPlPausedOk && eachPlGains.size == 1 && eachPlGains[0]!.1 == p0 && eachPlGains[0]!.2.1 == 12
  -- 3b. Unified `Instruction.dealDamageFixed` to each creature except your tokens:
  let gTok0 := addTwoDmgReps gBase
  let (gTok1, _) := gTok0.createToken p0 Game.humanSoldierToken (cause := some testCause)
  let sExceptTok := gTok1.events.size
  let gExceptPaused :=
    gTok1.applyAbilityEffect p0
      { body := Instruction.dealDamageFixed
          (.objects (.inZones .battlefield (.all #[.hasType .creature, .not (.all #[.isToken true, .controlledBy .you])]))) 1 }
      #[] (some llSrc.id)
  let exceptPausedOk := match gExceptPaused.pending with | .chooseReplacement .. => true | _ => false
  let gExceptDone := resolveAllRepChoices gExceptPaused
  let exceptGains := countLifeGainsSince gExceptDone sExceptTok
  -- Hits `llSrc`, `v1`, `v2` (3 non-token creatures, skipping `p0`'s Soldier token) for 4 each => single `12` life gain!
  let soldierStillUndamaged :=
    gExceptDone.battlefield.any (fun o => o.printed.isToken && o.status.damage == 0)
  let exceptTokOk :=
    exceptPausedOk && soldierStillUndamaged &&
    exceptGains.size == 1 && exceptGains[0]!.1 == p0 && exceptGains[0]!.2.1 == 12
  -- 3c. Unified `Instruction.dealDamageFixed` to each creature or planeswalker an opponent controls:
  let gOppCp0 := addTwoDmgReps gBase
  let sOppCp := gOppCp0.events.size
  let gOppCpPaused :=
    gOppCp0.applyAbilityEffect p0
      { body := Instruction.dealDamageFixed
          (.objects (.inZones .battlefield (.all #[.any #[.hasType .creature, .hasType .planeswalker], .controlledBy .opponent]))) 1 }
      #[] (some llSrc.id)
  let oppCpPausedOk := match gOppCpPaused.pending with | .chooseReplacement .. => true | _ => false
  let gOppCpDone := resolveAllRepChoices gOppCpPaused
  let oppCpGains := countLifeGainsSince gOppCpDone sOppCp
  -- Hits `v1` and `v2` for 4 each => single `8` life gain!
  let oppCpOk := oppCpPausedOk && oppCpGains.size == 1 && oppCpGains[0]!.1 == p0 && oppCpGains[0]!.2.1 == 8
  -- 3d. Unified `Instruction.dealDamageFixed` to up to one creature/planeswalker and target player:
  let upToOneAndPlEff : Effect := {
    targets := { slots := #[
      { domain := .creatureOrPlaneswalker, count := .upTo 1 },
      .of .anyPlayer
    ] }
    body := Instruction.dealDamageFixed .allTargets 1
  }
  let gUpTo0 := addTwoDmgReps gBase
  let sUpTo := gUpTo0.events.size
  let gUpToPaused :=
    gUpTo0.applyAbilityEffect p0 upToOneAndPlEff
      #[Target.permanent v1.id, Target.player p2] (some llSrc.id)
  let upToPausedOk := match gUpToPaused.pending with | .chooseReplacement .. => true | _ => false
  let gUpToDone := resolveAllRepChoices gUpToPaused
  let upToGains := countLifeGainsSince gUpToDone sUpTo
  let upToOk := upToPausedOk && upToGains.size == 1 && upToGains[0]!.1 == p0 && upToGains[0]!.2.1 == 8
  -- 3e. `dealDamageToPlayers` across `Pending.chooseReplacement`:
  let gCauseOpp0 := addTwoDmgReps gBase
  let sCauseOpp := gCauseOpp0.events.size
  let gCauseOppPaused :=
    gCauseOpp0.dealDamageToPlayers #[p1, p2] 1 (source := some llSrc) (cause := some testCause)
  let causeOppPausedOk := match gCauseOppPaused.pending with | .chooseReplacement .. => true | _ => false
  let gCauseOppDone := resolveAllRepChoices gCauseOppPaused
  let causeOppGains := countLifeGainsSince gCauseOppDone sCauseOpp
  let causeOppOk :=
    causeOppPausedOk && causeOppGains.size == 1 && causeOppGains[0]!.1 == p0 && causeOppGains[0]!.2.1 == 8
  mustHold "3a.damageEachPlayer" eachPlOk &&
  mustHold "3.replay" (replayOk #[gEachPlDone]) &&
  mustHold "3b.damageEachCreatureExceptYourTokens" exceptTokOk &&
  mustHold "3.replay" (replayOk #[gExceptDone]) &&
  mustHold "3c.damageEachOppCreatureAndPw" oppCpOk &&
  mustHold "3.replay" (replayOk #[gOppCpDone]) &&
  mustHold "3d.damageUpToOneAndPlayer" upToOk &&
  mustHold "3.replay" (replayOk #[gUpToDone]) &&
  mustHold "3e.causeDealsDamageToOpponents" causeOppOk &&
  mustHold "3.replay" (replayOk #[gCauseOppDone])

#guard
  -- 3f. Unified divided damage and multi-permanent damage +
  --     `Pumps.dealDamageLoseIndestructibleExileTo` across `Pending.chooseReplacement`:
  let gTrig0 := addTwoDmgReps gBase
  let sDiv := gTrig0.events.size
  let gDivPaused :=
    gTrig0.applyTriggeredAbility p0 (.onEnterDealDividedDamage 2 2) (some llSrc.id)
      #[Target.permanent v1.id, Target.player p2] #[1, 1]
  let divPausedOk := match gDivPaused.pending with | .chooseReplacement .. => true | _ => false
  let gDivDone := resolveAllRepChoices gDivPaused
  let divGains := countLifeGainsSince gDivDone sDiv
  let divOk := divPausedOk && divGains.size == 1 && divGains[0]!.1 == p0 && divGains[0]!.2.1 == 8
  let sObjs := gTrig0.events.size
  let gObjsPaused :=
    gTrig0.applyAbilityEffect p0
      { body := Instruction.dealDamageFixed
          (.objects (.inZones .battlefield (.all #[.hasType .creature, .controlledBy .opponent]))) 1 }
      #[] (some llSrc.id)
  let objsPausedOk := match gObjsPaused.pending with | .chooseReplacement .. => true | _ => false
  let gObjsDone := resolveAllRepChoices gObjsPaused
  let objsGains := countLifeGainsSince gObjsDone sObjs
  let objsOk := objsPausedOk && objsGains.size == 1 && objsGains[0]!.1 == p0 && objsGains[0]!.2.1 == 8
  let sSmite := gTrig0.events.size
  let gSmitePaused := gTrig0.applyEffect p0 (Effect.dealDamageLoseIndestructibleExile 1) #[.permanent v1.id] (sourceId := some llSrc.id)
  let smitePausedOk := match gSmitePaused.pending with | .chooseReplacement .. => true | _ => false
  let gSmiteDone := resolveAllRepChoices gSmitePaused
  let smiteGains := countLifeGainsSince gSmiteDone sSmite
  let smiteOk :=
    smitePausedOk && smiteGains.size == 1 && smiteGains[0]!.1 == p0 && smiteGains[0]!.2.1 == 4 &&
    gSmiteDone.untilEotLosesIndestructible (gSmiteDone.object! v1.id) &&
    gSmiteDone.untilEotExileIfDies (gSmiteDone.object! v1.id)
  mustHold "3f.triggerDividedAndSmite" divOk &&
  mustHold "3.replay" (replayOk #[gDivDone]) &&
  mustHold "3f.triggerDividedAndSmite" objsOk &&
  mustHold "3.replay" (replayOk #[gObjsDone]) &&
  mustHold "3f.triggerDividedAndSmite" smiteOk &&
  mustHold "3.replay" (replayOk #[gSmiteDone])

end Part5G15

end Phase25Item3EventAlignment

section Phase25Item4EventAlignment

def mkSixSeatThreeTeams25i4 (seed : UInt64 := 2540) : Game :=
  let cfg : StartConfig := {
    seats := #[
      { name := "Chandra", deck := testRedDeck, teammate := some ⟨1⟩ },
      { name := "Nissa", deck := testGreenDeck, teammate := some ⟨0⟩ },
      { name := "Liliana", deck := testRedDeck, teammate := some ⟨3⟩ },
      { name := "Jace", deck := testGreenDeck, teammate := some ⟨2⟩ },
      { name := "Ajani", deck := testRedDeck, teammate := some ⟨5⟩ },
      { name := "Gideon", deck := testGreenDeck, teammate := some ⟨4⟩ }
    ]
    format := .constructed
    seed
    startingPlayer := some 0
  }
  match Start.start cfg with
  | .ok g => (keepOpeningHands g 40).advanceStep
  | .error e => panic! e

-- 1. CR 726.2 / 726.4 / 113.8 / 800.4a,d / 805.4, 805.4a (Rulings 937, 938, 940):
--    Inherent sourceless monarch end-step draw & combat-damage triggers + 2HG succession.
namespace Part5G16

#guard
  -- 1a. 2HG monarch end-step draw fires once on the shared turn's final seat (`⟨1⟩`),
  --     stays sourceless (`ctxSrc = none`, CR 113.8), and still draws for `⟨0⟩` if `⟨2⟩`
  --     steals the monarchy before resolution (Ruling 938):
  let gMon2hg0 := (mkTwoHeadedGiant24i4 2541).becomeMonarch ⟨0⟩
  let gSeat0End := gMon2hg0.record (GameEvent.stepped gMon2hg0.turnNumber .end ⟨0⟩)
  let gSeat1 := (gSeat0End.startNextTurn).record (GameEvent.stepped gMon2hg0.turnNumber .end ⟨1⟩)
  let seat1TrigQueued :=
    gSeat0End.waitingTriggers.isEmpty &&
    gSeat1.waitingTriggers.size == 1 &&
    gSeat1.waitingTriggers[0]!.controller == ⟨0⟩ &&
    gSeat1.waitingTriggers[0]!.source.id == noSourceSentinelId
  let gSeat1Stacked := gSeat1.receivePriority ⟨1⟩
  let stackObj? := gSeat1Stacked.stack.back?.bind (fun se => gSeat1Stacked.findObject? se.objectId)
  let sourcelessOnStack := stackObj?.any (fun so => so.sourceId == none)
  let hand0Before := (gSeat1Stacked.player ⟨0⟩).hand.size
  let sDraw := gSeat1Stacked.events.size
  let gSeat1StolenRes := (gSeat1Stacked.becomeMonarch ⟨2⟩).resolveTop
  let drawMovedSourceless :=
    (gSeat1StolenRes.events.extract sDraw gSeat1StolenRes.events.size).any fun e =>
      match e.change, e.cause? with
      | .rules (.zone (.moved _ _ (.library ⟨0⟩) (.hand ⟨0⟩) ..)), some (.oneShotEffect _ src _) =>
        src == none
      | _, _ => false
  let endStepDrawOk :=
    seat1TrigQueued &&
    sourcelessOnStack &&
    (gSeat1StolenRes.player ⟨2⟩).isMonarch &&
    (gSeat1StolenRes.player ⟨0⟩).hand.size == hand0Before + 1 &&
    drawMovedSourceless
  -- 1b. Multiple creatures dealing combat damage to the monarch queue one sourceless
  --     monarch trigger per attacking creature (ordered by the monarch, Ruling 940);
  --     lethal combat damage removes the monarch's waiting trigger via CR 800.4a,d (Ruling 937):
  let g3 := (mkThreePlayer24i4 2542).becomeMonarch ⟨0⟩
  let g3Bears := addPermanent (addPermanent g3 bear ⟨1⟩ ⟨1⟩) bear ⟨2⟩ ⟨2⟩
  let b1 := (g3Bears.battlefield.filter (fun o => o.name == bear.name && o.controller == some ⟨1⟩))[0]!.id
  let b2 := (g3Bears.battlefield.filter (fun o => o.name == bear.name && o.controller == some ⟨2⟩))[0]!.id
  let combatCause : EventCause := .turnBased (.dealCombatDamage false)
  let g3Hit := g3Bears.withBatch (some combatCause) fun g =>
    let g := g.record (GameEvent.damagedPlayer g.turnNumber
      (g.snapshotDamageSource (g.object! b1)) ⟨0⟩ 2 true (cause := combatCause))
    g.record (GameEvent.damagedPlayer g.turnNumber
      (g.snapshotDamageSource (g.object! b2)) ⟨0⟩ 2 true (cause := combatCause))
  let g3Prio := g3Hit.receivePriority ⟨0⟩
  let twoPrompted :=
    g3Hit.waitingTriggers.size == 2 &&
    g3Hit.waitingTriggers.all (fun w => w.controller == ⟨0⟩ && w.source.id == noSourceSentinelId) &&
    (match g3Prio.pending with | .chooseTriggerToStack ⟨0⟩ => true | _ => false)
  let g3Stacked := mustApply g3Prio ⟨0⟩ (.stackTriggers #[0, 1])
  let g3ResTop := g3Stacked.resolveTop
  let g3ResBot := g3ResTop.resolveTop
  let monarchCauseSourceless :=
    match g3ResBot.events.findRev? (fun e => match e.change with | .rules (.player (.becameMonarch ..)) => true | _ => false) with
    | some e => match e.cause? with | some (.oneShotEffect _ src _) => src == none | _ => false
    | none => false
  let multiHitOk :=
    twoPrompted &&
    (g3ResTop.player ⟨2⟩).isMonarch &&
    (g3ResBot.player ⟨1⟩).isMonarch &&
    monarchCauseSourceless
  -- Lethal combat damage: `⟨0⟩` is at 2 life on `⟨2⟩`'s turn; `⟨1⟩`'s bear deals 2 combat damage to `⟨0⟩`.
  -- `⟨0⟩`'s monarch trigger is removed when `⟨0⟩` loses/leaves (CR 800.4a,d), so active player `⟨2⟩`
  -- inherits the monarchy via CR 726.4 and `⟨1⟩` never steals it from a dead trigger!
  let g3Lethal0 := ((g3Bears.startNextTurn).startNextTurn).loseLife ⟨0⟩ 18 (cause := some testCause)
  let g3LethalHit := g3Lethal0.withBatch (some combatCause) fun g =>
    let g := g.record (GameEvent.damagedPlayer g.turnNumber
      (g.snapshotDamageSource (g.object! b1)) ⟨0⟩ 2 true (cause := combatCause))
    g.record (GameEvent.life g.turnNumber ⟨0⟩ 2 false true true (cause := combatCause))
  let g3LethalAfter := g3LethalHit.receivePriority ⟨2⟩
  let lethalOk :=
    g3LethalHit.waitingTriggers.size == 1 &&
    (g3LethalAfter.player ⟨0⟩).leftTheGame &&
    g3LethalAfter.waitingTriggers.isEmpty &&
    g3LethalAfter.stack.isEmpty &&
    (g3LethalAfter.player ⟨2⟩).isMonarch &&
    !(g3LethalAfter.player ⟨1⟩).isMonarch
  mustHold "1a.endStepDraw" endStepDrawOk &&
  mustHold "1.replay" (replayOk #[gSeat1StolenRes]) &&
  mustHold "1b.multiHitAndLethal" multiHitOk &&
  mustHold "1.replay" (replayOk #[g3ResBot]) &&
  mustHold "1b.multiHitAndLethal" lethalOk &&
  mustHold "1.replay" (replayOk #[g3LethalAfter])

#guard
  -- 1c. CR 726.4 2HG succession: when active player `⟨0⟩` has already departed on Seat `⟨0⟩`
  --     while teammate `⟨1⟩`'s seat has not yet begun (`!isSharedTurnFinalSeat`), an opponent
  --     monarch `⟨4⟩` leaving passes monarchy to `⟨1⟩` (`nextLiving activePlayer`), whereas on
  --     final Seat `⟨1⟩` (`isSharedTurnFinalSeat`), `⟨1⟩` leaving passes monarchy to `⟨2⟩`:
  let g6 := (mkSixSeatThreeTeams25i4 2543).becomeMonarch ⟨4⟩
  let g6MidLeave := (g6.playerLeavesGame ⟨0⟩).playerLeavesGame ⟨4⟩
  let g6FinalSeat := ((mkSixSeatThreeTeams25i4 2544).startNextTurn).becomeMonarch ⟨1⟩
  let g6FinalLeave := g6FinalSeat.playerLeavesGame ⟨1⟩
  let successionOk :=
    (g6MidLeave.player ⟨1⟩).isMonarch &&
    (g6FinalLeave.player ⟨2⟩).isMonarch
  mustHold "1c.succession2hg" successionOk &&
  mustHold "1.replay" (replayOk #[g6MidLeave]) &&
  mustHold "1.replay" (replayOk #[g6FinalLeave])

end Part5G16

-- 2. CR 302.6 / 101.2 / 800.4k,m / 805.4a / 810.2:
--    2HG shared-turn summoning sickness, active-team `opponentsCantCastOnActiveTurn` / `canCastForSneak`,
--    and `startNextTurnCore` `departed` deduplication.
#guard
  let g0 := mkTwoHeadedGiant24i4 2545
  let gIns := insertObject (insertObject g0 bear ⟨0⟩ (.hand ⟨0⟩)) bear ⟨1⟩ (.hand ⟨1⟩)
  let c0Card := (gIns.player ⟨0⟩).hand.back!
  let c1Card := (gIns.player ⟨1⟩).hand.back!
  let (gPut0, c0Id) := gIns.putOntoBattlefield c0Card ⟨0⟩ (cause := some testCause)
  let (gPut1, c1Id) := gPut0.putOntoBattlefield c1Card ⟨1⟩ (cause := some testCause)
  let gWithOpp := addPermanent gPut1 bear ⟨2⟩ ⟨2⟩
  let stolenId := (gWithOpp.battlefield.filter (fun o => o.name == bear.name && o.controller == some ⟨2⟩))[0]!.id
  let gStolen := gWithOpp.createEffect (.layered (.objects #[stolenId]) (.control ⟨1⟩) .indefinite) (cause := some testCause)
  -- Advance from Seat `⟨0⟩` into Seat `⟨1⟩` of the SAME shared turn (including `⟨1⟩`'s untap step):
  let gMateSeat := gStolen.startNextTurnAndBegin
  let stillSickOnMateSeat :=
    gMateSeat.activePlayer == ⟨1⟩ &&
    (gMateSeat.object! c0Id).status.summoningSick &&
    (gMateSeat.object! c1Id).status.summoningSick &&
    gMateSeat.hasSummoningSickness (gMateSeat.object! c0Id) &&
    gMateSeat.hasSummoningSickness (gMateSeat.object! c1Id) &&
    gMateSeat.hasSummoningSickness (gMateSeat.object! stolenId)
  -- Advance through Team B (`⟨2⟩`, `⟨3⟩`) back to Team A's next shared turn (`⟨0⟩`):
  let gNextTeamA := ((gMateSeat.startNextTurnAndBegin).startNextTurnAndBegin).startNextTurnAndBegin
  let clearedOnNextSharedTurn :=
    gNextTeamA.activePlayer == ⟨0⟩ &&
    !(gNextTeamA.object! c0Id).status.summoningSick &&
    !(gNextTeamA.object! c1Id).status.summoningSick &&
    !gNextTeamA.hasSummoningSickness (gNextTeamA.object! c0Id) &&
    !gNextTeamA.hasSummoningSickness (gNextTeamA.object! c1Id) &&
    !gNextTeamA.hasSummoningSickness (gNextTeamA.object! stolenId)

  -- Active-team `opponentsCantCastOnActiveTurn` & `canCastForSneak`:
  let grandAbolisherDef : CardDef := {
    bear with
    name := "P25i4 Team Abolisher"
    staticAbilities := #[.opponentsCantCastOnYourTurn]
  }
  let gAbol := addPermanent g0 grandAbolisherDef ⟨1⟩ ⟨1⟩
  let gBlk := gAbol.record (GameEvent.stepped gAbol.turnNumber .declareBlockers ⟨0⟩)
  let activeTeamChecksOk :=
    !gBlk.opponentsCantCastOnActiveTurn ⟨0⟩ &&
    !gBlk.opponentsCantCastOnActiveTurn ⟨1⟩ &&
    gBlk.opponentsCantCastOnActiveTurn ⟨2⟩ &&
    gBlk.canCastForSneak ⟨0⟩ &&
    gBlk.canCastForSneak ⟨1⟩ &&
    !gBlk.canCastForSneak ⟨2⟩

  -- `Turns.startNextTurnCore` deduplicates `departed` when a player with multiple queued extra turns leaves:
  let g3Ex0 := addPermanent (mkThreePlayer24i4 2546) bear ⟨0⟩ ⟨0⟩
  let exBearId := (g3Ex0.battlefield.filter (·.name == bear.name))[0]!.id
  let g3Ex1 := (g3Ex0.record (GameEvent.extraTurnAdded g3Ex0.turnNumber ⟨1⟩ (cause := testCause)))
    |>.record (GameEvent.extraTurnAdded g3Ex0.turnNumber ⟨1⟩ (cause := testCause))
  let g3Ex3 := g3Ex1.createEffect
    (.layered (.objects #[exBearId]) (.ptModify 1 1) (.untilEndOfNextTurnOf ⟨1⟩))
    (cause := some testCause)
  let g3ExDeparted := (g3Ex3.concede ⟨1⟩).startNextTurn
  let departedDedupOk :=
    g3ExDeparted.activePlayer == ⟨2⟩ &&
    g3ExDeparted.activeEffects.isEmpty &&
    g3ExDeparted.power (g3ExDeparted.object! exBearId) == 2

  mustHold "2a.sharedTurnSummoningSickness" (stillSickOnMateSeat && clearedOnNextSharedTurn) &&
  mustHold "2b.activeTeamAndDeparted" (activeTeamChecksOk && departedDedupOk) &&
  mustHold "2.replay" (replayOk #[gStolen, gMateSeat, gNextTeamA, gBlk, g3ExDeparted])

-- 3. CR 109.2 / 118.12a / 205.3j / 508.1d / 508.4c / 603.7c / 608.2h:
--    *Jace, Multiverse Architect* `{2}` tax & controller/subtype-scoped `cantAttackJace`,
--    plus `.merfolkAttackPlayer`, `.creatureAttacksYouOrYourPlaneswalker`, and *Garruk, Curse Breaker* scoping.
#guard
  let jaceSubDef : CardDef := { name := "Sculptor of Minds", types := #[.planeswalker], subtypes := #[.jace], loyalty := some 4 }
  let fakeJaceNameDef : CardDef := { name := "Jace Impostor", types := #[.planeswalker], subtypes := #[.bolas], loyalty := some 4 }
  let addPw4 (g : Game) (c : CardDef) (p : PlayerId) : Game :=
    insertObject g c p .battlefield (some p) { summoningSick := false, counters := #[(.loyalty, 4)] }
  let g2hg := mkTwoHeadedGiant24i4 2547
  let gJ0 := addPw4 (addPw4 (addPw4 g2hg jaceSubDef ⟨2⟩) jaceSubDef ⟨3⟩) fakeJaceNameDef ⟨2⟩
  let j2Id := (gJ0.battlefield.filter (fun o => o.name == jaceSubDef.name && o.controller == some ⟨2⟩))[0]!.id
  let j3Id := (gJ0.battlefield.filter (fun o => o.name == jaceSubDef.name && o.controller == some ⟨3⟩))[0]!.id
  let fakeId := (gJ0.battlefield.filter (fun o => o.name == fakeJaceNameDef.name))[0]!.id
  let handBeforePay := (gJ0.player ⟨0⟩).hand.size
  let gJWithMana := gJ0.addMana ⟨0⟩ .colorless 2
  let jaceTaxEff := jaceMultiverseArchitect.triggeredAbilities[0]!.effect
  let gJPromptPay := (gJWithMana.change (.pushContinuationFrame {})).applyAbilityEffect ⟨2⟩ jaceTaxEff #[] (some j2Id)
  let gJPaid := mustApply gJPromptPay ⟨0⟩ .payGeneric
  let paidOk :=
    gJPaid.pending == .none &&
    (gJPaid.player ⟨0⟩).hand.size == handBeforePay &&
    !gJPaid.cantAttackJace ⟨0⟩ (gJPaid.object! j2Id)

  let gJPromptDec := (gJ0.change (.pushContinuationFrame {})).applyAbilityEffect ⟨2⟩ jaceTaxEff #[] (some j2Id)
  let gJDeclined := mustApply gJPromptDec ⟨0⟩ .decline
  let declinedScopedOk :=
    gJDeclined.cantAttackJace ⟨0⟩ (gJDeclined.object! j2Id) &&
    !gJDeclined.cantAttackJace ⟨0⟩ (gJDeclined.object! j3Id) &&
    !gJDeclined.cantAttackJace ⟨0⟩ (gJDeclined.object! fakeId)

  -- Conceding in a 3-player game while `.payOrLetCounter` is pending cleanly flushes `.unlessPays`:
  let g3J0 := addPw4 (mkThreePlayer24i4 2548) jaceSubDef ⟨1⟩
  let j3pId := (g3J0.battlefield.filter (·.name == jaceSubDef.name))[0]!.id
  let g3JPrompt := (g3J0.change (.pushContinuationFrame {})).applyAbilityEffect ⟨1⟩ jaceTaxEff #[] (some j3pId)
  let g3JConcede := g3JPrompt.concede ⟨0⟩
  let concedeFlushOk :=
    (g3JConcede.player ⟨0⟩).leftTheGame &&
    !(match g3JConcede.pending with
      | .resolutionChoice ⟨0⟩ (.chooseBool _ _ _ _ (.interp true none) ..) => true
      | _ => false) &&
    g3JConcede.topInterp?.isNone

  -- `.merfolkAttackPlayer`, `.creatureAttacksYouOrYourPlaneswalker`, and *Garruk, Curse Breaker* locked attackers:
  let merfolkDef : CardDef := creature "P25i4 Merfolk" ManaCost.empty #[.merfolk] 2 2
  let merfolkWatcherDef : CardDef := {
    bear with
    name := "P25i4 Merfolk Watcher"
    triggeredAbilities := #[TriggeredAbility.onWatch Effect.watchMerfolkAttackDraw]
  }
  let revengeWatcherDef : CardDef := {
    bear with
    name := "P25i4 Revenge Watcher"
    triggeredAbilities := #[TriggeredAbility.ofPattern .creatureAttacksYouOrYourPlaneswalker (Instruction.gainLifeFixed 1)]
  }
  let garrukWatcherDef : CardDef := {
    bear with
    name := "P25i4 Garruk Watcher"
    triggeredAbilities := #[TriggeredAbility.ofPattern .creaturesAttackYourOpponent (Instruction.pumpAndTrample .triggerSubject 2 2) (grouping := .perPlayerInBatch)]
  }
  let battleDef : CardDef := {
    name := "P25i4 Siege Battle"
    types := #[.battle]
    subtypes := #[.siege]
    defense := some 4
  }
  let gComb0 :=
    let g := mkThreePlayer24i4 2549
    let g := addPermanent (addPermanent g merfolkDef ⟨0⟩ ⟨0⟩) merfolkWatcherDef ⟨0⟩ ⟨0⟩
    let g := addPermanent (addPermanent (addPw4 g jaceSubDef ⟨1⟩) battleDef ⟨1⟩ ⟨1⟩) revengeWatcherDef ⟨1⟩ ⟨1⟩
    addPermanent g garrukWatcherDef ⟨2⟩ ⟨2⟩
  let mfId := (gComb0.battlefield.filter (·.name == merfolkDef.name))[0]!.id
  let pw1Id := (gComb0.battlefield.filter (·.name == jaceSubDef.name))[0]!.id
  let bat1Id := (gComb0.battlefield.filter (·.name == battleDef.name))[0]!.id
  let declCause := some (EventCause.turnBased .declareAttackers)
  -- Attacking a planeswalker: fires `.creatureAttacksYouOrYourPlaneswalker` for `⟨1⟩`, NOT `.merfolkAttackPlayer` or Garruk!
  let mfSnapPw := { (gComb0.snapshot (gComb0.object! mfId)) with attacking := true, attackingTarget := some (.planeswalker pw1Id) }
  let gAtkPw := gComb0.record (GameEvent.attackersDeclared gComb0.turnNumber ⟨0⟩ #[(mfSnapPw, .planeswalker pw1Id)] (cause := declCause))
  let atkPwOk :=
    gAtkPw.waitingTriggers.size == 1 &&
    gAtkPw.waitingTriggers[0]!.controller == ⟨1⟩ &&
    gAtkPw.waitingTriggers[0]!.pattern == .creatureAttacksYouOrYourPlaneswalker
  -- Attacking a battle: fires NEITHER `.merfolkAttackPlayer` NOR `.creatureAttacksYouOrYourPlaneswalker` NOR Garruk!
  let mfSnapBat := { (gComb0.snapshot (gComb0.object! mfId)) with attacking := true, attackingTarget := some (.battle bat1Id) }
  let gAtkBat := gComb0.record (GameEvent.attackersDeclared gComb0.turnNumber ⟨0⟩ #[(mfSnapBat, .battle bat1Id)] (cause := declCause))
  let atkBatOk := gAtkBat.waitingTriggers.isEmpty
  -- Attacking player `⟨1⟩`: fires `.merfolkAttackPlayer`, `.creatureAttacksYouOrYourPlaneswalker`, AND `⟨2⟩`'s Garruk (locking `#[mfId]`):
  let mfSnapPl := { (gComb0.snapshot (gComb0.object! mfId)) with attacking := true, attackingTarget := some (.player ⟨1⟩) }
  let gAtkPl0 := gComb0.record (GameEvent.attackersDeclared gComb0.turnNumber ⟨0⟩ #[(mfSnapPl, .player ⟨1⟩)] (cause := declCause))
  let gAtkPlStacked := gAtkPl0.receivePriority ⟨0⟩
  -- Put a second creature onto the battlefield tapped & attacking `⟨1⟩` BEFORE Garruk's trigger on top of stack resolves:
  let gAtkWithLate := insertObject gAtkPlStacked bear ⟨0⟩ (.hand ⟨0⟩)
  let lateCard := (gAtkWithLate.player ⟨0⟩).hand.back!
  let (gAtkLateEntered, lateId) := gAtkWithLate.putOntoBattlefield lateCard ⟨0⟩
    (tapped := true) (attacking := true) (attackingTarget := some (.player ⟨1⟩)) (cause := some testCause)
  -- APNAP puts `⟨0⟩` bottom, `⟨1⟩` middle, `⟨2⟩` (Garruk) on top! Resolve top (Garruk):
  let gGarrukRes := gAtkLateEntered.resolveTop
  let garrukLockedOk :=
    gGarrukRes.power (gGarrukRes.object! mfId) == 4 &&
    gGarrukRes.toughness (gGarrukRes.object! mfId) == 4 &&
    gGarrukRes.hasTrample (gGarrukRes.object! mfId) &&
    gGarrukRes.power (gGarrukRes.object! lateId) == 2 &&
    !gGarrukRes.hasTrample (gGarrukRes.object! lateId)

  mustHold "3a.jaceTaxPayDeclineConcede" (paidOk && declinedScopedOk && concedeFlushOk) &&
  mustHold "3b.combatTriggerScoping" (atkPwOk && atkBatOk && garrukLockedOk) &&
  mustHold "3.replay" (replayOk #[gJPaid, gJDeclined, g3JConcede, gAtkPw, gAtkBat, gGarrukRes])

-- 4. CR 122.1c–d / 611.2a / 613.1a,c / 704.5q / 800.4c:
--    Shield, stun, and CR 704.5q counter removals routed through `recordRemoveCounters`
--    (`.whileSourceHasCounter` expiry + CR 800.4c control exile) and layer-resolved `g.name` logs.
#guard
  let gBase := addPermanent miniAfterDraw bear me me
  let bId := (gBase.battlefield.filter (·.name == bear.name))[0]!.id
  -- 4a. Shield counter removals (`destroyPermanent`, prevented `markDamageOn`, unpreventable `markDamageOn`):
  let mkShielded : Game :=
    let g := gBase.recordPutCounters bId .shield 1 (byPlayer := some me) (cause := some testCause)
    g.createEffect (.layered (.objects #[bId]) (.ptModify 3 3) (.whileSourceHasCounter bId .shield))
      (cause := some testCause)
  let gShieldDestroy := mkShielded.destroyPermanent (mkShielded.object! bId) (cause := some testCause)
  let gShieldPrevDmg := mkShielded.markDamageOn (mkShielded.object! bId) 2 "" (cause := some testCause)
  let gShieldUnprevDmg := mkShielded.markDamageOn (mkShielded.object! bId) 1 "" (unpreventable := true) (cause := some testCause)
  let shieldExpiryOk :=
    gShieldDestroy.power (gShieldDestroy.object! bId) == 2 &&
    gShieldPrevDmg.power (gShieldPrevDmg.object! bId) == 2 &&
    gShieldUnprevDmg.power (gShieldUnprevDmg.object! bId) == 2 &&
    (gShieldUnprevDmg.object! bId).status.damage == 1

  -- 4b. Stun counter removals (`untapStepPermanents` and `untapPermanent`):
  let mkStunned : Game :=
    let g := (gBase.becomeTapped (gBase.object! bId) (cause := some testCause))
      |>.recordPutCounters bId .stun 1 (byPlayer := some me) (cause := some testCause)
    g.createEffect (.layered (.objects #[bId]) (.ptModify 2 2) (.whileSourceHasCounter bId .stun))
      (cause := some testCause)
  let gStunStep := mkStunned.untapStepPermanents #[bId]
  let gStunEffect := mkStunned.untapPermanent (mkStunned.object! bId) (cause := some testCause)
  let stunExpiryOk :=
    (gStunStep.object! bId).status.tapped &&
    (gStunStep.object! bId).status.stun == 0 &&
    gStunStep.power (gStunStep.object! bId) == 2 &&
    (gStunEffect.object! bId).status.tapped &&
    (gStunEffect.object! bId).status.stun == 0 &&
    gStunEffect.power (gStunEffect.object! bId) == 2

  -- 4c. CR 704.5q counter annihilation expires `.whileSourceHasCounter` Layer 2 control
  --     via `endControlEffectById` BEFORE `expireMatching`, exiling `victimId` under CR 800.4c
  --     when its default controller `⟨1⟩` has left the game:
  let g3 := mkThreePlayer24i4 2550
  let g3Src := addPermanent g3 bear ⟨0⟩ ⟨0⟩
  let srcId := (g3Src.battlefield.filter (·.name == bear.name))[0]!.id
  let g3Ins := insertObject g3Src bear ⟨0⟩ (.hand ⟨0⟩)
  let vCard := (g3Ins.player ⟨0⟩).hand.back!
  -- `⟨0⟩` owns `vCard`, put onto battlefield under `⟨1⟩`'s control (`defaultController = some ⟨1⟩`):
  let (g3Put, victimId) := g3Ins.putOntoBattlefield vCard ⟨1⟩ (cause := some testCause)
  let g3Plus := g3Put.recordPutCounters srcId .plusOnePlusOne 1 (byPlayer := some ⟨0⟩) (cause := some testCause)
  let g3Ctrl := g3Plus.createEffect
    (.layered (.objects #[victimId]) (.control ⟨2⟩) (.whileSourceHasCounter srcId .plusOnePlusOne))
    (cause := some testCause)
  -- `⟨1⟩` concedes (`victimId` is owned by `⟨0⟩` and controlled by `⟨2⟩`, so it remains on battlefield):
  let g3AfterConcede := g3Ctrl.concede ⟨1⟩
  let stillOnBfBefore7045q := (g3AfterConcede.object! victimId).isOnBattlefield
  -- Put a `-1/-1` counter on `srcId` and run SBAs (CR 704.5q removes `+1/+1` & `-1/-1` pair -> CR 800.4c exiles `victimId`!):
  let g3Annihilated := (g3AfterConcede.recordPutCounters srcId .minusOneMinusOne 1
    (byPlayer := some ⟨0⟩) (cause := some testCause)).checkSBA
  let cr7045q8004cOk :=
    stillOnBfBefore7045q &&
    (g3Annihilated.object! srcId).status.plusOnePlusOne == 0 &&
    (g3Annihilated.object! srcId).status.minusOneMinusOne == 0 &&
    (g3Annihilated.findObject? victimId).isNone &&
    (g3Annihilated.object! (g3Annihilated.followMoved victimId)).zone == .exile &&
    g3Annihilated.log.any (fun s => s.contains "CR 800.4c")

  -- 4d. Layer-resolved `g.name` in pump & lethal-damage SBA logs (CR 613.1a,c):
  let renamedDef : CardDef := creature "Renamed Champion" ManaCost.empty #[.hero] 2 2
  let gCopy := gBase.createEffect
    (.layered (.objects #[bId]) (.copy renamedDef) .untilEndOfTurn)
    (cause := some testCause)
  let gPumped := gCopy.pumpPermanent (gCopy.object! bId) 1 1
  let gLethal := (gPumped.markDamageOn (gPumped.object! bId) 3 "" (cause := some testCause)).checkSBA
  let layerNameLogOk :=
    gPumped.log.any (fun s => s.contains "Renamed Champion gets +1/+1") &&
    gLethal.log.any (fun s => s.contains "Renamed Champion dies from lethal damage")

  mustHold "4a.shieldExpiry" shieldExpiryOk &&
  mustHold "4b.stunExpiry" stunExpiryOk &&
  mustHold "4c.cr7045qAnd8004c" cr7045q8004cOk &&
  mustHold "4d.layerNameLog" layerNameLogOk &&
  mustHold "4.replay" (replayOk #[gShieldDestroy, gShieldPrevDmg, gShieldUnprevDmg, gStunStep, gStunEffect, g3Annihilated, gLethal])

end Phase25Item4EventAlignment

section Phase26Item1EventAlignment

private def mkThreePlayer26i1 (_seed : UInt64 := 0) : Game := miniThreePlayer

def mkSixSeatThreeTeams26i1 (seed : UInt64 := 2611) : Game :=
  let cfg : StartConfig := {
    seats := #[
      { name := "Chandra", deck := testRedDeck, teammate := some ⟨1⟩ },
      { name := "Nissa", deck := testGreenDeck, teammate := some ⟨0⟩ },
      { name := "Liliana", deck := testRedDeck, teammate := some ⟨3⟩ },
      { name := "Jace", deck := testGreenDeck, teammate := some ⟨2⟩ },
      { name := "Ajani", deck := testRedDeck, teammate := some ⟨5⟩ },
      { name := "Gideon", deck := testGreenDeck, teammate := some ⟨4⟩ }
    ]
    format := .constructed
    seed
    startingPlayer := some 0
  }
  match Start.start cfg with
  | .ok g => (keepOpeningHands g 40).advanceStep
  | .error e => panic! e

def openProposalActionDepth26i1 (g : Game) : Nat :=
  g.events.foldl (fun d e =>
    match e.change with
    | .engine (.beginProposalAction _) => d + 1
    | .engine .endProposalAction => d - 1
    | _ => d) 0

-- 1. CR 104.3a / 610.3 / 734.1 / 800.4a:
--    Mid-proposal player departure inside a paused `depth > 0` `.action` bracket is partitioned
--    outside the cost action and preserved across `reverseToProposalCheckpointCore?`, remapping
--    `ZoneEvent.ceasedToExist` and CR 800.4a `ZoneEvent.moved` onto `ckpt` object IDs.
#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let p2 : PlayerId := ⟨2⟩
  let rggSpellDef : CardDef := {
    name := "P26i1 RGG Spell"
    manaCost := ⟨#[.colored .red, .colored .green, .colored .green]⟩
    types := #[.instant]
    spellAbility := some { effect := { body := Instruction.drawFixed 1 } }
  }
  let painLandDef : CardDef := {
    name := "P26i1 Pain Land"
    types := #[.land]
    activatedAbilities := #[ActivatedAbility.manaAbility (.sequence #[(.colored .red, .const 1)]) (damageYou := 1)]
  }
  let treasureCardDef : CardDef := {
    name := "P26i1 Lotus Petal"
    types := #[.artifact]
    activatedAbilities := #[ActivatedAbility.manaTapSacrificeAnyColor]
  }
  let gBase := mkThreePlayer26i1 2612
  -- `p1` owns `treasureCardDef` controlled by `p0`; `p2` owns `bear` controlled by `p1`:
  let g0 :=
    insertObject
      (addPermanent
        (addPermanent
          (addPermanent
            (addPermanent gBase bear p1 p1)
            painLandDef p0 p0)
          treasureCardDef p1 p0)
        bear p2 p1)
      rggSpellDef p0 (.hand p0)
  let p1OwnBearId := (g0.battlefield.filter (fun o => o.name == bear.name && o.owner == p1))[0]!.id
  let p2BearUnderP1Id := (g0.battlefield.filter (fun o => o.name == bear.name && o.owner == p2))[0]!.id
  let painLandId := (g0.battlefield.filter (·.name == painLandDef.name))[0]!.id
  let treasId := (g0.battlefield.filter (·.name == treasureCardDef.name))[0]!.id
  let spellId := (g0.player p0).hand.back!
  let idAdd : ReplacementId := { kind := .addNoncombatDamage, object := some p1OwnBearId }
  let idMul : ReplacementId := { kind := .multiplyDamage, object := some p1OwnBearId }
  let gWithReps :=
    (g0.createEffect (.replacement {
      id := idAdd, source := some p1OwnBearId, controller := some p2,
      affectedPlayer := p0, kind := .addNoncombatDamage (some painLandId) 2
    }) (cause := some testCause)).createEffect (.replacement {
      id := idMul, source := some p1OwnBearId, controller := some p2,
      affectedPlayer := p0, kind := .multiplyDamage (some painLandId) 2
    }) (cause := some testCause)
  -- `p0` proposes `rggSpellDef`, sacrifices `p1`-owned `treasId` for `{R}` (`treasId -> treasGyId`),
  -- then taps `painLandId` (`openProposalActionDepth26i1 == 1`, paused on `Pending.chooseReplacement p0`):
  let gCast := mustApply gWithReps p0 (.cast spellId)
  let gAfterTreas := mustApply gCast p0 (.tapForMana treasId (.colored .red))
  let treasGyId := gAfterTreas.followMoved treasId
  let gPaused := mustApply gAfterTreas p0 (.tapForMana painLandId (.colored .red))
  -- While `openProposalActionDepth26i1 == 1`, `p1` concedes!
  let gAfterConcede := mustApply gPaused p1 .concede
  let gResumed :=
    match gAfterConcede.pending with
    | .chooseReplacement q cs => mustApply gAfterConcede q (.chooseReplacement cs[0]!)
    | _ => gAfterConcede
  -- Insufficient mana (`{R}{R}` vs `{R}{G}{G}`) reverses the proposal via CR 734.1:
  let gRev := mustApply gResumed p0 .pay
  let ckptDepartureOk :=
    openProposalActionDepth26i1 gPaused == 1 &&
    treasGyId != treasId &&
    (gAfterConcede.player p1).leftTheGame &&
    gRev.proposalCheckpoints.isEmpty &&
    gRev.proposedSpell.isNone &&
    gRev.pending == .none &&
    (gRev.player p1).leftTheGame &&
    (gRev.findObject? treasId).isNone &&
    (gRev.findObject? treasGyId).isNone &&
    (gRev.findObject? p1OwnBearId).isNone &&
    (gRev.findObject? p2BearUnderP1Id).isNone &&
    (gRev.object! (gRev.followMoved p2BearUnderP1Id)).zone == .exile &&
    !(gRev.object! painLandId).status.tapped &&
    (gRev.player p0).life == 20 &&
    (gRev.player p0).manaPool.total == 0 &&
    (gRev.player p0).hand.contains spellId
  mustHold "1.ckptDeparturePreserved" ckptDepartureOk &&
  mustHold "1.replay" (replayOk #[gPaused, gAfterConcede, gResumed, gRev])

-- 2. CR 601.2 / 800.4a / 810.8a:
--    Non-owner `proposedSpell` abort, `.mayCastUpToFromExile` pruning, post-cast cleanup,
--    2HG `concedePlayersLoop` proposal abort, and CR 800.4a opponent-owned controlled stack-card exile.
namespace Part5G21

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def gBase := mkThreePlayer26i1 2613

#guard
  let p2 : PlayerId := ⟨2⟩
  let redInstDef : CardDef := {
    name := "P26i1 Red Instant"
    manaCost := ⟨#[.colored .red]⟩
    types := #[.instant]
    spellAbility := some { effect := { body := Instruction.drawFixed 1 } }
  }
  -- 2a. Non-owner `proposedSpell` abort (`p0` proposing `p1`'s exiled card) & `.mayCastUpToFromExile` pruning:
  let gEx0 :=
    insertObject (insertObject gBase redInstDef p1 .exile) redInstDef p2 .exile
  let p1ExId := (gEx0.objects.filter (fun o => o.zone == .exile && o.owner == p1))[0]!.id
  let p2ExId := (gEx0.objects.filter (fun o => o.zone == .exile && o.owner == p2))[0]!.id
  let gExPerm :=
    (gEx0.createEffect (.permission p0 (.playFromExile p1ExId { player := p0 }) .untilEndOfTurn) (cause := some testCause)).createEffect
      (.permission p0 (.playFromExile p2ExId { player := p0 }) .untilEndOfTurn) (cause := some testCause)
  let gPrunePrompt := gExPerm.change (.pending (.resolutionChoice p0 (.castDuringResolution (.exileCasts #[p1ExId, p2ExId] 2))))
  let gPruned := mustApply gPrunePrompt p1 .concede
  let prunePromptOk :=
    (gPruned.player p1).leftTheGame &&
    (gPruned.findObject? p1ExId).isNone &&
    (match gPruned.pending with
     | .resolutionChoice q (.castDuringResolution { eligible := ids, cleanup := .multiExile left, .. }) =>
       q == p0 && ids == #[p2ExId] && left == 2
     | _ => false)
  -- `p0` proposes `p1ExId` (paused at `.activateManaAbilities p0`) with `pendingMayCastFromExile` waiting;
  -- `p1` concedes -> `p0`'s proposal of `p1`'s card is aborted and `p2ExId` is re-offered!
  let gNonOwnerProp :=
    (mustApply (gExPerm.change (.pushContinuationFrame {})) p0 (.cast p1ExId)).changes #[
      .clearProposalScope,
      .continuation (.pendingMayCastFromExile (some (p0, #[p1ExId, p2ExId], 1))) ]
  let gNonOwnerAborted := mustApply gNonOwnerProp p1 .concede
  let nonOwnerAbortOk :=
    gNonOwnerProp.proposedSpell.isSome &&
    (gNonOwnerAborted.player p1).leftTheGame &&
    gNonOwnerAborted.proposedSpell.isNone &&
    gNonOwnerAborted.proposalCheckpoints.isEmpty &&
    (gNonOwnerAborted.findObject? p1ExId).isNone &&
    (match gNonOwnerAborted.pending with
     | .resolutionChoice q (.castDuringResolution { eligible := ids, cleanup := .multiExile left, .. }) =>
       q == p0 && ids == #[p2ExId] && left == 1
     | _ => false)
  -- 2b. 6-seat (3-team) 2HG `concedePlayersLoop` proposal abort when teammate `⟨0⟩` concedes
  --     while `⟨1⟩` is `prop.caster` (including when `Pending.chooseReplacement` is on `⟨2⟩ != prop.caster`):
  let g6 := mkSixSeatThreeTeams26i1 2614
  let g6Hand := mustApply (insertObject g6 redInstDef ⟨1⟩ (.hand ⟨1⟩)) ⟨0⟩ .pass
  let s1SpellId := (g6Hand.player ⟨1⟩).hand.back!
  let g6Prop := mustApply g6Hand ⟨1⟩ (.cast s1SpellId)
  let g6OtherChooser :=
    let g := addPermanent (addPermanent g6Prop bear ⟨2⟩ ⟨2⟩) bear ⟨2⟩ ⟨2⟩
    let bA := (g.battlefield.filter (·.controller == some ⟨2⟩))[0]!.id
    let bB := (g.battlefield.filter (·.controller == some ⟨2⟩))[1]!.id
    let rA : ReplacementId := { kind := .addNoncombatDamage, object := some bA }
    let rB : ReplacementId := { kind := .multiplyDamage, object := some bB }
    g.change (.pending (.chooseReplacement ⟨2⟩ #[rA, rB]))
  let g6Conceded := mustApply g6OtherChooser ⟨0⟩ .concede
  let twoHgAbortOk :=
    (g6Conceded.player ⟨0⟩).leftTheGame &&
    (g6Conceded.player ⟨1⟩).leftTheGame &&
    g6Conceded.proposedSpell.isNone &&
    g6Conceded.proposalCheckpoints.isEmpty &&
    g6Conceded.pending == .none &&
    g6Conceded.stillInGame g6Conceded.priority
  mustHold "2a.prunePromptOk" prunePromptOk &&
  mustHold "2.replay" (replayOk #[gPruned]) &&
  mustHold "2a.nonOwnerAbortOk" nonOwnerAbortOk &&
  mustHold "2.replay" (replayOk #[gNonOwnerAborted]) &&
  mustHold "2b.twoHgAbortOk" twoHgAbortOk &&
  mustHold "2.replay" (replayOk #[g6Conceded])

#guard
  let freeInstDef : CardDef := {
    name := "P26i1 Free Instant"
    manaCost := ManaCost.empty
    types := #[.instant]
    spellAbility := some { effect := { body := Instruction.drawFixed 1 } }
  }
  -- 2c. CR 800.4a opponent-owned card spell on `.stack` controlled by departing `p1` is EXILED
  --     (and `.payWard` / unless-pays `.chooseBool` skip countering it into `p0`'s graveyard):
  let gSt0 := insertObject gBase freeInstDef p0 .exile
  let p0FreeExId := (gSt0.objects.filter (fun o => o.zone == .exile && o.owner == p0))[0]!.id
  let gStPerm :=
    (gSt0.createEffect (.permission p1 (.playFromExile p0FreeExId { player := p1, withoutManaCost := true }) .untilEndOfTurn)
      (cause := some testCause))
  let gP1Prio := mustApply gStPerm p0 .pass
  let gOnStack := mustApply gP1Prio p1 (.cast p0FreeExId)
  let stackCardId := gOnStack.stack.back!.objectId
  let gDirectLeave := mustApply gOnStack p1 .concede
  let gWardLeave := mustApply (gOnStack.change (.pending (.payWard p1 stackCardId (CostSpec.ofGeneric 2)))) p1 .concede
  let gCounterLeave := mustApply
    (gOnStack.change (.pending (.resolutionChoice p1 (.chooseBool "may pay {2}"
      (cost? := some (CostSpec.ofGeneric 2)) (defaultAns := .payManaForAgent)
      (kind := .interp true (some stackCardId)))))) p1 .concede
  let exiledNotGrave (g : Game) : Bool :=
    let finalObj := g.object! (g.followMoved stackCardId)
    g.stack.isEmpty && finalObj.zone == .exile && !(g.player p0).graveyard.contains finalObj.id
  let stackExileOk :=
    (gOnStack.object! stackCardId).owner == p0 &&
    (gOnStack.object! stackCardId).controller == some p1 &&
    exiledNotGrave gDirectLeave &&
    exiledNotGrave gWardLeave &&
    exiledNotGrave gCounterLeave
  mustHold "2c.stackExileOk" stackExileOk &&
  mustHold "2.replay" (replayOk #[gOnStack]) &&
  mustHold "2.replay" (replayOk #[gDirectLeave]) &&
  mustHold "2.replay" (replayOk #[gWardLeave]) &&
  mustHold "2.replay" (replayOk #[gCounterLeave])

end Part5G21

-- 3. CR 608.2b / 701.22 / 701.25 / 800.4a,c,f:
--    `popOuter` single-pop preservation across paused post-leave SBA continuations,
--    stale-ID `.moveAll` counters & `surveilMoveLoop`, Trickster library connive tail,
--    `.scry`/`.surveil` departure `declineMayThenCore` + `finishLibraryLookCore`,
--    `afterCollectDiscardBatch` departed-opponent filter, and `Library.draw` departed-player no-op.
namespace Part5G22

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def gBase := mkThreePlayer26i1 2615

#guard
  -- 3a. `popOuter` preserved once across paused post-leave SBA replacement choice (`saved? == none, popOuter == true`):
  let zeroZeroDef : CardDef := creature "P26i1 Fragile" ManaCost.empty #[] 0 0
  let leyA : CardDef := { name := "P26i1 Leyline A", types := #[.enchantment] }
  let leyB : CardDef := { name := "P26i1 Leyline B", types := #[.enchantment] }
  let anthemDef : CardDef := { name := "P26i1 Anthem", types := #[.enchantment] }
  let gPop0 :=
    addPermanent (addPermanent (addPermanent (addPermanent gBase zeroZeroDef p2 p2) leyA p0 p0) leyB p0 p0) anthemDef p1 p1
  let fragId := (gPop0.battlefield.filter (·.name == zeroZeroDef.name))[0]!.id
  let leyAId := (gPop0.battlefield.filter (·.name == leyA.name))[0]!.id
  let leyBId := (gPop0.battlefield.filter (·.name == leyB.name))[0]!.id
  let anthId := (gPop0.battlefield.filter (·.name == anthemDef.name))[0]!.id
  let ridA : ReplacementId := { kind := .exileOppDeath, object := some leyAId }
  let ridB : ReplacementId := { kind := .exileOppDeath, object := some leyBId }
  let gPopSetup :=
    let g := ((gPop0.createEffect (.layered (.objects #[fragId]) (.ptModify 1 1) (.whileInZone anthId .battlefield))
        (cause := some testCause)).createEffect
      (.replacement { id := ridA, source := some leyAId, controller := some p0, affectedPlayer := p2,
                      kind := .exileInsteadOfGraveyard (some fragId) false })
      (cause := some testCause)).createEffect
      (.replacement { id := ridB, source := some leyBId, controller := some p0, affectedPlayer := p2,
                      kind := .exileInsteadOfGraveyard (some fragId) false })
      (cause := some testCause)
    let p1Item : EnteringAttackItem := .token p1 Game.humanSoldierToken true #[.player p2]
    let p0Item : EnteringAttackItem := .token p0 Game.humanSoldierToken true #[.player p2]
    g.change (.pending (.resolutionChoice p1 (.chooseEnteringAttackTarget #[p1Item] #[(p0Item, some (.player p2))] (some testCause))))
  let gPausedSba := mustApply gPopSetup p1 .concede
  let gAfterSba :=
    match gPausedSba.pending with
    | .chooseReplacement q cs => mustApply gPausedSba q (.chooseReplacement cs[0]!)
    | _ => gPausedSba
  let popOuterOnceOk :=
    (match gPausedSba.pending with | .chooseReplacement q _ => q == p2 | _ => false) &&
    !gPausedSba.tasks.isEmpty &&
    (gPausedSba.battlefield.filter (·.name == "Human Soldier")).size == 0 &&
    gAfterSba.pending == .none &&
    gAfterSba.tasks.isEmpty &&
    (gAfterSba.battlefield.filter (·.name == "Human Soldier")).size == 1
  -- 3b. Optional `.moveAll` counters stale `toId` after `recordRemoveCountersMulti` triggers CR 800.4c exile of `toId`,
  --     and `surveilMoveLoop` stale-ID safety:
  let gMv0 := addPermanent (insertObject gBase bear p0 (.hand p0)) bear p0 p0
  let srcBearId := (gMv0.battlefield.filter (·.name == bear.name))[0]!.id
  let handBearId := (gMv0.player p0).hand.back!
  let (gMvPut, dstBearId) := gMv0.putOntoBattlefield handBearId p1 (cause := some testCause)
  let gMvCnt := gMvPut.recordPutCounters srcBearId .plusOnePlusOne 2 (byPlayer := some p0) (cause := some testCause)
  let gMvCtrl :=
    gMvCnt.createEffect
      (.layered (.objects #[dstBearId]) (.control p0) (.whileSourceHasCounter srcBearId .plusOnePlusOne))
      (cause := some testCause)
  let gMvP1Left := mustApply gMvCtrl p1 .concede
  let moveAllEff : Effect := {
    targets := .creature
    body := .optional .you none (.permanent (.modifyCounters (.moveAll .this none) (.target 0))) .noop
  }
  let gMvAsk := gMvP1Left.applyAbilityEffect p0 moveAllEff #[.permanent dstBearId] (some srcBearId)
  let gMvAccepted := mustApply gMvAsk p0 .accept
  let gSurveilStale := gBase.surveilMoveLoop p0 #[⟨999999⟩] none
  let staleIdSafetyOk :=
    (gMvP1Left.object! dstBearId).isOnBattlefield &&
    gMvAccepted.pending == .none &&
    (gMvAccepted.object! srcBearId).status.plusOnePlusOne == 0 &&
    (gMvAccepted.findObject? dstBearId).isNone &&
    (gMvAccepted.object! (gMvAccepted.followMoved dstBearId)).zone == .exile &&
    gSurveilStale.events.size == gBase.events.size
  mustHold "3a.popOuterOnceOk" popOuterOnceOk &&
  mustHold "3.replay" (replayOk #[gPausedSba]) &&
  mustHold "3.replay" (replayOk #[gAfterSba]) &&
  mustHold "3b.staleIdSafetyOk" staleIdSafetyOk &&
  mustHold "3.replay" (replayOk #[gMvAccepted])

#guard
  -- 3c. Trickster library-placement target departure runs the connive tail,
  --     `.surveil` departure runs `declineMayThenCore` + `finishLibraryLookCore`,
  --     `afterCollectDiscardBatch` ignores departed opponents, and `Library.draw` no-ops on departed player:
  let gTr0 := addPermanent (addPermanent gBase bear p0 p0) bear p1 p1
  let conniveBearId := (gTr0.battlefield.filter (·.controller == some p0))[0]!.id
  let targetBearId := (gTr0.battlefield.filter (·.controller == some p1))[0]!.id
  let p0HandBeforeTr := (gTr0.player p0).hand.size
  let tricksterEff : Effect := {
    targets := TargetSpec.creature.append (TargetSpec.creatureYouControl.asUpTo 1)
    body := .seq #[
      .moveZone (.target 0) (.library .owner (.fromTop (.const 1)) true) .put {},
      .player (.connive (.target 1))
    ]
  }
  let gTrAsk := gTr0.applyEffect p0 tricksterEff #[.permanent targetBearId, .permanent conniveBearId]
  let gTrLeft := mustApply gTrAsk p1 .concede
  -- `p0` drew a card into hand and is now prompted to discard for connive!
  let tricksterConniveTailOk :=
    (gTrLeft.player p1).leftTheGame &&
    (gTrLeft.player p0).hand.size == p0HandBeforeTr + 1 &&
    (match gTrLeft.pending with | .resolutionChoice q (.chooseObjects { action := .discardChain .., .. }) => q == p0 | _ => false)
  let p0HandBeforeSurv := (gBase.player p0).hand.size
  let gSurvAsk :=
    ((gBase.change (.pushContinuationFrame {})).changes #[
      .surveilReturnMvAtMost (some 3),
      .continuation (.pendingDrawAfterScry (some (p0, 1))),
      .pending (.surveil p1 1 1)
    ])
  let gSurvLeft := mustApply gSurvAsk p1 .concede
  let surveilLeaveOk :=
    gSurvLeft.pending == .none &&
    gSurvLeft.surveilReturnMvAtMost.isNone &&
    (gSurvLeft.player p0).hand.size == p0HandBeforeSurv + 1
  let gDiscBase := mustApply (insertObject (insertObject gBase bear p2 (.hand p2)) hero p2 (.hand p2)) p1 .concede
  let p2Nonlands := ((gDiscBase.player p2).hand.filter (fun id => !(gDiscBase.object! id).printed.types.contains .land)).extract 0 2
  let p0HandBeforeFinish := (gDiscBase.player p0).hand.size
  let gDiscAsk := gDiscBase.applyEffect p0 garrukDiscardTwoEffect #[]
  let gDiscFinished := mustApply gDiscAsk p2 (.choosePermanents p2Nonlands)
  let gDeadDraw := gDiscFinished.draw p1 2
  let deadDrawAndShortOk :=
    (gDiscFinished.player p0).hand.size == p0HandBeforeFinish &&
    gDeadDraw.events.size == gDiscFinished.events.size
  mustHold "3c.tricksterConniveTailOk" tricksterConniveTailOk &&
  mustHold "3.replay" (replayOk #[gTrLeft]) &&
  mustHold "3c.surveilLeaveOk" surveilLeaveOk &&
  mustHold "3.replay" (replayOk #[gSurvLeft]) &&
  mustHold "3c.deadDrawAndShortOk" deadDrawAndShortOk &&
  mustHold "3.replay" (replayOk #[gDiscFinished])

end Part5G22

end Phase26Item1EventAlignment

end Mtg.Engine.EventTests
