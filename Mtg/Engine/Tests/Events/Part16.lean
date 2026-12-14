import Mtg.Engine.Agent
import Mtg.Engine.Tests.Builders
import Mtg.Engine.Tests.Events.Common

-- Merged from Part16.lean
namespace Mtg.Engine.EventTests.Shard1
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Game
open Mtg.Engine.Tests

section Phase50Item1EventAlignment

namespace Part16G1

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def p3 : PlayerId := ⟨3⟩

private def g4 :=
  (miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })).change
    (.addPlayer { id := p3, name := "Jace" })

private def legBearDef : CardDef := {
  creature "P50i1 LegendBear" ManaCost.empty #[.bear] 2 2 with
  supertypes := #[.legendary]
}

private def oddEvenDef : CardDef := {
  name := "P50i1 OddStatue"
  types := #[.artifact]
  staticAbilities := #[.asEntersChooseOddEven]
}

-- 1a(i). CR 800.4j `priorityInstead` normalization across trampoline execution when `p0`
--        (`g.activePlayer`) has left the game (`g.priorityInstead p0 == p1`):
private def gP0Gone := (mustApply g4 p0 .concede).change (.pending .none)

private def mkNoBatchRepauseBase (lowerTasks : Array TaskFrame) : Game × Array ObjectId := Id.run do
  let gA := insertObject (mustApply g4 p3 .concede) oddEvenDef p0 (.hand p0)
  let batchStartIdx := gA.events.size
  let (gPaused0, _) :=
    gA.putOntoBattlefield (gA.player p0).hand.back! p0 (cause := some testCause)
  let (bid, _) := gPaused0.currentBatch.get!
  let gLeg :=
    addPermanent (addPermanent (gPaused0.changes #[
      .pending (.chooseLegend p3 legBearDef.name #[⟨99998⟩, ⟨99999⟩]),
      .setTasks #[] ]) legBearDef p0 p0) legBearDef p0 p0
  let legIds := ((gLeg.permanentsOf p0).filter (·.name == legBearDef.name)).map (·.id)
  -- `flushDismissedPausedBatch` drains prefix tasks down to `indexBelowCloseBatch? bid`:
  -- `.closeBatch ⟨99999⟩` clears `currentBatch` (`curBid? == none`), then `.restorePending (.chooseLegend p0)` repauses!
  let gOut :=
    gLeg.changes #[
      .pushContinuationFrame {},
      .setTasks (lowerTasks ++ #[
        .work (.closeBatch bid batchStartIdx),
        .work (.restorePending (.chooseLegend p0 legBearDef.name legIds)),
        .work (.closeBatch ⟨99999⟩ gLeg.events.size) ]) ]
  return (gOut, legIds)

#guard
  let zeroToughDef : CardDef := creature "P50i1 Germ" ManaCost.empty #[.germ] 0 0
  let gP0GoneSba := addPermanent gP0Gone zeroToughDef p1 p1
  let gCleanupRun := gP0GoneSba.runTurnStep .cleanupAfterClearEot
  let gStepUpkeepRun := gP0Gone.runTurnStep (.beginStepCont .upkeep)
  let gBodyUpkeepRun := gP0Gone.runTurnStep (.beginStepBody .upkeep)
  let gBodyAtkRun := gP0Gone.runTurnStep (.beginStepBody .declareAttackers)
  let gPostCastDepCasterRun :=
    (gP0Gone.pushTask (.work (.finishPostCast p0 true))).runUntilIdleOrPrompt 0
  let gPostCastOpenContRun :=
    (gP0Gone.changes #[
      .pushContinuationFrame {},
      .pushTask (.driver (.receivePriority p0)),
      .pushTask (.driver .finishResolution),
      .pushTask (.work (.finishPostCast p2 true)) ]).runUntilIdleOrPrompt 0
  let gPostCastRuntime := gP0Gone.finishPostCast p0 (grantPriority := true)
  let gBecomeCastGoneSpellRun :=
    (gP0Gone.changes #[
      .pushContinuationFrame {},
      .pushTask (.driver (.receivePriority p0)),
      .pushTask (.work (.finishBecomeCast p2 ⟨999999⟩ true)) ]).runUntilIdleOrPrompt 0
  let gRecvDepartedRun :=
    (gP0Gone.pushTask (.driver (.receivePriority p0))).runUntilIdleOrPrompt 0
  let gRecvLivingRun :=
    (gP0Gone.pushTask (.driver (.receivePriority p2))).runUntilIdleOrPrompt 0
  let actShrineDef : CardDef := {
    name := "P50i1 Shrine"
    types := #[.artifact]
    activatedAbilities := #[{
      cost := CostSpec.ofItems #[.mana (ManaCost.ofGeneric 1)]
      effect := Effect.gainLife 1
    }]
  }
  let gP0GoneWithShrine :=
    ((addPermanent gP0Gone actShrineDef p2 p2).change (.priority p2)).pushTask (.driver (.receivePriority p0))
  let shrineId := (gP0GoneWithShrine.permanentsOf p2).find? (·.name == actShrineDef.name) |>.get!.id
  let gP0GoneWithProp := (mustApply gP0GoneWithShrine p2 (.activate shrineId 0)).change (.pending .none)
  let gCompActRun :=
    (gP0GoneWithProp.pushTask (.work .completeActivation)).runUntilIdleOrPrompt 0
  let gBecomeActRun :=
    (gP0Gone.changes #[
      .pushTask (.driver (.receivePriority p0)),
      .pushTask (.work (.finishBecomeActivated p2 "Src" none none none none none)) ]).runUntilIdleOrPrompt 0
  let gLoyActRun :=
    (gP0Gone.changes #[
      .pushTask (.driver (.receivePriority p0)),
      .pushTask (.work (.finishPostLoyaltyActivated p2 "Src" none none none none none)) ]).runUntilIdleOrPrompt 0
  let gPostSbaCleanupRun := gP0Gone.runTurnStep (.postSbaCleanup true)
  mustHold "1a.priorityInsteadAndKeepLegend" (mustHold "1a_priorityInsteadExecution"
      (gP0Gone.priorityInstead p0 == p1 &&
       gCleanupRun.cleanupGivesPriority && gCleanupRun.priority == p1 && gCleanupRun.pending == .none &&
       gStepUpkeepRun.step == .upkeep && gStepUpkeepRun.priority == p1 && gStepUpkeepRun.pending == .none &&
       gBodyUpkeepRun.priority == p1 && gBodyUpkeepRun.pending == .none &&
       gBodyAtkRun.priority == p1 && gBodyAtkRun.pending == .none &&
       gPostCastDepCasterRun.priority == p1 && gPostCastDepCasterRun.pending == .none &&
       gPostCastOpenContRun.priority == p1 && gPostCastOpenContRun.pending == .none &&
       gPostCastRuntime.priority == p1 &&
       gBecomeCastGoneSpellRun.priority == p1 && gBecomeCastGoneSpellRun.pending == .none &&
       gRecvDepartedRun.priority == p1 && gRecvDepartedRun.pending == .none &&
       gRecvLivingRun.priority == p2 && gRecvLivingRun.pending == .none &&
       gCompActRun.priority == p1 && gCompActRun.pending == .none &&
       gBecomeActRun.priority == p1 && gBecomeActRun.pending == .none &&
       gLoyActRun.priority == p1 && gLoyActRun.pending == .none &&
       gPostSbaCleanupRun.cleanupGivesPriority && gPostSbaCleanupRun.priority == p1 && gPostSbaCleanupRun.pending == .none)) &&
  mustHold "1.replay" (replayOk #[gCleanupRun]) &&
  mustHold "1.replay" (replayOk #[gStepUpkeepRun]) &&
  mustHold "1.replay" (replayOk #[gPostCastRuntime]) &&
  mustHold "1.replay" (replayOk #[gCompActRun])

#guard
  -- 1a(ii). `.beginTurnAfterStartExpiry` departed-active-player execution & untap phase-in draining:
  let gExpTurnResumed := gP0Gone.runTurnStep .beginTurnAfterStartExpiry
  -- Deferred `protectionFromEverything` turn-start expiry + `.untap` phase-in draining:
  let gProtExp :=
    gP0Gone.createEffect (.protectionFromEverything p0) (cause := some testCause)
  let gProtExpResumed := gProtExp.runTurnStep .beginTurnAfterStartExpiry
  -- Queued `.phaseInControlled p0` above `.beginTurnAfterStartExpiry` drains cleanly into `.upkeep` with priority `p1`:
  let gUntapPausedRun :=
    (gP0Gone.changes #[
      .pushContinuationFrame {},
      .pushTask (.driver (.turnStep .beginTurnAfterStartExpiry)),
      .pushTask (.work (.phaseInControlled p0)) ]).runUntilIdleOrPrompt 0
  let g2pOver := mustApply miniAfterDraw p0 .concede
  let g2pOverRun := g2pOver.runTurnStep .beginTurnAfterStartExpiry
  -- 1a(iii). `Decisions.keepLegend` enclosing-driver priority routing:
  let gKeepBase := addPermanent (addPermanent g4 legBearDef p0 p0) legBearDef p0 p0
  let keepLegIds := ((gKeepBase.permanentsOf p0).filter (·.name == legBearDef.name)).map (·.id)
  let gKeepQueuedP2 :=
    gKeepBase.changes #[
      .pushContinuationFrame {},
      .pushTask (.driver (.receivePriority p2)),
      .pending (.chooseLegend p0 legBearDef.name keepLegIds) ]
  let gKeepResumed := mustApply gKeepQueuedP2 p0 (.keepLegend keepLegIds[0]!)
  mustHold "1a.priorityInsteadAndKeepLegend" (mustHold "1a_beginTurnAfterStartExpiryParity"
      (gExpTurnResumed.step == .upkeep &&
       gExpTurnResumed.priority == p1 &&
       gExpTurnResumed.pending == .none &&
       gProtExpResumed.step == .upkeep &&
       gProtExpResumed.priority == p1 &&
       gProtExpResumed.pending == .none &&
       gUntapPausedRun.step == .upkeep &&
       gUntapPausedRun.priority == p1 &&
       gUntapPausedRun.pending == .none &&
       g2pOverRun.over &&
       g2pOverRun.events.size == g2pOver.events.size)) &&
  mustHold "1.replay" (replayOk #[gP0Gone]) &&
  mustHold "1.replay" (replayOk #[gExpTurnResumed]) &&
  mustHold "1.replay" (replayOk #[gProtExpResumed]) &&
  mustHold "1.replay" (replayOk #[gUntapPausedRun]) &&
  mustHold "1a.priorityInsteadAndKeepLegend" (mustHold "1a_keepLegendContinuationFirst"
      (gKeepResumed.pending == .none &&
       gKeepResumed.priority == p2)) &&
  mustHold "1.replay" (replayOk #[gKeepResumed])

#guard
  -- 1b. `StateBasedActions.checkSBACountedWithLeaves` post-close repause restoration across BOTH
  --     `curBid? == none` (`g.currentBatch.isNone && g.sbaPaused`) and `curBid? == some newBid`
  --     (`newBid != origBid`), preserving lower queued prompts, work tails, and pending losers without double-chaining:
  let liveP1Prompt : Pending :=
    .resolutionChoice p1 (.chooseBool "may pay {2}"
      (cost? := some (CostSpec.ofGeneric 2))
      (defaultAns := .payManaForAgent) (kind := .interp true none))
  -- (i) `curBid? == none` repause with lower `.work (.restorePending liveP1Prompt)` above `.gainLife p0 5`:
  let (gSbaPend0, sbaPendLegs) :=
    mkNoBatchRepauseBase #[
      .work (.gainLife p0 5 (some testCause)),
      .work (.restorePending liveP1Prompt none #[p3]),
      .sbaFixpoint {} ]
  let (gSbaPend1, sbaPendChanged, _) :=
    gSbaPend0.checkSBACountedWithLeaves (departedIn := #[p3])
  let gSbaPendAfterKeep := mustApply gSbaPend1 p0 (.keepLegend sbaPendLegs[0]!)
  let gSbaPendDone := mustApply gSbaPendAfterKeep p1 .decline
  -- (ii) `curBid? == none` repause with lower `.sbaFixpoint { savedPending := some liveP1Prompt }` above `.gainLife p0 5`:
  let (gSbaOuter0, sbaOuterLegs) :=
    mkNoBatchRepauseBase #[
      .work (.gainLife p0 5 (some testCause)),
      .sbaFixpoint { savedPending := some liveP1Prompt, departed := #[p3] } ]
  let (gSbaOuter1, sbaOuterChanged, _) :=
    gSbaOuter0.checkSBACountedWithLeaves (departedIn := #[p3])
  let gSbaOuterAfterKeep := mustApply gSbaOuter1 p0 (.keepLegend sbaOuterLegs[0]!)
  let gSbaOuterDone := mustApply gSbaOuterAfterKeep p1 .decline
  mustHold "1b.sbaPostCloseRepause" (mustHold "1b_checkSBACountedFlushedFromPendingNoBatch"
      (sbaPendChanged &&
       gSbaPend1.currentBatch.isNone &&
       (match gSbaPend1.pending with | .chooseLegend q _ _ => q == p0 | _ => false) &&
       gSbaPendAfterKeep.pending == liveP1Prompt &&
       (gSbaPendAfterKeep.player p0).life == 20 &&
       gSbaPendDone.pending == .none &&
       (gSbaPendDone.player p0).life == 25)) &&
  mustHold "1.replay" (replayOk #[gSbaPend1]) &&
  mustHold "1.replay" (replayOk #[gSbaPendAfterKeep]) &&
  mustHold "1.replay" (replayOk #[gSbaPendDone]) &&
  mustHold "1b.sbaPostCloseRepause" (mustHold "1b_checkSBACountedFlushedFromOuterNoBatch"
      (sbaOuterChanged &&
       gSbaOuter1.currentBatch.isNone &&
       (match gSbaOuter1.pending with | .chooseLegend q _ _ => q == p0 | _ => false) &&
       gSbaOuterAfterKeep.pending == liveP1Prompt &&
       (gSbaOuterAfterKeep.player p0).life == 20 &&
       gSbaOuterDone.pending == .none &&
       (gSbaOuterDone.player p0).life == 25)) &&
  mustHold "1.replay" (replayOk #[gSbaOuter1]) &&
  mustHold "1.replay" (replayOk #[gSbaOuterAfterKeep]) &&
  mustHold "1.replay" (replayOk #[gSbaOuterDone])

#guard
  -- (iii) `curBid? == none` repause with lower `.gainLife p0 7` + `.gainLife p0 5` and pending loser `p2`:
  let (gCorePend0, corePendLegs) :=
    mkNoBatchRepauseBase #[
      .work (.gainLife p0 7 (some testCause)),
      .work (.gainLife p0 5 (some testCause)),
      .sbaFixpoint {} ]
  let gCorePendLoser :=
    gCorePend0.record (GameEvent.playerLost gCorePend0.turnNumber p2 .lifeZeroOrLess)
  let (gCorePend1, corePendChanged, _) :=
    gCorePendLoser.checkSBACountedWithLeaves (departedIn := #[p3])
  let gCorePendDone := mustApply gCorePend1 p0 (.keepLegend corePendLegs[0]!)
  mustHold "1b.sbaPostCloseRepause" (mustHold "1b_checkSBACountedWithLeavesNoBatchOuterAfterAndLoser"
      (corePendChanged &&
       gCorePend1.currentBatch.isNone &&
       (match gCorePend1.pending with | .chooseLegend q _ _ => q == p0 | _ => false) &&
       (gCorePendDone.player p2).leftTheGame &&
       gCorePendDone.pending == .none &&
       (gCorePendDone.player p0).life == 32)) &&
  mustHold "1.replay" (replayOk #[gCorePend1]) &&
  mustHold "1.replay" (replayOk #[gCorePendDone])

#guard
  -- (iv) `curBid? == some newBid` (`newBid != origBid`) via `queuedLinkedExile` returning `oddEvenDef`
  --      on `.closeBatch bid`: verifies no double-chaining of lower `.gainLife 5` (`life == 32`, not `37`)
  --      while running `.gainLife 7` + loser `p2`:
  let (gNewBid0, newBidLegs, origBid) : Game × Array ObjectId × BatchId := Id.run do
    let gA0 := insertObject (mustApply g4 p3 .concede) oddEvenDef p0 .exile
    let exOddId := gA0.objects.back!.id
    let gA := insertObject gA0 oddEvenDef p0 (.hand p0)
    let batchStartIdx := gA.events.size
    let (gPaused0, _) :=
      gA.putOntoBattlefield (gA.player p0).hand.back! p0 (cause := some testCause)
    let (bid, _) := gPaused0.currentBatch.get!
    let gLeg :=
      addPermanent (addPermanent (gPaused0.changes #[
        .pending (.chooseLegend p3 legBearDef.name #[⟨99998⟩, ⟨99999⟩]),
        .setTasks #[],
        .queueLinkedExile #[exOddId],
        .pushContinuationFrame {} ]) legBearDef p0 p0) legBearDef p0 p0
    let legIds := ((gLeg.permanentsOf p0).filter (·.name == legBearDef.name)).map (·.id)
    let gWithLoser :=
      (gLeg.change (.setTasks #[
        .work (.gainLife p0 7 (some testCause)),
        .work (.gainLife p0 5 (some testCause)),
        .sbaFixpoint {},
        .work (.closeBatch bid batchStartIdx) ])).record
        (GameEvent.playerLost gLeg.turnNumber p2 .lifeZeroOrLess)
    return (gWithLoser, legIds, bid)
  let (gNewBid1, newBidChanged, _) :=
    gNewBid0.checkSBACountedWithLeaves (departedIn := #[p3])
  let gNewBidAfterMode := mustApply gNewBid1 p0 (.chooseMode 0)
  let gNewBidDone := mustApply gNewBidAfterMode p0 (.keepLegend newBidLegs[0]!)
  mustHold "1b.sbaPostCloseRepause" (mustHold "1b_checkSBACountedWithLeavesNewBatchNoDoubleChain"
      (newBidChanged &&
       gNewBid1.currentBatch.any (fun (b, _) => b != origBid) &&
       (match gNewBid1.pending with | .chooseReplacement q _ => q == p0 | _ => false) &&
       (gNewBidAfterMode.player p2).leftTheGame &&
       (match gNewBidAfterMode.pending with | .chooseLegend q _ _ => q == p0 | _ => false) &&
       gNewBidDone.pending == .none &&
       (gNewBidDone.player p0).life == 32)) &&
  mustHold "1.replay" (replayOk #[gNewBid1]) &&
  mustHold "1.replay" (replayOk #[gNewBidAfterMode]) &&
  mustHold "1.replay" (replayOk #[gNewBidDone])

end Part16G1

end Phase50Item1EventAlignment

section Phase50Item2EventAlignment

private def isCastAction (a : Option Action) (id : ObjectId) : Bool :=
  match a with
  | some (.cast cid) => cid == id
  | _ => false

private def isCastDirect (a : Action) (id : ObjectId) : Bool :=
  match a with
  | .cast cid => cid == id
  | _ => false

private def isDeclineAction (a : Option Action) : Bool :=
  match a with
  | some .decline => true
  | _ => false

private def isDeclineDirect (a : Action) : Bool :=
  match a with
  | .decline => true
  | _ => false

private def isAcceptDirect (a : Action) : Bool :=
  match a with
  | .accept => true
  | _ => false

private def isAnnounceKicker (a : Option Action) (want : Bool) : Bool :=
  match a with
  | some (.announceAlternativeCast v) => v == want
  | _ => false

namespace Part16G2

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def g3 := miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })

-- 2b. Impending (`CR 702.176a`) castability & affordability across `Casting.canCastAndPayImpending`,
--     `Agent` (`chooseCast`, `shouldActivate`, `.castDuringResolution`, `.chooseKicker`), and
--     paid `ResolutionChoices.defaultChoiceAction` `.castDuringResolution` (both Morph and Impending):
private def impendingOverlordDef : CardDef := {
  creature "P50i2 MistOverlord" (ManaCost.ofGeneric 6) #[.avatar] 5 5 with
  types := #[.enchantment, .creature]
  keywords := #[.impending 4 (CostSpec.ofGeneric 2)]
}

private def gImpBase := emptyHand g3 p0

private def gImpHand2 := (insertObject gImpBase impendingOverlordDef p0 (.hand p0)).addMana p0 .colorless 2

private def impHand2Id := (gImpHand2.player p0).hand.back!

#guard
  -- 2a. `Turns.expireUntilTurnCommandEffects` pre-copy-restore `preState?` snapshot across
  --     `expireUntilNextTurnEffects` (`!teamHasLiving`) and `beginTurn` (`isSharedTurnFirstSeat`):
  let nullSummonerCloneDef : CardDef := {
    creature "P50i2 NullSummoner" ManaCost.empty #[.wizard] 2 3 with
    staticAbilities := #[.castExiledWithSevenInGraveyard]
  }
  let exiledSpellDef : CardDef := {
    name := "P50i2 ExiledBolt"
    manaCost := ManaCost.ofGeneric 1
    types := #[.instant]
    spellAbility := some { effect := Effect.gainLife 2 }
  }
  -- Build a state where `p1` controls `bear` copied into `nullSummonerCloneDef` until `p0`'s next
  -- turn, `p1` has 7 cards in graveyard, `exId` was exiled with `exiledBy := some copierId`, and
  -- `exId` also has an expiring `.playFromExile exId { player := p2 } (.untilNextTurnOf p0)` where
  -- `p2` has left the game (`(pre.activePlayPermissions exObj).isEmpty == true`, while
  -- `pre.mayCastExiledBySource p1 exObj == true` BEFORE `restoreCopiesUntilNextTurn p0` and `false` AFTER):
  let mkPreCopyExpiryGame : Game × ObjectId := Id.run do
    let mut g := mustApply (addPermanent g3 bear p1 p1) p2 .concede
    for _ in [0:7] do
      g := insertObject g bear p1 (.graveyard p1)
    let copierId := (g.permanentsOf p1)[0]!.id
    g := insertObject g exiledSpellDef p1 (.hand p1)
    let handCardId := (g.player p1).hand.back!
    let (gMoved0, exId) :=
      g.move handCardId .exile none (cause := some testCause)
    let gMoved := gMoved0.changeObject exId (.exiledBy (some copierId))
    g :=
      (gMoved.createEffect
        (.layered (.objects #[copierId]) (.copy nullSummonerCloneDef) (.untilNextTurnOf p0))
        (cause := some testCause)).createEffect
        (.permission (some p2) (.playFromExile exId { player := p2 }) (.untilNextTurnOf p0))
        (cause := some testCause)
    return (g, exId)
  -- (i) `expireUntilNextTurnEffects p0` when `!teamHasLiving` (`p0` has left in a 4-player game):
  let p3 : PlayerId := ⟨3⟩
  let (gDepPre0, exDepId) := mkPreCopyExpiryGame
  let gDepPre1 :=
    mustApply (gDepPre0.change (.addPlayer { id := p3, name := "Jace" })) p0 .concede
  let preDepLogSize := gDepPre1.log.size
  let gDepExpired := gDepPre1.expireUntilNextTurnEffects p0
  let depLogs := gDepExpired.log.extract preDepLogSize gDepExpired.log.size
  -- (ii) `beginTurn` (`isSharedTurnFirstSeat` `preExpire` when `p0` begins their turn):
  let (gBeginPre0, exBeginId) := mkPreCopyExpiryGame
  let preBeginLogSize := gBeginPre0.log.size
  let gBeginExpired := gBeginPre0.beginTurn
  let beginLogs := gBeginExpired.log.extract preBeginLogSize gBeginExpired.log.size
  let item2aOk :=
    mustHold "2a_expireUntilNextTurnEffectsPreState"
      ((gDepExpired.findObject? exDepId).isSome &&
       depLogs.any (· == s!"{exiledSpellDef.name} can no longer be played from exile")) &&
    mustHold "2a_beginTurnSharedFirstSeatPreState"
      ((gBeginExpired.findObject? exBeginId).isSome &&
       beginLogs.any (· == s!"{exiledSpellDef.name} can no longer be played from exile"))
  let gImpHand1 := (insertObject gImpBase impendingOverlordDef p0 (.hand p0)).addMana p0 .colorless 1
  let impHand1Obj := gImpHand1.object! (gImpHand1.player p0).hand.back!
  let impHand2Obj := gImpHand2.object! impHand2Id
  let gImpGy2 := (insertObject gImpBase impendingOverlordDef p0 (.graveyard p0)).addMana p0 .colorless 2
  let impGyObj := gImpGy2.object! (gImpGy2.player p0).graveyard.back!
  mustHold "2a.expireFraUntilTurnEffectsPreState" item2aOk &&
  mustHold "2.replay" (replayOk #[gDepExpired]) &&
  mustHold "2.replay" (replayOk #[gBeginExpired]) &&
  mustHold "2b.impendingParity" (mustHold "2b_canCastAndPayImpending"
      (!gImpHand1.canCastAndPayImpending p0 impHand1Obj &&
       gImpHand2.canCastAndPayImpending p0 impHand2Obj &&
       !gImpGy2.canCastAndPayImpending p0 impGyObj))

#guard
  let impendingCyclerDef : CardDef := {
    impendingOverlordDef with
    name := "P50i2 CyclingOverlord"
    activatedAbilities := #[{
      cost := CostSpec.ofItems #[.mana (ManaCost.ofGeneric 1), .discard (.exact 1) .self]
      activeZones := #[.hand]
      effect := Effect.draw 1
    }]
  }
  -- `Agent.choose` casts `impHand2Id` from `morphOnlyPlayable`, then chooses `.announceKicker true`
  -- at `.chooseKicker` when front `{6}` is unaffordable (and `.announceKicker false` when `{6}` IS affordable):
  let agChooseCast2 := Agent.choose gImpHand2 p0
  let gImpProposed2 := mustApply gImpHand2 p0 (.cast impHand2Id)
  let agChooseKicker2 := Agent.choose gImpProposed2 p0
  let gImpCastPaid := mustApply (mustApply gImpProposed2 p0 (.announceAlternativeCast true)) p0 .pay
  let gImpEntered := mustApply (mustApply (mustApply gImpCastPaid p0 .pass) p1 .pass) p2 .pass
  let gImpHand6 := gImpHand2.addMana p0 .colorless 4
  let gImpProposed6 := mustApply gImpHand6 p0 (.cast impHand2Id)
  let agChooseKicker6 := Agent.choose gImpProposed6 p0
  -- `Agent` `shouldActivate` does not cycle `impendingCyclerDef` when Impending `{2}` is payable:
  let gCyc2 := (insertObject gImpBase impendingCyclerDef p0 (.hand p0)).addMana p0 .colorless 2
  let cycId := (gCyc2.player p0).hand.back!
  let agChooseCyc2 := Agent.choose gCyc2 p0
  mustHold "2b.impendingParity" (mustHold "2b_agentCastKickerAndNoCycle"
      (isCastAction agChooseCast2 impHand2Id &&
       isAnnounceKicker agChooseKicker2 true &&
       isAnnounceKicker agChooseKicker6 false &&
       (gImpEntered.permanentsOf p0).any (fun o =>
         o.name == impendingOverlordDef.name && o.status.time == 4 && !gImpEntered.isCreature o) &&
       isCastAction agChooseCyc2 cycId)) &&
  mustHold "2.replay" (replayOk #[gImpHand2]) &&
  mustHold "2.replay" (replayOk #[gImpProposed2]) &&
  mustHold "2.replay" (replayOk #[gImpCastPaid]) &&
  mustHold "2.replay" (replayOk #[gImpEntered]) &&
  mustHold "2.replay" (replayOk #[gImpProposed6]) &&
  mustHold "2.replay" (replayOk #[gCyc2])

#guard
  let morphBehemothDef : CardDef := {
    creature "P50i2 MorphBehemoth" (ManaCost.ofGeneric 7) #[.beast] 6 6 with
    keywords := #[.morph (CostSpec.ofGeneric 3)]
  }
  -- `Agent` `.castDuringResolution` (exiled-else-damage): casts exiled `impendingOverlordDef` with 2 mana, declines with 1 mana:
  let gExImp0 := insertObject gImpBase impendingOverlordDef p0 .exile
  let exImpId := (gExImp0.objects.filter (fun o => o.zone == .exile)).back!.id
  let exElseChoice : ResolutionChoice :=
    .castDuringResolution {
      eligible := #[exImpId]
      withoutPaying := false
      acceptSingle := true
      defaultTryCast := false
      agentTryCast := true
      filter := .fromExileNonland
      prompt := "may cast a spell, or decline"
    }
  let gExElse1 :=
    (gExImp0.addMana p0 .colorless 1).change (.pending (.resolutionChoice p0 exElseChoice))
  let gExElse2 :=
    (gExImp0.addMana p0 .colorless 2).change (.pending (.resolutionChoice p0 exElseChoice))
  let agExElse1 := Agent.choose gExElse1 p0
  let agExElse2 := Agent.choose gExElse2 p0
  -- `ResolutionChoices.defaultChoiceAction` `.castDuringResolution` (`withoutPaying := false`) handles both Impending & Morph:
  let paidCastChoice (id : ObjectId) : ResolutionChoice :=
    .castDuringResolution {
      eligible := #[id]
      withoutPaying := false
      exileInstantSorceryInstead := false
      defaultTryCast := true
      agentTryCast := true
      prompt := "may cast a spell, or decline"
    }
  let gFraImp1 := gExImp0.addMana p0 .colorless 1
  let gFraImp2 := gExImp0.addMana p0 .colorless 2
  let fraImp1Act := gFraImp1.defaultChoiceAction p0 (paidCastChoice exImpId)
  let fraImp2Act := gFraImp2.defaultChoiceAction p0 (paidCastChoice exImpId)
  let gExMorph0 := insertObject gImpBase morphBehemothDef p0 .exile
  let exMorphId := (gExMorph0.objects.filter (fun o => o.zone == .exile)).back!.id
  let gFraMorph2 := gExMorph0.addMana p0 .colorless 2
  let gFraMorph3 := gExMorph0.addMana p0 .colorless 3
  let fraMorph2Act := gFraMorph2.defaultChoiceAction p0 (paidCastChoice exMorphId)
  let fraMorph3Act := gFraMorph3.defaultChoiceAction p0 (paidCastChoice exMorphId)
  mustHold "2b.impendingParity" (mustHold "2b_agentMayCastExiledElseDamageAndFraMayCastCards"
      (isDeclineAction agExElse1 &&
       isCastAction agExElse2 exImpId &&
       isDeclineDirect fraImp1Act &&
       isCastDirect fraImp2Act exImpId &&
       isDeclineDirect fraMorph2Act &&
       isCastDirect fraMorph3Act exMorphId)) &&
  mustHold "2.replay" (replayOk #[gExElse1]) &&
  mustHold "2.replay" (replayOk #[gExElse2]) &&
  mustHold "2.replay" (replayOk #[gFraImp2]) &&
  mustHold "2.replay" (replayOk #[gFraMorph3])

end Part16G2

end Phase50Item2EventAlignment

section Phase50Item3EventAlignment

namespace Part16G3

private def p0 : PlayerId := ⟨0⟩

private def p2 : PlayerId := ⟨2⟩

private def g3 := miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })

#guard
  let p1 : PlayerId := ⟨1⟩
  let equipDef : CardDef := {
    name := "P50i3 PhaseBlade"
    types := #[.artifact]
    subtypes := #[.equipment]
  }
  let oddEvenDef : CardDef := {
    name := "P50i3 OddStatue"
    types := #[.artifact]
    staticAbilities := #[.asEntersChooseOddEven]
  }
  -- 3a(i). `Phasing.phaseInControlled` defers `targetIds` evaluation when `sbaPausedOnPhasing g`
  --        holds on entry: `p0`'s Equipment `eq` phased out indirectly with `p1`'s `host`
  --        (`phasedWith == some hostObj.id`), while an open replacement prompt precedes
  --        `phaseInControlled p0` and `p1` leaves the game (removing `host`) before `phaseInControlled p0` runs:
  let gInd0 := addPermanent (addPermanent g3 bear p1 p1) equipDef p0 p0
  let hostObj := (gInd0.permanentsOf p1)[0]!
  let eqObj0 := (gInd0.permanentsOf p0).find? (·.name == equipDef.name) |>.get!
  let gIndAttached := gInd0.attachSourceTo eqObj0 hostObj (cause := some testCause)
  -- Phase out `hostObj`: `eqObj0` phases out indirectly with `hostObj`!
  let gIndPhased := gIndAttached.phaseOut (gIndAttached.object! hostObj.id) (cause := some testCause)
  let eqIndObj := gIndPhased.object! eqObj0.id
  let initiallyIndirect :=
    eqIndObj.status.phasedOut && eqIndObj.status.phasedWith == some hostObj.id &&
      (gIndPhased.phaseInControlled p0 |>.object! eqObj0.id).status.phasedOut
  -- Pause on `oddEvenDef` entering for `p0`, then call `phaseInControlled p0` while paused:
  let gIndPause0 := insertObject gIndPhased oddEvenDef p0 (.hand p0)
  let (gIndPaused, _) :=
    gIndPause0.putOntoBattlefield (gIndPause0.player p0).hand.back! p0 (cause := some testCause)
  let gIndDeferred := gIndPaused.phaseInControlled p0
  -- Before resolving `p0`'s replacement choice, `p1` concedes (`hostObj` leaves the game, making
  -- `canPhaseInDirectly eq == true`), then `p0` resolves `.chooseMode 0`: `eq` phases in!
  let gIndP1Gone := mustApply gIndDeferred p1 .concede
  let gIndResumed := mustApply gIndP1Gone p0 (.chooseMode 0)
  -- 3a(ii). `WorkStep.phaseInControlledLoop` explicit `allowDirectSingle`:
  --         - `Game.indexBelowCloseBatch?` includes post-close `.phaseInControlledLoop #[] _ _ true _`
  --           for both `allowDirectSingle == false` and `allowDirectSingle == true`;
  --         - `.phaseInControlledLoop #[eq.id] cause none false false` (`allowDirectSingle == false`)
  --           does NOT bypass `canPhaseInDirectly` (CR 702.26h), whereas `allowDirectSingle == true`
  --           and direct `g.phaseIn eq` DO phase `eq` in!
  let testBid : BatchId := ⟨42⟩
  let gSplitFalse :=
    gIndPhased.change (.setTasks #[
      .driver (.receivePriority p0),
      .work (.phaseInControlledLoop #[] (some testCause) none true false),
      .work (.closeBatch testBid 0) ])
  let gSplitTrue :=
    gIndPhased.change (.setTasks #[
      .driver (.receivePriority p0),
      .work (.phaseInControlledLoop #[] (some testCause) none true true),
      .work (.closeBatch testBid 0) ])
  let splitPreservesFalse := gSplitFalse.indexBelowCloseBatch? testBid == some 1
  let splitPreservesTrue := gSplitTrue.indexBelowCloseBatch? testBid == some 1
  let gLoopBlocked :=
    (gIndPhased.pushTask
      (.work (.phaseInControlledLoop #[eqObj0.id] (some (.turnBased .phaseInOut)) none false false))).runUntilIdleOrPrompt 0
  let gLoopAllowed :=
    (gIndPhased.pushTask
      (.work (.phaseInControlledLoop #[eqObj0.id] (some (.turnBased .phaseInOut)) none false true))).runUntilIdleOrPrompt 0
  let gDirectAllowed :=
    gIndPhased.phaseIn (gIndPhased.object! eqObj0.id) (cause := some testCause)
  let item3aOk :=
    mustHold "3a_deferredPhaseInControlledPostPause"
      (initiallyIndirect &&
       !(gIndResumed.object! eqObj0.id).status.phasedOut) &&
    mustHold "3a_allowDirectSingleGuardAndSplit"
      (splitPreservesFalse &&
       splitPreservesTrue &&
       (gLoopBlocked.object! eqObj0.id).status.phasedOut &&
       !(gLoopAllowed.object! eqObj0.id).status.phasedOut &&
       !(gDirectAllowed.object! eqObj0.id).status.phasedOut)
  mustHold "3a.phasingPostPauseAndAllowDirectSingle" item3aOk &&
  mustHold "3.replay" (replayOk #[gIndPhased]) &&
  mustHold "3.replay" (replayOk #[gIndDeferred]) &&
  mustHold "3.replay" (replayOk #[gIndP1Gone]) &&
  mustHold "3.replay" (replayOk #[gIndResumed]) &&
  mustHold "3.replay" (replayOk #[gLoopBlocked]) &&
  mustHold "3.replay" (replayOk #[gDirectAllowed])

#guard
  -- 3b(i). CR 702.26b `!phasedOut` counter/tap trigger suppression across `Event.countersPutInEvent`,
  --        `Event.matchesTrigger`, and `Core.matchTriggers`:
  let plusOneWatcherDef : CardDef := {
    creature "P50i3 PlusOneWatcher" ManaCost.empty #[.hero] 1 4 with
    triggeredAbilities := #[TriggeredAbility.resourcePlusOneOnHeroesCreateWall]
  }
  let goblinWatcherDef : CardDef := {
    name := "P50i3 GoblinWatcher"
    types := #[.enchantment]
    triggeredAbilities := #[TriggeredAbility.ofPattern .youPutCountersOnGoblinOrcArmy (Instruction.drawFixed 1)
      (grouping := .oncePerBatch)]
  }
  let tapWatcherDef : CardDef := {
    name := "P50i3 TapWatcher"
    types := #[.enchantment]
    triggeredAbilities := #[TriggeredAbility.watchFirstTapUntap]
  }
  let goblinHeroDef : CardDef :=
    creature "P50i3 GoblinHero" ManaCost.empty #[.goblin, .hero] 2 2
  let gPo0 :=
    addPermanent
      (addPermanent
        (addPermanent (addPermanent g3 plusOneWatcherDef p0 p0) goblinWatcherDef p0 p0)
        tapWatcherDef p0 p0)
      goblinHeroDef p0 p0
  let ghObj0 := (gPo0.permanentsOf p0).find? (·.name == goblinHeroDef.name) |>.get!
  let gPo1 := gPo0.phaseOut ghObj0 (cause := some testCause)
  let phasedSnap := gPo1.snapshot (gPo1.object! ghObj0.id)
  let phasedCtrEv :=
    GameEvent.counters gPo1.turnNumber (some p0) phasedSnap .plusOnePlusOne 1 (cause := testCause)
  let phasedTapEv :=
    GameEvent.tapped gPo1.turnNumber phasedSnap (cause := testCause)
  let gPoBatch :=
    gPo1.withBatch (some testCause) fun g =>
      (g.record phasedCtrEv).record phasedTapEv
  let phasedSuppressedOk :=
    phasedSnap.phasedOut &&
    phasedCtrEv.countersPutInEvent.isEmpty &&
    !eventMatchesViaCore gPo1 phasedCtrEv p0 none .youPutPlusOneOnCreature &&
    !eventMatchesViaCore gPo1 phasedCtrEv p0 none .youPutCountersOnGoblinOrcArmy &&
    !eventMatchesViaCore gPo1 phasedTapEv p0 (some ghObj0.id) .thisBecomesTapped &&
    !eventMatchesViaCore gPo1 phasedTapEv p0 (some ghObj0.id) .creaturesYouControlBecomeTapped &&
    gPoBatch.waitingTriggers.isEmpty
  -- 3b(ii). Intra-batch LKI fallback in `Core.matchTriggers` for `.youPutPlusOne` and
  --         `.youPutCountersOnGoblinOrcArmy`:
  --         (a) Mid-batch leave-battlefield (`eo.id.bind post.findObject? == none`):
  let gMidLeave0 :=
    addPermanent (addPermanent (addPermanent g3 plusOneWatcherDef p0 p0) goblinWatcherDef p0 p0)
      goblinHeroDef p0 p0
  let midLeaveTargetId := (gMidLeave0.permanentsOf p0).find? (·.name == goblinHeroDef.name) |>.get!.id
  let gMidLeaveBatch :=
    gMidLeave0.withBatch (some testCause) fun g =>
      let g :=
        g.putCountersDeferredLog midLeaveTargetId .plusOnePlusOne 1 (some p0) (.playerPutsOn p0)
          (cause := some testCause)
      (g.move midLeaveTargetId .exile none (cause := some testCause)).1
  --         (b) Mid-batch leave-battlefield AND mid-batch phase-out of a noncreature artifact
  --             animated into a Goblin Hero Creature (`eo.toCardDef` would return `plainRelicDef`
  --             if `eo.printed` were not cleared on LKI `causeForQueue`, and `post.findObject?`
  --             returns `!isOnBattlefield` when phased out):
  let plainRelicDef : CardDef := {
    name := "P50i3 AnimRelic"
    types := #[.artifact]
  }
  let gMidPhase0 :=
    addPermanent (addPermanent (addPermanent g3 plusOneWatcherDef p0 p0) goblinWatcherDef p0 p0)
      plainRelicDef p0 p0
  let relicId := (gMidPhase0.permanentsOf p0).find? (·.name == plainRelicDef.name) |>.get!.id
  let gMidPhaseAnim :=
    (gMidPhase0.createEffect
      (.layered (.objects #[relicId]) (.types .add #[.creature] #[.goblin, .hero] #[]) .untilEndOfTurn)
      (cause := some testCause)).createEffect
      (.layered (.objects #[relicId]) (.ptSet 2 2) .untilEndOfTurn)
      (cause := some testCause)
  let gMidAnimLeaveBatch :=
    gMidPhaseAnim.withBatch (some testCause) fun g =>
      let g :=
        g.putCountersDeferredLog relicId .plusOnePlusOne 1 (some p0) (.playerPutsOn p0)
          (cause := some testCause)
      (g.move relicId .exile none (cause := some testCause)).1
  let gMidPhaseBatch :=
    gMidPhaseAnim.withBatch (some testCause) fun g =>
      let g :=
        g.putCountersDeferredLog relicId .plusOnePlusOne 1 (some p0) (.playerPutsOn p0)
          (cause := some testCause)
      g.phaseOut (g.object! relicId) (cause := some testCause)
  mustHold "3b.phasedOutGuardsAndIntraBatchCounterLki" (mustHold "3b_phasedOutCounterAndTapSuppressed"
      phasedSuppressedOk) &&
  mustHold "3.replay" (replayOk #[gPoBatch]) &&
  mustHold "3b.phasedOutGuardsAndIntraBatchCounterLki" (mustHold "3b_intraBatchLeaveBattlefieldLki"
      ((gMidLeaveBatch.findObject? midLeaveTargetId).isNone &&
       (gMidLeaveBatch.waitingTriggers.filter (·.pattern == .youPutPlusOneOnOtherHeroYouControl)).size == 1 &&
       (gMidLeaveBatch.waitingTriggers.filter (·.pattern == .youPutCountersOnGoblinOrcArmy)).size == 1 &&
       (gMidAnimLeaveBatch.findObject? relicId).isNone &&
       (gMidAnimLeaveBatch.waitingTriggers.filter (·.pattern == .youPutPlusOneOnOtherHeroYouControl)).size == 1 &&
       (gMidAnimLeaveBatch.waitingTriggers.filter (·.pattern == .youPutCountersOnGoblinOrcArmy)).size == 1)) &&
  mustHold "3.replay" (replayOk #[gMidLeaveBatch]) &&
  mustHold "3.replay" (replayOk #[gMidAnimLeaveBatch]) &&
  mustHold "3b.phasedOutGuardsAndIntraBatchCounterLki" (mustHold "3b_intraBatchAnimatedPhaseOutLki"
      ((gMidPhaseBatch.object! relicId).status.phasedOut &&
       !gMidPhaseBatch.isCreature (gMidPhaseBatch.object! relicId) &&
       (gMidPhaseBatch.waitingTriggers.filter (·.pattern == .youPutPlusOneOnOtherHeroYouControl)).size == 1 &&
       (gMidPhaseBatch.waitingTriggers.filter (·.pattern == .youPutCountersOnGoblinOrcArmy)).size == 1)) &&
  mustHold "3.replay" (replayOk #[gMidPhaseBatch])

end Part16G3

end Phase50Item3EventAlignment

section Phase50Item4EventAlignment

private def isCastDirect4 (a : Action) (id : ObjectId) : Bool :=
  match a with
  | .cast cid => cid == id
  | _ => false

private def isDeclineDirect4 (a : Action) : Bool :=
  match a with
  | .decline => true
  | _ => false

private def isAcceptDirect4 (a : Action) : Bool :=
  match a with
  | .accept => true
  | _ => false

namespace Part16G4

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def g3 := miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })

-- 4a(i). `LandsAndMana.hasUsableNonPlainManaAbility` preserves post-mana sacrifice, discard,
--        `CostPick`, and `.crew` costs (both direct `d.picks` and `effCost` plain-source taps):
private def sacSpellDef : CardDef := {
  name := "P50i4 ShrapnelBlast"
  manaCost := { symbols := #[.colored .green] }
  types := #[.instant]
  spellAbility := some { effect := Effect.gainLife 3, additionalCosts := #[AdditionalCostSpec.mandatory CostSpec.sacrificeArtifactOrCreature] }
}

private def gBase := emptyHand g3 p0

-- 4a(ii). `ResolutionChoices.defaultChoiceAction` (`.mayCastCascade`, `.mayCastCards`, `.mayCastFromGraveyard`)
--         uses `currentKeywords`, `canPaySpellCostFromSources`, and `canPayAnnouncedAdditionalFromSources`:
private def urComboLandDef : CardDef := {
  name := "P50i4 SteamConduit"
  types := #[.land]
  activatedAbilities := #[ActivatedAbility.manaAbility (.combination (.explicit #[.colored .blue, .colored .red]) (.const 2))]
}

#guard
  let (gTr1a, _) :=
    (insertObject (addPermanent gBase forest p0 p0) sacSpellDef p0 (.hand p0)).createOneToken
      p0 Game.treasureToken (cause := some testCause)
  let gTrProp1 := mustApply gTr1a p0 (.cast (gTr1a.player p0).hand.back!)
  let trLoneBlocked :=
    !gTrProp1.hasUsableNonPlainManaAbility p0 (prop? := gTrProp1.proposedSpell)
  let (gTr2a, _) :=
    (insertObject (addPermanent (addPermanent gBase forest p0 p0) bear p0 p0) sacSpellDef p0 (.hand p0)).createOneToken
      p0 Game.treasureToken (cause := some testCause)
  let gTrProp2 := mustApply gTr2a p0 (.cast (gTr2a.player p0).hand.back!)
  let trExtraAllowed :=
    gTrProp2.hasUsableNonPlainManaAbility p0 (prop? := gTrProp2.proposedSpell)
  -- Springleaf Drum (`d.picks = #[.tapUntappedCreature]`) + Vehicle Crew 1 `{1}`:
  let drumDef : CardDef := {
    name := "P50i4 Drum"
    types := #[.artifact]
    activatedAbilities := #[{
      cost := CostSpec.ofItems #[.tapSelf, .tapObjects (.exact 1) (.all #[.hasType .creature, .tapped false, .controlledBy .you])]
      effect := { body := Instruction.addSimpleMana #[.colored .blue] }
    }]
  }
  let crewSkiffDef : CardDef := {
    name := "P50i4 Skiff"
    types := #[.artifact]
    subtypes := #[.vehicle]
    activatedAbilities := #[{
      cost := CostSpec.ofItems #[.mana (ManaCost.ofGeneric 1), .tapObjects (.totalPowerAtLeast (.const 1)) (.all #[.otherThan .this, .hasType .creature, .tapped false, .controlledBy .you])]
      effect := Effect.gainLife 2
    }]
  }
  let gDrumCrew1 :=
    addPermanent (addPermanent (addPermanent (addPermanent gBase forest p0 p0) drumDef p0 p0) crewSkiffDef p0 p0) bear p0 p0
  let skiff1Id := (gDrumCrew1.permanentsOf p0).find? (·.name == crewSkiffDef.name) |>.get!.id
  let gDrumCrewProp1 := mustApply gDrumCrew1 p0 (.activate skiff1Id 0)
  let drumLoneCrewBlocked :=
    !gDrumCrewProp1.hasUsableNonPlainManaAbility p0 (prop? := gDrumCrewProp1.proposedSpell)
  let gDrumCrew2 := addPermanent gDrumCrew1 bear p0 p0
  let gDrumCrewProp2 := mustApply gDrumCrew2 p0 (.activate skiff1Id 0)
  let drumTwoCrewAllowed :=
    gDrumCrewProp2.hasUsableNonPlainManaAbility p0 (prop? := gDrumCrewProp2.proposedSpell)
  -- Filter artifact (`{1}, {T}: Add {U}{U}`) + Vehicle Crew 1 `{1}` when the ONLY plain mana source
  -- is a 1/1 haste mana Elf:
  let filterSignetDef : CardDef := {
    name := "P50i4 Signet"
    types := #[.artifact]
    activatedAbilities := #[{
      cost := CostSpec.ofItems #[.mana (ManaCost.ofGeneric 1), .tapSelf]
      effect := { body := Instruction.addSimpleMana #[.colored .blue, .colored .blue] }
    }]
  }
  let hasteElfDef : CardDef := {
    llanowarElves with
    name := "P50i4 HasteElf"
    power := some (.fixed 1)
    toughness := some (.fixed 1)
    keywords := #[Keyword.haste]
  }
  let gEffCrew1 :=
    addPermanent (addPermanent (addPermanent gBase filterSignetDef p0 p0) crewSkiffDef p0 p0) hasteElfDef p0 p0
  let effSkiffId := (gEffCrew1.permanentsOf p0).find? (·.name == crewSkiffDef.name) |>.get!.id
  let gEffCrewProp1 := mustApply gEffCrew1 p0 (.activate effSkiffId 0)
  let effLoneElfCrewBlocked :=
    !gEffCrewProp1.hasUsableNonPlainManaAbility p0 (prop? := gEffCrewProp1.proposedSpell)
  let gEffCrew2 := addPermanent gEffCrew1 forest p0 p0
  let gEffCrewProp2 := mustApply gEffCrew2 p0 (.activate effSkiffId 0)
  let effWithForestAllowed :=
    gEffCrewProp2.hasUsableNonPlainManaAbility p0 (prop? := gEffCrewProp2.proposedSpell)
  mustHold "4a.nonPlainCostPreservationAndFraDefaultActions" (mustHold "4a_nonPlainPreservesPostManaCosts"
      (trLoneBlocked &&
       trExtraAllowed &&
       drumLoneCrewBlocked &&
       drumTwoCrewAllowed &&
       effLoneElfCrewBlocked &&
       effWithForestAllowed)) &&
  mustHold "4.replay" (replayOk #[gTrProp1]) &&
  mustHold "4.replay" (replayOk #[gTrProp2]) &&
  mustHold "4.replay" (replayOk #[gDrumCrewProp1]) &&
  mustHold "4.replay" (replayOk #[gDrumCrewProp2]) &&
  mustHold "4.replay" (replayOk #[gEffCrewProp1]) &&
  mustHold "4.replay" (replayOk #[gEffCrewProp2])

#guard
  let urSpellDef : CardDef := {
    name := "P50i4 SteamBolt"
    manaCost := { symbols := #[.colored .blue, .colored .red] }
    types := #[.sorcery]
    spellAbility := some { effect := Effect.gainLife 2 }
  }
  let greenCreature2Def : CardDef :=
    creature "P50i4 SaprolingHost" { symbols := #[.generic 1, .colored .green] } #[.plant] 2 2
  let gComboEx := insertObject (addPermanent gBase urComboLandDef p0 p0) urSpellDef p0 .exile
  let comboExId := (gComboEx.objects.filter (fun o => o.zone == .exile)).back!.id
  let gComboGy0 := insertObject (addPermanent gBase urComboLandDef p0 p0) urSpellDef p0 (.graveyard p0)
  let comboGyId := (gComboGy0.player p0).graveyard.back!
  let gComboGy :=
    gComboGy0.createEffect (.permission (some p0) (.flashback comboGyId) .untilEndOfTurn)
      (cause := some testCause)
  -- Layer-6 granted `flash` on an exiled `{1}{G}` creature with a timing-bound `withoutManaCost`
  -- `.playFromExile` grant for `p1` during `p0`'s turn (`priority == p1`, `0` mana): without `flash`,
  -- `timingAllowsCast` is `false` so `paidResolutionOrigPerm?` ignores the free grant (`.decline`);
  -- with Layer-6 `flash` (`keywords := g.currentKeywords o`), `paidResolutionOrigPerm?` selects it (`.cast`)!
  let gFlash0a := (insertObject gBase greenCreature2Def p1 .exile).change (.priority p1)
  let flashExId := (gFlash0a.objects.filter (fun o => o.zone == .exile)).back!.id
  let gFlash0 :=
    gFlash0a.createEffect
      (.permission (some p1) (.playFromExile flashExId { player := p1, withoutManaCost := true }) .untilEndOfTurn)
      (cause := some testCause)
  let gFlashGranted :=
    gFlash0.createEffect
      (.layered (.objects #[flashExId]) (.abilities { keywords := #[Keyword.flash] } .none) .untilEndOfTurn)
      (cause := some testCause)
  let paidCastChoice4 (id : ObjectId) : ResolutionChoice :=
    .castDuringResolution {
      eligible := #[id]
      withoutPaying := false
      exileInstantSorceryInstead := false
      defaultTryCast := true
      agentTryCast := true
      prompt := "may cast a spell, or decline"
    }
  let gyCastChoice4 (id : ObjectId) : ResolutionChoice :=
    .castDuringResolution {
      eligible := #[id]
      withoutPaying := false
      exileInstantSorceryInstead := true
      defaultTryCast := false
      agentTryCast := true
      filter := .fromGraveyardArtifactInstantOrSorcery
      prompt := "may cast an artifact, instant, or sorcery card from your graveyard, or decline"
    }
  let flashNoKwAct := gFlash0.defaultChoiceAction p1 (paidCastChoice4 flashExId)
  let flashGrantedAct := gFlashGranted.defaultChoiceAction p1 (paidCastChoice4 flashExId)
  mustHold "4a.nonPlainCostPreservationAndFraDefaultActions" (mustHold "4a_1_availMana" (!(gComboEx.availableMana p0).canPay urSpellDef.manaCost)) &&
  mustHold "4a.nonPlainCostPreservationAndFraDefaultActions" (mustHold "4a_2_comboEx" (isCastDirect4 (gComboEx.defaultChoiceAction p0 (paidCastChoice4 comboExId)) comboExId)) &&
  mustHold "4.replay" (replayOk #[gComboEx]) &&
  mustHold "4a.nonPlainCostPreservationAndFraDefaultActions" (mustHold "4a_3_comboGy" (isCastDirect4 (gComboGy.defaultChoiceAction p0 (gyCastChoice4 comboGyId) (forAgent := true)) comboGyId)) &&
  mustHold "4.replay" (replayOk #[gComboGy]) &&
  mustHold "4a.nonPlainCostPreservationAndFraDefaultActions" (mustHold "4a_4_flashLayer6"
      (isDeclineDirect4 flashNoKwAct &&
       isCastDirect4 flashGrantedAct flashExId)) &&
  mustHold "4.replay" (replayOk #[gFlashGranted])

#guard
  let cascadeChoice4 (id : ObjectId) : ResolutionChoice :=
    .castDuringResolution {
      eligible := #[id]
      withoutPaying := true
      acceptSingle := true
      defaultTryCast := true
      agentTryCast := true
      cleanup := .bottomExiledRandom p0 #[]
      prompt := "cascade: cast the exiled card without paying its mana cost (accept), or decline"
    }
  -- `canPayAnnouncedAdditionalFromSources` on cascade `.castDuringResolution`: a spell with
  -- `additionalCostDiscardOrPayGeneric := some 2` when `p0` has an empty hand and `1`
  -- `ManaOutput.combination` (`tapAddTwoAmong`) land (`availableMana` scores it as `0`, so
  -- old `canPayAnnouncedAdditional` returned `false`, whereas `canPayAnnouncedAdditionalFromSources`
  -- sees `{2}` and accepts):
  let discardOrPay2CascDef : CardDef := {
    name := "P50i4 SteamCascade"
    manaCost := { symbols := #[.generic 2] }
    types := #[.sorcery]
    spellAbility := some { effect := Effect.gainLife 2, additionalCosts := #[AdditionalCostSpec.mandatory (CostSpec.discardCardOrPayGeneric 2)] }
  }
  let gCascPay0 := insertObject gBase discardOrPay2CascDef p0 .exile
  let cascPayId := (gCascPay0.objects.filter (fun o => o.zone == .exile)).back!.id
  let gCascPayCombo := addPermanent gCascPay0 urComboLandDef p0 p0
  let sacCascadeDef : CardDef := {
    sacSpellDef with
    name := "P50i4 SacCascade"
  }
  let gCascNoSac := insertObject gBase sacCascadeDef p0 .exile
  let cascNoSacId := (gCascNoSac.objects.filter (fun o => o.zone == .exile)).back!.id
  let gCascWithSac := addPermanent gCascNoSac bear p0 p0
  mustHold "4a.nonPlainCostPreservationAndFraDefaultActions" (mustHold "4a_5_cascComboPayExtra"
      (isDeclineDirect4 (gCascPay0.defaultChoiceAction p0 (cascadeChoice4 cascPayId)) &&
       isAcceptDirect4 (gCascPayCombo.defaultChoiceAction p0 (cascadeChoice4 cascPayId)))) &&
  mustHold "4.replay" (replayOk #[gCascPayCombo]) &&
  mustHold "4a.nonPlainCostPreservationAndFraDefaultActions" (mustHold "4a_6_cascNoSac" (isDeclineDirect4 (gCascNoSac.defaultChoiceAction p0 (cascadeChoice4 cascNoSacId)))) &&
  mustHold "4a.nonPlainCostPreservationAndFraDefaultActions" (mustHold "4a_7_cascWithSac" (isAcceptDirect4 (gCascWithSac.defaultChoiceAction p0 (cascadeChoice4 cascNoSacId)))) &&
  mustHold "4.replay" (replayOk #[gCascWithSac])

#guard
  -- 4b(i). `InterpCtx` preservation across `.unlessPays` -> `Decisions.decline`
  --        `.payOrLetCounter` AND payer `p2` conceding (CR 800.4a):
  let gUnlessB0 :=
    addPermanent (addPermanent (addPermanent g3 bear p1 p1) bear p1 p1) bear p2 p2
  let p1Bears := gUnlessB0.permanentsOf p1
  let bearAId := p1Bears[0]!.id
  let bearBId := p1Bears[1]!.id
  let p2ExtraBearId := (gUnlessB0.permanentsOf p2)[0]!.id
  -- `p2` temporarily controls `bearA` (owned by `p1`); if `p2` concedes (CR 800.4a), control of
  -- `bearA` reverts to `p1` so `Target.permanent bearAId` stays legal when the `.unlessPays` continuation runs!
  let gUnlessBase :=
    gUnlessB0.createEffect (.layered (.objects #[bearAId]) (.control p2) .untilEndOfTurn)
      (cause := some testCause)
  let innerAllCtx : Instruction :=
    .seq #[
      Instruction.ifThen (.castPred (.castFrom .graveyard .this))
        (Instruction.loseLife (.objectStat .power .this) .opponents),
      Instruction.loseLife (.objectStat .toughness .this) .opponents,
      Instruction.ifThen (.castPred (.giftPromised .this))
        (Instruction.loseLife .chosenX .opponents),
      .ifCond (.castPred (.wasKicked .this))
        (.permanent (.phaseOut (.inZones .battlefield (.all #[.hasType .creature, .controlledBy (PlayerFilter.ofExpr (.controllerOf (.target 0)))]))))
        (.permanent (.phaseOut (.target 0)))
    ]
  let unlessEff : Effect := {
    targets := .creature
    body := .unlessPays (.controllerOf (.target 0)) (CostSpec.ofGeneric 2) innerAllCtx
  }
  let gUnless0 :=
    gUnlessBase.applyUnified p0 unlessEff #[.permanent bearAId]
      (castFromGraveyard := true)
      (kicked := true)
      (giftPromised := true)
      (chosenX := some 4)
      (lastKnownPower := some 5)
      (lastKnownToughness := some 7)
  -- Decline `.payOrLetCounter` as `p2`: `p1` & `p2` each lose `5 + 7 + 4 = 16` life (`20 -> 4`),
  -- and `phaseOutKicker` (`kicked == true`) phases out BOTH creatures `p2` controls (`bearA` & `p2ExtraBearId`)!
  let gUnlessDeclined := mustApply gUnless0 p2 .decline
  -- Payer `p2` concedes at `.payOrLetCounter`: `Leaving` sets `interpChoiceVar` false, `bearA`
  -- reverts to `p1`, and the resumed `.unlessPays` continuation causes `p1` to lose `16` life (`20 -> 4`) and phases out
  -- BOTH `bearA` and `bearB` (`kicked == true`, whereas `kicked == false` would phase out only `bearA`)!
  let gUnlessFlushed := mustApply gUnless0 p2 .concede
  let unlessCtxOk :=
    match gUnless0.topInterp? with
    | some st =>
      st.ctx.castFromGraveyard && st.ctx.kicked && st.ctx.giftPromised &&
        st.ctx.chosenX == 4 && st.ctx.lastKnownPower == some 5 && st.ctx.lastKnownToughness == some 7
    | none => false
  mustHold "4b.unlessPaysResCtxAndChosenXZero" (mustHold "4b_unlessPaysResCtxDeclineAndFlush"
      (unlessCtxOk &&
       (gUnlessDeclined.player p1).life == 4 &&
       (gUnlessDeclined.player p2).life == 4 &&
       (gUnlessDeclined.object! bearAId).status.phasedOut &&
       (gUnlessDeclined.object! p2ExtraBearId).status.phasedOut &&
       !(gUnlessDeclined.object! bearBId).status.phasedOut &&
       (gUnlessFlushed.player p2).leftTheGame &&
       (gUnlessFlushed.player p1).life == 4 &&
       (gUnlessFlushed.object! bearAId).status.phasedOut &&
       (gUnlessFlushed.object! bearBId).status.phasedOut)) &&
  mustHold "4.replay" (replayOk #[gUnless0]) &&
  mustHold "4.replay" (replayOk #[gUnlessDeclined]) &&
  mustHold "4.replay" (replayOk #[gUnlessFlushed])

private def xHydraPermDef16 : CardDef :=
  creature "P50i4 XSourceHydra" { symbols := #[.x] } #[.hydra] 3 3

private def gXSrcBf16 : Game :=
  let gXSrc0 := (insertObject gBase xHydraPermDef16 p0 (.hand p0)).addMana p0 .colorless 5
  let gXSrcCast :=
    mustApply (mustApply (mustApply gXSrc0 p0 (.cast (gXSrc0.player p0).hand.back!)) p0 (.chooseX 5)) p0 .pay
  mustApply (mustApply (mustApply gXSrcCast p0 .pass) p1 .pass) p2 .pass

private def xSrcId16 : ObjectId :=
  (gXSrcBf16.permanentsOf p0).find? (·.name == xHydraPermDef16.name) |>.get!.id

private def loseXEff16 : Effect := {
  body := Instruction.loseLife .chosenX .opponents
}

#guard
  -- 4b(ii-a). Explicit `chosenX = some 0` precedence over permanent `sourceId` `chosenXOf? == some 5`
  --           across unified `Interpreter` (`createTokens`), `applyAbilityEffect`, and `TaskFrame.interp`.
  let srcHasX5 := gXSrcBf16.chosenXOf? xSrcId16 == some 5
  let warriorsEff : Effect := {
    body := Instruction.createTokens .warrior .chosenX
  }
  let gWarriorsZero := gXSrcBf16.applyEffect p0 warriorsEff #[] (chosenX := some 0) (sourceId := some xSrcId16)
  let gWarriorsFallback := gXSrcBf16.applyEffect p0 warriorsEff #[] (chosenX := none) (sourceId := some xSrcId16)
  let countWarriors (g : Game) : Nat :=
    ((g.permanentsOf p0).filter (fun o => g.hasSubtype o .warrior || o.name.contains "Warrior")).size
  let gAbZero :=
    gXSrcBf16.applyAbilityEffect p0 loseXEff16 #[] (sourceId := some xSrcId16) (chosenX := some 0)
  let gAbFallback :=
    gXSrcBf16.applyAbilityEffect p0 loseXEff16 #[] (sourceId := some xSrcId16) (chosenX := none)
  let loseXAndTghQueue : Array Instruction := #[
    Instruction.loseLife .chosenX .opponents,
    Instruction.loseLife (.objectStat .toughness .this) .opponents
  ]
  let gContAbZero :=
    (gXSrcBf16.pushTask
      (.interp {
        ctx := { controller := p0, sourceId := some xSrcId16, chosenX := 0, lastKnownPower := some 4, lastKnownToughness := some 7 }
        queue := loseXAndTghQueue
        stack := #[]
      })).runUntilIdleOrPrompt 0
  let gContAbLkiZero :=
    (gXSrcBf16.pushTask
      (.interp {
        ctx := { controller := p0, sourceId := none, chosenX := 0, lastKnownPower := some 4, lastKnownToughness := some 7 }
        queue := loseXAndTghQueue
        stack := #[]
      })).runUntilIdleOrPrompt 0
  mustHold "4b_chosenXZeroCore"
    (srcHasX5 &&
     countWarriors gWarriorsZero == 0 &&
     countWarriors gWarriorsFallback == 5 &&
     (gAbZero.player p1).life == 20 &&
     (gAbFallback.player p1).life == 15 &&
     (gContAbZero.player p1).life == 17 &&
     (gContAbLkiZero.player p1).life == 13) &&
  mustHold "4.replay" (replayOk #[gXSrcBf16, gWarriorsZero, gWarriorsFallback, gAbZero, gAbFallback, gContAbZero, gContAbLkiZero])

#guard
  -- 4b(ii-b). Explicit `chosenX = some 0` precedence across `WorkStep.continueSpellModes`,
  --           `acceptMay`, `chooseMode`, and `Instruction.addMana`.
  let gContModesZero :=
    (gXSrcBf16.pushTask
      (.work (.continueSpellModes p0 #[loseXEff16] #[] false false false (some 0) (some xSrcId16)))).runUntilIdleOrPrompt 0
  let mayXEff : Effect := {
    body := Instruction.may .you none (Instruction.loseLife .chosenX .opponents)
  }
  let gMayZero :=
    mustApply (gXSrcBf16.applyEffect p0 mayXEff #[] (chosenX := some 0) (sourceId := some xSrcId16)) p0 .accept
  let orXEff : Effect := {
    body := .chooseModes {
      modes := #[{ body := Instruction.loseLife .chosenX .opponents }, { body := Instruction.gainLifeFixed 1 }]
      chooseAtResolution := true
    }
  }
  let gOrPromptZero :=
    gXSrcBf16.applyEffect p0 orXEff #[] (chosenX := some 0) (sourceId := some xSrcId16)
  let gOrZero :=
    match gOrPromptZero.apply p0 (.chooseMode 0) with
    | .ok g' => g'
    | .error msg => panic! s!"chooseMode failed: {msg}"
  let addManaXEff : Effect := {
    body := Instruction.addMana { spec := .sequence #[(.colorless, .chosenX)] }
  }
  let gAddManaZero :=
    gXSrcBf16.applyAbilityEffect p0 addManaXEff #[] (sourceId := some xSrcId16) (chosenX := some 0)
  let gAddManaFallback :=
    gXSrcBf16.applyAbilityEffect p0 addManaXEff #[] (sourceId := some xSrcId16) (chosenX := none)
  mustHold "4b_chosenXZeroModesAndMana"
    ((gContModesZero.player p1).life == 20 &&
     (gMayZero.player p1).life == 20 &&
     (gOrZero.player p1).life == 20 &&
     (gAddManaZero.player p0).manaPool.total == 0 &&
     (gAddManaFallback.player p0).manaPool.total == 5) &&
  mustHold "4.replay" (replayOk #[gContModesZero, gMayZero, gOrZero, gAddManaZero, gAddManaFallback])

end Part16G4

end Phase50Item4EventAlignment

end Mtg.Engine.EventTests.Shard1

-- Merged from Part17.lean
namespace Mtg.Engine.EventTests.Shard2
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Game
open Mtg.Engine.Tests

section Phase51Item1EventAlignment

namespace Part17G1

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def p3 : PlayerId := ⟨3⟩

private def g4 :=
  (miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })).change
    (.addPlayer { id := p3, name := "Jace" })

private def zeroToughDef : CardDef := creature "P51i1 Germ" ManaCost.empty #[.germ] 0 0

private def zeroInstDef : CardDef := {
  name := "P51i1 ZeroInst"
  manaCost := ManaCost.zero
  types := #[.instant]
  spellAbility := some { effect := Effect.gainLife 1 }
}

--         (b) All-passed `.cleanup` (`nextTurnSeatOf` vs `cleanupGivesPriority` + EOT-exposed SBA),
--             plus `.cleanup` concession paused on `.chooseLegend` keeping priority with `p1` after `keepLegend`:
private def fcAllPassed : ConcedeTailState := { wasIdlePriority := true }

--         (e) Post-`resolveTop` `!g.stack.isEmpty`: active player `p0` loses during `resolveTop` while a lower
--             stack entry remains — BOTH `PriorityActions.pass` and `runConcedeTail` grant `p1`!
--             And when top spell opens a non-replacement prompt (`scry 1` for `p2`), `runConcedeTail` stops at `.scry p2`:
private def selfLoseInstDef : CardDef := {
  name := "P51i1 SelfFatal"
  manaCost := ManaCost.zero
  types := #[.instant]
  spellAbility := some { effect := { body := Instruction.loseLifeFixed 20 } }
}

#guard
  -- 1a(i). `Entering.stepReceivePriority` post-SBA and post-`putTriggerBatch` CR 800.4j `priorityInstead` re-resolution:
  --        (a) `p0` is at `0` life on entry (`stillInGame p0 == true`), loses & leaves in SBA,
  --            and `receivePriority p0` grants priority to `p1` (and queues `.driver (.receivePriority p1)` when
  --            `p2`'s unannounced trigger opens `.chooseTargets p2`, NOT departed `p0`):
  let gZeroLife := g4.loseLife p0 20 (cause := some testCause)
  let gRecvAfterSba := gZeroLife.receivePriority p0
  let tgtDiesZeroDef : CardDef := {
    zeroToughDef with
    name := "P51i1 TgtDiesGerm"
    triggeredAbilities := #[
      TriggeredAbility.mkTrigger .thisDies
        { targets := .player, body := Instruction.gainLifeFixed 1 (.target 0) }
    ]
  }
  let gZeroLifeWithTgtTrig := addPermanent gZeroLife tgtDiesZeroDef p2 p2
  let gRecvTgtAfterSba := gZeroLifeWithTgtTrig.receivePriority p0
  --        (b) Post-`putTriggerBatch` trigger ordering: when `p0` loses in SBA and `p1`'s `0/0` Germ
  --            simultaneously dies with TWO `.dies` triggers so `stepReceivePriority` pauses on
  --            `.chooseTriggerToStack p1`, `queuedPriorityRecipient?` is `some p1` (not `some p0`):
  let twoDiesZeroDef : CardDef := {
    zeroToughDef with
    name := "P51i1 TwoDiesGerm"
    triggeredAbilities := #[
      TriggeredAbility.mkTrigger .thisDies (Effect.gainLife 1),
      TriggeredAbility.mkTrigger .thisDies (Effect.gainLife 2)
    ]
  }
  let gZeroLifeOrder := addPermanent gZeroLife twoDiesZeroDef p1 p1
  let gRecvOrderAfterSba := gZeroLifeOrder.receivePriority p0
  -- 1a(ii). `Concede.runConcedeTail` runtime parity across deferred casts, cleanup, combat, and stack resolution:
  --         (a) Deferred exile/copy arm (`pendingMayCastFromExile` when `proposedSpell.isNone`):
  let gEx0 := insertObject g4 zeroInstDef p2 .exile
  let exCardId := (gEx0.objects.filter (·.zone == .exile)).back!.id
  let fcIdleFalse : ConcedeTailState := {}
  let gPendingExOpen :=
    gEx0.changes #[.pushContinuationFrame {}, .pendingMayCastFromExile (some (p2, #[exCardId], 1))]
  let gPendingExEmpty :=
    gEx0.changes #[.pushContinuationFrame {}, .pendingMayCastFromExile (some (p2, #[exCardId], 0))]
  let gPendingExOpenRun := gPendingExOpen.runConcedeTail fcIdleFalse
  let gPendingExEmptyRun := gPendingExEmpty.runConcedeTail fcIdleFalse
  mustHold "1a.priorityAndConcedeExecution" (mustHold "1a_receivePriorityPostSbaAndPutTriggerBatch"
      ((gRecvAfterSba.player p0).leftTheGame &&
       gRecvAfterSba.priority == p1 &&
       (gRecvTgtAfterSba.player p0).leftTheGame &&
       gRecvTgtAfterSba.pending == .chooseTargets p2 &&
       gRecvTgtAfterSba.queuedPriorityRecipient? == some p1 &&
       (gRecvOrderAfterSba.player p0).leftTheGame &&
       gRecvOrderAfterSba.pending == .chooseTriggerToStack p1 &&
       gRecvOrderAfterSba.queuedPriorityRecipient? == some p1)) &&
  mustHold "1.replay" (replayOk #[gRecvAfterSba]) &&
  mustHold "1.replay" (replayOk #[gRecvTgtAfterSba]) &&
  mustHold "1.replay" (replayOk #[gRecvOrderAfterSba]) &&
  mustHold "1a.priorityAndConcedeExecution" (mustHold "1a_concedeTailDeferredExile"
      (gPendingExOpenRun.pending == .resolutionChoice p2 (.castDuringResolution (.exileCasts #[exCardId] 1)) &&
       gPendingExOpenRun.pendingMayCastFromExile.isNone &&
       gPendingExOpenRun.queuedPriorityRecipient? == some p0 &&
       gPendingExEmptyRun.pending == .none &&
       gPendingExEmptyRun.pendingMayCastFromExile.isNone &&
       gPendingExEmptyRun.priority == p0)) &&
  mustHold "1.replay" (replayOk #[gPendingExOpenRun]) &&
  mustHold "1.replay" (replayOk #[gPendingExEmptyRun])

#guard
  let legBearDef : CardDef := { bear with name := "P51i1 LegBear", supertypes := #[.legendary] }
  let gCleanupIdle :=
    ((g4.record (GameEvent.stepBegan g4.turnNumber .cleanup p0)).change
      (.cleanupGivesPriority true)).change (.consecutivePasses 4)
  let gCleanupIdleRun := gCleanupIdle.runConcedeTail fcAllPassed
  let gCleanupGerm0 := addPermanent gCleanupIdle zeroToughDef p1 p1
  let cleanupGermId := (gCleanupGerm0.permanentsOf p1)[0]!.id
  let gCleanupGivesPrio :=
    gCleanupGerm0.createEffect
      (.layered (.objects #[cleanupGermId]) (.ptModify 1 1) .untilEndOfTurn)
      (cause := some testCause)
  let gCleanupGivesPrioRun := gCleanupGivesPrio.runConcedeTail fcAllPassed
  let gCleanupLeg0 :=
    addPermanent
      (addPermanent
        ((g4.record (GameEvent.stepBegan g4.turnNumber .cleanup p0)).change (.cleanupGivesPriority true))
        legBearDef p1 p1)
      legBearDef p1 p1
  let cleanupLegIds := ((gCleanupLeg0.permanentsOf p1).filter (·.name == legBearDef.name)).map (·.id)
  let gCleanupConcedePaused := mustApply (gCleanupLeg0.change (.consecutivePasses 4)) p2 .concede
  let gCleanupAfterKeep := mustApply gCleanupConcedePaused p1 (.keepLegend cleanupLegIds[0]!)
  --         (c) CR 508.8 empty `.declareAttackers` (`hadAttackersThisCombat == false` -> `.endOfCombat` `p0`)
  --             vs non-empty `.declareAttackers` (-> `.declareBlockers` prompt):
  let gDeclAtkEmpty :=
    ((g4.record (GameEvent.phaseBegan g4.turnNumber .combat)).record
      (GameEvent.stepBegan g4.turnNumber .declareAttackers p0)).change (.consecutivePasses 4)
  let gDeclAtkEmptyRun := gDeclAtkEmpty.runConcedeTail fcAllPassed
  let gAtkPerm0 := addPermanent gDeclAtkEmpty bear p0 p0
  let atkBearId := (gAtkPerm0.permanentsOf p0)[0]!.id
  let gDeclAtkNonEmpty :=
    gAtkPerm0.record (GameEvent.attackersDeclared gAtkPerm0.turnNumber p0
      #[(gAtkPerm0.snapshot (gAtkPerm0.object! atkBearId), .player p1)])
  let gDeclAtkNonEmptyRun := gDeclAtkNonEmpty.runConcedeTail fcAllPassed
  --         (d) CR 510.4 `.combatDamage` with `pendingRegularCombatDamage == true`: unblocked regular-strike
  --             attacker deals damage and grants `p0`, whereas multi-blocked regular-strike attacker opens assignment:
  let gRegDmgUnblocked :=
    (((gDeclAtkNonEmpty.record (GameEvent.stepBegan gDeclAtkNonEmpty.turnNumber .combatDamage p0)).record
      (GameEvent.extraStepAdded gDeclAtkNonEmpty.turnNumber .combatDamage .afterCurrent
        testCause)).change (.consecutivePasses 4))
  let gRegDmgUnblockedRun := gRegDmgUnblocked.runConcedeTail fcAllPassed
  let gRegDmgMulti0 := addPermanent (addPermanent gRegDmgUnblocked bear p1 p1) hero p1 p1
  let p1BlkIds := (gRegDmgMulti0.permanentsOf p1).map (·.id)
  let gRegDmgMulti :=
    (gRegDmgMulti0.record (GameEvent.blockersDeclared gRegDmgMulti0.turnNumber p1 #[
      (gRegDmgMulti0.snapshot (gRegDmgMulti0.object! p1BlkIds[0]!), atkBearId),
      (gRegDmgMulti0.snapshot (gRegDmgMulti0.object! p1BlkIds[1]!), atkBearId) ])).record
      (GameEvent.becameBlocked gRegDmgMulti0.turnNumber
        (gRegDmgMulti0.snapshot (gRegDmgMulti0.object! atkBearId)) #[p1BlkIds[0]!, p1BlkIds[1]!])
  let gRegDmgMultiRun := gRegDmgMulti.runConcedeTail fcAllPassed
  mustHold "1a.priorityAndConcedeExecution" (mustHold "1a_advanceStepCleanupAndCombat"
      (gCleanupIdleRun.activePlayer == p1 &&
       gCleanupIdleRun.step == .upkeep &&
       gCleanupIdleRun.priority == p1 &&
       gCleanupIdleRun.pending == .none &&
       gCleanupGivesPrioRun.cleanupGivesPriority &&
       gCleanupGivesPrioRun.activePlayer == p0 &&
       gCleanupGivesPrioRun.step == .cleanup &&
       gCleanupGivesPrioRun.priority == p0 &&
       gCleanupGivesPrioRun.pending == .none &&
       gCleanupAfterKeep.activePlayer == p1 &&
       gCleanupAfterKeep.priority == p1 &&
       gDeclAtkEmptyRun.step == .endOfCombat &&
       gDeclAtkEmptyRun.priority == p0 &&
       gDeclAtkEmptyRun.pending == .none &&
       gDeclAtkNonEmptyRun.step == .declareBlockers &&
       gDeclAtkNonEmptyRun.pending == .declareBlockers &&
       gRegDmgUnblockedRun.step == .combatDamage &&
       gRegDmgUnblockedRun.pending == .none &&
       gRegDmgUnblockedRun.priority == p0 &&
       (gRegDmgUnblockedRun.player p1).life == 18 &&
       gRegDmgMultiRun.step == .combatDamage &&
       gRegDmgMultiRun.pending == .assignCombatDamage p0 true)) &&
  mustHold "1.replay" (replayOk #[gCleanupIdleRun]) &&
  mustHold "1.replay" (replayOk #[gCleanupGivesPrioRun]) &&
  mustHold "1.replay" (replayOk #[gCleanupAfterKeep]) &&
  mustHold "1.replay" (replayOk #[gDeclAtkEmptyRun]) &&
  mustHold "1.replay" (replayOk #[gDeclAtkNonEmptyRun]) &&
  mustHold "1.replay" (replayOk #[gRegDmgUnblockedRun]) &&
  mustHold "1.replay" (replayOk #[gRegDmgMultiRun])

#guard
  let scryInstDef : CardDef := {
    name := "P51i1 ScryInst"
    manaCost := ManaCost.zero
    types := #[.instant]
    spellAbility := some { effect := { body := Instruction.scryFixed 1 } }
  }
  -- Put `zeroInstDef` at the bottom and `selfLoseInstDef` on top:
  let gBottom0 := (insertObject g4 zeroInstDef p2 (.hand p2)).change (.priority p2)
  let gBottom1 := mustApply gBottom0 p2 (.cast (gBottom0.player p2).hand.back!)
  let gTopLose0 := (insertObject gBottom1 selfLoseInstDef p0 (.hand p0)).change (.priority p0)
  let gTopLose1 := mustApply gTopLose0 p0 (.cast (gTopLose0.player p0).hand.back!)
  let gTopLoseAllPassed := gTopLose1.change (.consecutivePasses 4)
  let gTopLoseRun := gTopLoseAllPassed.runConcedeTail fcAllPassed
  let gTopLoseViaPass :=
    mustApply (mustApply (mustApply (mustApply gTopLose1 p0 .pass) p1 .pass) p2 .pass) p3 .pass
  let gTopScry0 := (insertObject (insertObject gBottom1 bear p2 (.library p2)) scryInstDef p2 (.hand p2)).change (.priority p2)
  let gTopScry1 := mustApply gTopScry0 p2 (.cast (gTopScry0.player p2).hand.back!)
  let gTopScryAllPassed := gTopScry1.change (.consecutivePasses 4)
  let gTopScryRun := gTopScryAllPassed.runConcedeTail fcAllPassed
  --         (f) Restoring a saved `.chooseReplacement` across `runConcedeTail` preserves enclosing `.driver (.receivePriority p3)`
  --             and resumes to `p3` once `p0` resolves the replacement choice:
  let headWolfDef : CardDef := {
    bear with name := "P51i1 HeadWolf", staticAbilities := #[.exileOppDeathCreateWolf]
  }
  let gTrick0 :=
    mustApply (addPermanent (addPermanent g4 bear p0 p0) headWolfDef p1 p1) p2 .concede
  let trickBearId := (gTrick0.permanentsOf p0)[0]!.id
  let gTrickFin :=
    gTrick0.recordPutCounters trickBearId .finality 1 (some p0) (cause := some testCause)
  let gPausedRepl :=
    gTrickFin.moveToOwnerGraveyard (gTrickFin.object! trickBearId) "dies" (cause := some testCause)
  let fcOverOdd : ConcedeTailState := { savedPending := some gPausedRepl.pending }
  let gFcOverOddPaused :=
    (gPausedRepl.changes #[
      .pending .none,
      .pushContinuationFrame {},
      .insertTask 0 (.driver (.receivePriority p3)) ]).runConcedeTail fcOverOdd
  let firstRepChoice :=
    match gPausedRepl.pending with | .chooseReplacement _ cs => cs[0]! | _ => default
  let gFcOverOddDone := mustApply gFcOverOddPaused p0 (.chooseReplacement firstRepChoice)
  mustHold "1a.priorityAndConcedeExecution" (mustHold "1a_postResolveTopAllPassedRecip"
      ((gTopLoseRun.player p0).leftTheGame &&
       gTopLoseRun.stack.size == 1 &&
       gTopLoseRun.priority == p1 &&
       gTopLoseRun.pending == .none)) &&
  mustHold "1.replay" (replayOk #[gTopLoseRun]) &&
  mustHold "1a.priorityAndConcedeExecution" (mustHold "1a_postResolveTopViaPass"
      ((gTopLoseViaPass.player p0).leftTheGame &&
       gTopLoseViaPass.stack.size == 1 &&
       gTopLoseViaPass.priority == p1)) &&
  mustHold "1.replay" (replayOk #[gTopLoseViaPass]) &&
  mustHold "1a.priorityAndConcedeExecution" (mustHold "1a_postResolveTopScrySettles"
      ((match gTopScryRun.pending with | .scry q _ _ => q == p2 | _ => false) &&
       gTopScryRun.queuedPriorityRecipient? == some p0)) &&
  mustHold "1.replay" (replayOk #[gTopScryRun]) &&
  mustHold "1a.priorityAndConcedeExecution" (mustHold "1a_concedeTailRestoresReplacementAndEnclosingPriority"
      (gFcOverOddPaused.pending == gPausedRepl.pending &&
       gFcOverOddPaused.queuedPriorityRecipient? == some p3 &&
       gFcOverOddDone.pending == .none &&
       gFcOverOddDone.priority == p3 &&
       (gFcOverOddDone.followMovedToZone? trickBearId (· == .exile)).isSome)) &&
  mustHold "1.replay" (replayOk #[gFcOverOddPaused]) &&
  mustHold "1.replay" (replayOk #[gFcOverOddDone])

#guard
  let oddEvenDef : CardDef := {
    name := "P51i1 OddStatue"
    types := #[.artifact]
    staticAbilities := #[.asEntersChooseOddEven]
  }
  let gTwoStack0 :=
    insertObject (insertObject g4 zeroInstDef p2 (.hand p2)) selfLoseInstDef p0 (.hand p0)
  let gTwoStack1 := mustApply gTwoStack0 p0 (.cast (gTwoStack0.player p0).hand.back!)
  -- 1b. Non-priority prompt-opening `ControlDriver.turnStep` control-ownership guards
  --     across `Trampoline` (`finishAndGrantPriority`, `finishResolutionChoice`),
  --     `Decisions.chooseReplacement`, and `ManaAbilities.activateManaAbility`:
  let gPauseClean0 := insertObject g4 oddEvenDef p0 (.hand p0)
  let (gPausedOddClean, _) :=
    gPauseClean0.putOntoBattlefield (gPauseClean0.player p0).hand.back! p0 (cause := some testCause)
  -- Queue `.driver (.turnStep (.beginStepCont .declareAttackers))` below the `.chooseReplacement` move/batch work:
  let gSettlingPaused :=
    (gPausedOddClean.record (GameEvent.phaseBegan gPausedOddClean.turnNumber .combat)).chainTask
      (.driver (.turnStep (.beginStepCont .declareAttackers)))
  let settlesWithoutGrant :=
    gSettlingPaused.hasControlOwner &&
    gSettlingPaused.queuedPriorityRecipient?.isNone
  let gAfterFagp := gSettlingPaused.finishAndGrantPriority p2
  let gAfterFfc := gSettlingPaused.finishResolutionChoice
  let gAfterChooseMode := mustApply gAfterFagp p0 (.chooseMode 0)
  -- Activating a plain mana ability while a `.turnStep` control owner is queued does NOT append `.receivePriority`:
  let gManaPause0 := addPermanent gSettlingPaused forest p0 p0
  let forestId := (gManaPause0.permanentsOf p0).find? (·.name == forest.name) |>.get!.id
  let gManaReady :=
    gManaPause0.changes #[
      .pending (.activateManaAbilities p0) ]
  let gAfterManaAct :=
    match gManaReady.activateManaAbility p0 forestId 0 #[.colored .green] with
    | .ok g' => g'
    | .error e => panic! e
  let gEmptySettleBase :=
    g4.changes #[.pushContinuationFrame {}, .pushTask (.driver (.receivePriority p0))]
  let gEmptySettleAllGone :=
    #[p0, p1, p2, p3].foldl
      (fun acc p => acc.record (GameEvent.playerLeftGame acc.turnNumber p))
      gEmptySettleBase
  let gEmptyBaseRun :=
    (gEmptySettleBase.pushTask (.work (.restorePending .none))).runUntilIdleOrPrompt 0
  let gEmptyAllGoneRun :=
    (gEmptySettleAllGone.pushTask (.work (.restorePending .none))).runUntilIdleOrPrompt 0
  let gEmptyAllGoneDiscRun :=
    (gEmptySettleAllGone.pushTask (.work (.restorePending (.resolutionChoice p0 (.payProposalCost ⟨0⟩ .discardCard))))).runUntilIdleOrPrompt 0
  let emptySettlesOk :=
    !gEmptySettleAllGone.over &&
    gEmptySettleAllGone.livingPlayers.isEmpty &&
    gEmptyBaseRun.pending == .none &&
    gEmptyBaseRun.priority == p0 &&
    gEmptyBaseRun.tasks.isEmpty &&
    gEmptyAllGoneRun.pending == .none &&
    gEmptyAllGoneRun.tasks.isEmpty &&
    gEmptyAllGoneDiscRun.pending == .none &&
    gEmptyAllGoneDiscRun.tasks.isEmpty
  let item1bOk :=
    mustHold "1b_controlOwnerGuards"
      (settlesWithoutGrant &&
       emptySettlesOk &&
       gAfterFagp.hasControlOwner &&
       gAfterFagp.queuedPriorityRecipient?.isNone &&
       gAfterFagp.pending == gSettlingPaused.pending &&
       gAfterFfc.hasControlOwner &&
       gAfterFfc.queuedPriorityRecipient?.isNone &&
       gAfterFfc.pending == gSettlingPaused.pending &&
       gAfterChooseMode.pending == .declareAttackers &&
       gAfterChooseMode.tasks.isEmpty &&
       gAfterManaAct.pending == .activateManaAbilities p0 &&
       gAfterManaAct.hasControlOwner &&
       gAfterManaAct.queuedPriorityRecipient?.isNone &&
       gAfterManaAct.tasks.contains (.driver (.turnStep (.beginStepCont .declareAttackers))))
  mustHold "1b.controlOwnerGuards" item1bOk &&
  mustHold "1.replay" (replayOk #[gAfterFagp]) &&
  mustHold "1.replay" (replayOk #[gAfterFfc]) &&
  mustHold "1.replay" (replayOk #[gAfterChooseMode]) &&
  mustHold "1.replay" (replayOk #[gAfterManaAct]) &&
  mustHold "1.replay" (replayOk #[gEmptySettleAllGone]) &&
  mustHold "1.replay" (replayOk #[gTwoStack1])

end Part17G1

end Phase51Item1EventAlignment

section Phase51Item2EventAlignment

namespace Part17G2

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def p3 : PlayerId := ⟨3⟩

private def g4 :=
  (miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })).change
    (.addPlayer { id := p3, name := "Jace" })

-- 2a(ii). Single top-copy restore logging in `Turns.expireEffectsByDuration` & `Core.restoreCopiesWhere`:
private def copy1Def : CardDef := { bear with name := "P51i2 OlderCopy" }

private def copy2Def : CardDef := { bear with name := "P51i2 TopCopy" }

private def gStackCopy0 := addPermanent g4 bear p0 p0

private def copyTargetId := (gStackCopy0.permanentsOf p0)[0]!.id

-- 2a(iii). CR 800.4c `coDepartingIds` `cmdInitSeeds` (departing player's battlefield commander
--          returning to `.command`) & `coDepartingIdsFwd` log/unattach suppression in `Movement.move`
--          and `Attachments.ceaseToExist`:
private def cmdDef : CardDef := { bear with name := "P51i2 Warlord", supertypes := #[.legendary] }

private def equipDef : CardDef := { name := "P51i2 Greaves", types := #[.artifact], subtypes := #[.equipment] }

private def cmdCfg : StartConfig := {
  seats := #[
    { name := "P0", deck := testRedDeck },
    { name := "P1", deck := testGreenDeck },
    { name := "P2", deck := testRedDeck, commanders := #[cmdDef] },
    { name := "P3", deck := testGreenDeck }
  ]
  format := .constructed
  seed := 51
  startingPlayer := some 0
}

private def gCmd0 : Game :=
  match Start.start cmdCfg with
  | .ok g => (keepOpeningHands g 20).advanceStep
  | .error e => panic! e

private def cmdInitObj := (gCmd0.objects.filter (fun o => o.name == cmdDef.name))[0]!

private def _h49 := gCmd0.move cmdInitObj.id .battlefield (some p2) (cause := some testCause)
private def gCmdBf0 := _h49.1
private def cmdBfId := _h49.2

-- `p0` owns `hostBear` whose `defaultController` is `p3` (who concedes first), and `cmdBfId` steals `hostBear` for `p2`;
-- `p2` also has a token `tokEq` attached to `hostBear` controlled by `p2`:
private def gCmdBf1 := addPermanent gCmdBf0 bear p0 p3

private def depHostId := (gCmdBf1.permanentsOf p3)[0]!.id

private def gCmdBf2 :=
  mustApply
    (gCmdBf1.createEffect
      (.layered (.objects #[depHostId]) (.control p2) (.whileSourceOnBattlefield cmdBfId))
      (cause := some testCause))
    p3 .concede

private def _h53 := gCmdBf2.createOneToken p2 equipDef (cause := some testCause)
private def gCmdBf3 := _h53.1
private def tokEq := _h53.2

private def gCmdBf4 := gCmdBf3.attachSourceTo (gCmdBf3.object! tokEq.id) (gCmdBf3.object! depHostId) (cause := some testCause)

-- `beginTurn` simultaneous direct + command-emblem `.copy` collapse (Phase 54):
-- `copyTargetId` has older `.copy copy1Def` tied to `.command` emblem `embBT` (`.untilNextTurnOf p0`)
-- and newer `.copy copy2Def` (`.untilNextTurnOf p0`). Both expire simultaneously in `beginTurn`,
-- collapsing into a single `"{bear.name} is no longer a copy of {copy2Def.name}"` log without
-- mentioning the intermediate `copy1Def.name`:
private def embBTDef : CardDef := { name := "P51i2 TurnEmb", types := #[.enchantment] }

-- Co-departing permanents via direct `Expiry.coDepartingIds` in `Movement.move`
-- and `Attachments.ceaseToExist` (phased-in CR 800.4c exile vs phased-out CR 702.26b preservation),
-- plus phased-out battlefield-seed CR 800.4c exile in `playerLeavesGameCore` (`includePhasedOut := true`):
private def anchorMoveDef : CardDef := { name := "P51i2 MoveAnchor", types := #[.artifact] }

private def gPhSkip0 :=
  insertObject (addPermanent (addPermanent g4 bear p0 p3) anchorMoveDef p2 p2) embBTDef p2 .command (some p2)

private def phDepId := (gPhSkip0.permanentsOf p3)[0]!.id

private def moveAnchorId := (gPhSkip0.permanentsOf p2)[0]!.id

#guard
  -- 2a(i). `Turns.expirePlayFromExileEffect` / `emitExpiredPlayFromExileLogs` post-simultaneous-expiry
  --        `mayCastExiledBySource` across simultaneous `.control` & `.playFromExile` EOT expiry:
  let nullSummonerDef : CardDef := {
    creature "P51i2 NullSummoner" ManaCost.empty #[.wizard] 2 3 with
    staticAbilities := #[.castExiledWithSevenInGraveyard]
  }
  let exBoltDef : CardDef := {
    name := "P51i2 ExBolt"
    manaCost := ManaCost.ofGeneric 1
    types := #[.instant]
    spellAbility := some { effect := Effect.gainLife 2 }
  }
  let mkSimulCtrlExileGame (p1AlsoSeven : Bool) (loseAbilInstead : Bool := false)
      (untilNextTurnP1 : Bool := false) : Game × ObjectId := Id.run do
    let mut g := addPermanent g4 nullSummonerDef p1 p1
    for _ in [0:7] do
      g := insertObject g bear p0 (.graveyard p0)
    if p1AlsoSeven then
      for _ in [0:7] do
        g := insertObject g bear p1 (.graveyard p1)
    let summId := (g.permanentsOf p1)[0]!.id
    g := insertObject g exBoltDef p0 (.hand p0)
    let (gM, exId) := g.move (g.player p0).hand.back! .exile none (cause := some testCause)
    g := gM.changeObject exId (.exiledBy (some summId))
    let dur : EffectDuration := if untilNextTurnP1 then .untilNextTurnOf p1 else .untilEndOfTurn
    g :=
      if loseAbilInstead then
        g.createEffect (.layered (.objects #[summId]) (.abilities {} .all) dur)
          (cause := some testCause)
      else
        g.createEffect (.layered (.objects #[summId]) (.control p0) dur)
          (cause := some testCause)
    g :=
      g.createEffect
        (.permission (some p2) (.playFromExile exId { player := p2 }) dur)
        (cause := some testCause)
    return (g, exId)
  let (gSimulLost0, exSimulLostId) := mkSimulCtrlExileGame false
  let preSimulLostLog := gSimulLost0.log.size
  let gSimulLostAfter := gSimulLost0.clearEOT
  let simulLostLogs := gSimulLostAfter.log.extract preSimulLostLog gSimulLostAfter.log.size
  let (gSimulNextLost0, exSimulNextLostId) := mkSimulCtrlExileGame false (untilNextTurnP1 := true)
  let preSimulNextLostLog := gSimulNextLost0.log.size
  let gSimulNextLostAfter := gSimulNextLost0.startNextTurnAndBegin
  let simulNextLostLogs := gSimulNextLostAfter.log.extract preSimulNextLostLog gSimulNextLostAfter.log.size
  let (gSimulRegainAbil0, _) := mkSimulCtrlExileGame true (loseAbilInstead := true)
  let preSimulRegainLog := gSimulRegainAbil0.log.size
  let gSimulRegainAfter := gSimulRegainAbil0.clearEOT
  let simulRegainLogs := gSimulRegainAfter.log.extract preSimulRegainLog gSimulRegainAfter.log.size
  let gBothEot :=
    (gStackCopy0.createEffect (.layered (.objects #[copyTargetId]) (.copy copy1Def) .untilEndOfTurn)
      (cause := some testCause)).createEffect
      (.layered (.objects #[copyTargetId]) (.copy copy2Def) .untilEndOfTurn)
      (cause := some testCause)
  let preBothEotLog := gBothEot.log.size
  let gBothEotCleared := gBothEot.clearEOT
  let bothEotLogs := gBothEotCleared.log.extract preBothEotLog gBothEotCleared.log.size
  mustHold "2a.expiryCopyAndCoDeparting" (mustHold "2a_simultaneousCtrlAndPlayFromExileLogs"
      ((gSimulLostAfter.findObject? exSimulLostId).isSome &&
       (simulLostLogs.filter (· == s!"{exBoltDef.name} can no longer be played from exile")).size == 1) &&
  mustHold "2.replay" (replayOk #[gSimulLostAfter]) &&
  mustHold "2a.expiryCopyAndCoDeparting" ((gSimulNextLostAfter.findObject? exSimulNextLostId).isSome) &&
  mustHold "2a.expiryCopyAndCoDeparting" ((simulNextLostLogs.filter (· == s!"{exBoltDef.name} can no longer be played from exile")).size == 1) &&
  mustHold "2.replay" (replayOk #[gSimulNextLostAfter]) &&
  mustHold "2a.expiryCopyAndCoDeparting" (!simulRegainLogs.any (· == s!"{exBoltDef.name} can no longer be played from exile"))) &&
  mustHold "2.replay" (replayOk #[gSimulRegainAfter]) &&
  mustHold "2a.expiryCopyAndCoDeparting" (mustHold "2a_stackedCopyRestoreSingleLog"
      ((bothEotLogs.filter (· == s!"{bear.name} is no longer a copy of {copy2Def.name}")).size == 1) &&
  mustHold "2a.expiryCopyAndCoDeparting" (!bothEotLogs.any (·.contains copy1Def.name)) &&
  mustHold "2.replay" (replayOk #[gBothEotCleared]))

#guard
  let gBothStepEnd :=
    (gStackCopy0.createEffect (.layered (.objects #[copyTargetId]) (.copy copy1Def) (.untilEndOfStepOrPhase (.step .upkeep)))
      (cause := some testCause)).createEffect
      (.layered (.objects #[copyTargetId]) (.copy copy2Def) (.untilEndOfStepOrPhase (.step .upkeep)))
      (cause := some testCause)
  let preBothStepLog := gBothStepEnd.log.size
  let gBothStepCleared := gBothStepEnd.expireAtStepEnd .upkeep
  let bothStepLogs := gBothStepCleared.log.extract preBothStepLog gBothStepCleared.log.size
  let gBaseIndefTopEot :=
    (gStackCopy0.createEffect (.layered (.objects #[copyTargetId]) (.copy copy1Def) .indefinite)
      (cause := some testCause)).createEffect
      (.layered (.objects #[copyTargetId]) (.copy copy2Def) .untilEndOfTurn)
      (cause := some testCause)
  let preTopOnlyLog := gBaseIndefTopEot.log.size
  let gTopOnlyCleared := gBaseIndefTopEot.clearEOT
  let topOnlyLogs := gTopOnlyCleared.log.extract preTopOnlyLog gTopOnlyCleared.log.size
  let gOlderEotSurvivingTop :=
    (gStackCopy0.createEffect (.layered (.objects #[copyTargetId]) (.copy copy1Def) .untilEndOfTurn)
      (cause := some testCause)).createEffect
      (.layered (.objects #[copyTargetId]) (.copy copy2Def) .indefinite)
      (cause := some testCause)
  let preSurvivingTopLog := gOlderEotSurvivingTop.log.size
  let gSurvivingTopCleared := gOlderEotSurvivingTop.clearEOT
  let survivingTopLogs := gSurvivingTopCleared.log.extract preSurvivingTopLog gSurvivingTopCleared.log.size
  let gRestoreWhere0 :=
    (gStackCopy0.createEffect (.layered (.objects #[copyTargetId]) (.copy copy1Def) (.untilNextTurnOf p1))
      (cause := some testCause)).createEffect
      (.layered (.objects #[copyTargetId]) (.copy copy2Def) (.untilNextTurnOf p1))
      (cause := some testCause)
  let preRwLog := gRestoreWhere0.log.size
  let gRestoreWhereDone := gRestoreWhere0.restoreCopiesUntilNextTurn p1
  let rwLogs := gRestoreWhereDone.log.extract preRwLog gRestoreWhereDone.log.size
  let gBtCopy0 := insertObject gStackCopy0 embBTDef p1 .command (some p1)
  let embBTId := (gBtCopy0.objects.filter (·.zone == .command)).back!.id
  let gBtCopy1 :=
    (((gBtCopy0.createEffect (.gameRule (.commandEmblem embBTId) (.untilNextTurnOf p0))
        (cause := some testCause)).createEffect
      (.layered (.objects #[copyTargetId]) (.copy copy1Def) (.whileInZone embBTId .command))
      (cause := some testCause)).createEffect
      (.layered (.objects #[copyTargetId]) (.copy copy2Def) (.untilNextTurnOf p0))
      (cause := some testCause))
  let preBtCopyLog := gBtCopy1.log.size
  let gBtCopyDone := gBtCopy1.beginTurn
  let btCopyLogs := gBtCopyDone.log.extract preBtCopyLog gBtCopyDone.log.size
  mustHold "2a.expiryCopyAndCoDeparting" ((bothStepLogs.filter (· == s!"{bear.name} is no longer a copy of {copy2Def.name}")).size == 1) &&
  mustHold "2a.expiryCopyAndCoDeparting" (!bothStepLogs.any (·.contains copy1Def.name)) &&
  mustHold "2.replay" (replayOk #[gBothStepCleared]) &&
  mustHold "2a.expiryCopyAndCoDeparting" ((topOnlyLogs.filter (· == s!"{copy1Def.name} is no longer a copy of {copy2Def.name}")).size == 1) &&
  mustHold "2.replay" (replayOk #[gTopOnlyCleared]) &&
  mustHold "2a.expiryCopyAndCoDeparting" (!survivingTopLogs.any (·.contains "is no longer a copy of")) &&
  mustHold "2.replay" (replayOk #[gSurvivingTopCleared]) &&
  mustHold "2a.expiryCopyAndCoDeparting" ((rwLogs.filter (· == s!"{bear.name} is no longer a copy of {copy2Def.name}")).size == 1) &&
  mustHold "2a.expiryCopyAndCoDeparting" (!rwLogs.any (·.contains copy1Def.name)) &&
  mustHold "2.replay" (replayOk #[gRestoreWhereDone]) &&
  mustHold "2a.expiryCopyAndCoDeparting" ((btCopyLogs.filter (· == s!"{bear.name} is no longer a copy of {copy2Def.name}")).size == 1) &&
  mustHold "2a.expiryCopyAndCoDeparting" (!btCopyLogs.any (·.contains copy1Def.name)) &&
  mustHold "2.replay" (replayOk #[gBtCopyDone])

#guard
  let coDepsForP2 := gCmdBf4.coDepartingIds #[] (departingPlayer? := some p2)
  let ceaseEmbId := (gPhSkip0.objects.filter (·.zone == .command)).back!.id
  let gLiveMoveSetup :=
    mustApply
      ((gPhSkip0.createEffect
          (.layered (.objects #[phDepId]) (.control p2) (.whileSourceOnBattlefield moveAnchorId))
          (cause := some testCause)).createEffect
        (.layered (.objects #[phDepId]) (.copy copy1Def) (.whileSourceOnBattlefield moveAnchorId))
        (cause := some testCause))
      p3 .concede
  let preLiveMoveLog := gLiveMoveSetup.log.size
  let (gLiveAfterMove, _) := gLiveMoveSetup.move moveAnchorId .exile none (cause := some testCause)
  let liveMoveLogs := gLiveAfterMove.log.extract preLiveMoveLog gLiveAfterMove.log.size
  let gLiveCeaseSetup :=
    mustApply
      (((gPhSkip0.createEffect (.gameRule (.commandEmblem ceaseEmbId) .indefinite)
          (cause := some testCause)).createEffect
          (.layered (.objects #[phDepId]) (.control p2) (.whileInZone ceaseEmbId .command))
          (cause := some testCause)).createEffect
        (.layered (.objects #[phDepId]) (.copy copy1Def) (.whileInZone ceaseEmbId .command))
        (cause := some testCause))
      p3 .concede
  let preLiveCeaseLog := gLiveCeaseSetup.log.size
  let gLiveAfterCease := gLiveCeaseSetup.ceaseToExist ceaseEmbId (cause := some testCause)
  let liveCeaseLogs := gLiveAfterCease.log.extract preLiveCeaseLog gLiveAfterCease.log.size
  let gPhMoveSetup := gLiveMoveSetup.phaseOut (gLiveMoveSetup.object! phDepId) (cause := some testCause)
  let prePhMoveLog := gPhMoveSetup.log.size
  let (gPhAfterMove, _) := gPhMoveSetup.move moveAnchorId .exile none (cause := some testCause)
  let phMoveLogs := gPhAfterMove.log.extract prePhMoveLog gPhAfterMove.log.size
  mustHold "2a.expiryCopyAndCoDeparting" (mustHold "2a_commanderCoDepartingIdsAndLogSuppression"
      (coDepsForP2.contains cmdBfId &&
       coDepsForP2.contains depHostId &&
       coDepsForP2.contains tokEq.id &&
       (gLiveMoveSetup.coDepartingIds #[moveAnchorId]).contains phDepId &&
       (gLiveCeaseSetup.coDepartingIds #[ceaseEmbId]).contains phDepId &&
       (gLiveAfterMove.followMovedToZone? phDepId (· == .exile)).isSome &&
       (gLiveAfterCease.followMovedToZone? phDepId (· == .exile)).isSome &&
       !liveMoveLogs.any (·.contains "is no longer a copy of") &&
       !liveCeaseLogs.any (·.contains "is no longer a copy of") &&
       !liveCeaseLogs.any (·.contains "returns to") &&
       !(gPhMoveSetup.coDepartingIds #[moveAnchorId]).contains phDepId &&
       (gPhAfterMove.object! phDepId).status.phasedOut &&
       phMoveLogs.any (· == s!"{bear.name} is no longer a copy of {copy1Def.name}"))) &&
  mustHold "2.replay" (replayOk #[gLiveAfterMove]) &&
  mustHold "2.replay" (replayOk #[gLiveAfterCease]) &&
  mustHold "2.replay" (replayOk #[gPhAfterMove])

#guard
  let preP2LeaveLog := gCmdBf4.log.size
  let gCmdAfterP2Leave := mustApply gCmdBf4 p2 .concede
  let p2LeaveLogs := gCmdAfterP2Leave.log.extract preP2LeaveLog gCmdAfterP2Leave.log.size
  -- Battlefield seed in `cmdInitSeeds` with `includePhasedOut := true` (`playerLeavesGameCore` ->
  -- `endControlEffectsSimultaneously`): `p2` owns `moveAnchorId`, which grants living `p1` control +
  -- `copy1Def` on phased-out `phDepId` (`fallback = departed p3 != p2`):
  let gPhLeaveSetup :=
    let gC :=
      mustApply
        ((gPhSkip0.createEffect
            (.layered (.objects #[phDepId]) (.control p1) (.whileSourceOnBattlefield moveAnchorId))
            (cause := some testCause)).createEffect
          (.layered (.objects #[phDepId]) (.copy copy1Def) (.whileSourceOnBattlefield moveAnchorId))
          (cause := some testCause))
        p3 .concede
    gC.phaseOut (gC.object! phDepId) (cause := some testCause)
  let prePhLeaveLog := gPhLeaveSetup.log.size
  let gPhAfterP2Leave := mustApply gPhLeaveSetup p2 .concede
  let phLeaveLogs := gPhAfterP2Leave.log.extract prePhLeaveLog gPhAfterP2Leave.log.size
  mustHold "2a.expiryCopyAndCoDeparting" ((gPhLeaveSetup.coDepartingIds #[moveAnchorId] (departingPlayer? := some p2) (includePhasedOut := true)).contains phDepId) &&
  mustHold "2a.expiryCopyAndCoDeparting" ((gPhAfterP2Leave.followMovedToZone? phDepId (· == .exile)).isSome) &&
  mustHold "2a.expiryCopyAndCoDeparting" (!phLeaveLogs.any (·.contains "is no longer a copy of")) &&
  mustHold "2.replay" (replayOk #[gPhAfterP2Leave]) &&
  mustHold "2a.expiryCopyAndCoDeparting" ((gCmdAfterP2Leave.followMovedToZone? depHostId (· == .exile)).isSome) &&
  mustHold "2a.expiryCopyAndCoDeparting" ((gCmdAfterP2Leave.findObject? tokEq.id).isNone) &&
  mustHold "2a.expiryCopyAndCoDeparting" (!p2LeaveLogs.any (·.contains "becomes unattached")) &&
  mustHold "2a.expiryCopyAndCoDeparting" (!p2LeaveLogs.any (·.contains "Control of")) &&
  mustHold "2.replay" (replayOk #[gCmdBf4]) &&
  mustHold "2.replay" (replayOk #[gCmdAfterP2Leave])

#guard
  -- 2b. 2HG `isSharedTurnFirstSeat` + `includeTeammates := true` `Phasing.phaseInControlled` parity
  --     in `Turns.stepTurnMachine` `.beginStepBody .untap` and `.beginTurnAfterStartExpiry`:
  let cfg2hg : StartConfig := {
    seats := #[
      { name := "A0", deck := testRedDeck, teammate := some ⟨1⟩ },
      { name := "A1", deck := testGreenDeck, teammate := some ⟨0⟩ },
      { name := "B0", deck := testRedDeck, teammate := some ⟨3⟩ },
      { name := "B1", deck := testGreenDeck, teammate := some ⟨2⟩ }
    ]
    format := .constructed
    seed := 512
    startingPlayer := some 0
  }
  let g2hg0 : Game :=
    match Start.start cfg2hg with
    | .ok g => (keepOpeningHands g 20).advanceStep
    | .error e => panic! e
  let g2hg1 := addPermanent (addPermanent g2hg0 bear ⟨2⟩ ⟨2⟩) hero ⟨3⟩ ⟨3⟩
  let b0PermId := (g2hg1.permanentsOf ⟨2⟩)[0]!.id
  let b1PermId := (g2hg1.permanentsOf ⟨3⟩)[0]!.id
  let g2hgPhased :=
    (g2hg1.phaseOut (g2hg1.object! b0PermId) (cause := some testCause)).phaseOut
      (g2hg1.object! b1PermId) (cause := some testCause)
  -- Advance across Team A (`⟨0⟩ -> ⟨1⟩ -> ⟨2⟩`): when Team B's shared turn begins on `⟨2⟩`,
  -- BOTH `b0PermId` (`⟨2⟩`) and `b1PermId` (`⟨3⟩`) phase in together!
  let gTeamBBegan := (g2hgPhased.startNextTurnAndBegin).startNextTurnAndBegin
  -- Now phase out `b0PermId` during `⟨2⟩`'s half of Team B's shared turn, and advance to `⟨3⟩`:
  -- `⟨3⟩` is NOT `isSharedTurnFirstSeat`, so `b0PermId` must STAY phased out on `⟨3⟩`'s half!
  let gTeamBHalfPhased := gTeamBBegan.phaseOut (gTeamBBegan.object! b0PermId) (cause := some testCause)
  let gTeamBSecondSeat := gTeamBHalfPhased.startNextTurnAndBegin
  let item2bOk :=
    mustHold "2b_2hgSharedTurnPhaseInControlledParity"
      (gTeamBBegan.activePlayer == ⟨2⟩ &&
       !(gTeamBBegan.object! b0PermId).status.phasedOut &&
       !(gTeamBBegan.object! b1PermId).status.phasedOut &&
       gTeamBSecondSeat.activePlayer == ⟨3⟩ &&
       (gTeamBSecondSeat.object! b0PermId).status.phasedOut)
  mustHold "2b.twoHeadedGiantPhasing" item2bOk &&
  mustHold "2.replay" (replayOk #[gTeamBBegan]) &&
  mustHold "2.replay" (replayOk #[gTeamBSecondSeat])

end Part17G2

end Phase51Item2EventAlignment

section Phase51Item3EventAlignment

namespace Part17G3

private def p0 : PlayerId := ⟨0⟩

private def p2 : PlayerId := ⟨2⟩

private def g3 := miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })

#guard
  let p1 : PlayerId := ⟨1⟩
  -- 3a(i). `GameObject.isLkiSnapshot` isolation in `damageSourceObjectFromLki` & `makeEventObjFromSnapshot`:
  --        No counter double-counting (`+1/+1` counters) and no post-departure anthem/ability-strip leakage!
  let anthemDef : CardDef := {
    name := "P51i3 WarBanner"
    types := #[.artifact]
    staticAbilities := #[.creaturesYouControlGet 1 1]
  }
  let gLki0 := addPermanent (addPermanent g3 anthemDef p0 p0) bear p0 p0
  let lkiBearId := (gLki0.permanentsOf p0).find? (·.name == bear.name) |>.get!.id
  let gLki1 :=
    (((gLki0.addCounters (gLki0.object! lkiBearId) .plusOnePlusOne 2 (byPlayer := some p0)
        (cause := some testCause)).createEffect
      (.layered (.objects #[lkiBearId]) (.abilities { keywords := #[Keyword.lifelink] } .none) .untilEndOfTurn)
      (cause := some testCause)).createEffect
      (.layered (.objects #[lkiBearId]) (.types .add #[] #[.goblin] #[]) .untilEndOfTurn)
      (cause := some testCause))
  let liveBearObj := gLki1.object! lkiBearId
  let livePtBefore := (gLki1.power liveBearObj, gLki1.toughness liveBearObj) -- 2 + 2 (+1/+1) + 1 (anthem) = (5, 5)
  let bearSnap := gLki1.snapshot liveBearObj
  let (gLkiExiled0, _) := gLki1.move lkiBearId .exile none (cause := some testCause)
  -- Add a second post-departure anthem (`+1/+1`) and expire EOT effects (`clearEOT`):
  let gLkiPost := (addPermanent gLkiExiled0 anthemDef p0 p0).clearEOT
  let lkiReconstructed := Game.damageSourceObjectFromLki bearSnap
  -- 3a(ii). `.phasedOut` in `Event.lastKnownBefore?`, `Damage`, `ResolutionEffects.abilitySourceFor`,
  --         and intra-batch `Core.matchTriggers` (`.sagaChapter`, `.nthPlanCounter`, `.damage`):
  let gPhLki := gLki1.phaseOut (gLki1.object! lkiBearId) (cause := some testCause)
  let phLastKnown? := GameEvent.lastKnownBefore? gPhLki.events lkiBearId
  let phLastPower? := gPhLki.lastKnownPowerOf? lkiBearId
  let phDmgSrc? := gPhLki.damageSourceById? lkiBearId
  let phAbSrc := gPhLki.abilitySourceFor p0 (some lkiBearId)
  -- Dealing 3 damage from phased-out `lkiBearId` uses its pre-phase-out LKI (`lifelink == true`), gaining 3 life!
  let gPhDealt := gPhLki.dealDamageToPlayer p1 3 (source := phDmgSrc?) (cause := some testCause)
  -- Intra-batch `.sagaChapter` & `.nthPlanCounter` when the permanent phases out later in the SAME batch:
  let sagaPermDef : CardDef :=
    fromOracle [
      "P51i3 LoreSaga",
      "{1}{G}",
      "Enchantment — Saga",
      "I — You gain 1 life.",
      "II — You gain 2 life."
    ]
  let planPermDef : CardDef := {
    name := "P51i3 MasterPlan"
    types := #[.enchantment]
    triggeredAbilities := #[TriggeredAbility.mkTrigger (.putCountersOnSelf .plan) (Effect.gainLife 2) (word := .when) (grouping := .counterThreshold .plan #[1])]
  }
  let gSagaPlan0 :=
    addPermanent (addPermanent g3 sagaPermDef p0 p0) planPermDef p0 p0
  let sagaId := (gSagaPlan0.permanentsOf p0).find? (·.name == sagaPermDef.name) |>.get!.id
  let planId := (gSagaPlan0.permanentsOf p0).find? (·.name == planPermDef.name) |>.get!.id
  -- `addPermanent` puts `sagaPermDef` directly onto `.battlefield` with 0 lore counters;
  -- put 1 `.lore` counter on `sagaId` and 1 `.plan` counter on `planId`, then phase BOTH out in the same batch!
  let gSagaPlanBatch :=
    gSagaPlan0.withBatch (some testCause) fun g =>
      let g := g.putCountersDeferredLog sagaId .lore 1 (some p0) (.playerPutsOn p0) (cause := some testCause)
      let g := g.putCountersDeferredLog planId .plan 1 (some p0) (.playerPutsOn p0) (cause := some testCause)
      let g := g.phaseOut (g.object! sagaId) (cause := some testCause)
      g.phaseOut (g.object! planId) (cause := some testCause)
  let item3aOk :=
    mustHold "3a_isLkiSnapshotNoDoubleCountOrPostDepartureLeak"
      (livePtBefore == (5, 5) &&
       lkiReconstructed.isLkiSnapshot &&
       (gLkiPost.power lkiReconstructed, gLkiPost.toughness lkiReconstructed) == (5, 5) &&
       KeywordAbility.hasLifelink (gLkiPost.currentKeywords lkiReconstructed) &&
       gLkiPost.hasSubtype lkiReconstructed .goblin &&
       gLkiPost.controllerOf lkiReconstructed == some p0) &&
    mustHold "3a_phasedOutLastKnownBeforeAndDamageLki"
      (phLastKnown?.any (fun s => s.power == some 5 && KeywordAbility.hasLifelink s.keywords) &&
       phLastPower? == some 5 &&
       phDmgSrc?.any (fun o =>
         o.isLkiSnapshot &&
         (gPhLki.power o, gPhLki.toughness o) == (5, 5) &&
         KeywordAbility.hasLifelink (gPhLki.currentKeywords o)) &&
       phAbSrc.isLkiSnapshot &&
       KeywordAbility.hasLifelink (gPhLki.currentKeywords phAbSrc) &&
       (gPhDealt.player p1).life == 17 &&
       (gPhDealt.player p0).life == 23) &&
    mustHold "3a_intraBatchSagaAndPlanPhasedOutLki"
      ((gSagaPlanBatch.object! sagaId).status.phasedOut &&
       (gSagaPlanBatch.object! planId).status.phasedOut &&
       gSagaPlanBatch.waitingTriggers.any (fun wt => wt.source.id == sagaId) &&
       gSagaPlanBatch.waitingTriggers.any (fun wt => wt.source.id == planId))
  mustHold "3a.isLkiSnapshotAndPhasedLki" item3aOk &&
  mustHold "3.replay" (replayOk #[gLki1]) &&
  mustHold "3.replay" (replayOk #[gLkiPost]) &&
  mustHold "3.replay" (replayOk #[gPhLki]) &&
  mustHold "3.replay" (replayOk #[gPhDealt]) &&
  mustHold "3.replay" (replayOk #[gSagaPlanBatch])

#guard
  -- 3b(i). `.equippedBecomesTapped` CR 702.26b suppression & intra-batch `preFallbackEqs` vs `detachedBeforeTap`:
  let tapBowDef : CardDef :=
    fromOracle [
      "P51i3 TapBow",
      "{R}",
      "Artifact — Equipment",
      "Whenever equipped creature becomes tapped, it deals 1 damage to each opponent.",
      "Equip {1}"
    ]
  let gEq0 := addPermanent (addPermanent g3 bear p0 p0) tapBowDef p0 p0
  let eqHostId := (gEq0.permanentsOf p0).find? (·.name == bear.name) |>.get!.id
  let eqBowId := (gEq0.permanentsOf p0).find? (·.name == tapBowDef.name) |>.get!.id
  let gEqAttached := gEq0.attachSourceTo (gEq0.object! eqBowId) (gEq0.object! eqHostId) (cause := some testCause)
  -- Directly phase out ONLY `eqBowId` (`eqHostId` stays phased in), then tap `eqHostId`: NO trigger!
  let gEqPhased := gEqAttached.phaseOut (gEqAttached.object! eqBowId) (cause := some testCause)
  let gHostTappedWhileEqPhased := setTapped gEqPhased eqHostId true
  -- Conversely, when `eqBowId` is phased in at tap time and exiled AFTER the tap in the SAME batch, it DOES trigger!
  let gHostTappedThenEqExiled :=
    gEqAttached.withBatch (some testCause) fun g =>
      let g := setTapped g eqHostId true
      (g.move eqBowId .exile none (cause := some testCause)).1
  -- And if `eqBowId` is exiled BEFORE `eqHostId` is tapped in the SAME batch (`detachedBeforeTap`), it does NOT trigger!
  let gEqExiledThenHostTapped :=
    gEqAttached.withBatch (some testCause) fun g =>
      let g := (g.move eqBowId .exile none (cause := some testCause)).1
      setTapped g eqHostId true
  -- 3b(ii). CR 702.26b `!phasedOut` + `fromZone != .battlefield` across `Event` predicates,
  --         `Core.eventSuppressedByKarn`, and `Movement` `.wouldDie` replacement suppression:
  let karnDef : CardDef := {
    name := "P51i3 KarnGuard"
    types := #[.planeswalker]
    loyalty := some 5
    staticAbilities := #[.enteringArtifactsCreaturesDontTrigger]
  }
  let gKarn := addPermanent g3 karnDef p0 p0
  let dummyId : ObjectId := ⟨777777⟩
  let phasedGobArtSnap : EventObject := {
    id := some dummyId
    name := "P51i3 PhasedGobCog"
    owner := p0
    controller := some p0
    zone := .battlefield
    phasedOut := true
    attacking := true
    types := #[.artifact, .creature]
    subtypes := #[.goblin]
    power := some 2
    toughness := some 2
  }
  let liveGobArtSnap : EventObject := { phasedGobArtSnap with phasedOut := false }
  let phasedDeathEv := GameEvent.moved 1 phasedGobArtSnap .battlefield (.graveyard p0) (cause := testCause)
  let phasedEtbEv := GameEvent.moved 1 phasedGobArtSnap .stack .battlefield (cause := testCause)
  let sameZoneMoveEv := GameEvent.moved 1 liveGobArtSnap .battlefield .battlefield (cause := testCause)
  let realEtbEv := GameEvent.moved 1 liveGobArtSnap .stack .battlefield (cause := testCause)
  let phasedCreatedEv := GameEvent.created 1 p0 { phasedGobArtSnap with token := true } (cause := testCause)
  let phasedCtrEv := GameEvent.counters 1 (some p0) phasedGobArtSnap .plusOnePlusOne 1 (cause := testCause)
  let phasedTapEv := GameEvent.tapped 1 phasedGobArtSnap (cause := testCause)
  let gWithPhasedDeath := (quiet g3).record phasedDeathEv
  -- Moving a phased-out creature with `.exileIfDiesUntilEot` to graveyard does NOT apply `.wouldDie` exile replacement:
  let gDie0 := addPermanent g3 bear p0 p0
  let dieBearId := (gDie0.permanentsOf p0)[0]!.id
  let gDiePhased :=
    (gDie0.createEffect (.exileIfDiesUntilEot dieBearId) (cause := some testCause)).phaseOut
      (gDie0.object! dieBearId) (cause := some testCause)
  let (gDieMoved, dieNewId) := gDiePhased.move dieBearId (.graveyard p0) none (cause := some testCause)
  let item3bOk :=
    mustHold "3b_equippedBecomesTappedPhasedAndIntraBatch"
      (gHostTappedWhileEqPhased.waitingTriggers.isEmpty &&
       gHostTappedThenEqExiled.waitingTriggers.size == 1 &&
       gEqExiledThenHostTapped.waitingTriggers.isEmpty) &&
    mustHold "3b_eventPredicatesAndKarnAndWouldDie"
      (!phasedDeathEv.isCreatureToGraveyard &&
       GameEvent.creatureDeaths #[phasedDeathEv] 1 == 0 &&
       gWithPhasedDeath.loggedCreatureDeaths == 0 &&
       !phasedDeathEv.isPermanentToGraveyard &&
       (GameEvent.creaturesToGraveyard #[phasedDeathEv] 1).isEmpty &&
       (GameEvent.lastDiedAttacker #[phasedDeathEv]).isNone &&
       !phasedEtbEv.enteredBattlefield &&
       !sameZoneMoveEv.enteredBattlefield &&
       !GameEvent.artifactEntered #[phasedEtbEv, phasedCreatedEv, sameZoneMoveEv] 1 p0 &&
       !GameEvent.subtypeEntered #[phasedEtbEv, phasedCreatedEv, sameZoneMoveEv] 1 p0 .goblin &&
       !GameEvent.objectEntered #[phasedEtbEv, sameZoneMoveEv] 1 dummyId &&
       !phasedCreatedEv.watches .wouldCreateToken &&
       !phasedCtrEv.watches .wouldPutCounter &&
       (GameEvent.lastBecameTapped #[phasedTapEv]).isNone &&
       !gKarn.eventSuppressedByKarn phasedEtbEv &&
       !gKarn.eventSuppressedByKarn phasedCreatedEv &&
       !gKarn.eventSuppressedByKarn sameZoneMoveEv &&
       gKarn.eventSuppressedByKarn realEtbEv &&
       (gDieMoved.object! dieNewId).zone == Zone.graveyard p0)
  mustHold "3b.phasedSuppressionPredicatesAndKarn" item3bOk &&
  mustHold "3.replay" (replayOk #[gHostTappedWhileEqPhased]) &&
  mustHold "3.replay" (replayOk #[gHostTappedThenEqExiled]) &&
  mustHold "3.replay" (replayOk #[gEqExiledThenHostTapped]) &&
  mustHold "3.replay" (replayOk #[gKarn]) &&
  mustHold "3.replay" (replayOk #[gDieMoved])

end Part17G3

end Phase51Item3EventAlignment

section Phase51Item4EventAlignment

private def isCastDirect51 (a : Action) (id : ObjectId) : Bool :=
  match a with
  | .cast cid => cid == id
  | _ => false

private def isDeclineDirect51 (a : Action) : Bool :=
  match a with
  | .decline => true
  | _ => false

private def isOptCast51 (a? : Option Action) (id : ObjectId) : Bool :=
  match a? with
  | some (.cast cid) => cid == id
  | _ => false

private def isOptDecline51 (a? : Option Action) : Bool :=
  match a? with
  | some .decline => true
  | _ => false

private def isOptAnnounceKickerTrue51 (a? : Option Action) : Bool :=
  match a? with
  | some (.announceAlternativeCast true) => true
  | _ => false

namespace Part17G4

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def gBase := emptyHand (miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })) p0

private def lookedSorcDef : CardDef := {
  name := "P51i4 LookedSorc"
  manaCost := ManaCost.ofGeneric 2
  types := #[.sorcery]
  spellAbility := some { effect := Effect.gainLife 2 }
}

#guard
  -- 4a(i). Layer-6 `flash` in `Decisions.castAsPartOfResolution` (`ignoreTiming := false`):
  let gResFlash0 := (insertObject gBase bear p1 .exile).change (.priority p1)
  let resExBearId := (gResFlash0.objects.filter (·.zone == .exile)).back!.id
  let resNoFlash : Game :=
    gResFlash0.castAsPartOfResolution p1 resExBearId (withoutManaCost := true) (ignoreTiming := false)
  let gResFlashGranted :=
    gResFlash0.createEffect
      (.layered (.objects #[resExBearId]) (.abilities { keywords := #[Keyword.flash] } .none) .untilEndOfTurn)
      (cause := some testCause)
  let resWithFlash : Game :=
    gResFlashGranted.castAsPartOfResolution p1 resExBearId (withoutManaCost := true) (ignoreTiming := false)
  -- 4a(ii). `ResolutionChoices.defaultChoiceAction` `.mayCastFromGraveyard`:
  --         (a) Zone precondition (`o.zone == .graveyard o.owner`) and type precondition (`isArtifact || isInstantOrSorcery`);
  --         (b) Impending fallback (`impending := some (4, {2})`, front `{6}`) on an artifact creature in graveyard!
  let zeroArtDef : CardDef := { name := "P51i4 ZeroRelic", manaCost := ManaCost.zero, types := #[.artifact] }
  let artOverlordDef : CardDef := {
    creature "P51i4 GearOverlord" (ManaCost.ofGeneric 6) #[.construct] 5 5 with
    types := #[.artifact, .creature]
    keywords := #[.impending 4 (CostSpec.ofGeneric 2)]
  }
  let gGy0 := insertObject gBase zeroArtDef p0 (.graveyard p0)
  let gyArtId := (gGy0.player p0).graveyard.back!
  let (gGyMovedToExile, movedExId) := gGy0.move gyArtId .exile none (cause := some testCause)
  -- Non-artifact, non-instant/sorcery card in graveyard (`bear`, cost `{0}` variant):
  let zeroBearDef : CardDef := creature "P51i4 ZeroBear" ManaCost.zero #[.bear] 2 2
  let gGyNonArt := insertObject gBase zeroBearDef p0 (.graveyard p0)
  let gyNonArtId := (gGyNonArt.player p0).graveyard.back!
  let gGyImp0 := insertObject gBase artOverlordDef p0 (.graveyard p0)
  let gyImpId := (gGyImp0.player p0).graveyard.back!
  let gGyImp1 := gGyImp0.addMana p0 .colorless 1
  let gGyImp2 := gGyImp0.addMana p0 .colorless 2
  let gyCastChoice51 (id : ObjectId) : ResolutionChoice :=
    .castDuringResolution {
      eligible := #[id]
      withoutPaying := false
      exileInstantSorceryInstead := true
      defaultTryCast := false
      agentTryCast := true
      filter := .fromGraveyardArtifactInstantOrSorcery
      prompt := "may cast an artifact, instant, or sorcery card from your graveyard, or decline"
    }
  mustHold "4a.flashFraGraveyardAndAgent" (mustHold "4a_castAsPartOfResolutionLayer6Flash"
      (resNoFlash.stack.isEmpty &&
       resWithFlash.stack.size == 1)) &&
  mustHold "4.replay" (replayOk #[resNoFlash]) &&
  mustHold "4.replay" (replayOk #[resWithFlash]) &&
  mustHold "4.replay" (replayOk #[gResFlashGranted]) &&
  mustHold "4a.flashFraGraveyardAndAgent" (mustHold "4a_mayCastFromGraveyardZoneTypeAndImpending"
      (isCastDirect51 (gGy0.defaultChoiceAction p0 (gyCastChoice51 gyArtId) (forAgent := true)) gyArtId &&
       isDeclineDirect51 (gGyMovedToExile.defaultChoiceAction p0 (gyCastChoice51 movedExId) (forAgent := true)) &&
       isDeclineDirect51 (gGyNonArt.defaultChoiceAction p0 (gyCastChoice51 gyNonArtId) (forAgent := true)) &&
       isDeclineDirect51 (gGyImp1.defaultChoiceAction p0 (gyCastChoice51 gyImpId) (forAgent := true)) &&
       isCastDirect51 (gGyImp2.defaultChoiceAction p0 (gyCastChoice51 gyImpId) (forAgent := true)) gyImpId)) &&
  mustHold "4.replay" (replayOk #[gGyMovedToExile]) &&
  mustHold "4.replay" (replayOk #[gGyNonArt]) &&
  mustHold "4.replay" (replayOk #[gGyImp2])

#guard
  -- 4a(iii). `Agent.choose`:
  --          (a) `.chooseKicker` Morph/Impending fallback when `prop.alternativeCost == true`
  --              (e.g. unpayable `payLifeEqualManaValue := true` alongside a clean `.playFromExile` permission):
  let morph5Def : CardDef := {
    creature "P51i4 ExMorph" (ManaCost.ofGeneric 5) #[.beast] 4 4 with
    keywords := #[.morph (CostSpec.ofGeneric 2)]
  }
  let gAltMorph0 := ((insertObject gBase morph5Def p0 .exile).loseLife p0 14 (cause := some testCause)).addMana p0 .colorless 3
  let altMorphExId := (gAltMorph0.objects.filter (·.zone == .exile)).back!.id
  -- `p0` starts at `6` life so `payLifeEqualManaValue := true` (`payLife == 5`) wins `playPermissionFor?` (`alternativeCost == true`),
  -- then loses `4` life (`2` life < `5`) before answering `.chooseKicker` while a clean `.playFromExile` permission allows `{3}` Morph:
  let gAltMorphPerms :=
    (gAltMorph0.createEffect
      (.permission (some p0) (.playFromExile altMorphExId { player := p0, payLifeEqualManaValue := true }) .untilEndOfTurn)
      (cause := some testCause)).createEffect
      (.permission (some p0) (.playFromExile altMorphExId { player := p0 }) .untilEndOfTurn)
      (cause := some testCause)
  let gAltMorphProposed :=
    (mustApply gAltMorphPerms p0 (.cast altMorphExId)).loseLife p0 4 (cause := some testCause)
  let agAltMorphChoice := Agent.choose gAltMorphProposed p0
  --          (b) `.mayCastFromLooked` checks spell taxes (`opponentsNoncreatureSpellsCostMore`) and mandatory additional costs:
  let taxPermDef : CardDef := {
    name := "P51i4 TaxStatue"
    types := #[.artifact]
    staticAbilities := #[.opponentsNoncreatureSpellsCostMore]
  }
  let sacLookedSorcDef : CardDef := {
    lookedSorcDef with
    name := "P51i4 LookedSacSorc"
    spellAbility := some { additionalCosts := #[AdditionalCostSpec.mandatory CostSpec.sacrificeCreature] }
  }
  let gLooked0 := addPermanent (insertObject gBase lookedSorcDef p0 (.library p0)) taxPermDef p1 p1
  let lookedCardId := (gLooked0.player p0).library.back!
  let gLookedUnpaid := gLooked0.change (.pending (.resolutionChoice p0 (.castDuringResolution (.looked p0 #[lookedCardId] (some 3)))))
  let gLookedPaid := (gLooked0.addMana p0 .colorless 1).change (.pending (.resolutionChoice p0 (.castDuringResolution (.looked p0 #[lookedCardId] (some 3)))))
  let gLookedSac0 := insertObject gBase sacLookedSorcDef p0 (.library p0)
  let lookedSacId := (gLookedSac0.player p0).library.back!
  let gLookedNoCreature := gLookedSac0.change (.pending (.resolutionChoice p0 (.castDuringResolution (.looked p0 #[lookedSacId] (some 3)))))
  let gLookedWithCreature := (addPermanent gLookedSac0 bear p0 p0).change (.pending (.resolutionChoice p0 (.castDuringResolution (.looked p0 #[lookedSacId] (some 3)))))
  mustHold "4a.flashFraGraveyardAndAgent" (mustHold "4a_agentChooseKickerAltCostAndMayCastFromLooked"
      (gAltMorphProposed.proposedSpell.any (·.alternativeCost) &&
       isOptAnnounceKickerTrue51 agAltMorphChoice &&
       isOptDecline51 (Agent.choose gLookedUnpaid p0) &&
       isOptCast51 (Agent.choose gLookedPaid p0) lookedCardId &&
       isOptDecline51 (Agent.choose gLookedNoCreature p0) &&
       isOptCast51 (Agent.choose gLookedWithCreature p0) lookedSacId)) &&
  mustHold "4.replay" (replayOk #[gAltMorphProposed]) &&
  mustHold "4.replay" (replayOk #[gLookedUnpaid]) &&
  mustHold "4.replay" (replayOk #[gLookedPaid]) &&
  mustHold "4.replay" (replayOk #[gLookedNoCreature]) &&
  mustHold "4.replay" (replayOk #[gLookedWithCreature])

#guard
  -- 4b. `Casting.tapPreservesPostManaCosts`: `teamworkCreatures`, `needsBehold`,
  --     `sneakAttacker`-excluded `sacrificeCreatureOrArtifactChoices`, tap-less `costPicksPayable`, and `zemoBoast`:
  let gTw0 := addPermanent (insertObject gBase lookedSorcDef p0 (.hand p0)) bear p0 p0
  let twBearId := (gTw0.permanentsOf p0)[0]!.id
  let gTwProp0 := mustApply gTw0 p0 (.cast (gTw0.player p0).hand.back!)
  let propTw := { gTwProp0.proposedSpell.get! with teamworkPaid := true, teamworkCreatures := #[twBearId] }
  let gTwTapped := setTapped gTwProp0 twBearId true
  let propBehold := { gTwProp0.proposedSpell.get! with needsBehold := some .dragon }
  let dragonDef : CardDef := creature "P51i4 Whelp" ManaCost.empty #[.dragon] 2 2
  let gWithDragon := addPermanent gTwProp0 dragonDef p0 p0
  let sacCreatureSpellDef : CardDef := {
    name := "P51i4 SneakSac"
    manaCost := ManaCost.ofGeneric 1
    types := #[.sorcery]
    spellAbility := some { effect := Effect.gainLife 2, additionalCosts := #[AdditionalCostSpec.mandatory CostSpec.sacrificeCreature] }
  }
  let gSnk0 := addPermanent (insertObject gBase sacCreatureSpellDef p0 (.hand p0)) bear p0 p0
  let snkAtkId := (gSnk0.permanentsOf p0)[0]!.id
  let gSnkProp0 := mustApply gSnk0 p0 (.cast (gSnk0.player p0).hand.back!)
  let propSneakSac := {
    gSnkProp0.proposedSpell.get! with
    needsSacrificeOther := true
    sneakAttacker := some snkAtkId
  }
  let gSnkExtra := addPermanent gSnkProp0 hero p0 p0
  let taplessSacRelicDef : CardDef := {
    name := "P51i4 SacAltar"
    types := #[.artifact]
    activatedAbilities := #[{
      cost := CostSpec.ofItems #[.mana (ManaCost.ofGeneric 1), .sacrifice (.exact 1) (.filter (.all #[.otherThan .this, .any #[.hasType .creature, .hasType .artifact]]))]
      effect := Effect.gainLife 1
    }]
  }
  let gAltar0 := addPermanent gBase taplessSacRelicDef p0 p0
  let altarId := (gAltar0.permanentsOf p0)[0]!.id
  let propAltar : ProposedSpell := {
    caster := p0
    cost := ManaCost.ofGeneric 1
    spellId := ⟨999991⟩
    original := gAltar0.object! altarId
    originalSnapshot := gAltar0.snapshot (gAltar0.object! altarId)
    kind := .activatedAbility
    sourceId := some altarId
    activation := some taplessSacRelicDef.activatedAbilities[0]!
    needsSacrificeOther := true
  }
  let gAltarWithBear := addPermanent gAltar0 bear p0 p0
  let item4bOk :=
    mustHold "4b_tapPreservesPostManaCostsAllPreconditions"
      (gTwProp0.tapPreservesPostManaCosts p0 propTw #[] &&
       !gTwProp0.tapPreservesPostManaCosts p0 propTw #[twBearId] &&
       !gTwTapped.tapPreservesPostManaCosts p0 propTw #[] &&
       !gTwProp0.tapPreservesPostManaCosts p0 propBehold #[] &&
       gWithDragon.tapPreservesPostManaCosts p0 propBehold #[] &&
       !gSnkProp0.tapPreservesPostManaCosts p0 propSneakSac #[] &&
       gSnkExtra.tapPreservesPostManaCosts p0 propSneakSac #[] &&
       !gAltar0.tapPreservesPostManaCosts p0 propAltar #[] &&
       gAltarWithBear.tapPreservesPostManaCosts p0 propAltar #[])
  mustHold "4b.tapPreservesPostManaCosts" item4bOk &&
  mustHold "4.replay" (replayOk #[gTwProp0]) &&
  mustHold "4.replay" (replayOk #[gTwTapped]) &&
  mustHold "4.replay" (replayOk #[gWithDragon]) &&
  mustHold "4.replay" (replayOk #[gSnkProp0]) &&
  mustHold "4.replay" (replayOk #[gSnkExtra]) &&
  mustHold "4.replay" (replayOk #[gAltar0]) &&
  mustHold "4.replay" (replayOk #[gAltarWithBear])

end Part17G4

end Phase51Item4EventAlignment

end Mtg.Engine.EventTests.Shard2

-- Merged from Part18.lean
namespace Mtg.Engine.EventTests.Shard3
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Game
open Mtg.Engine.Tests

section Phase52Item1EventAlignment

namespace Part18G1

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def p3 : PlayerId := ⟨3⟩

private def g4 :=
  (miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })).change
    (.addPlayer { id := p3, name := "Jace" })

private def legBearDef : CardDef := { bear with name := "P52i1 LegBear", supertypes := #[.legendary] }

private def zeroInstDef : CardDef := {
  name := "P52i1 ZeroInst"
  manaCost := ManaCost.zero
  types := #[.instant]
  spellAbility := some { effect := Effect.gainLife 1 }
}

private def tgtDiesDef : CardDef := {
  creature "P52i1 TgtGerm" ManaCost.empty #[.germ] 0 0 with
  triggeredAbilities := #[
    TriggeredAbility.mkTrigger .thisDies
      { targets := .player, body := Instruction.gainLifeFixed 1 (.target 0) }
  ]
}

-- `.cleanupAfterClearEot` opening `.chooseLegend` pauses on `.chooseLegend` before granting cleanup priority:
private def gCleanupLeg0 := addPermanent (addPermanent g4 legBearDef p0 p0) legBearDef p0 p0

-- `.postSbaCleanup true` when a waiting trigger requires targets (`.chooseTargets`) or ordering (`.chooseTriggerToStack`):
private def gCleanupTgt0 := addPermanent g4 tgtDiesDef p1 p1

private def _sharedTuple26 := gCleanupTgt0.checkSBACountedWithLeaves
private def gCleanupTgt1 := _sharedTuple26.1

private def isLegendPromptFor (g : Game) (who : PlayerId) : Bool :=
  match g.pending with
  | .chooseLegend q nm ids => q == who && nm == legBearDef.name && ids.size == 2
  | _ => false

#guard
  -- 1a(i). `Entering.receivePriority` `.chooseReplacement` control-owner guards (`!g.hasControlOwner`):
  --        (a) Already paused on `.chooseReplacement` with an existing control owner `.driver (.turnStep (.beginStepCont .declareAttackers))`:
  --            `receivePriority p2` does NOT insert a duplicate `.driver (.receivePriority p2 .full)`!
  let gRepSettling :=
    g4.changes #[
      .pushContinuationFrame {},
      .pushTask (.driver (.turnStep (.beginStepCont .declareAttackers))),
      .pending (.chooseReplacement p0 #[]) ]
  let gRepAfterRecvSettling := gRepSettling.receivePriority p2
  --        (b) Already paused on `.chooseReplacement` with `.driver .finishResolution` (not a control owner):
  --            `receivePriority p2` inserts `.driver (.receivePriority p2 .full)` beneath it so priority returns to `p2` once idle!
  let gRepImplicit :=
    g4.changes #[
      .pushContinuationFrame {},
      .pushTask (.driver .finishResolution),
      .pending (.chooseReplacement p0 #[]) ]
  let gRepAfterRecvImplicit := gRepImplicit.receivePriority p2
  let gRepAfterRecvImplicitDone := (gRepAfterRecvImplicit.change (.pending .none)).runUntilIdleOrPrompt 0
  --        (c) Already paused on `.chooseReplacement` with atomic work `.work (.finishPostStep (.logExiledIfInExile ...))`:
  --            `receivePriority p2` inserts `.driver (.receivePriority p2 .full)` beneath the work frame!
  let nonSettlingWork : WorkStep := .finishPostStep (.logExiledIfInExile ⟨9999⟩ "msg")
  let gRepNonSettling :=
    g4.changes #[
      .pushContinuationFrame {},
      .pushTask (.work nonSettlingWork),
      .pending (.chooseReplacement p0 #[]) ]
  let gRepAfterRecvNonSettling := gRepNonSettling.receivePriority p2
  let gRepAfterRecvNonSettlingDone := (gRepAfterRecvNonSettling.change (.pending .none)).runUntilIdleOrPrompt 0
  mustHold "1a.priorityAndTurnCleanupProbes" (mustHold "1a_receivePriorityChooseReplacementGuards"
      (gRepAfterRecvSettling.tasks == gRepSettling.tasks &&
       gRepAfterRecvImplicit.tasks == #[.driver (.receivePriority p2 .full), .driver .finishResolution] &&
       gRepAfterRecvImplicit.queuedPriorityRecipient? == some p2 &&
       gRepAfterRecvImplicitDone.pending == .none &&
       gRepAfterRecvImplicitDone.priority == p2 &&
       gRepAfterRecvNonSettling.tasks == #[.driver (.receivePriority p2 .full), .work nonSettlingWork] &&
       gRepAfterRecvNonSettling.queuedPriorityRecipient? == some p2 &&
       gRepAfterRecvNonSettlingDone.pending == .none &&
       gRepAfterRecvNonSettlingDone.priority == p2)) &&
  mustHold "1.replay"
    (replayOk #[gRepAfterRecvSettling]) &&
  mustHold "1.replay"
    (replayOk #[gRepAfterRecvImplicit]) &&
  mustHold "1.replay"
    (replayOk #[gRepAfterRecvImplicitDone]) &&
  mustHold "1.replay"
    (replayOk #[gRepAfterRecvNonSettling]) &&
  mustHold "1.replay"
    (replayOk #[gRepAfterRecvNonSettlingDone])

#guard
  -- 1a(ii). Direct trampoline runs across post-`resolveTop` concede tail, cleanup SBA/trigger steps,
  --         and turn-starting `.startNextTurn` / `.continueStartNextTurn` / `.beginTurnAfterStartExpiry`:
  let zeroLegBearDef : CardDef := { legBearDef with manaCost := ManaCost.zero }
  -- Post-`resolveTop` resolving a second duplicate legend -> `.sbaFixpoint` opens `.chooseLegend` before granting priority!
  let gStackLeg0 := addPermanent (insertObject g4 zeroLegBearDef p0 (.hand p0)) legBearDef p0 p0
  let gStackLeg1 := mustApply gStackLeg0 p0 (.cast (gStackLeg0.player p0).hand.back!)
  let gStackLegAllPassed := gStackLeg1.change (.consecutivePasses 4)
  let gStackLegRun := gStackLegAllPassed.runConcedeTail { wasIdlePriority := true }
  let gCleanupLegRun := gCleanupLeg0.runTurnStep .cleanupAfterClearEot
  -- PR #700 review regressions:
  -- (1) `.postSbaCleanup true` runs `.receivePriority` at `.full` (checking SBAs even on `.postSbaCleanup true`
  --     and before stacking waiting triggers per CR 704.3):
  let gCleanupLegWithTrig :=
    let wt : WaitingTrigger := {
      controller := p1
      source := (gCleanupLeg0.permanentsOf p0)[0]!
      ability := TriggeredAbility.mkTrigger .thisDies (Effect.gainLife 1)
      pattern := .thisDies
    }
    gCleanupLeg0.change (.waitingTriggers #[wt])
  let gPostSbaLegRun := gCleanupLeg0.runTurnStep (.postSbaCleanup true)
  let gPostSbaLegTrigRun := gCleanupLegWithTrig.runTurnStep (.postSbaCleanup true)
  mustHold "1a.priorityAndTurnCleanupProbes" (mustHold "1a_postResolveTopLegend"
      (gStackLegRun.stack.isEmpty &&
       isLegendPromptFor gStackLegRun p0 &&
       gStackLegRun.queuedPriorityRecipient? == some p0)) &&
  mustHold "1.replay"
    (replayOk #[gStackLegRun]) &&
  mustHold "1a.priorityAndTurnCleanupProbes" (mustHold "1a_cleanupClearEotLegend"
      (!gCleanupLegRun.cleanupGivesPriority &&
       isLegendPromptFor gCleanupLegRun p0)) &&
  mustHold "1.replay"
    (replayOk #[gCleanupLegRun]) &&
  mustHold "1a.priorityAndTurnCleanupProbes" (mustHold "1a_postSbaCleanupChecksSba"
      (gPostSbaLegRun.cleanupGivesPriority &&
       isLegendPromptFor gPostSbaLegRun p0 &&
       gPostSbaLegRun.queuedPriorityRecipient? == some p0 &&
       gPostSbaLegTrigRun.cleanupGivesPriority &&
       isLegendPromptFor gPostSbaLegTrigRun p0 &&
       !gPostSbaLegTrigRun.waitingTriggers.isEmpty &&
       gPostSbaLegTrigRun.queuedPriorityRecipient? == some p0)) &&
  mustHold "1.replay"
    (replayOk #[gPostSbaLegRun]) &&
  mustHold "1.replay"
    (replayOk #[gPostSbaLegTrigRun])

#guard
  let twoDiesDef : CardDef := {
    creature "P52i1 TwoDiesGerm" ManaCost.empty #[.germ] 0 0 with
    triggeredAbilities := #[
      TriggeredAbility.mkTrigger .thisDies (Effect.gainLife 1),
      TriggeredAbility.mkTrigger .thisDies (Effect.gainLife 2)
    ]
  }
  let gPostSbaTgtRun := gCleanupTgt1.runTurnStep (.postSbaCleanup true)
  let gCleanupOrder0 := addPermanent g4 twoDiesDef p1 p1
  let (gCleanupOrder1, _, _) := gCleanupOrder0.checkSBACountedWithLeaves
  let gPostSbaOrderRun := gCleanupOrder1.runTurnStep (.postSbaCleanup true)
  mustHold "1a.priorityAndTurnCleanupProbes" (mustHold "1a_postSbaCleanupTriggers"
      (gPostSbaTgtRun.pending == .chooseTargets p1 &&
       gPostSbaTgtRun.queuedPriorityRecipient? == some p0 &&
       gPostSbaOrderRun.pending == .chooseTriggerToStack p1 &&
       gPostSbaOrderRun.queuedPriorityRecipient? == some p0)) &&
  mustHold "1.replay"
    (replayOk #[gPostSbaTgtRun]) &&
  mustHold "1.replay"
    (replayOk #[gPostSbaOrderRun])

#guard
  -- Healthy next-turn transitions advance to `p1`'s upkeep and grant `p1` priority:
  let gStartNextRun := g4.runTurnStep (.startNextTurn true)
  let gEndTurnRun := g4.runTurnStep .endTurnAfterCleanupStepEnded
  let gPostSbaFalseRun := g4.runTurnStep (.postSbaCleanup false)
  mustHold "1a.priorityAndTurnCleanupProbes" (mustHold "1a_startNextTurnHealthy"
      (gStartNextRun.pending == .none &&
       gStartNextRun.activePlayer == p1 &&
       gStartNextRun.step == .upkeep &&
       gStartNextRun.priority == p1 &&
       gEndTurnRun.pending == .none &&
       gEndTurnRun.activePlayer == p1 &&
       gEndTurnRun.step == .upkeep &&
       gEndTurnRun.priority == p1 &&
       gPostSbaFalseRun.pending == .none &&
       gPostSbaFalseRun.activePlayer == p1 &&
       gPostSbaFalseRun.step == .upkeep &&
       gPostSbaFalseRun.priority == p1)) &&
  mustHold "1.replay"
    (replayOk #[gStartNextRun]) &&
  mustHold "1.replay"
    (replayOk #[gEndTurnRun]) &&
  mustHold "1.replay"
    (replayOk #[gPostSbaFalseRun])

#guard
  -- Turn-starting transitions when next player `p1` has a live `legBearDef` AND a phased-out `legBearDef`
  -- that phases in during `p1`'s untap step: `p1`'s upkeep `.sbaFixpoint` opens `.chooseLegend`!
  let gNextLeg0 := addPermanent (addPermanent g4 legBearDef p1 p1) legBearDef p1 p1
  let nextLeg2Id := (gNextLeg0.permanentsOf p1)[1]!.id
  let gNextLegPhased := gNextLeg0.phaseOut (gNextLeg0.object! nextLeg2Id) (cause := some testCause)
  let gNextLegStartRun := gNextLegPhased.runTurnStep (.startNextTurn true)
  let gNextLegContRun := gNextLegPhased.runTurnStep (.continueStartNextTurn p1 #[] true)
  -- (2) `.beginTurnAfterStartExpiry` stops without clearing an active `.chooseReplacement` or preempting a
  --     higher paused frame on `g.tasks`:
  let repCycleId : ReplacementId := { kind := .replaceDraw, player := some p0 }
  let gTurnCycle :=
    g4.changes #[
      .replacementOrder #[repCycleId],
      .pending (.chooseReplacement p0 #[repCycleId]) ]
  let gTurnCycleRun := gTurnCycle.runTurnStep .beginTurnAfterStartExpiry
  let gTurnPausedRun :=
    (gCleanupLeg0.changes #[
      .pushTask (.driver (.turnStep .beginTurnAfterStartExpiry)),
      .pushTask (.driver (.receivePriority p0 .full)) ]).runUntilIdleOrPrompt 0
  mustHold "1a.priorityAndTurnCleanupProbes" (mustHold "1a_startNextTurnUpkeepLegend"
      (gNextLegStartRun.activePlayer == p1 &&
       gNextLegStartRun.step == .upkeep &&
       isLegendPromptFor gNextLegStartRun p1 &&
       gNextLegStartRun.queuedPriorityRecipient? == some p1 &&
       gNextLegContRun.activePlayer == p1 &&
       gNextLegContRun.step == .upkeep &&
       isLegendPromptFor gNextLegContRun p1 &&
       gNextLegContRun.queuedPriorityRecipient? == some p1)) &&
  mustHold "1.replay"
    (replayOk #[gNextLegStartRun]) &&
  mustHold "1.replay"
    (replayOk #[gNextLegContRun]) &&
  mustHold "1a.priorityAndTurnCleanupProbes" (mustHold "1a_beginTurnAfterStartExpiryStopsOnPrompt"
      (gTurnCycleRun.pending == .chooseReplacement p0 #[repCycleId] &&
       gTurnCycleRun.step == gTurnCycle.step &&
       isLegendPromptFor gTurnPausedRun p0 &&
       gTurnPausedRun.step == gCleanupLeg0.step &&
       gTurnPausedRun.tasks.contains (.driver (.turnStep .beginTurnAfterStartExpiry)))) &&
  mustHold "1.replay"
    (replayOk #[gTurnCycleRun]) &&
  mustHold "1.replay"
    (replayOk #[gTurnPausedRun])

#guard
  -- 1b. Resolution-cast `.finishProposedSpellCosts` (`grantPriority == false`), pre-`.finalize` stage failures,
  --     unpaid `sneakAttacker` exclusion, and `finishResolutionChoice` prompt-vs-priority split:
  let gEx0 := insertObject g4 zeroInstDef p2 .exile
  let exCardId := (gEx0.objects.filter (·.zone == .exile)).back!.id
  let gFrcOpensExile :=
    gEx0.changes #[.pushContinuationFrame {}, .pendingMayCastFromExile (some (p2, #[exCardId], 1))]
  let gFrcOpensExileRun := gFrcOpensExile.finishResolutionChoice
  let gFrcOpensTargets :=
    (gCleanupTgt1.putTriggerBatch gCleanupTgt1.currentTriggerBatch).change (.pending .none)
  let gFrcOpensTargetsRun := gFrcOpensTargets.finishResolutionChoice
  let gFrcGrantsRun := (g4.change (.priority p1)).finishResolutionChoice
  mustHold "1b.resolutionCastAndStageProbes" (mustHold "1b_finishResolutionChoiceSplit"
      (gFrcOpensExileRun.pending == .resolutionChoice p2 (.castDuringResolution (.exileCasts #[exCardId] 1)) &&
       gFrcOpensExileRun.queuedPriorityRecipient? == some p0 &&
       gFrcOpensTargetsRun.pending == .chooseTargets p1 &&
       gFrcOpensTargetsRun.queuedPriorityRecipient? == some p0 &&
       gFrcGrantsRun.pending == .none &&
       gFrcGrantsRun.priority == p0 &&
       gFrcGrantsRun.tasks.isEmpty)) &&
  mustHold "1.replay"
    (replayOk #[gFrcOpensExileRun]) &&
  mustHold "1.replay"
    (replayOk #[gFrcOpensTargetsRun]) &&
  mustHold "1.replay"
    (replayOk #[gFrcGrantsRun])

private def resPropSetup : Game × ProposedSpell :=
  let gRes0 := insertObject (emptyHand g4 p0) zeroInstDef p0 (.hand p0)
  let resOrigId := (gRes0.player p0).hand.back!
  let resOrig := gRes0.object! resOrigId
  let gResCkpt := gRes0.pushProposalScope p0 (.spell false)
  let (gResOnStack, resSpellId) := gResCkpt.move resOrigId .stack (some p0) (verb := some .cast) (actor := some p0)
  let gResOnStack := gResOnStack.putStackEntry p0 resSpellId
  let resProp : ProposedSpell := {
    caster := p0
    spellId := resSpellId
    original := resOrig
    originalSnapshot := gRes0.snapshot resOrig
    cost := ManaCost.empty
    resolutionCast := true
  }
  (gResOnStack.change (.proposedSpell (some resProp)), resProp)

#guard
  -- Resolution-cast proposed spell on stack (`prop.resolutionCast == true`, `grantPriority == false`):
  let gResPropClean := resPropSetup.1
  let gResPropCleanRun :=
    ((gResPropClean.change (.priority p1)).pushTask (.work (.finishProposedSpellCosts .finalize false))).runUntilIdleOrPrompt 0
  let gResPropCleanOuterRun :=
    ((gResPropClean.change (.insertTask 0 (.driver (.receivePriority p2 .full)))).pushTask
      (.work (.finishProposedSpellCosts .finalize false))).runUntilIdleOrPrompt 0
  let gResPropExBase := insertObject gResPropClean zeroInstDef p2 .exile
  let resExId := (gResPropExBase.objects.filter (·.zone == .exile)).back!.id
  let gResPropWithExile :=
    gResPropExBase.changes #[
      .pushContinuationFrame {},
      .pendingMayCastFromExile (some (p2, #[resExId], 1)) ]
  let gResPropWithExileRun :=
    (gResPropWithExile.pushTask (.work (.finishProposedSpellCosts .finalize false))).runUntilIdleOrPrompt 0
  mustHold "1b_resolutionCastFinishProposedSpellCosts"
    (gResPropCleanRun.pending == .none &&
     gResPropCleanRun.proposedSpell.isNone &&
     !gResPropCleanRun.hasProposalScope &&
     gResPropCleanRun.stack.size == 1 &&
     gResPropCleanRun.priority == p0 &&
     gResPropCleanOuterRun.pending == .none &&
     gResPropCleanOuterRun.proposedSpell.isNone &&
     !gResPropCleanOuterRun.hasProposalScope &&
     gResPropCleanOuterRun.stack.size == 1 &&
     gResPropCleanOuterRun.priority == p2 &&
     gResPropWithExileRun.pending == .resolutionChoice p2 (.castDuringResolution (.exileCasts #[resExId] 1)) &&
     gResPropWithExileRun.proposedSpell.isNone &&
     !gResPropWithExileRun.hasProposalScope &&
     gResPropWithExileRun.stack.size == 1 &&
     gResPropWithExileRun.queuedPriorityRecipient? == some p0) &&
  mustHold "1.replay" (replayOk #[gResPropCleanRun, gResPropCleanOuterRun, gResPropWithExileRun])

#guard
  -- Pre-`.finalize` stage failures (`.teamwork` tapped, `.behold` missing Dragon, `.sneak` blocked/unpaid):
  let (gResPropClean, resProp) := resPropSetup
  let gTw0 := addPermanent gResPropClean bear p0 p0
  let twBearId := (gTw0.permanentsOf p0)[0]!.id
  let gTwTapped :=
    (setTapped gTw0 twBearId true).change
      (.proposedSpell (some { resProp with resolutionCast := false, teamworkPaid := true, teamworkCreatures := #[twBearId] }))
  let gTwTappedRun :=
    (gTwTapped.pushTask (.work (.finishProposedSpellCosts .teamwork true))).runUntilIdleOrPrompt 0
  let gTwTappedNoCkpt := gTwTapped.clearProposalScope
  let gBeholdMissing :=
    gResPropClean.change
      (.proposedSpell (some { resProp with resolutionCast := false, needsBehold := some .dragon }))
  let gBeholdMissingRun :=
    (gBeholdMissing.pushTask (.work (.finishProposedSpellCosts .behold true))).runUntilIdleOrPrompt 0
  let gBeholdMissingNoCkpt := gBeholdMissing.clearProposalScope
  let gSneakBlocked :=
    gTw0.change
      (.proposedSpell (some { resProp with resolutionCast := false, sneakAttacker := some twBearId }))
  let gSneakBlockedRun :=
    (gSneakBlocked.pushTask (.work (.finishProposedSpellCosts .sneak true))).runUntilIdleOrPrompt 0
  let gSneakSoleSac0 :=
    let g := addPermanent (insertObject g4 zeroInstDef p0 (.hand p0)) bear p0 p0
    let atkId := (g.permanentsOf p0)[0]!.id
    let g := g.beginStep .declareAttackers
    let g := mustApply g p0 (.declareAttackers #[atkId] none #[] #[])
    let g := g.advanceStep
    let g := mustApply g p1 (.declareBlockers #[])
    let spId := (g.player p0).hand.back!
    let orig := g.object! spId
    let g := g.pushProposalScope p0 (.spell true)
    let (g, stId) := g.move spId .stack (some p0) (verb := some .cast) (actor := some p0)
    g.change (.proposedSpell (some {
      caster := p0
      spellId := stId
      original := orig
      originalSnapshot := g.snapshot orig
      cost := ManaCost.empty
      sneakAttacker := some atkId
      needsSacrificeOther := true
    }))
  let gSneakSoleSacRun :=
    (gSneakSoleSac0.pushTask (.work (.finishProposedSpellCosts .sneak true))).runUntilIdleOrPrompt 0
  let gSneakSoleSacNoCkpt := gSneakSoleSac0.clearProposalScope
  let gSneakWithExtraSac := addPermanent gSneakSoleSac0 hero p0 p0
  let gSneakWithExtraSacRun :=
    (gSneakWithExtraSac.pushTask (.work (.finishProposedSpellCosts .sneak true))).runUntilIdleOrPrompt 0
  mustHold "1b_preFinalizeStageAndUnpaidSneakAttacker"
    (gTwTappedRun.pending == .none &&
     gTwTappedRun.proposedSpell.isNone &&
     !gTwTappedRun.hasProposalScope &&
     gTwTappedRun.stack.isEmpty &&
     gTwTappedRun.priority == p0 &&
     !(gTwTappedNoCkpt.finishProposedSpellCosts .teamwork true).isOk &&
     gBeholdMissingRun.pending == .none &&
     gBeholdMissingRun.proposedSpell.isNone &&
     !gBeholdMissingRun.hasProposalScope &&
     gBeholdMissingRun.stack.isEmpty &&
     gBeholdMissingRun.priority == p0 &&
     !(gBeholdMissingNoCkpt.finishProposedSpellCosts .behold true).isOk &&
     gSneakBlockedRun.pending == .none &&
     gSneakBlockedRun.proposedSpell.isNone &&
     !gSneakBlockedRun.hasProposalScope &&
     gSneakBlockedRun.stack.isEmpty &&
     gSneakBlockedRun.priority == p0 &&
     gSneakSoleSacRun.pending == .none &&
     gSneakSoleSacRun.proposedSpell.isNone &&
     !gSneakSoleSacRun.hasProposalScope &&
     gSneakSoleSacRun.stack.isEmpty &&
     gSneakSoleSacRun.priority == p0 &&
     !(gSneakSoleSacNoCkpt.finishProposedSpellCosts .sneak true).isOk &&
     (match gSneakWithExtraSacRun.pending with | .resolutionChoice q (.payProposalCost _ .sacrificeArtifactOrCreature) => q == p0 | _ => false) &&
     gSneakWithExtraSacRun.proposedSpell.isSome) &&
  mustHold "1.replay" (replayOk #[gTwTappedRun, gBeholdMissingRun, gSneakBlockedRun, gSneakSoleSacRun, gSneakWithExtraSacRun])

#guard
  -- (3) `finishProposedSpellCosts .sneak` -> `.finalize` after `paySneak`:
  --     an owned card returned to hand by `paySneak` opens `.discardForAdditionalCost`, whereas both an owned token
  --     (not a card under CR 108.2b / 111.8) and an opponent-owned attacker leave `p0` with no discardable card and
  --     reverse under CR 734.1:
  let tokBearDef : CardDef := { bear with name := "P52i1 TokBear", isToken := true, keywords := #[Keyword.haste] }
  let mkSneakDiscardProbe (atkDef : CardDef) (atkOwner : PlayerId) : Game :=
    let g := addPermanent (insertObject (emptyHand g4 p0) zeroInstDef p0 (.hand p0)) atkDef atkOwner p0
    let atkId := (g.permanentsOf p0)[0]!.id
    let g := g.beginStep .declareAttackers
    let g := mustApply g p0 (.declareAttackers #[atkId] none #[] #[])
    let g := g.advanceStep
    let g := mustApply g p1 (.declareBlockers #[])
    let spId := (g.player p0).hand.back!
    let orig := g.object! spId
    let g := g.pushProposalScope p0 (.spell true)
    let (g, stId) := g.move spId .stack (some p0) (verb := some .cast) (actor := some p0)
    g.change (.proposedSpell (some {
      caster := p0
      spellId := stId
      original := orig
      originalSnapshot := g.snapshot orig
      cost := ManaCost.empty
      sneakAttacker := some atkId
      needsDiscardCard := true
    }))
  let gSneakTokDisc0 := mkSneakDiscardProbe tokBearDef p0
  let gSneakTokDiscRun :=
    match gSneakTokDisc0.finishProposedSpellCosts .sneak true with
    | .ok g => g
    | .error e => panic! s!"gSneakTokDiscRun failed: {e}"
  let gSneakOppDisc0 := mkSneakDiscardProbe bear p1
  let gSneakOppDiscNoCkpt := gSneakOppDisc0.clearProposalScope
  let gSneakOppDiscRun :=
    match gSneakOppDisc0.finishProposedSpellCosts .sneak true with
    | .ok g => g
    | .error e => panic! s!"gSneakOppDiscRun failed: {e}"
  let gSneakCardDisc0 := mkSneakDiscardProbe bear p0
  let gSneakCardDiscRun :=
    match gSneakCardDisc0.finishProposedSpellCosts .sneak true with
    | .ok g => g
    | .error e => panic! s!"gSneakCardDiscRun failed: {e}"
  mustHold "1b.resolutionCastAndStageProbes" (mustHold "1b_sneakDiscardTokenVsCard"
      (gSneakTokDiscRun.pending == .none &&
       gSneakTokDiscRun.proposedSpell.isNone &&
       !gSneakTokDiscRun.hasProposalScope &&
       gSneakTokDiscRun.stack.isEmpty &&
       gSneakTokDiscRun.priority == p0 &&
       gSneakOppDiscRun.pending == .none &&
       gSneakOppDiscRun.proposedSpell.isNone &&
       !gSneakOppDiscRun.hasProposalScope &&
       gSneakOppDiscRun.stack.isEmpty &&
       gSneakOppDiscRun.priority == p0 &&
       !(gSneakOppDiscNoCkpt.finishProposedSpellCosts .sneak true).isOk &&
       (match gSneakCardDiscRun.pending with | .resolutionChoice q (.payProposalCost _ .discardCard) => q == p0 | _ => false) &&
       gSneakCardDiscRun.proposedSpell.isSome)) &&
  mustHold "1.replay"
    (replayOk #[gSneakTokDiscRun]) &&
  mustHold "1.replay"
    (replayOk #[gSneakOppDiscRun]) &&
  mustHold "1.replay"
    (replayOk #[gSneakCardDiscRun])

end Part18G1


end Phase52Item1EventAlignment

section Phase52Item2EventAlignment

namespace Part18G2

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def p3 : PlayerId := ⟨3⟩

private def g4 :=
  (miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })).change
    (.addPlayer { id := p3, name := "Jace" })

private def copy1Def : CardDef := { bear with name := "P52i2 CopyOne" }

private def relicDef : CardDef := { name := "P52i2 Relic", types := #[.artifact] }

#guard
  let embDef : CardDef := { name := "P52i2 BaseEmb", types := #[.enchantment] }
  -- 2a(i)-(ii). `Turns.beginTurn` `preTurnExp` copy-emblem & `Leaving.recordRemoveCountersMulti` pre-removal `coDepartingIds`:
  let gEmbCopy0 := insertObject g4 embDef p1 .command (some p1)
  let embCopyId := (gEmbCopy0.objects.filter (·.zone == .command)).back!.id
  let gEmbCopy1 :=
    (gEmbCopy0.createEffect (.gameRule (.commandEmblem embCopyId) (.untilNextTurnOf p0))
      (cause := some testCause)).createEffect
      (.layered (.objects #[embCopyId]) (.copy copy1Def) (.untilNextTurnOf p0))
      (cause := some testCause)
  let preEmbCopyEvs := gEmbCopy1.events.size
  let gEmbCopyAfter := gEmbCopy1.beginTurn
  let embCeasedWithCopyName :=
    (gEmbCopyAfter.events.extract preEmbCopyEvs gEmbCopyAfter.events.size).any fun ev =>
      match ev.change with
      | .rules (.zone (.ceasedToExist eo)) =>
        eo.id == some embCopyId && eo.name == copy1Def.name
      | _ => false
  let gCtr0 := addPermanent (addPermanent g4 relicDef p2 p2) bear p0 p3
  let ctrSrcId := (gCtr0.permanentsOf p2)[0]!.id
  let ctrDepId := (gCtr0.permanentsOf p3)[0]!.id
  let gCtr1 :=
    let g := gCtr0.recordPutCounters ctrSrcId .charge 1 (some p2) (cause := some testCause)
    let g := g.createEffect (.layered (.objects #[ctrDepId]) (.control p1) (.whileSourceHasCounter ctrSrcId .charge))
      (cause := some testCause)
    let g := g.createEffect (.layered (.objects #[ctrDepId]) (.copy copy1Def) (.whileSourceHasCounter ctrSrcId .charge))
      (cause := some testCause)
    let g := mustApply g p3 .concede
    g.phaseOut (g.object! ctrDepId) (cause := some testCause)
  let preCtrLog := gCtr1.log.size
  let gCtrAfter := gCtr1.recordRemoveCountersMulti ctrSrcId #[(.charge, 1)] (byPlayer := some p2) (cause := some testCause)
  let ctrLogs := gCtrAfter.log.extract preCtrLog gCtrAfter.log.size
  mustHold "2a_beginTurnPreTurnExpCopyEmblem" embCeasedWithCopyName &&
  mustHold "2a_preRemovalCounterCoDepartingPhased"
    ((gCtrAfter.followMovedToZone? ctrDepId (· == .exile)).isSome &&
     !ctrLogs.any (·.contains "is no longer a copy of")) &&
  mustHold "2.replay" (replayOk #[gEmbCopyAfter, gCtrAfter])

#guard
  let copy2Def : CardDef := { bear with name := "P52i2 CopyTwo" }
  let embDef : CardDef := { name := "P52i2 BaseEmb", types := #[.enchantment] }
  -- 2a(iii)-(iv). Multi-step `Core.restoreCopiesWhere` & `.copy`-aware `Leaving.coDepartingIds`:
  let gComb0 := insertObject (addPermanent (addPermanent g4 bear p0 p0) relicDef p2 p2) embDef p2 .command (some p2)
  let combTgtId := (gComb0.permanentsOf p0)[0]!.id
  let combSrcId := (gComb0.permanentsOf p2)[0]!.id
  let combEmbId := (gComb0.objects.filter (·.zone == .command)).back!.id
  let gComb1 :=
    (((gComb0.createEffect (.gameRule (.commandEmblem combEmbId) (.whileSourceOnBattlefield combSrcId))
        (cause := some testCause)).createEffect
      (.layered (.objects #[combTgtId]) (.copy copy1Def) (.whileInZone combEmbId .command))
      (cause := some testCause)).createEffect
      (.layered (.objects #[combTgtId]) (.copy copy2Def) (.whileSourceOnBattlefield combSrcId))
      (cause := some testCause))
  let preCombLog := gComb1.log.size
  let (gCombAfter, _) := gComb1.move combSrcId .exile none (cause := some testCause)
  let combLogs := gCombAfter.log.extract preCombLog gCombAfter.log.size
  let gTwoStep0 :=
    (gComb0.createEffect (.layered (.objects #[combTgtId]) (.copy copy1Def) (.untilNextTurnOf p1))
      (cause := some testCause)).createEffect
      (.layered (.objects #[combTgtId]) (.copy copy2Def) .untilEndOfTurn)
      (cause := some testCause)
  let preTwoStepLog := gTwoStep0.log.size
  let gTwoStep1 := gTwoStep0.restoreCopiesWhere (fun _ _ _ d => d == .untilEndOfTurn) (preState? := some gTwoStep0)
  let gTwoStep2 := gTwoStep1.restoreCopiesWhere (fun _ _ _ d => d == .untilNextTurnOf p1) (preState? := some gTwoStep0)
  let twoStepLogs := gTwoStep2.log.extract preTwoStepLog gTwoStep2.log.size
  let gCopyCtrl0 := addPermanent g4 relicDef p0 p3
  let copyCtrlId := (gCopyCtrl0.permanentsOf p3)[0]!.id
  let gCopyCtrlWithCopy :=
    gCopyCtrl0.createEffect (.layered (.objects #[copyCtrlId]) (.copy bear) .untilEndOfTurn)
      (cause := some testCause)
  let copyCtrlEid := gCopyCtrlWithCopy.activeEffects.back!.1
  let gCopyCtrl1 :=
    let g := gCopyCtrlWithCopy.createEffect
      (.layered (.creaturesWithout #[Keyword.flying]) (.control p1) .indefinite)
      (cause := some testCause)
    mustApply g p3 .concede
  let preCopyCtrlLog := gCopyCtrl1.log.size
  let gCopyCtrlAfter := gCopyCtrl1.clearEOT
  let copyCtrlLogs := gCopyCtrlAfter.log.extract preCopyCtrlLog gCopyCtrlAfter.log.size
  let gCopyCtrlPhased := gCopyCtrl1.phaseOut (gCopyCtrl1.object! copyCtrlId) (cause := some testCause)
  let phasedCopyCoDep :=
    gCopyCtrlPhased.coDepartingIds #[] (endingCopyEids := #[copyCtrlEid]) (includePhasedOut := true)
  mustHold "2a_multiStepRestoreCopiesWhere"
    ((combLogs.filter (· == s!"{bear.name} is no longer a copy of {copy2Def.name}")).size == 1 &&
     !combLogs.any (·.contains copy1Def.name) &&
     twoStepLogs.any (· == s!"{copy1Def.name} is no longer a copy of {copy2Def.name}") &&
     twoStepLogs.any (· == s!"{bear.name} is no longer a copy of {copy1Def.name}")) &&
  mustHold "2a_copyAwareCoDepartingIds"
    ((gCopyCtrlAfter.followMovedToZone? copyCtrlId (· == .exile)).isSome &&
     !copyCtrlLogs.any (·.contains "is no longer a copy of") &&
     phasedCopyCoDep.contains copyCtrlId) &&
  mustHold "2.replay" (replayOk #[gCombAfter, gTwoStep2, gCopyCtrlAfter])

#guard
  -- 2b(i). 2HG departed-team `Phasing.phaseInControlled` indirect phase-in:
  let eq2hgDef : CardDef := { name := "P52i2 2HGBlade", types := #[.artifact], subtypes := #[.equipment] }
  let cfg2hg : StartConfig := {
    seats := #[
      { name := "A0", deck := testRedDeck, teammate := some ⟨1⟩ },
      { name := "A1", deck := testGreenDeck, teammate := some ⟨0⟩ },
      { name := "B0", deck := testRedDeck, teammate := some ⟨3⟩ },
      { name := "B1", deck := testGreenDeck, teammate := some ⟨2⟩ }
    ]
    format := .constructed
    seed := 522
    startingPlayer := some 0
  }
  let g2hg0 : Game :=
    match Start.start cfg2hg with
    | .ok g => (keepOpeningHands g 20).advanceStep
    | .error e => panic! e
  let g2hg1 := addPermanent (addPermanent g2hg0 bear ⟨0⟩ ⟨0⟩) eq2hgDef ⟨2⟩ ⟨3⟩
  let host2hgId := (g2hg1.permanentsOf ⟨0⟩)[0]!.id
  let att2hgId := (g2hg1.permanentsOf ⟨3⟩)[0]!.id
  let g2hg2 :=
    let g := g2hg1.attachSourceTo (g2hg1.object! att2hgId) (g2hg1.object! host2hgId) (cause := some testCause)
    let g := g.phaseOut (g.object! host2hgId) (cause := some testCause)
    g.record (GameEvent.playerLeftGame g.turnNumber ⟨3⟩)
  let g2hgTeamB := (g2hg2.startNextTurnAndBegin).startNextTurnAndBegin
  let (g2hgHostGone, _) := g2hgTeamB.move host2hgId .exile none (cause := some testCause)
  let g2hgOppUntap := g2hgHostGone.startNextTurnAndBegin
  let g2hgTeamBNext := (g2hgOppUntap.startNextTurnAndBegin).startNextTurnAndBegin
  mustHold "2b_2hgDepartedTeamIndirectPhaseIn"
    ((g2hgTeamB.object! att2hgId).status.phasedOut &&
     g2hgOppUntap.activePlayer == ⟨0⟩ &&
     (g2hgOppUntap.object! att2hgId).status.phasedOut &&
     g2hgTeamBNext.activePlayer == ⟨2⟩ &&
     (g2hgTeamBNext.events.extract g2hgOppUntap.events.size g2hgTeamBNext.events.size).any (fun ev =>
       match ev.change with
       | .rules (.permanent (.phasedIn eo _)) => eo.id == some att2hgId
       | _ => false)) &&
  mustHold "2.replay" (replayOk #[g2hgOppUntap, g2hgTeamBNext])

#guard
  let exSpellDef : CardDef := {
    name := "P52i2 ExSpell"
    manaCost := ManaCost.ofGeneric 1
    types := #[.instant]
    spellAbility := some { effect := Effect.gainLife 1 }
  }
  let nullSummonerDef : CardDef := {
    creature "P52i2 NullSummoner" ManaCost.empty #[.wizard] 2 3 with
    staticAbilities := #[.castExiledWithSevenInGraveyard]
  }
  -- 2b(ii)-(iii). Non-`Turns` `.playFromExile` logs, deferred `.logExpiredPlayFromExile`, and `.whileInZone` expiry logs:
  let gExMove0 := insertObject (addPermanent g4 relicDef p0 p0) exSpellDef p0 .exile
  let exMoveSrcId := (gExMove0.permanentsOf p0)[0]!.id
  let exMoveCardId := (gExMove0.objects.filter (·.zone == .exile)).back!.id
  let gExMove1 :=
    gExMove0.createEffect
      (.permission (some p0) (.playFromExile exMoveCardId { player := p0 }) (.whileSourceOnBattlefield exMoveSrcId))
      (cause := some testCause)
  let preExMoveLog := gExMove1.log.size
  let (gExMoveAfter, _) := gExMove1.move exMoveSrcId .exile none (cause := some testCause)
  let exMoveLogs := gExMoveAfter.log.extract preExMoveLog gExMoveAfter.log.size
  let gExCtr0 :=
    let g := gExMove0.recordPutCounters exMoveSrcId .charge 1 (some p0) (cause := some testCause)
    g.createEffect
      (.permission (some p0) (.playFromExile exMoveCardId { player := p0 }) (.whileSourceHasCounter exMoveSrcId .charge))
      (cause := some testCause)
  let preExCtrLog := gExCtr0.log.size
  let gExCtrAfter := gExCtr0.recordRemoveCountersMulti exMoveSrcId #[(.charge, 1)] (byPlayer := some p0) (cause := some testCause)
  let exCtrLogs := gExCtrAfter.log.extract preExCtrLog gExCtrAfter.log.size
  let gPauseEx0 : Game := Id.run do
    let mut g := addPermanent g4 nullSummonerDef p0 p3
    for _ in [0:7] do
      g := insertObject g bear p0 (.graveyard p0)
    let summId := (g.permanentsOf p3)[0]!.id
    g := insertObject g exSpellDef p0 .exile
    let exId := (g.objects.filter (·.zone == .exile)).back!.id
    g := g.changeObject exId (.exiledBy (some summId))
    g := g.createEffect (.layered (.objects #[summId]) (.control p0) .untilEndOfTurn) (cause := some testCause)
    g := g.createEffect (.permission (some p2) (.playFromExile exId { player := p2 }) .untilEndOfTurn) (cause := some testCause)
    g := mustApply g p3 .concede
    g := g.changes #[
      .pushContinuationFrame {},
      .pushTask (.work (.endControlExileLoop #[(summId, s!"{nullSummonerDef.name} is exiled (CR 800.4c)", some p0)] (some testCause) none #[])),
      .pending (.chooseReplacement p0 #[]) ]
    g := g.expireMatching (fun | .permission _ (.playFromExile ..) _ => true | _ => false) (cause := some testCause)
    return g
  let prePauseLog := gPauseEx0.log.size
  let gPauseExResumed := (gPauseEx0.change (.pending .none)).runUntilIdleOrPrompt 0
  let pauseExLogs := gPauseExResumed.log.extract prePauseLog gPauseExResumed.log.size
  let gWiz0 := insertObject (addPermanent g4 bear p0 p0) exSpellDef p1 .exile
  let wizTgtId := (gWiz0.permanentsOf p0)[0]!.id
  let wizSrcId := (gWiz0.objects.filter (·.zone == .exile)).back!.id
  let gWiz1 :=
    (gWiz0.createEffect (.layered (.objects #[wizTgtId]) (.copy copy1Def) (.whileInZone wizSrcId .exile))
      (cause := some testCause)).createEffect
      (.layered (.objects #[wizTgtId]) (.control p1) (.whileInZone wizSrcId .exile))
      (cause := some testCause)
  let preWizMoveLog := gWiz1.log.size
  let (gWizAfterMove, _) := gWiz1.move wizSrcId (.graveyard p1) none (cause := some testCause)
  let wizMoveLogs := gWizAfterMove.log.extract preWizMoveLog gWizAfterMove.log.size
  let preWizCeaseLog := gWiz1.log.size
  let gWizAfterCease := gWiz1.ceaseToExist wizSrcId (cause := some testCause)
  let wizCeaseLogs := gWizAfterCease.log.extract preWizCeaseLog gWizAfterCease.log.size
  mustHold "2b_playFromExileDeferredAndNonTurnsLogs"
    (exMoveLogs.any (· == s!"{exSpellDef.name} can no longer be played from exile") &&
     exCtrLogs.any (· == s!"{exSpellDef.name} can no longer be played from exile") &&
     !gPauseEx0.log.any (· == s!"{exSpellDef.name} can no longer be played from exile") &&
     pauseExLogs.any (· == s!"{exSpellDef.name} can no longer be played from exile")) &&
  mustHold "2b_whileInZoneCopyAndControlLogs"
    (wizMoveLogs.any (· == s!"{bear.name} is no longer a copy of {copy1Def.name}") &&
     wizMoveLogs.any (· == s!"{bear.name} returns to {(gWiz1.player p0).name}'s control") &&
     wizCeaseLogs.any (· == s!"{bear.name} is no longer a copy of {copy1Def.name}") &&
     wizCeaseLogs.any (· == s!"{bear.name} returns to {(gWiz1.player p0).name}'s control")) &&
  mustHold "2.replay" (replayOk #[gExMoveAfter, gExCtrAfter, gPauseExResumed, gWizAfterMove, gWizAfterCease])

end Part18G2


end Phase52Item2EventAlignment

section Phase52Item3EventAlignment

namespace Part18G3

private def p0 : PlayerId := ⟨0⟩

private def g2 := emptyHand miniAfterDraw p0

-- 3a(ii). `eo.faceDown` masking on live phased-out, battlefield LKI, and stack LKI:
private def morphRichDef : CardDef := {
  creature "P52i3 RichMorph" (ManaCost.ofGeneric 5) #[.beast] 5 5 with
  keywords := #[.morph (CostSpec.ofGeneric 2)]
  activatedAbilities := #[{ cost := CostSpec.ofGeneric 1, effect := Effect.gainLife 1 }]
  loyalty := some 4
}

private def gFd0 := (insertObject g2 morphRichDef p0 (.hand p0)).addMana p0 .colorless 3

private def gFd1 := mustApply (mustApply (mustApply gFd0 p0 (.cast (gFd0.player p0).hand.back!)) p0 (.announceAlternativeCast true)) p0 .pay

private def gFdDown := gFd1.resolveTop

private def fdId := (gFdDown.permanentsOf p0)[0]!.id

#guard
  -- 3a(i). `isLkiSnapshot` stack `{X}` mana value (`damageSourceObjectFromLki` / `lkiEventObjectAsGameObject`)
  --        + `Core.staticManaValue` / `Core.objectManaValue` parity + `noSourceSentinelId` cleanup:
  let xFireballDef : CardDef := {
    name := "P52i3 XFire"
    manaCost := ⟨#[.x, .colored .red]⟩
    types := #[.sorcery]
    spellAbility := some { effect := Effect.gainLife 1 }
  }
  let gX0 := (insertObject g2 xFireballDef p0 (.hand p0)).addMana p0 (.colored .red) 1 |>.addMana p0 .colorless 3
  let gX1 := mustApply (mustApply (mustApply gX0 p0 (.cast (gX0.player p0).hand.back!)) p0 (.chooseX 3)) p0 .pay
  let xSpellId := gX1.stack.back!.objectId
  let xSnap := gX1.snapshot (gX1.object! xSpellId)
  let xLkiDmg := Game.damageSourceObjectFromLki xSnap
  let xLkiObj := Game.lkiEventObjectAsGameObject xSnap
  let xNoIdLki := Game.lkiEventObjectAsGameObject { xSnap with id := none }
  let xSynthSnap : EventObject := {
    id := none, name := "P52i3 SynthX", owner := p0, controller := some p0,
    zone := .stack, manaValue := 4, chosenX := some 3, types := #[.sorcery]
  }
  let xSynthLki := Game.damageSourceObjectFromLki xSynthSnap
  let gFdPhased := gFdDown.phaseOut (gFdDown.object! fdId) (cause := some testCause)
  let fdSnap := gFdDown.snapshot (gFdDown.object! fdId)
  let fdLki := Game.lkiEventObjectAsGameObject fdSnap
  let fdStackSnap : EventObject := { fdSnap with zone := .stack, chosenX := some 4 }
  let fdStackLki := Game.damageSourceObjectFromLki fdStackSnap
  let fdCov := gFdDown.copiableValues fdLki
  mustHold "3a.isLkiSnapshotFidelity" (mustHold "3a_stackXManaValueAndSentinel"
      (xSnap.manaValue == 4 &&
       xLkiDmg.printed.manaCost == xFireballDef.manaCost &&
       xLkiObj.printed.manaCost == xFireballDef.manaCost &&
       gX1.objectManaValue xLkiDmg == 4 &&
       gX1.objectManaValue xLkiObj == 4 &&
       gX1.objectManaValue xSynthLki == 4 &&
       xNoIdLki.id == noSourceSentinelId &&
       xSynthLki.id == noSourceSentinelId)) &&
  mustHold "3.replay"
    (replayOk #[gX1]) &&
  mustHold "3a.isLkiSnapshotFidelity" (mustHold "3a_faceDownMaskingAndZeroManaValue"
      (gFdPhased.objectManaValue (gFdPhased.object! fdId) == 0 &&
       gFdDown.objectManaValue fdLki == 0 &&
       gFdDown.objectManaValue fdStackLki == 0 &&
       fdCov.name == "" &&
       fdCov.types == #[.creature] &&
       fdCov.manaCost == ManaCost.empty &&
       fdCov.activatedAbilities.isEmpty &&
       fdCov.loyalty.isNone)) &&
  mustHold "3.replay"
    (replayOk #[gFdPhased])

#guard
  -- 3a(iii). Layer-6 ability-loss / granted-ability / non-duplicated `triggeredAbilities` fidelity on `isLkiSnapshot`:
  let impEqWardDef : CardDef := {
    creature "P52i3 ImpEquip" (ManaCost.ofGeneric 4) #[.construct] 3 3 with
    types := #[.artifact, .creature]
    subtypes := #[.equipment]
    keywords := #[.impending 3 (CostSpec.ofGeneric 2), Keyword.prowess, .ward (CostSpec.ofGeneric 2)]
    activatedAbilities := #[
      Catalog.equipAbility (ManaCost.ofGeneric 1),
      { cost := CostSpec.ofGeneric 2, effect := Effect.gainLife 1 }
    ]
  }
  let gL60 := addPermanent g2 impEqWardDef p0 p0
  let l6Id := (gL60.permanentsOf p0)[0]!.id
  let l6IntactSnap := gL60.snapshot (gL60.object! l6Id)
  let l6IntactLki := Game.lkiEventObjectAsGameObject l6IntactSnap
  let gL6Stripped :=
    gL60.createEffect (.layered (.objects #[l6Id]) (.abilities {} .all) .untilEndOfTurn)
      (cause := some testCause)
  let l6StrippedSnap := gL6Stripped.snapshot (gL6Stripped.object! l6Id)
  let l6StrippedLki := Game.lkiEventObjectAsGameObject l6StrippedSnap
  let grantedTrig := TriggeredAbility.mkTrigger .thisDies (Effect.gainLife 3)
  let gFdGranted :=
    gFdDown.createEffect
      (.layered (.objects #[fdId])
        (.abilities {
          keywords := #[Keyword.prowess, .ward (CostSpec.ofGeneric 1)]
          triggeredAbilities := #[grantedTrig]
        } .none)
        .untilEndOfTurn)
      (cause := some testCause)
  let fdGrantedSnap := gFdGranted.snapshot (gFdGranted.object! fdId)
  let fdGrantedLki := Game.lkiEventObjectAsGameObject fdGrantedSnap
  mustHold "3a.isLkiSnapshotFidelity" (mustHold "3a_layer6LkiFidelityAndNoImpendingDuplication"
      (gL60.retainsPrintedAbilities l6IntactLki &&
       (gL60.triggeredAbilities l6IntactLki).size == 1 &&
       !(gL60.prowessTriggers l6IntactLki).isEmpty &&
       !(gL60.wardCostsOn l6IntactLki).isEmpty &&
       (gL60.activatedAbilitiesOf l6IntactLki).size == 2 &&
       EvalExpr.viewHasKeyword gL60 (.lki l6IntactSnap) (.param .equip) &&
       EvalExpr.viewHasKeyword gL60 (.lki l6IntactSnap) (.param .ward) &&
       !gL6Stripped.retainsPrintedAbilities l6StrippedLki &&
       (gL6Stripped.triggeredAbilities l6StrippedLki).isEmpty &&
       (gL6Stripped.prowessTriggers l6StrippedLki).isEmpty &&
       (gL6Stripped.wardCostsOn l6StrippedLki).isEmpty &&
       (gL6Stripped.activatedAbilitiesOf l6StrippedLki).isEmpty &&
       !EvalExpr.viewHasKeyword gL6Stripped (.lki l6StrippedSnap) (.param .equip) &&
       !EvalExpr.viewHasKeyword gL6Stripped (.lki l6StrippedSnap) (.param .ward) &&
       !gFdGranted.retainsPrintedAbilities fdGrantedLki &&
       (gFdGranted.triggeredAbilities fdGrantedLki).size == 1 &&
       !(gFdGranted.prowessTriggers fdGrantedLki).isEmpty &&
       !(gFdGranted.wardCostsOn fdGrantedLki).isEmpty &&
       EvalExpr.viewHasKeyword gFdGranted (.lki fdGrantedSnap) (.param .ward))) &&
  mustHold "3.replay"
    (replayOk #[gL6Stripped]) &&
  mustHold "3.replay"
    (replayOk #[gFdGranted])

#guard
  -- 3b(i)-(ii). `.phasedIn` & `!before.phasedOut` LKI boundaries & `findLiveSourceObject?` trigger-queue snapshots:
  let trDef : CardDef := { name := "P52i3 GoldBox", types := #[.artifact], subtypes := #[.treasure] }
  let gPhBound0 := addPermanent g2 trDef p0 p0
  let trId := (gPhBound0.permanentsOf p0)[0]!.id
  let gPhBoundOut := gPhBound0.phaseOut (gPhBound0.object! trId) (cause := some testCause)
  let (gPhOutThenExiled, _) := gPhBoundOut.move trId .exile none (cause := some testCause)
  let gPhBoundIn := gPhBoundOut.phaseInControlled p0
  let gPhInNotTr :=
    gPhBoundIn.createEffect (.layered (.objects #[trId]) (.types .set #[.artifact] #[] #[]) .untilEndOfTurn)
      (cause := some testCause)
  let anthemDef : CardDef := {
    name := "P52i3 Banner", types := #[.artifact],
    staticAbilities := #[.creaturesYouControlGet 3 3]
  }
  let trigBearDef : CardDef := {
    bear with
    name := "P52i3 TrigBear"
    triggeredAbilities := #[TriggeredAbility.mkTrigger .thisAttacks (Effect.gainLife 1)]
  }
  let gTq0 := addPermanent (addPermanent g2 anthemDef p0 p0) trigBearDef p0 p0
  let tqBearId := (gTq0.permanentsOf p0).find? (·.name == trigBearDef.name) |>.get!.id
  let gTqPhased := gTq0.phaseOut (gTq0.object! tqBearId) (cause := some testCause)
  let preTqEvs := gTqPhased.events.size
  let gTqStacked :=
    gTqPhased.putTriggeredAbilityOnStack p0 (gTqPhased.object! tqBearId) trigBearDef.triggeredAbilities[0]!
      "attacked" (eventCause := some testCause)
  let tqPutSnapOk :=
    (gTqStacked.events.extract preTqEvs gTqStacked.events.size).any fun ev =>
      match ev.change with
      | .rules (.triggerQueue (.putOnStack _ srcSnap _ _)) =>
        srcSnap.id == some tqBearId && srcSnap.power == some 5 && !srcSnap.phasedOut
      | _ => false
  let wtTq : WaitingTrigger := {
    controller := p0
    source := gTqPhased.object! tqBearId
    ability := trigBearDef.triggeredAbilities[0]!
    pattern := .thisAttacks
  }
  let gTqWait := gTqPhased.putWaitingTrigger wtTq .thisAttacks
  let tqWaitSnapOk :=
    (gTqWait.events.extract preTqEvs gTqWait.events.size).any fun ev =>
      match ev.change with
      | .rules (.triggerQueue (.triggered srcSnap _ _ _)) =>
        srcSnap.id == some tqBearId && srcSnap.power == some 5 && !srcSnap.phasedOut
      | _ => false
  mustHold "3b_phasedInAndNonPhasedOutLkiBoundaries"
    ((GameEvent.lastKnownBefore? gPhBoundIn.events trId).isNone &&
     (GameEvent.lastKnownBefore? gPhOutThenExiled.events trId).any (fun eo => !eo.phasedOut && eo.subtypes.contains .treasure) &&
     GameEvent.isTreasureSourceInLog gPhOutThenExiled.events trId &&
     !GameEvent.isTreasureSourceInLog gPhInNotTr.events trId) &&
  mustHold "3b_triggerQueueFindLiveSourceLki" (tqPutSnapOk && tqWaitSnapOk) &&
  mustHold "3.replay" (replayOk #[gPhOutThenExiled, gPhBoundIn, gPhInNotTr, gTqStacked, gTqWait])

#guard
  let p1 : PlayerId := ⟨1⟩
  -- 3b(iii)-(iv). Phased-out attachment / `EvalExpr` LKI & pre-`removeFromCombat` `Phasing.phaseOut` combat LKI:
  let bladeDef : CardDef := { name := "P52i3 Blade", types := #[.artifact], subtypes := #[.equipment] }
  let gAtt0 := addPermanent (addPermanent g2 bear p0 p0) bladeDef p0 p0
  let attHostId := (gAtt0.permanentsOf p0).find? (·.name == bear.name) |>.get!.id
  let attBladeId := (gAtt0.permanentsOf p0).find? (·.name == bladeDef.name) |>.get!.id
  let gAtt1 := gAtt0.attachSourceTo (gAtt0.object! attBladeId) (gAtt0.object! attHostId) (cause := some testCause)
  let gAttPhased := gAtt1.phaseOut (gAtt1.object! attHostId) (cause := some testCause)
  let attEnv : EvalEnv := { controller := p0, sourceId := some attHostId }
  let bladeEnv : EvalEnv := { controller := p0, sourceId := some attBladeId }
  let eqFilter : ObjectFilter := { zones := .battlefield, pred := .hasSubtype (.literal .equipment) }
  let eqCountExpr : ValueExpr :=
    .aggregate .count .one (.inZones .battlefield (.all #[.hasSubtype (.literal .equipment), .attachedTo .this]))
  let phEqCount := EvalExpr.evalValue gAttPhased attEnv eqCountExpr
  let phHostView? := EvalExpr.resolveObjectView? gAttPhased attEnv attHostId
  let phHasAttEval :=
    match phHostView? with
    | some v => EvalExpr.evalObjectPred gAttPhased attEnv v (.hasAttachment eqFilter)
    | none => false
  let phCoreHasAtt :=
    gAttPhased.evalTriggerCond p0 (some (gAttPhased.object! attHostId)) none
      (.exists (.filter .this (.hasAttachment eqFilter)))
  let phCoreAttachedHost :=
    gAttPhased.evalTriggerCond p0 (some (gAttPhased.object! attBladeId)) none
      (.exists (.filter .attachedHost (.hasType .creature)))
  let phEvalAttachedTo :=
    match EvalExpr.resolveObjectView? gAttPhased bladeEnv attBladeId with
    | some v => EvalExpr.evalObjectPred gAttPhased attEnv v (.attachedTo .this)
    | none => false
  let gCbt0 := addPermanent g2 bear p0 p0
  let cbtBearId := (gCbt0.permanentsOf p0)[0]!.id
  let gCbtAtk := mustApply (gCbt0.beginStep .declareAttackers) p0 (.declareAttackers #[cbtBearId] none #[] #[])
  let gCbtPhased := gCbtAtk.phaseOut (gCbtAtk.object! cbtBearId) (cause := some testCause)
  let cbtPhasedSnap? := GameEvent.lastKnownBefore? gCbtPhased.events cbtBearId
  let cbtEnv : EvalEnv := { controller := p0, sourceId := some cbtBearId }
  let cbtEvalAttacking :=
    EvalExpr.evalCondition gCbtPhased cbtEnv (.exists (.filter .this (.combatRole .attacking)))
  let cbtCoreAttacking :=
    gCbtPhased.evalTriggerCond p0 (some (gCbtPhased.object! cbtBearId)) none
      (.exists (.filter .this (.combatRole .attacking)))
  let cbtDefendingPlayer :=
    EvalExpr.evalPlayerPred gCbtPhased cbtEnv p1 .isDefendingPlayer
  mustHold "3b_phasedOutAttachmentAndEvalExprLki"
    ((match phHostView? with | some (.lki _) => true | _ => false) &&
     phEqCount == 1 &&
     phHasAttEval &&
     phCoreHasAtt &&
     phEvalAttachedTo &&
     phCoreAttachedHost &&
     EvalExpr.evalValue gAttPhased { controller := p0, sourceId := some attHostId }
       (.count (.inZones .battlefield (.all #[.hasSubtype (.literal .equipment), .attachedTo .this]))) == 1) &&
  mustHold "3b_phaseOutPreRemoveFromCombatLki"
    (cbtPhasedSnap?.any (fun eo => eo.attacking && eo.attackingTarget == some (.player p1)) &&
     cbtEvalAttacking &&
     cbtCoreAttacking &&
     cbtDefendingPlayer) &&
  mustHold "3.replay" (replayOk #[gAttPhased, gCbtPhased])

end Part18G3


end Phase52Item3EventAlignment

section Phase52Item4EventAlignment

private def isOptChooseX52 (a? : Option Action) (n : Nat) : Bool :=
  match a? with
  | some (.chooseX k) => k == n
  | _ => false

private def isOptAnnounceKickerTrue52 (a? : Option Action) : Bool :=
  match a? with
  | some (.announceAlternativeCast true) => true
  | _ => false

namespace Part18G4

private def p0 : PlayerId := ⟨0⟩

private def gBase := emptyHand miniAfterDraw p0

#guard
  -- 4a(i) & 4a(iv)(a). `ManaAbilities.addTapManaToPool` / `TapManaChoice.applyToPool` provenance
  --                    & `Casting.tapPreservesPostManaCosts` unpaid `prop.tapSource`:
  let trLandDef : CardDef := {
    name := "P52i4 TreasureLand"
    types := #[.artifact, .land]
    subtypes := #[.treasure]
    activatedAbilities := #[ActivatedAbility.manaAbility (.fixedOne (.colored .red))]
  }
  let gTrTap0 := addPermanent gBase trLandDef p0 p0
  let trLandObj := (gTrTap0.permanentsOf p0)[0]!
  let poolFromAddTap := gTrTap0.addTapManaToPool ManaPool.empty trLandObj (.colored .red)
  let tapChoicesTr := gTrTap0.tapChoicesForSource trLandObj #[.colored .red] (ManaCost.ofColor .red)
  let poolFromChoice := (tapChoicesTr[0]!).applyToPool ManaPool.empty
  let tapEnchDef : CardDef := {
    name := "P52i4 ManaEnch"
    types := #[.enchantment]
    activatedAbilities := #[
      ActivatedAbility.manaAbility (.fixedOne .colorless),
      { cost := CostSpec.ofItems #[.mana (ManaCost.ofGeneric 1), .tapSelf], effect := Effect.gainLife 2 }
    ]
  }
  let gEnch0 := addPermanent (addPermanent gBase tapEnchDef p0 p0) forest p0 p0
  let enchObj := (gEnch0.permanentsOf p0).find? (·.name == tapEnchDef.name) |>.get!
  let forestObj := (gEnch0.permanentsOf p0).find? (·.name == forest.name) |>.get!
  let propEnch : ProposedSpell := {
    caster := p0
    cost := ManaCost.ofGeneric 1
    spellId := ⟨987654⟩
    original := enchObj
    originalSnapshot := gEnch0.snapshot enchObj
    kind := .activatedAbility
    sourceId := some enchObj.id
    activation := some tapEnchDef.activatedAbilities[1]!
    tapSource := true
  }
  let enchSourcesAll := #[(enchObj, #[ManaType.colorless]), (forestObj, #[ManaType.colored .green])]
  let enchSourcesOnly := #[(enchObj, #[ManaType.colorless])]
  mustHold "4a_addTapManaAndChoiceProvenance"
    (poolFromAddTap.units.size == 1 &&
     poolFromAddTap.units[0]!.source == some trLandObj.id &&
     poolFromAddTap.units[0]!.fromTreasure &&
     poolFromChoice.units.size == 1 &&
     poolFromChoice.units[0]!.source == some trLandObj.id &&
     poolFromChoice.units[0]!.fromTreasure) &&
  mustHold "4a_enchTapPreservesEmpty" (gEnch0.tapPreservesPostManaCosts p0 propEnch #[]) &&
  mustHold "4a_enchTapPreservesSelfFalse" (!gEnch0.tapPreservesPostManaCosts p0 propEnch #[enchObj.id]) &&
  mustHold "4a_enchSubsetAllTrue" (gEnch0.hasCostPreservingPaymentSubset ManaPool.empty (ManaCost.ofGeneric 1) enchSourcesAll {} (some (p0, propEnch))) &&
  mustHold "4a_enchSubsetOnlyFalse" (!gEnch0.hasCostPreservingPaymentSubset ManaPool.empty (ManaCost.ofGeneric 1) enchSourcesOnly {} (some (p0, propEnch))) &&
  mustHold "4.replay" (replayOk #[gTrTap0, gEnch0])

#guard
  -- 4a(iv)(b). `Casting.hasCostPreservingPaymentSubset` `.tapObjects` + `teamworkCreatures`:
  let tapEnchPickAb : ActivatedAbility := {
    cost := CostSpec.ofItems #[
      .mana (ManaCost.ofGeneric 1),
      .tapObjects (.count (.const 1)) (.all #[.hasType .enchantment, .tapped false, .controlledBy .you])
    ]
    effect := Effect.gainLife 1
  }
  let tapEnchPickDef : CardDef := {
    name := "P52i4 PickEnch"
    types := #[.enchantment]
    activatedAbilities := #[
      ActivatedAbility.manaAbility (.fixedOne .colorless),
      tapEnchPickAb
    ]
  }
  let gEnchPick1 := addPermanent gBase tapEnchPickDef p0 p0
  let enchPickA := (gEnchPick1.permanentsOf p0)[0]!
  let propEnchPick1 : ProposedSpell := {
    caster := p0
    cost := ManaCost.ofGeneric 1
    spellId := ⟨987655⟩
    original := enchPickA
    originalSnapshot := gEnchPick1.snapshot enchPickA
    kind := .activatedAbility
    sourceId := some enchPickA.id
    activation := some tapEnchPickAb
  }
  let gEnchPick2 := addPermanent gEnchPick1 tapEnchPickDef p0 p0
  let enchPickB := (gEnchPick2.permanentsOf p0)[1]!
  let dorkDef : CardDef := {
    creature "P52i4 Dork" ManaCost.empty #[.elf] 1 1 with
    keywords := #[Keyword.haste]
    activatedAbilities := #[ActivatedAbility.manaAbility (.fixedOne (.colored .green))]
  }
  let gDork0 := addPermanent (addPermanent gBase dorkDef p0 p0) dorkDef p0 p0
  let dorkA := (gDork0.permanentsOf p0)[0]!
  let dorkB := (gDork0.permanentsOf p0)[1]!
  let gDork1 := insertObject gDork0 { name := "P52i4 TwSpell", manaCost := ManaCost.ofColor .green, types := #[.sorcery], spellAbility := some { effect := Effect.gainLife 1 } } p0 (.hand p0)
  let gDorkProp := mustApply gDork1 p0 (.cast (gDork1.player p0).hand.back!)
  let propTwDork := { gDorkProp.proposedSpell.get! with teamworkPaid := true, teamworkCreatures := #[dorkA.id] }
  let dorkSources := #[(dorkA, #[ManaType.colored .green]), (dorkB, #[ManaType.colored .green])]
  mustHold "4a_enchTapObjectsOnlyFalse" (!gEnchPick1.hasCostPreservingPaymentSubset ManaPool.empty (ManaCost.ofGeneric 1) #[(enchPickA, #[ManaType.colorless])] {} (some (p0, propEnchPick1))) &&
  mustHold "4a_enchTapObjectsTwoTrue" (gEnchPick2.hasCostPreservingPaymentSubset ManaPool.empty (ManaCost.ofGeneric 1) #[(enchPickA, #[ManaType.colorless]), (enchPickB, #[ManaType.colorless])] {} (some (p0, propEnchPick1))) &&
  mustHold "4a_dorkTwSubsetTrue" (gDorkProp.hasCostPreservingPaymentSubset ManaPool.empty (ManaCost.ofColor .green) dorkSources {} (some (p0, propTwDork))) &&
  mustHold "4a_dorkTwOnlyFalse" (!gDorkProp.hasCostPreservingPaymentSubset ManaPool.empty (ManaCost.ofColor .green) #[(dorkA, #[ManaType.colored .green])] {} (some (p0, propTwDork))) &&
  mustHold "4.replay" (replayOk #[gDorkProp])

#guard
  -- 4b(i)-(ii). `Decisions.castAsPartOfResolution` clean-permission `canMorph` gate & `.chooseX` resolution additional cost:
  let morphSorcDef : CardDef := {
    name := "P52i4 ResMorphSorc"
    manaCost := ManaCost.ofGeneric 5
    types := #[.sorcery]
    spellAbility := some { effect := Effect.gainLife 1 }
    keywords := #[.morph (CostSpec.ofGeneric 2)]
  }
  let radagastDef : CardDef := {
    creature "P52i4 FlashGrant" ManaCost.empty #[.wizard] 2 2 with
    staticAbilities := #[StaticAbility.firstCreatureHasFlash]
  }
  let dummyStackInst : CardDef := {
    name := "P52i4 StackDummy"
    manaCost := ManaCost.zero
    types := #[.instant]
    spellAbility := some { effect := Effect.gainLife 1 }
  }
  let gResMorph0 :=
    let g := addPermanent (insertObject (insertObject gBase morphSorcDef p0 .exile) dummyStackInst p0 (.hand p0)) radagastDef p0 p0
    let exId := (g.objects.filter (·.zone == .exile)).back!.id
    let g := g.createEffect
      (.permission (some p0) (.playFromExile exId { player := p0, withoutManaCost := true }) .untilEndOfTurn)
      (cause := some testCause)
    let g := mustApply g p0 (.cast (g.player p0).hand.back!)
    g.addMana p0 .colorless 3
  let resMorphExId := (gResMorph0.objects.filter (·.zone == .exile)).back!.id
  let gResMorphCast :=
    gResMorph0.castAsPartOfResolution p0 resMorphExId (ignoreTiming := false) (withoutManaCost := false)
  let xChoiceSpellDef : CardDef := {
    name := "P52i4 XChoice"
    manaCost := ⟨#[.x, .colored .red]⟩
    types := #[.sorcery]
    spellAbility := some {
      effect := Effect.gainLife 1
      additionalCosts := #[AdditionalCostSpec.mandatory (CostSpec.sacrificeArtifactOrCreatureOrPayGeneric 2)]
    }
  }
  let gResX0 :=
    (insertObject gBase xChoiceSpellDef p0 .exile).addMana p0 (.colored .red) 1 |>.addMana p0 .colorless 4
  let resXExId := (gResX0.objects.filter (·.zone == .exile)).back!.id
  let gResXPrompt :=
    gResX0.castAsPartOfResolution p0 resXExId (ignoreTiming := true) (withoutManaCost := false)
  let agResXChoice := Agent.choose gResXPrompt p0
  mustHold "4b_castAsPartOfResolutionCleanPermMorph"
    (gResMorphCast.stack.size == 2 &&
     gResMorphCast.proposedSpell.isSome) &&
  mustHold "4b_agentChooseXResolutionCastAdditionalCost"
    (gResXPrompt.pending == .chooseX p0 &&
     isOptChooseX52 agResXChoice 2) &&
  mustHold "4.replay" (replayOk #[gResMorphCast, gResXPrompt])

#guard
  let p1 : PlayerId := ⟨1⟩
  -- 4b(iii)-(iv). `Agent.choose` `.chooseKicker` `preSpell` affordability & Sneak `sneakAttacker` sacrifice exclusion:
  let notFromHandRedDef : CardDef := {
    name := "P52i4 ExileDiscount"
    types := #[.enchantment]
    staticAbilities := #[
      .costModifier none (.spells .you .anyObject none (some .hand) #[.battlefield]) (.reduceGeneric (.const 3))
    ]
  }
  let morphChoiceHandDef : CardDef := {
    creature "P52i4 MorphChoice" (ManaCost.ofGeneric 3) #[.beast] 4 4 with
    keywords := #[.morph (CostSpec.ofGeneric 2)]
    spellAbility := some {
      additionalCosts := #[AdditionalCostSpec.mandatory (CostSpec.sacrificeArtifactOrCreatureOrPayGeneric 2)]
    }
  }
  let gPreSpell0 :=
    (addPermanent (insertObject gBase morphChoiceHandDef p0 (.hand p0)) notFromHandRedDef p0 p0).addMana p0 .colorless 3
  let gPreSpellKicker := mustApply gPreSpell0 p0 (.cast (gPreSpell0.player p0).hand.back!)
  let agPreSpellChoice := Agent.choose gPreSpellKicker p0
  let sneakMandSacDef : CardDef := {
    bear with
    name := "P52i4 SneakMandSac"
    manaCost := ManaCost.ofGeneric 4
    spellAbility := some { additionalCosts := #[AdditionalCostSpec.mandatory CostSpec.sacrificeCreature] }
    keywords := #[.sneak CostSpec.empty]
  }
  let sneakChoiceSacDef : CardDef := {
    bear with
    name := "P52i4 SneakChoiceSac"
    manaCost := ManaCost.ofGeneric 4
    spellAbility := some {
      additionalCosts := #[AdditionalCostSpec.mandatory (CostSpec.sacrificeArtifactOrCreatureOrPayGeneric 2)]
    }
    keywords := #[.sneak CostSpec.empty]
  }
  let gSnkBase :=
    let g := addPermanent (insertObject (insertObject gBase sneakMandSacDef p0 (.hand p0)) sneakChoiceSacDef p0 (.hand p0)) bear p0 p0
    let atkId := (g.permanentsOf p0)[0]!.id
    let g := g.beginStep .declareAttackers
    let g := mustApply g p0 (.declareAttackers #[atkId] none #[] #[])
    let g := g.advanceStep
    mustApply g p1 (.declareBlockers #[])
  let snkAtkId := (gSnkBase.permanentsOf p0)[0]!.id
  let snkMandId := ((gSnkBase.player p0).hand.filter (fun id => (gSnkBase.object! id).name == sneakMandSacDef.name))[0]!
  let snkChoiceId := ((gSnkBase.player p0).hand.filter (fun id => (gSnkBase.object! id).name == sneakChoiceSacDef.name))[0]!
  let snkMandRejected := !(gSnkBase.apply p0 (.castWithSneak snkMandId snkAtkId)).isOk
  let gSnkChoicePrompt := mustApply gSnkBase p0 (.castWithSneak snkChoiceId snkAtkId)
  let snkChoiceProp := gSnkChoicePrompt.proposedSpell.get!
  let snkAnnounceSacRejected := !(gSnkChoicePrompt.apply p0 (.chooseAdditionalCost false)).isOk
  mustHold "4b_agentChooseKickerPreSpellNotFromHand"
    (gPreSpellKicker.pending == .chooseAlternativeCast p0 .morph &&
     isOptAnnounceKickerTrue52 agPreSpellChoice) &&
  mustHold "4b_sneakAttackerSacrificeExclusion"
    (snkMandRejected &&
     gSnkChoicePrompt.additionalCostChoosesGeneric p0 snkChoiceProp &&
     snkAnnounceSacRejected &&
     (gSnkBase.mandatorySacrificeError? p0 snkMandId sneakMandSacDef (excludeExtra? := some snkAtkId)).isSome) &&
  mustHold "4.replay" (replayOk #[gPreSpellKicker, gSnkChoicePrompt])

end Part18G4


end Phase52Item4EventAlignment

end Mtg.Engine.EventTests.Shard3
