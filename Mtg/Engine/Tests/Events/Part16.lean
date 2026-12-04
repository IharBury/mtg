import Mtg.Engine.Agent
import Mtg.Engine.Tests.Builders
import Mtg.Engine.Tests.Events.Common

namespace Mtg.Engine.EventTests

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

#guard
  -- 4b(ii). Explicit `chosenX = some 0` precedence over permanent `sourceId` `chosenXOf? == some 5`
  --         across unified `Interpreter` (`warriorsX`, `applyUnifiedAbility`),
  --         `TaskFrame.interp`, `WorkStep.continueSpellModes`, `acceptMay`, `chooseMode`, and `Instruction.addMana`:
  let xHydraPermDef : CardDef :=
    creature "P50i4 XSourceHydra" { symbols := #[.x] } #[.hydra] 3 3
  let gXSrc0 := (insertObject gBase xHydraPermDef p0 (.hand p0)).addMana p0 .colorless 5
  let gXSrcCast :=
    mustApply (mustApply (mustApply gXSrc0 p0 (.cast (gXSrc0.player p0).hand.back!)) p0 (.chooseX 5)) p0 .pay
  let gXSrcBf := mustApply (mustApply (mustApply gXSrcCast p0 .pass) p1 .pass) p2 .pass
  let xSrcId := (gXSrcBf.permanentsOf p0).find? (·.name == xHydraPermDef.name) |>.get!.id
  let srcHasX5 := gXSrcBf.chosenXOf? xSrcId == some 5
  -- 1. Unified `Interpreter` (`createTokens` Warriors with `ValueExpr.chosenX`):
  let warriorsEff : Effect := {
    body := Instruction.createTokens .warrior .chosenX
  }
  let gWarriorsZero := gXSrcBf.applyEffect p0 warriorsEff #[] (chosenX := some 0) (sourceId := some xSrcId)
  let gWarriorsFallback := gXSrcBf.applyEffect p0 warriorsEff #[] (chosenX := none) (sourceId := some xSrcId)
  let countWarriors (g : Game) : Nat :=
    ((g.permanentsOf p0).filter (fun o => g.hasSubtype o .warrior || o.name.contains "Warrior")).size
  -- 2. `applyUnifiedAbility`:
  let loseXEff : Effect := {
    body := Instruction.loseLife .chosenX .opponents
  }
  let gAbZero :=
    gXSrcBf.applyAbilityEffect p0 loseXEff #[] (sourceId := some xSrcId) (chosenX := some 0)
  let gAbFallback :=
    gXSrcBf.applyAbilityEffect p0 loseXEff #[] (sourceId := some xSrcId) (chosenX := none)
  -- 3. `TaskFrame.interp` (`chosenX := 0`, `lastKnownToughness := some 7`):
  --    On-battlefield `xSrcId` (`3/3`) deals `0 + 3 = 3` (`20 -> 17`, proving `chosenX = 0` beats
  --    `xSrcId`'s `chosenXOf? = some 5` and is not swapped with `lastKnownToughness = some 7`), and
  --    off-battlefield (`sourceId := none`) deals `0 + 7 = 7` (`20 -> 13`, proving `lastKnownToughness`
  --    is preserved in its own slot):
  let loseXAndTghQueue : Array Instruction := #[
    Instruction.loseLife .chosenX .opponents,
    Instruction.loseLife (.objectStat .toughness .this) .opponents
  ]
  let gContAbZero :=
    (gXSrcBf.pushTask
      (.interp {
        ctx := { controller := p0, sourceId := some xSrcId, chosenX := 0, lastKnownPower := some 4, lastKnownToughness := some 7 }
        queue := loseXAndTghQueue
        stack := #[]
      })).runUntilIdleOrPrompt 0
  let gContAbLkiZero :=
    (gXSrcBf.pushTask
      (.interp {
        ctx := { controller := p0, sourceId := none, chosenX := 0, lastKnownPower := some 4, lastKnownToughness := some 7 }
        queue := loseXAndTghQueue
        stack := #[]
      })).runUntilIdleOrPrompt 0
  -- 4. `WorkStep.continueSpellModes` (`chosenX := some 0`, `sourceId := some xSrcId`):
  let gContModesZero :=
    (gXSrcBf.pushTask
      (.work (.continueSpellModes p0 #[loseXEff] #[] false false false (some 0) (some xSrcId)))).runUntilIdleOrPrompt 0
  -- 5. `acceptMay` & `chooseMode` (`chosenX := some 0`, `sourceId := some xSrcId`):
  let mayXEff : Effect := {
    body := Instruction.may .you none (Instruction.loseLife .chosenX .opponents)
  }
  let gMayZero :=
    mustApply (gXSrcBf.applyEffect p0 mayXEff #[] (chosenX := some 0) (sourceId := some xSrcId)) p0 .accept
  let orXEff : Effect := {
    body := .chooseModes {
      modes := #[{ body := Instruction.loseLife .chosenX .opponents }, { body := Instruction.gainLifeFixed 1 }]
      chooseAtResolution := true
    }
  }
  let gOrPromptZero :=
    gXSrcBf.applyEffect p0 orXEff #[] (chosenX := some 0) (sourceId := some xSrcId)
  let gOrZero :=
    match gOrPromptZero.apply p0 (.chooseMode 0) with
    | .ok g' => g'
    | .error msg => panic! s!"chooseMode failed: {msg}"
  -- 6. Unified `Instruction.addMana` (`chosenX := some 0` vs `chosenX := none` fallback):
  let addManaXEff : Effect := {
    body := Instruction.addMana { spec := .sequence #[(.colorless, .chosenX)] }
  }
  let gAddManaZero :=
    gXSrcBf.applyAbilityEffect p0 addManaXEff #[] (sourceId := some xSrcId) (chosenX := some 0)
  let gAddManaFallback :=
    gXSrcBf.applyAbilityEffect p0 addManaXEff #[] (sourceId := some xSrcId) (chosenX := none)
  mustHold "4b.unlessPaysResCtxAndChosenXZero" (mustHold "4b_chosenXZeroPrecedenceOverSourceId"
      (srcHasX5 &&
       countWarriors gWarriorsZero == 0 &&
       countWarriors gWarriorsFallback == 5 &&
       (gAbZero.player p1).life == 20 &&
       (gAbFallback.player p1).life == 15 &&
       (gContAbZero.player p1).life == 17 &&
       (gContAbLkiZero.player p1).life == 13 &&
       (gContModesZero.player p1).life == 20 &&
       (gMayZero.player p1).life == 20 &&
       (gOrZero.player p1).life == 20 &&
       (gAddManaZero.player p0).manaPool.total == 0 &&
       (gAddManaFallback.player p0).manaPool.total == 5)) &&
  mustHold "4.replay" (replayOk #[gXSrcBf]) &&
  mustHold "4.replay" (replayOk #[gWarriorsZero]) &&
  mustHold "4.replay" (replayOk #[gWarriorsFallback]) &&
  mustHold "4.replay" (replayOk #[gAbZero]) &&
  mustHold "4.replay" (replayOk #[gAbFallback]) &&
  mustHold "4.replay" (replayOk #[gContAbZero]) &&
  mustHold "4.replay" (replayOk #[gContAbLkiZero]) &&
  mustHold "4.replay" (replayOk #[gContModesZero]) &&
  mustHold "4.replay" (replayOk #[gMayZero]) &&
  mustHold "4.replay" (replayOk #[gOrZero]) &&
  mustHold "4.replay" (replayOk #[gAddManaZero]) &&
  mustHold "4.replay" (replayOk #[gAddManaFallback])

end Part16G4

end Phase50Item4EventAlignment

end Mtg.Engine.EventTests
