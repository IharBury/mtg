import Mtg.Engine.Agent
import Mtg.Engine.Tests.Builders
import Mtg.Engine.Tests.Events.Common

-- Merged from Part14.lean
namespace Mtg.Engine.EventTests.Shard1
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

section Phase48Item1EventAlignment

namespace Part14G1

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def p3 : PlayerId := ⟨3⟩

private def g4 :=
  (miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })).change
    (.addPlayer { id := p3, name := "Jace" })

private def zeroInstDef : CardDef := {
  name := "P48i1 ZeroBolt"
  manaCost := ManaCost.zero
  types := #[.instant]
  spellAbility := some { effect := Effect.gainLife 1 }
}

private def legBearDef : CardDef := { bear with name := "P48i1 LegBear", supertypes := #[.legendary] }

-- 1a(i). `Entering.completeActiveResolutions` preserves `continuations` when a `.interp` task is queued
--        or `proposedSpell.isNone && (pendingMayCastFromExile.isSome || pendingFreeCopies.isSome)` holds:
private def gEx0 := insertObject g4 zeroInstDef p0 .exile

private def exCardId := (gEx0.objects.filter (fun (o : GameObject) => o.zone == Zone.exile)).back!.id

-- 1a(ii). `Leaving.playerLeavesGameCore` / `Concede.stepConcedeTail` reopen deferred exile casts
--         when `!wasAbortedProposal` and an enclosing `.driver (.receivePriority p0)` sits on `g.tasks`:
private def payGen (q : PlayerId) (n : Nat) : Pending :=
  .resolutionChoice q (.chooseBool s!"may pay \{{n}}"
    (cost? := some (CostSpec.ofGeneric n))
    (defaultAns := .payManaForAgent) (kind := .interp true none))

-- 1a(iii). `finishAndGrantPriority`, `finishResolutionChoice`, `afterWardResolved`, `chooseReplacement`,
--          `afterTriggerTargetsChosen`, and `receivePriority` reopen deferred exile/copy prompts
--          AHEAD of `triggerNeedingTargets`, and cease uncast `pendingFreeCopies` (`castsLeft == 0`):
private def gAnchorBase := addPermanent gEx0 ({ name := "P48i1 Anchor", types := #[.artifact] }) p0 p0

private def tgtAnchor := (gAnchorBase.permanentsOf p0).back!

-- `afterWardResolved` (`Pending.payWard` declined) reopens `pendingMayCastFromExile`:
private def wardPermDef : CardDef := { bear with name := "P48i1 WardBear", keywords := #[.ward (CostSpec.ofGeneric 2)] }

private def tgtBoltDef : CardDef := {
  name := "P48i1 Bolt"
  manaCost := ManaCost.zero
  types := #[.instant]
  spellAbility := some { effect := { targets := .creature, body := Instruction.gainLifeFixed 1 } }
}

private def gWard0 := insertObject (addPermanent gEx0 wardPermDef p1 p1) tgtBoltDef p0 (.hand p0)

private def wardCreatureId := (gWard0.permanentsOf p1)[0]!.id

private def gWardCast :=
  mustApply (mustApply gWard0 p0 (.cast (gWard0.player p0).hand.back!)) p0 (.target (.permanent wardCreatureId))

private def gWardTriggered := mustApply (mustApply (mustApply (mustApply gWardCast p0 .pass) p1 .pass) p2 .pass) p3 .pass

-- 1b. `StateBasedActions.checkSBACountedWithLeaves` / `runSbaFixpointCore` stacked-prompt &
--     post-close batch flush preservation + `ConcedeTailState.wasAssigningCombatDamage` runtime guards:
private def gLegBase := addPermanent (addPermanent g4 legBearDef p0 p0) legBearDef p0 p0

#guard
  let frameWithCtx : ContinuationFrame := { resolvingContext := some (none, p0) }
  let gMayThenHold :=
    (gEx0.changes #[
      .pushContinuationFrame frameWithCtx,
      .pushTask (.interp { ctx := { controller := p0 }, queue := #[Instruction.gainLifeFixed 1], stack := #[] })
    ]).completeActiveResolutions
  let gDefExHold :=
    (gEx0.changes #[
      .pushContinuationFrame frameWithCtx,
      .continuation (.pendingMayCastFromExile (some (p0, #[exCardId], 1))) ]).completeActiveResolutions
  let gDefCopyHold :=
    (gEx0.changes #[
      .pushContinuationFrame frameWithCtx,
      .continuation (.pendingFreeCopies (some (p0, #[exCardId], 3, 1))) ]).completeActiveResolutions
  let gLeaveNonFra0 :=
    gEx0.changes #[
      .pushContinuationFrame {},
      .continuation (.pendingMayCastFromExile (some (p0, #[exCardId], 1))),
      .pushTask (.driver (.receivePriority p0)),
      .pending (payGen p2 1) ]
  let gLeaveNonFraReopened := mustApply gLeaveNonFra0 p2 .concede
  mustHold "1a.completeActiveResAndDeferredReopen" (mustHold "1a_completeActiveResolutionsPreservesFrames"
      (gMayThenHold.continuations.size == 1 &&
       gDefExHold.continuations.size == 1 &&
       gDefCopyHold.continuations.size == 1)) &&
  mustHold "1.replay"
    (replayOk #[gMayThenHold]) &&
  mustHold "1.replay"
    (replayOk #[gDefExHold]) &&
  mustHold "1.replay"
    (replayOk #[gDefCopyHold]) &&
  mustHold "1a.completeActiveResAndDeferredReopen" (mustHold "1a_leaveNonFraReopen"
      (gLeaveNonFraReopened.pending == .resolutionChoice p0 (.castDuringResolution (.exileCasts #[exCardId] 1)) &&
       gLeaveNonFraReopened.pendingMayCastFromExile.isNone)) &&
  mustHold "1.replay"
    (replayOk #[gLeaveNonFraReopened])

#guard
  let bigSorcDef : CardDef := {
    name := "P48i1 HugeSorc"
    manaCost := ManaCost.ofGeneric 6
    types := #[.sorcery]
    spellAbility := some { effect := Effect.gainLife 1 }
  }
  let tgtTrigAb : TriggeredAbility :=
    TriggeredAbility.mkTrigger (.gainLife .you)
      { targets := .player, body := Instruction.gainLifeFixed 1 (.target 0) }
  let gExAndTrig :=
    gAnchorBase.putTriggeredAbilityOnStack p0 tgtAnchor tgtTrigAb "triggers" (eventCause := some testCause)
  let gFgpBeforeTrig :=
    (gExAndTrig.changes #[
      .pushContinuationFrame {},
      .continuation (.pendingMayCastFromExile (some (p0, #[exCardId], 1))) ]).finishAndGrantPriority p2
  let gFfcBeforeTrig :=
    (gExAndTrig.changes #[
      .pushContinuationFrame {},
      .continuation (.pendingMayCastFromExile (some (p0, #[exCardId], 1))) ]).finishResolutionChoice
  let gCopyBase := insertObject gAnchorBase bigSorcDef p0 (.hand p0)
  let (gCopyEx0, copyExId) :=
    gCopyBase.move (gCopyBase.player p0).hand.back! .exile none (isCopy := some true) (cause := some testCause)
  let gCopyExAndTrig :=
    gCopyEx0.putTriggeredAbilityOnStack p0 tgtAnchor tgtTrigAb "triggers" (eventCause := some testCause)
  let gRecvCeaseThenTrig :=
    (gCopyExAndTrig.changes #[
      .pushContinuationFrame {},
      .continuation (.pendingFreeCopies (some (p0, #[copyExId], 0, 0))) ]).receivePriority p2
  mustHold "1a_reopenAheadOfTriggerTargetsAndCeaseCopies"
    (gFgpBeforeTrig.pending == .resolutionChoice p0 (.castDuringResolution (.exileCasts #[exCardId] 1)) &&
     gFgpBeforeTrig.queuedPriorityRecipient? == some p2 &&
     gFfcBeforeTrig.pending == .resolutionChoice p0 (.castDuringResolution (.exileCasts #[exCardId] 1)) &&
     (gRecvCeaseThenTrig.findObject? copyExId).isNone &&
     gRecvCeaseThenTrig.pending == .chooseTargets p0 &&
     gRecvCeaseThenTrig.queuedPriorityRecipient? == some p2) &&
  mustHold "1.replay" (replayOk #[gFgpBeforeTrig, gFfcBeforeTrig, gRecvCeaseThenTrig])

#guard
  let tgtTrigAb : TriggeredAbility :=
    TriggeredAbility.mkTrigger (.gainLife .you)
      { targets := .player, body := Instruction.gainLifeFixed 1 (.target 0) }
  let gExAndTrig :=
    gAnchorBase.putTriggeredAbilityOnStack p0 tgtAnchor tgtTrigAb "triggers" (eventCause := some testCause)
  let gTrigTargetReady := gExAndTrig.receivePriority p2
  let gAfterTrigTgtReopen :=
    mustApply
      (gTrigTargetReady.changes #[
        .pushContinuationFrame {},
        .continuation (.pendingMayCastFromExile (some (p0, #[exCardId], 1))) ])
      p0 (.target (.player p1))
  let gWardAfterDecline :=
    mustApply
      (gWardTriggered.changes #[
        .pushContinuationFrame {},
        .continuation (.pendingMayCastFromExile (some (p0, #[exCardId], 1))) ])
      p0 .decline
  let oddEvenDef : CardDef := {
    name := "P48i1 OddStatue"
    types := #[.artifact]
    staticAbilities := #[.asEntersChooseOddEven]
  }
  let gRep0 := insertObject gEx0 oddEvenDef p0 (.hand p0)
  let (gRepPaused, _) := gRep0.putOntoBattlefield (gRep0.player p0).hand.back! p0 (cause := some testCause)
  let gRepReopened :=
    mustApply
      (gRepPaused.changes #[
        .pushContinuationFrame {},
        .continuation (.pendingMayCastFromExile (some (p0, #[exCardId], 1))) ])
      p0 (.chooseMode 0)
  mustHold "1a_reopenAfterTrigWardAndReplacement"
    (gAfterTrigTgtReopen.pending == .resolutionChoice p0 (.castDuringResolution (.exileCasts #[exCardId] 1)) &&
     gWardAfterDecline.pending == .resolutionChoice p0 (.castDuringResolution (.exileCasts #[exCardId] 1)) &&
     gRepReopened.pending == .resolutionChoice p0 (.castDuringResolution (.exileCasts #[exCardId] 1))) &&
  mustHold "1.replay" (replayOk #[gAfterTrigTgtReopen, gWardAfterDecline, gRepReopened])

#guard
  -- 1a(iv). `afterWardResolved` with `.interp` + `pendingMayCastFromExile.isSome` runs `.interp`,
  --         reopens `.resolutionChoice`, and chains `.driver .afterWard` on `g.tasks` instead of looping;
  --         `afterTriggerTargetsChosen` consumes only `.chooseTargets _` and defers reopen while `pending != .none || afterRandom != .none`:
  let interpWaitP0 : InterpState := {
    ctx := { controller := p0, sourceId := some tgtAnchor.id }
    queue := #[Instruction.gainLifeFixed 4]
    stack := #[]
  }
  let gWardTrigSeqReopen :=
    mustApply
      (gWardTriggered.changes #[
        .pushContinuationFrame { pendingMayCastFromExile := some (p0, #[exCardId], 1) },
        .pushTask (.interp interpWaitP0) ])
      p0 .decline
  let gWardTrigSeqFinished := mustApply gWardTrigSeqReopen p0 .decline
  let gTrigKeepNonTargetPending :=
    (gEx0.changes #[
      .pushContinuationFrame { pendingMayCastFromExile := some (p0, #[exCardId], 1) },
      .pending (payGen p0 1) ]).afterTriggerTargetsChosen
  let gTrigKeepAfterRandom :=
    (gEx0.changes #[
      .pushContinuationFrame { pendingMayCastFromExile := some (p0, #[exCardId], 1) },
      .pending (.chooseTargets p0),
      .afterRandom (.gainLife p0 2) ]).afterTriggerTargetsChosen
  mustHold "1a.completeActiveResAndDeferredReopen" (mustHold "1a_wardTrigSeqReopenAndAfterTrigIdleGuard"
      (gWardTrigSeqReopen.pending == .resolutionChoice p0 (.castDuringResolution (.exileCasts #[exCardId] 1)) &&
       gWardTrigSeqReopen.pendingMayCastFromExile.isNone &&
       gWardTrigSeqReopen.topInterp?.isNone &&
       gWardTrigSeqReopen.tasks.contains (.driver .afterWard) &&
       (gWardTrigSeqReopen.player p0).life == 24 &&
       gWardTrigSeqFinished.pending == .none &&
       (gWardTrigSeqFinished.player p0).life == 24 &&
       gWardTrigSeqFinished.tasks.isEmpty &&
       gTrigKeepNonTargetPending.pending == payGen p0 1 &&
       gTrigKeepNonTargetPending.pendingMayCastFromExile.isSome &&
       gTrigKeepAfterRandom.pending == .none &&
       gTrigKeepAfterRandom.afterRandom == .gainLife p0 2 &&
       gTrigKeepAfterRandom.pendingMayCastFromExile.isSome)) &&
  mustHold "1.replay"
    (replayOk #[gWardTrigSeqFinished])

#guard
  let legIds := ((gLegBase.permanentsOf p0).filter (·.name == legBearDef.name)).map (·.id)
  let gSbaFold0 :=
    ((gLegBase.record (GameEvent.playerLost gLegBase.turnNumber p2 .lifeZeroOrLess)).record
      (GameEvent.playerLost gLegBase.turnNumber p3 .lifeZeroOrLess)).changes #[
      .pushContinuationFrame {},
      .pushTask (.work (.gainLife p0 9 (some testCause))),
      .pushTask (.sbaFixpoint { savedPending := some (payGen p0 2), departed := #[p2] }) ]
  let (gSbaFold1, _, _) :=
    gSbaFold0.checkSBACountedWithLeaves (savedIn := some (payGen p0 4)) (departedIn := #[p3])
  let gSbaFoldStep1 := mustApply gSbaFold1 p0 (.keepLegend legIds[0]!)
  let gSbaFoldStep2 := mustApply gSbaFoldStep1 p0 .decline
  let gSbaFoldDone := mustApply gSbaFoldStep2 p0 .decline
  mustHold "1b.sbaFixpointAndCombatGuards" (mustHold "1b_checkSBACountedFoldTail"
      (gSbaFoldStep1.pending == payGen p0 4 &&
       gSbaFoldStep2.pending == payGen p0 2 &&
       gSbaFoldDone.pending == .none &&
       (gSbaFoldDone.player p0).life == 29 &&
       (gSbaFoldDone.player p2).leftTheGame &&
       (gSbaFoldDone.player p3).leftTheGame)) &&
  mustHold "1.replay"
    (replayOk #[gSbaFoldDone])

#guard
  -- Invalidated first legend group flushes only through `.closeBatch curBid` and repauses on the second
  -- legend group while keeping lower queued `.work` / `.sbaFixpoint` frames intact on `g.tasks`:
  let legHero48Def : CardDef := { hero with supertypes := #[.legendary] }
  let gTwoGrp48Base :=
    addPermanent
      (addPermanent gLegBase legHero48Def p0 p0)
      legHero48Def p0 p0
  let gTwoGrp48Paused := gTwoGrp48Base.checkSBA
  let firstGrp48Ids :=
    match gTwoGrp48Paused.pending with | .chooseLegend _ _ ids => ids | _ => #[]
  let closeFrame48 : TaskFrame :=
    (gTwoGrp48Paused.tasks.find? fun | .work (.closeBatch ..) => true | _ => false).getD (.sbaFixpoint {})
  let mkPushedOuterRepauseInv (lowerTasks : Array TaskFrame) : Game :=
    let (gInv, _) :=
      (gTwoGrp48Paused.changes #[
        .pushContinuationFrame {},
        .setTasks (lowerTasks.push closeFrame48)
      ]).move firstGrp48Ids[0]! .exile none (cause := some testCause)
        (suppressInteractive := true)
    gInv
  let gRepOuterLeaveInv :=
    mkPushedOuterRepauseInv #[
      .work (.gainLife p0 5 (some testCause)),
      .sbaFixpoint { departed := #[p2] } ]
  let (gRepOuterLeaveMid, repOuterLeaveSt, repOuterLeaveDoneFlg) :=
    gRepOuterLeaveInv.runSbaFixpointCore {}
  let secondKeep48Id :=
    match gRepOuterLeaveMid.pending with | .chooseLegend _ _ ids => ids[0]! | _ => ⟨999999⟩
  let gRepOuterLeaveDone := mustApply gRepOuterLeaveMid p0 (.keepLegend secondKeep48Id)
  let gRepOuterSbaInv :=
    mkPushedOuterRepauseInv #[
      .work (.gainLife p0 6 (some testCause)),
      .sbaFixpoint {} ]
  let (gRepOuterSbaMid, repOuterSbaSt, repOuterSbaDoneFlg) :=
    gRepOuterSbaInv.runSbaFixpointCore {}
  let gRepOuterSbaDone := mustApply gRepOuterSbaMid p0 (.keepLegend secondKeep48Id)
  let gRepOuterPlainInv :=
    mkPushedOuterRepauseInv #[.work (.gainLife p0 8 (some testCause))]
  let (gRepOuterPlainMid, repOuterPlainSt, repOuterPlainDoneFlg) :=
    gRepOuterPlainInv.runSbaFixpointCore { departed := #[p2] }
  let gRepOuterPlainDone := mustApply gRepOuterPlainMid p0 (.keepLegend secondKeep48Id)
  mustHold "1b.sbaFixpointAndCombatGuards" (mustHold "1b_pushedOuterRepauseFoldTail"
      (repOuterLeaveSt.didSba && !repOuterLeaveDoneFlg &&
       gRepOuterLeaveMid.tasks.contains (.work (.gainLife p0 5 (some testCause))) &&
       (gRepOuterLeaveDone.player p0).life == 25 &&
       repOuterSbaSt.didSba && !repOuterSbaDoneFlg &&
       gRepOuterSbaMid.tasks.contains (.work (.gainLife p0 6 (some testCause))) &&
       (gRepOuterSbaDone.player p0).life == 26 &&
       repOuterPlainSt.didSba && !repOuterPlainDoneFlg && repOuterPlainSt.departed == #[p2] &&
       gRepOuterPlainMid.tasks.contains (.work (.gainLife p0 8 (some testCause))) &&
       (gRepOuterPlainDone.player p0).life == 28)) &&
  mustHold "1.replay"
    (replayOk #[gRepOuterLeaveDone]) &&
  mustHold "1.replay"
    (replayOk #[gRepOuterSbaDone]) &&
  mustHold "1.replay"
    (replayOk #[gRepOuterPlainDone])

#guard
  -- Stale legend choice with `currentBatch == none` clears `.chooseLegend` and leaves lower tasks untouched:
  let mkStaleLegendFlush (frames : Array TaskFrame) : Game :=
    g4.changes #[
      .pending (.chooseLegend p0 "Stale48" #[⟨999998⟩]),
      .pushContinuationFrame {},
      .setTasks frames ]
  let flushLeaveTasks : Array TaskFrame :=
    #[.work (.gainLife p0 5 (some testCause)), .sbaFixpoint { departed := #[p2] }]
  let (gFlushLeaveNoFold, flushLeaveSt, flushLeaveDoneFlg) :=
    (mkStaleLegendFlush flushLeaveTasks).runSbaFixpointCore {}
  let flushSbaTasks : Array TaskFrame :=
    #[.work (.gainLife p0 6 (some testCause)), .sbaFixpoint {}]
  let (gFlushSbaNoFold, flushSbaSt, flushSbaDoneFlg) :=
    (mkStaleLegendFlush flushSbaTasks).runSbaFixpointCore {}
  let flushPlainTasks : Array TaskFrame := #[.work (.gainLife p0 8 (some testCause))]
  let (gFlushPlainNoFold, flushPlainSt, flushPlainDoneFlg) :=
    (mkStaleLegendFlush flushPlainTasks).runSbaFixpointCore { departed := #[p2] }
  mustHold "1b.sbaFixpointAndCombatGuards" (mustHold "1b_flushPeelPreservesTasksWhenNoBatch"
      (flushLeaveSt.didSba && flushLeaveDoneFlg &&
       gFlushLeaveNoFold.tasks == flushLeaveTasks &&
       ((gFlushLeaveNoFold.runUntilIdleOrPrompt 0).player p0).life == 25 &&
       flushSbaSt.didSba && flushSbaDoneFlg &&
       gFlushSbaNoFold.tasks == flushSbaTasks &&
       ((gFlushSbaNoFold.runUntilIdleOrPrompt 0).player p0).life == 26 &&
       flushPlainSt.didSba && flushPlainDoneFlg && flushPlainSt.departed == #[p2] &&
       gFlushPlainNoFold.tasks == flushPlainTasks &&
       ((gFlushPlainNoFold.runUntilIdleOrPrompt 0).player p0).life == 28))

#guard
  -- Combat-damage `wasAssigningCombatDamage := some true` restores saved prompts first and opens
  -- `.assignCombatDamage` (rather than granting priority) when multi-blocked, whereas idle concedes grant priority:
  let gAtk48 := addPermanent g4 bear p0 p0
  let atk48Id := (gAtk48.permanentsOf p0)[0]!.id
  let gWithAtk48 :=
    gAtk48.record (GameEvent.attacked gAtk48.turnNumber p0 (gAtk48.snapshot (gAtk48.object! atk48Id)) p1)
  let gMultiBlk48_0 := addPermanent (addPermanent gWithAtk48 bear p1 p1) hero p1 p1
  let blk48Ids := (gMultiBlk48_0.permanentsOf p1).map (·.id)
  let gMultiBlk48 :=
    (gMultiBlk48_0.record
      (GameEvent.blockersDeclared gMultiBlk48_0.turnNumber p1
        #[(gMultiBlk48_0.snapshot (gMultiBlk48_0.object! blk48Ids[0]!), atk48Id),
          (gMultiBlk48_0.snapshot (gMultiBlk48_0.object! blk48Ids[1]!), atk48Id)]
        (cause := some (.turnBased .declareBlockers)))).record
      (GameEvent.becameBlocked gMultiBlk48_0.turnNumber
        (gMultiBlk48_0.snapshot (gMultiBlk48_0.object! atk48Id)) blk48Ids
        (cause := some (.turnBased .declareBlockers)))
  let gFcCombatSaved :=
    gMultiBlk48.runConcedeTail { wasAssigningCombatDamage := some true, savedPending := some (payGen p0 1) }
  let gFcCombatPrompt :=
    gMultiBlk48.runConcedeTail { wasAssigningCombatDamage := some true }
  let gCplCombatPrompt :=
    gMultiBlk48.runConcedeTail { remaining := #[p2], wasAssigningCombatDamage := some true }
  let gFcIdleSaved := g4.runConcedeTail { savedPending := some (payGen p0 1) }
  let gFcIdleDone := mustApply gFcIdleSaved p0 .decline
  let eventCombatGuardsOk :=
    gFcCombatSaved.pending == payGen p0 1 &&
    gFcCombatPrompt.pending == .assignCombatDamage p0 true &&
    (gCplCombatPrompt.player p2).leftTheGame &&
    gCplCombatPrompt.pending == .assignCombatDamage p0 true &&
    gFcIdleSaved.pending == payGen p0 1 &&
    gFcIdleDone.pending == .none &&
    gFcIdleDone.priority == p0
  mustHold "1b.sbaFixpointAndCombatGuards" (mustHold "1b_eventCombatDamageGuards" eventCombatGuardsOk)

#guard
  -- 1c(i). Nested `.restorePending .none` LIFO unwinding, delimited `.proposalScope` reversal
  --        undoing speculative life gain & discarding trailing speculative tasks, and enclosing driver handoff:
  let sorc1Def : CardDef := {
    name := "P48i1 Sorc1"
    manaCost := ManaCost.ofGeneric 1
    types := #[.sorcery]
    spellAbility := some { effect := Effect.gainLife 2 }
  }
  let gUnpayableBase :=
    insertObject (addPermanent (emptyHand g4 p0) forest p0 p0) sorc1Def p0 (.hand p0)
  let tmpForestId := (gUnpayableBase.permanentsOf p0)[0]!.id
  let sorc1HandId := (gUnpayableBase.player p0).hand.back!
  let mkUnpayableProp (outerTasks : Array TaskFrame) : Game :=
    let g0 := outerTasks.foldl (fun acc f => acc.pushTask f) gUnpayableBase
    let gCastPaused := mustApply g0 p0 (.cast sorc1HandId)
    let (gNoForest, _) := gCastPaused.move tmpForestId .exile none (cause := some testCause)
    gNoForest.change (.pending .none)
  let revCostStep : TaskFrame :=
    .work (.finishPostStep (.resumeProposalCostAfterLeave p0 (.resolutionChoice p0 (.payProposalCost sorc1HandId .discardCard))))
  let gPopsGrantRun :=
    (g4.changes #[
      .pushContinuationFrame {},
      .pushTask (.driver (.receivePriority p1)),
      .pushTask (.work (.gainLife p0 1 (some testCause))),
      .pushTask (.work (.restorePending .none)),
      .pushTask (.work (.restorePending .none)) ]).runUntilIdleOrPrompt 0
  let gNestedRestoreResumed :=
    ((mkUnpayableProp #[.driver (.receivePriority p2)]).changes #[
      .pushContinuationFrame {},
      .pushTask (.work (.gainLife p0 7 (some testCause))),
      .pushTask revCostStep,
      .pushTask (.work (.gainLife p0 1 (some testCause))),
      .pushTask (.work (.restorePending .none)),
      .pushTask (.work (.restorePending .none)) ]).runUntilIdleOrPrompt 0
  let gOuterFraResumed :=
    ((mkUnpayableProp #[.driver (.receivePriority p2), .driver .finishResolution]).changes #[
      .pushContinuationFrame {},
      .pushTask (.work (.restorePending .none)),
      .pushTask revCostStep ]).runUntilIdleOrPrompt 0
  let gOuterP3Resumed :=
    ((mkUnpayableProp #[.driver (.receivePriority p3)]).changes #[
      .pushContinuationFrame {},
      .pushTask (.work (.restorePending .none)),
      .pushTask revCostStep ]).runUntilIdleOrPrompt 0
  mustHold "1c_nestedRestoreAndProposalScopeUnwind"
    (gPopsGrantRun.pending == .none &&
     (gPopsGrantRun.player p0).life == 21 &&
     gPopsGrantRun.priority == p1 &&
     gNestedRestoreResumed.proposedSpell.isNone &&
     (gNestedRestoreResumed.player p0).life == 20 &&
     gNestedRestoreResumed.priority == p2 &&
     gOuterFraResumed.proposedSpell.isNone &&
     gOuterFraResumed.priority == p2 &&
     gOuterP3Resumed.proposedSpell.isNone &&
     gOuterP3Resumed.priority == p3) &&
  mustHold "1.replay" (replayOk #[gPopsGrantRun, gNestedRestoreResumed, gOuterFraResumed, gOuterP3Resumed])

#guard
  -- 1c(iii). Non-pausing `.restorePending (.assignCombatDamage p0 true)` unwinds into lower tasks/drivers,
  --          and departed `redirectPendingAfterLeave` on `.chooseTargets p0` vs `.chooseMode p0`:
  let gAssignProbeRun :=
    (g4.changes #[
      .pushContinuationFrame {},
      .pushTask (.driver (.receivePriority p1)),
      .pushTask (.work (.gainLife p0 2 (some testCause))),
      .pushTask (.work (.restorePending .none)),
      .pushTask (.work (.restorePending (.assignCombatDamage p0 true))) ]).runUntilIdleOrPrompt 0
  let gAssignTwoNonPrioRun :=
    ((g4.change (.priority p3)).changes #[
      .pushContinuationFrame {},
      .pushTask (.work (.gainLife p0 2 (some testCause))),
      .pushTask (.work (.gainLife p0 1 (some testCause))),
      .pushTask (.work (.restorePending .none)),
      .pushTask (.work (.restorePending (.assignCombatDamage p0 true))) ]).runUntilIdleOrPrompt 0
  let gAssignBottomPrioRun :=
    (g4.changes #[
      .pushContinuationFrame {},
      .pushTask (.driver (.receivePriority p2)),
      .pushTask (.work (.gainLife p0 1 (some testCause))),
      .pushTask (.work (.restorePending .none)),
      .pushTask (.work (.restorePending (.assignCombatDamage p0 true))) ]).runUntilIdleOrPrompt 0
  let gDepPriorBase :=
    ((mustApply g4 p2 .concede).change (.priority p3)).changes #[
      .pushContinuationFrame {},
      .pushTask (.work (.gainLife p0 2 (some testCause))),
      .pushTask (.work .completeActivation) ]
  let gDepTargetRun :=
    (gDepPriorBase.pushTask (.work (.restorePending (.chooseTargets p0) none #[p2]))).runUntilIdleOrPrompt 0
  let gDepModeRun :=
    (gDepPriorBase.pushTask (.work (.restorePending (.chooseMode p0) none #[p2]))).runUntilIdleOrPrompt 0
  mustHold "1c_assignCombatDamageAndDepartedRedirect"
    (gAssignProbeRun.pending == .none &&
     (gAssignProbeRun.player p0).life == 22 &&
     gAssignProbeRun.priority == p1 &&
     gAssignTwoNonPrioRun.pending == .none &&
     (gAssignTwoNonPrioRun.player p0).life == 23 &&
     gAssignTwoNonPrioRun.priority == p3 &&
     !gAssignTwoNonPrioRun.hasControlOwner &&
     gAssignBottomPrioRun.pending == .none &&
     (gAssignBottomPrioRun.player p0).life == 21 &&
     gAssignBottomPrioRun.priority == p2 &&
     gDepTargetRun.pending == .none &&
     (gDepTargetRun.player p0).life == 22 &&
     gDepTargetRun.priority == p0 &&
     gDepModeRun.pending == .none &&
     (gDepModeRun.player p0).life == 22 &&
     gDepModeRun.priority == p3 &&
     !gDepModeRun.hasControlOwner) &&
  mustHold "1.replay" (replayOk #[gDepTargetRun, gDepModeRun])

#guard
  -- 1c(ii). Cleanup linked-exile return of a `0/0` Germ runs BEFORE `.cleanupAfterClearEot`,
  --         triggering a Pass-1 cleanup SBA (CR 514.3a) that grants priority to `p0` instead of starting `p1`'s turn:
  let zeroToughDef : CardDef := creature "P48i1 Germ" ManaCost.empty #[.germ] 0 0
  let gGermEx0 :=
    (insertObject g4 zeroToughDef p0 .exile).record
      (GameEvent.stepBegan g4.turnNumber .cleanup p0 (cause := some testCause))
  let germExId := (gGermEx0.objects.filter (fun (o : GameObject) => o.zone == Zone.exile)).back!.id
  let gProbeLinkedRun :=
    (gGermEx0.changes #[
      .pushContinuationFrame {},
      .pushTask (.driver (.turnStep .cleanupAfterClearEot)),
      .pushTask (.work (.finishLinkedExileMove #[germExId] none none #[] (some testCause))) ]).runUntilIdleOrPrompt 0
  let gProbeEmptyLinkedRun :=
    (gGermEx0.changes #[
      .pushContinuationFrame {},
      .pushTask (.driver (.turnStep .cleanupAfterClearEot)) ]).runUntilIdleOrPrompt 0
  mustHold "1c.restoreUnwindAndCleanupLinkedSba" (mustHold "1c_cleanupLinkedExileSba"
      (gProbeLinkedRun.cleanupGivesPriority &&
       gProbeLinkedRun.activePlayer == p0 &&
       gProbeLinkedRun.priority == p0 &&
       gProbeLinkedRun.pending == .none &&
       gProbeEmptyLinkedRun.activePlayer == p1 &&
       gProbeEmptyLinkedRun.step == .upkeep &&
       gProbeEmptyLinkedRun.priority == p1 &&
       gProbeEmptyLinkedRun.pending == .none)) &&
  mustHold "1.replay"
    (replayOk #[gProbeLinkedRun]) &&
  mustHold "1.replay"
    (replayOk #[gProbeEmptyLinkedRun])

end Part14G1


end Phase48Item1EventAlignment

section Phase48Item2EventAlignment

namespace Part14G2

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def p3 : PlayerId := ⟨3⟩

private def g4 :=
  (miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })).change
    (.addPlayer { id := p3, name := "Jace" })

-- 2a(ii). Unified timing-filtered `PlayPermission` ranking (`withoutManaCost` > payable `payLife` > `anyMana` > `ignoreTiming` > `!fromAdventure`):
--         During main phase, `withoutManaCost := true, ignoreTiming := false` beats `withoutManaCost := false, ignoreTiming := true`;
--         off-turn (`p1` active), `ignoreTiming := true` wins!
private def toOffTurnP1 (g : Game) : Game :=
  (g.record (GameEvent.turnBegan g.turnNumber p1 false (cause := some testCause))).change (.priority p0)

-- 2a(iii). CR 601.1a single-permission Morph binding in `CastExtras`:
--          Exiled Morph creature with `{ anyMana := true, ignoreTiming := false }` AND `{ anyMana := false, ignoreTiming := true }`
--          cast off-turn (`p1` active) selects the timing-legal `{ ignoreTiming := true, anyMana := false }` permission!
private def morphCreatureDef : CardDef := {
  bear with
  name := "P48i2 MorphStalker"
  manaCost := { symbols := #[.colored .blue, .colored .blue] }
  keywords := #[.morph (CostSpec.ofGeneric 2)]
}

-- 2b(i). `ResolutionChoices` `.castDuringResolution` (graveyard & exiled-else-damage), `defaultChoiceAction`, and `Agent`
--        with an unrelated unpayable `payLifeEqualManaValue` permission:
private def gySorcDef : CardDef := {
  name := "P48i2 GyChant"
  manaCost := ManaCost.ofGeneric 2
  types := #[.sorcery]
  spellAbility := some { effect := Effect.gainLife 3 }
}

#guard
  -- 2a(i)-(ii). `Costs.playManaCost` `(useImplicitPermissions := false)`, colored tax `.asAnyMana`,
  --             `Agent.choose` Null Summoner cast, and unified timing-filtered `PlayPermission` ranking:
  let nullSummonerDef : CardDef := {
    bear with
    name := "P48i2 NullSummoner"
    staticAbilities := #[.castExiledWithSevenInGraveyard]
  }
  let rrSorcDef : CardDef := {
    bear with
    name := "P48i2 RedPyre"
    manaCost := { symbols := #[.colored .red, .colored .red] }
  }
  let gNull0 :=
    Id.run do
      let mut g := addPermanent (emptyHand g4 p0) nullSummonerDef p0 p0
      for _ in [0:7] do
        g := insertObject g bear p0 (.graveyard p0)
      return g
  let nullId := (gNull0.permanentsOf p0).find? (·.name == nullSummonerDef.name) |>.get!.id
  let gNullHand := insertObject gNull0 rrSorcDef p0 (.hand p0)
  let (gNullExRaw, nullExId) := gNullHand.move (gNullHand.player p0).hand.back! .exile none (cause := some testCause)
  let gNullEx := (gNullExRaw.changeObject nullExId (.exiledBy (some nullId))).loseLife p0 19
  let gNullUnpayableLife :=
    (gNullEx.createEffect
      (.permission (some p0) (.playFromExile nullExId { player := p0, payLifeEqualManaValue := true }) .untilEndOfTurn)
      (cause := some testCause)).addMana p0 (.colored .green) 2
  let nullExObj := gNullUnpayableLife.object! nullExId
  let costNoImplicit :=
    gNullUnpayableLife.playManaCost { nullExObj with controller := some p0 } rrSorcDef
      (origPerm := none) (useImplicitPermissions := false)
  let costFreeAnyWithColoredTax :=
    gNullUnpayableLife.playManaCost { nullExObj with controller := some p0 } rrSorcDef
      (increase := { symbols := #[.colored .red] })
      (origPerm := some { player := p0, withoutManaCost := true, anyMana := true })
      (useImplicitPermissions := false)
  let agentPicksNullCast :=
    match Agent.choose gNullUnpayableLife p0 with | some (.cast id) => id == nullExId | _ => false
  let gNullAgentCast := mustApply (mustApply gNullUnpayableLife p0 (.cast nullExId)) p0 .pay
  let gRank0 := insertObject g4 rrSorcDef p0 .exile
  let rankExId := (gRank0.objects.filter (fun (o : GameObject) => o.zone == Zone.exile)).back!.id
  let gRankBoth :=
    ((gRank0.createEffect
        (.permission (some p0) (.playFromExile rankExId { player := p0, ignoreTiming := true }) .untilEndOfTurn)
        (cause := some testCause)).createEffect
      (.permission (some p0) (.playFromExile rankExId { player := p0, withoutManaCost := true }) .untilEndOfTurn)
      (cause := some testCause))
  let gRankOffTurn := toOffTurnP1 gRankBoth
  let gNullOffTurn := (toOffTurnP1 gNullEx).addMana p0 (.colored .green) 2
  let nullOffTurnPaidPerm := gNullOffTurn.paidResolutionOrigPerm? p0 (gNullOffTurn.object! nullExId)
  mustHold "2a_noImplicitHijackColoredTaxAnyManaAndAgent"
    (costNoImplicit == rrSorcDef.manaCost &&
     (ManaPool.empty.add (.colored .green) 1).canPay costFreeAnyWithColoredTax &&
     agentPicksNullCast &&
     gNullAgentCast.stack.size == 1 &&
     (gNullAgentCast.player p0).life == 1) &&
  mustHold "2a_unifiedTimingRankingAndCr6094b"
    ((gRankBoth.playPermissionFor? p0 (gRankBoth.object! rankExId)).any (·.withoutManaCost) &&
     (gRankOffTurn.playPermissionFor? p0 (gRankOffTurn.object! rankExId)).any (fun pm => pm.ignoreTiming && !pm.withoutManaCost) &&
     nullOffTurnPaidPerm.isNone) &&
  mustHold "2.replay" (replayOk #[gNullAgentCast, gRankBoth])

#guard
  -- 2a(iii). CR 601.1a single-permission Morph binding in `CastExtras`:
  let gMorphSplice0 := insertObject (toOffTurnP1 g4) morphCreatureDef p0 .exile
  let morphSpliceExId := (gMorphSplice0.objects.filter (fun (o : GameObject) => o.zone == Zone.exile)).back!.id
  let gMorphSplice1 :=
    ((gMorphSplice0.createEffect
        (.permission (some p0) (.playFromExile morphSpliceExId { player := p0, anyMana := true, ignoreTiming := false }) .untilEndOfTurn)
        (cause := some testCause)).createEffect
      (.permission (some p0) (.playFromExile morphSpliceExId { player := p0, anyMana := false, ignoreTiming := true }) .untilEndOfTurn)
      (cause := some testCause))
  let gMorphSpliceProp := mustApply gMorphSplice1 p0 (.cast morphSpliceExId)
  let gMorphSpliceChosen := mustApply gMorphSpliceProp p0 (.announceAlternativeCast true)
  mustHold "2a_cr6011aSingleMorphPermission"
    (gMorphSpliceProp.pending == .chooseAlternativeCast p0 .morph &&
     gMorphSpliceChosen.proposedSpell.any (fun prop => prop.chosenAltCast == some .morph && !prop.kicked && prop.cost == ManaCost.ofGeneric 3)) &&
  mustHold "2.replay" (replayOk #[gMorphSpliceChosen])

#guard
  -- 2b(i). `ResolutionChoices` `.castDuringResolution`, `defaultChoiceAction`, and `Agent` with unpayable `payLifeEqualManaValue`:
  let gGy0 := ((insertObject g4 gySorcDef p0 (.graveyard p0)).loseLife p0 19).addMana p0 .colorless 2
  let gyCardId := (gGy0.player p0).graveyard.back!
  let gGyUnpayablePerm :=
    gGy0.createEffect
      (.permission (some p0) (.playFromExile gyCardId { player := p0, payLifeEqualManaValue := true }) .untilEndOfTurn)
      (cause := some testCause)
  let gyCastChoice : ResolutionChoice :=
    .castDuringResolution {
      eligible := #[gyCardId]
      withoutPaying := false
      exileInstantSorceryInstead := true
      defaultTryCast := false
      agentTryCast := true
      filter := .fromGraveyardArtifactInstantOrSorcery
      prompt := "may cast an artifact, instant, or sorcery card from your graveyard, or decline"
    }
  let gGyDefaultOk :=
    match gGyUnpayablePerm.defaultChoiceAction p0 gyCastChoice (forAgent := true) with
    | .cast id => id == gyCardId
    | _ => false
  let gGyPrompt := gGyUnpayablePerm.change (.pending (.resolutionChoice p0 gyCastChoice))
  let gGyCastPaid := mustApply (mustApply gGyPrompt p0 (.cast gyCardId)) p0 .pay
  let gChandra0 := ((insertObject g4 gySorcDef p0 .exile).loseLife p0 19).addMana p0 .colorless 2
  let chandraExId := (gChandra0.objects.filter (fun (o : GameObject) => o.zone == Zone.exile)).back!.id
  let gChandraPrompt :=
    (gChandra0.createEffect
      (.permission (some p0) (.playFromExile chandraExId { player := p0, payLifeEqualManaValue := true }) .untilEndOfTurn)
      (cause := some testCause)).change
      (.pending (.resolutionChoice p0 (.castDuringResolution {
        eligible := #[chandraExId]
        withoutPaying := false
        acceptSingle := true
        defaultTryCast := false
        agentTryCast := true
        filter := .fromExileNonland
        prompt := "may cast a spell, or decline"
      })))
  let chandraAgentCasts :=
    match Agent.choose gChandraPrompt p0 with | some (.cast id) => id == chandraExId | _ => false
  mustHold "2b_gyDefaultAndChandraUnpayablePerm"
    (gGyDefaultOk &&
     gGyCastPaid.stack.size == 1 &&
     (gGyCastPaid.player p0).life == 1 &&
     chandraAgentCasts) &&
  mustHold "2.replay" (replayOk #[gGyCastPaid])

#guard
  -- 2b(ii). `castFreeCopy`, modal / X Morph-Impending offers under clean permission, and Flash+Morph off-turn timing:
  let gFreeCopy0 := insertObject g4 morphCreatureDef p0 (.hand p0)
  let (gFreeCopyEx, freeCopyId) :=
    gFreeCopy0.move (gFreeCopy0.player p0).hand.back! .exile none (isCopy := some true) (cause := some testCause)
  let gFreeCopyPrompt := gFreeCopyEx.change (.pending (.resolutionChoice p0 (.castDuringResolution (.freeCopies #[freeCopyId] 5 1))))
  let gFreeCopyCast := mustApply gFreeCopyPrompt p0 (.cast freeCopyId)
  let modalImpDef : CardDef := {
    bear with
    name := "P48i2 ModalImpTitan"
    manaCost := ManaCost.ofGeneric 4
    spellAbility := some { effect := { body := .chooseModes { modes := #[Effect.gainLife 1, Effect.gainLife 2] } } }
    keywords := #[.impending 2 (CostSpec.ofGeneric 1)]
  }
  let xImpDef : CardDef := {
    bear with
    name := "P48i2 XImpTitan"
    manaCost := { symbols := #[.x, .generic 2] }
    keywords := #[.impending 2 (CostSpec.ofGeneric 1)]
  }
  let gModImp0 :=
    (insertObject (insertObject g4 modalImpDef p0 .exile) xImpDef p0 .exile).loseLife p0 19
  let exObjs2b := gModImp0.objects.filter (fun (o : GameObject) => o.zone == Zone.exile)
  let modImpId := exObjs2b[0]!.id
  let xImpId := exObjs2b[1]!.id
  let gModImp1 :=
    ((((gModImp0.createEffect
          (.permission (some p0) (.playFromExile modImpId { player := p0, payLifeEqualManaValue := true }) .untilEndOfTurn)
          (cause := some testCause)).createEffect
        (.permission (some p0) (.playFromExile modImpId { player := p0 }) .untilEndOfTurn)
        (cause := some testCause)).createEffect
       (.permission (some p0) (.playFromExile xImpId { player := p0, payLifeEqualManaValue := true }) .untilEndOfTurn)
       (cause := some testCause)).createEffect
      (.permission (some p0) (.playFromExile xImpId { player := p0 }) .untilEndOfTurn)
      (cause := some testCause))
  let gModImpAfterMode := mustApply (mustApply gModImp1 p0 (.cast modImpId)) p0 (.chooseMode 0)
  let gXImpAfterX := mustApply (mustApply gModImp1 p0 (.cast xImpId)) p0 (.chooseX 0)
  let flashMorphDef : CardDef := {
    bear with
    name := "P48i2 FlashMorpher"
    manaCost := ManaCost.zero
    keywords := #[Keyword.flash, .morph (CostSpec.ofGeneric 2)]
  }
  let gFlashMorphOff0 := insertObject (toOffTurnP1 g4) flashMorphDef p0 (.hand p0)
  let flashMorphHandId := (gFlashMorphOff0.player p0).hand.back!
  let gFlashMorphCast := mustApply gFlashMorphOff0 p0 (.cast flashMorphHandId)
  mustHold "2b_freeCopyModalXMorphAndFlashMorph"
    (gFreeCopyCast.stack.size == 1 &&
     gFreeCopyCast.pending != .chooseAlternativeCast p0 .morph &&
     gModImpAfterMode.pending == .chooseAlternativeCast p0 .impending &&
     gXImpAfterX.pending == .chooseAlternativeCast p0 .impending &&
     !gFlashMorphOff0.canCastMorphFaceDown p0 (gFlashMorphOff0.object! flashMorphHandId) &&
     gFlashMorphCast.stack.size == 1 &&
     gFlashMorphCast.pending == .none) &&
  mustHold "2.replay" (replayOk #[gFreeCopyCast, gFlashMorphCast])

#guard
  -- 2c(i). Non-stack `stackCtrl?` guard on synthetic `{ o with controller := some p0 }` in `.graveyard`,
  --        plus `latestExileToStackAfterController?` stopping on non-`.stack` `.exile` departure:
  let prepHostDef : CardDef := {
    bear with
    name := "P48i2 UnprepHost"
    subFaces := #[{ kind := .prepare, name := "P48i2 Prep", manaCost := ManaCost.zero, types := #[.instant], spellAbility := some { effect := Effect.gainLife 1 }}]
  }
  let gPrep0 := insertObject (addPermanent g4 prepHostDef p0 p0) gySorcDef p0 (.graveyard p0)
  let unprepId := (gPrep0.permanentsOf p0)[0]!.id
  let gyPrepCardId := (gPrep0.player p0).graveyard.back!
  let gPrep1 :=
    gPrep0.createEffect
      (.permission (some p0) (.playFromExile gyPrepCardId { player := p0, withoutManaCost := true, prepareSource := some unprepId }) .untilEndOfTurn)
      (cause := some testCause)
  let synthGyObj := { gPrep1.object! gyPrepCardId with controller := some p0 }
  let gyPrepBaseObj := gPrep1.object! gyPrepCardId
  let gExLog0 := insertObject (addPermanent g4 prepHostDef p0 p0) gySorcDef p0 .exile
  let unprepLogId := (gExLog0.permanentsOf p0)[0]!.id
  let exLogCardId := (gExLog0.objects.filter (fun (o : GameObject) => o.zone == Zone.exile)).back!.id
  let gExLog1 :=
    gExLog0.createEffect
      (.permission (some p0) (.playFromExile exLogCardId { player := p0, withoutManaCost := true, prepareSource := some unprepLogId }) .untilEndOfTurn)
      (cause := some testCause)
  let exLogObj := gExLog1.object! exLogCardId
  let snapEx : EventObject := gExLog1.snapshot exLogObj
  let snapStackP0 : EventObject := { snapEx with id := some ⟨990001⟩, zone := .stack, controller := some p0 }
  let snapGy : EventObject := { snapEx with id := some ⟨990002⟩, zone := .graveyard p0, controller := none }
  let gExToStackLogged :=
    gExLog1.record (GameEvent.moved gExLog1.turnNumber snapEx .exile .stack (after := some snapStackP0) (cause := testCause))
  let gExToStackThenGyLogged :=
    gExToStackLogged.record (GameEvent.moved gExToStackLogged.turnNumber snapEx .exile (.graveyard p0) (after := some snapGy) (cause := testCause))
  let departedQueryObj : GameObject := { gyPrepBaseObj with id := exLogCardId }
  mustHold "2c_nonStackSynthCtrlAndExileStop"
    ((gPrep1.playPermissionsFor p0 synthGyObj).isEmpty &&
     (gPrep1.activePlayPermissions synthGyObj).isEmpty &&
     (gExToStackLogged.playPermissionsFor p0 departedQueryObj).size == 1 &&
     (gExToStackThenGyLogged.playPermissionsFor p0 departedQueryObj).isEmpty)

#guard
  -- 2c(ii)(a). `Leaving.coDepartingIds` phased-out source-leave guard & `Turns` `pre` `hadPlayable`:
  let srcArtDef : CardDef := { name := "P48i2 CtrlRelic", types := #[.artifact] }
  let gPhSrcPre := addPermanent (addPermanent g4 srcArtDef p0 p0) bear p0 p3
  let ctrlRelicId := (gPhSrcPre.permanentsOf p0).find? (·.name == srcArtDef.name) |>.get!.id
  let phOwnedP3Id := (gPhSrcPre.permanentsOf p3).find? (·.name == bear.name) |>.get!.id
  let gPhSrcControlled :=
    ((gPhSrcPre.createEffect
        (.layered (.objects #[phOwnedP3Id]) (.control p0) (.whileSourceOnBattlefield ctrlRelicId))
        (cause := some testCause)).createEffect
       (.layered (.objects #[phOwnedP3Id]) (.copy hero) (.whileSourceOnBattlefield ctrlRelicId))
       (cause := some testCause))
  let gPhSrc0 := mustApply gPhSrcControlled p3 .concede
  let gPhSrc1 := gPhSrc0.phaseOut (gPhSrc0.object! phOwnedP3Id) (cause := some testCause)
  let prePhSrcLeaveLog := gPhSrc1.log.size
  let (gPhSrcLeft, _) := gPhSrc1.move ctrlRelicId .exile none (cause := some testCause)
  let phSrcLeaveLogs := gPhSrcLeft.log.extract prePhSrcLeaveLog gPhSrcLeft.log.size
  let gTurnsPre0 :=
    insertObject (insertObject (addPermanent g4 llanowarElves p1 p1) gySorcDef p0 .exile) gySorcDef p0 .exile
  let borrowedElfId := (gTurnsPre0.permanentsOf p1)[0]!.id
  let exPair := gTurnsPre0.objects.filter (fun (o : GameObject) => o.zone == Zone.exile)
  let exTwin1 := exPair[0]!.id
  let exTwin2 := exPair[1]!.id
  let gTurnsPre1 :=
    ((((gTurnsPre0.createEffect (.layered (.objects #[borrowedElfId]) (.control p0) .untilEndOfTurn)
          (cause := some testCause)).createEffect
        (.permission (some p0) (.playFromExile exTwin1 { player := p0, requireSubtype := some .elf }) .untilEndOfTurn)
        (cause := some testCause)).createEffect
       (.permission (some p0) (.playFromExile exTwin1 { player := p0, withoutManaCost := true, requireSubtype := some .elf }) .untilEndOfTurn)
       (cause := some testCause)).createEffect
      (.permission (some p0) (.playFromExile exTwin2 { player := p0, requireSubtype := some .elf }) .untilEndOfTurn)
      (cause := some testCause))
  let preTurnsLog := gTurnsPre1.log.size
  let gTurnsEot := gTurnsPre1.clearEOT
  let turnsExpLogs :=
    (gTurnsEot.log.extract preTurnsLog gTurnsEot.log.size).filter
      (· == s!"{gySorcDef.name} can no longer be played from exile")
  mustHold "2c_phasedOutCoDepartingAndTurnsPre"
    ((gPhSrcLeft.object! phOwnedP3Id).status.phasedOut &&
     phSrcLeaveLogs.any (· == s!"{bear.name} is no longer a copy of {hero.name}") &&
     turnsExpLogs.size == 2) &&
  mustHold "2.replay" (replayOk #[gPhSrcLeft, gTurnsEot])

#guard
  -- 2c(ii)(b). BFS `commandEmblemEntries`, direct `.command` emblem return-control log, and `expireUntilNextTurnEffects` `preState?`:
  let srcArtDef : CardDef := { name := "P48i2 CtrlRelic", types := #[.artifact] }
  let embDef : CardDef := { name := "P48i2 Emblem", types := #[] }
  let gBfs0 :=
    insertObject (insertObject (addPermanent (addPermanent g4 srcArtDef p0 p0) bear p1 p1)
      embDef p0 .command (some p0)) embDef p0 .command (some p0)
  let bfsSrcId := (gBfs0.permanentsOf p0)[0]!.id
  let bfsBearId := (gBfs0.permanentsOf p1)[0]!.id
  let bfsEmbs := gBfs0.objects.filter (fun (o : GameObject) => o.zone == Zone.command)
  let parentEmbId := bfsEmbs[0]!.id
  let childEmbId := bfsEmbs[1]!.id
  let gBfs1 :=
    (((gBfs0.createEffect (.gameRule (.commandEmblem childEmbId) (.whileInZone parentEmbId .command))
        (cause := some testCause)).createEffect
       (.gameRule (.commandEmblem parentEmbId) (.whileSourceOnBattlefield bfsSrcId))
       (cause := some testCause)).createEffect
      (.layered (.objects #[bfsBearId]) (.control p0) (.whileInZone childEmbId .command))
      (cause := some testCause))
  let preDirectEmbLog := gBfs1.log.size
  let gDirectEmbCeased := gBfs1.ceaseToExist childEmbId (cause := some testCause)
  let directEmbLogs := gDirectEmbCeased.log.extract preDirectEmbLog gDirectEmbCeased.log.size
  let preBfsLeaveIdx := gBfs1.events.size
  let (gBfsSrcLeft, _) := gBfs1.move bfsSrcId .exile none (cause := some testCause)
  let ceasedOrder :=
    (gBfsSrcLeft.events.extract preBfsLeaveIdx gBfsSrcLeft.events.size).filterMap fun ev =>
      match ev.change with
      | .rules (.zone (.ceasedToExist snap)) => snap.id
      | _ => none
  let gDepCopy0 := insertObject (addPermanent (mustApply g4 p2 .concede) bear p0 p0) gySorcDef p0 .exile
  let depCopyBearId := (gDepCopy0.permanentsOf p0)[0]!.id
  let depExCardId := (gDepCopy0.objects.filter (fun (o : GameObject) => o.zone == Zone.exile)).back!.id
  let gDepCopy1 :=
    ((gDepCopy0.createEffect
        (.layered (.objects #[depCopyBearId]) (.copy llanowarElves) (.untilNextTurnOf p2))
        (cause := some testCause)).createEffect
      (.permission (some p0) (.playFromExile depExCardId { player := p0, requireSubtype := some .elf }) (.untilNextTurnOf p2))
      (cause := some testCause))
  let preDepExpLog := gDepCopy1.log.size
  let gDepCopyExpired := gDepCopy1.expireUntilNextTurnEffects p2
  let depCopyLogs := gDepCopyExpired.log.extract preDepExpLog gDepCopyExpired.log.size
  mustHold "2c_bfsCmdReturnLogAndDepNextTurnPre"
    (depCopyLogs.any (· == s!"{gySorcDef.name} can no longer be played from exile") &&
     depCopyLogs.any (· == s!"{bear.name} is no longer a copy of {llanowarElves.name}") &&
     directEmbLogs.any (· == s!"{bear.name} returns to {(gBfs1.player p1).name}'s control") &&
     ceasedOrder == #[parentEmbId, childEmbId]) &&
  mustHold "2.replay" (replayOk #[gDepCopyExpired, gDirectEmbCeased, gBfsSrcLeft])

#guard
  let zeroInst2Def : CardDef := {
    name := "P48i2 ZeroBolt"
    manaCost := ManaCost.zero
    types := #[.instant]
    spellAbility := some { effect := Effect.gainLife 1 }
  }
  let gExStack0 := insertObject g4 zeroInst2Def p0 .exile
  let exStackId0 := (gExStack0.objects.filter (fun (o : GameObject) => o.zone == Zone.exile)).back!.id
  let gExStack1 :=
    mustApply
      (gExStack0.createEffect
        (.permission (some p0) (.playFromExile exStackId0 { player := p0, withoutManaCost := true }) .untilEndOfTurn)
        (cause := some testCause))
      p0 (.cast exStackId0)
  let onStackId := gExStack1.stack.back!.objectId
  let (gBackToEx, backExId) := gExStack1.move onStackId .exile none (cause := some testCause)
  let (gExToGy, _) := gBackToEx.move backExId (.graveyard p0) none (cause := some testCause)
  mustHold "2.replay"
    (replayOk #[gExToGy])

end Part14G2


end Phase48Item2EventAlignment

section Phase48Item3EventAlignment

namespace Part14G3

private def p0 : PlayerId := ⟨0⟩

private def p2 : PlayerId := ⟨2⟩

private def p3 : PlayerId := ⟨3⟩

private def g4 :=
  (miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })).change
    (.addPlayer { id := p3, name := "Jace" })

-- CR 702.26h: Equipment attached to `hostBear` phases out indirectly with `hostBear` (`phasedWith == some hostBear.id`),
-- then `hostBear` is exiled from `.battlefield` while phased out (`g.move hostBear.id .exile none`),
-- leaving the Equipment phased out with `phasedWith == some hostBear.id` and `hostBear` no longer a battlefield object:
-- `phaseInControlled p0` phases the orphaned Equipment in directly!
private def equipDef : CardDef := {
  name := "P48i3 OrphanBlade"
  types := #[.artifact]
  subtypes := #[.equipment]
}

#guard
  -- 3a. Controllerless CR 800.4c `lkiCtrl` fallback attribution (`poSnapCtrl?` then `some fallback`):
  --     Permanent owned by living `p0` with `defaultController := some p2` (departed `p2`) and a `.leaving` trigger
  --     phases in with no active control effects -> CR 800.4c exiles it, attributing `lkiCtrl` to departed `p2`
  --     (`some fallback`) rather than living `cur.owner == p0`, so CR 800.4d suppresses the `.leaving` trigger!
  let ltbRelicDef : CardDef := {
    name := "P48i3 LtbRelic"
    types := #[.artifact]
    triggeredAbilities := #[TriggeredAbility.mkTrigger .thisLeaves (Effect.gainLife 5)]
  }
  let gP2Gone := mustApply g4 p2 .concede
  let (gLkiFb0, lkiFbObj) := gP2Gone.allocObject ltbRelicDef p0 .battlefield (some p2) { phasedOut := true }
  let gLkiFbPhasedIn := gLkiFb0.phaseIn (gLkiFb0.object! lkiFbObj.id)
  -- Conversely, if it phased out under living `p0`'s control (`poSnapCtrl? == some p0`) before `p0`'s control source left,
  -- `poSnapCtrl?` attributes the CR 800.4c departure to living `p0`, so `p0`'s `.leaving` trigger DOES fire!
  let ctrlSrcDef : CardDef := { name := "P48i3 CtrlAnchor", types := #[.artifact] }
  let gLkiPo0 := addPermanent g4 ctrlSrcDef p0 p0
  let ctrlAnchorId := (gLkiPo0.permanentsOf p0)[0]!.id
  let gLkiPo1 := addPermanent gLkiPo0 ltbRelicDef p0 p2
  let lkiPoObj := (gLkiPo1.permanentsOf p2).find? (·.name == ltbRelicDef.name) |>.get!
  let gLkiPo2 :=
    (gLkiPo1.createEffect
      (.layered (.objects #[lkiPoObj.id]) (.control p0) (.whileSourceOnBattlefield ctrlAnchorId))
      (cause := some testCause)).phaseOut (gLkiPo1.object! lkiPoObj.id) (cause := some testCause)
  let gLkiPo3 := mustApply gLkiPo2 p2 .concede
  let (gLkiPo4, _) := gLkiPo3.move ctrlAnchorId .exile none (cause := some testCause)
  let gLkiPoPhasedIn := gLkiPo4.phaseIn (gLkiPo4.object! lkiPoObj.id)
  let item3aOk :=
    mustHold "3a_lkiCtrlFallbackSuppressesDepartedTrigger"
      ((gLkiFbPhasedIn.followMovedToZone? lkiFbObj.id (· == .exile)).isSome &&
       gLkiFbPhasedIn.waitingTriggers.isEmpty) &&
    mustHold "3a_poSnapCtrlPreservesLivingTrigger"
      ((gLkiPoPhasedIn.followMovedToZone? lkiPoObj.id (· == .exile)).isSome &&
       gLkiPoPhasedIn.waitingTriggers.size == 1 &&
       gLkiPoPhasedIn.waitingTriggers[0]!.controller == p0)
  -- 3b. Post-batch `Phasing` CR 800.4c reconciliation (standalone `.phasedIn` batch is distinct from CR 800.4c exile batch!)
  --     AND CR 702.26h orphaned indirect phase-in (`phasedWith == some hostId` when `hostId` left while phased out):
  let phInBatch? :=
    gLkiFbPhasedIn.events.findSome? fun ev =>
      match ev.change with
      | .rules (.permanent (.phasedIn eo _)) => if eo.id == some lkiFbObj.id then ev.batch else none
      | _ => none
  let cr800ExileBatch? :=
    gLkiFbPhasedIn.events.findSome? fun ev =>
      match ev.change with
      | .rules (.zone (.moved before _ .battlefield .exile ..)) =>
        if before.id == some lkiFbObj.id then ev.batch else none
      | _ => none
  let gOrph0 := addPermanent (addPermanent g4 bear p0 p0) equipDef p0 p0
  let hostBearId := (gOrph0.permanentsOf p0).find? (fun (o : GameObject) => o.name == bear.name) |>.get!.id
  let bladeId := (gOrph0.permanentsOf p0).find? (fun (o : GameObject) => o.name == equipDef.name) |>.get!.id
  let gOrphAttached := gOrph0.attachSourceTo (gOrph0.object! bladeId) (gOrph0.object! hostBearId) (cause := some testCause)
  let gOrphPhasedOut := gOrphAttached.phaseOut (gOrphAttached.object! hostBearId) (cause := some testCause)
  let (gOrphHostGone, _) := gOrphPhasedOut.move hostBearId .exile none (cause := some testCause)
  let bladeWhileOrphaned := gOrphHostGone.object! bladeId
  let gOrphPhasedIn := gOrphHostGone.phaseInControlled p0
  let item3bOk :=
    mustHold "3b_postBatchPhasingReconcileSeparateBatches"
      (phInBatch?.isSome &&
       cr800ExileBatch?.isSome &&
       phInBatch? != cr800ExileBatch? &&
       gLkiFbPhasedIn.currentBatch.isNone) &&
    mustHold "3b_cr70226hOrphanedIndirectPhaseIn"
      (bladeWhileOrphaned.status.phasedOut &&
       bladeWhileOrphaned.status.phasedWith == some hostBearId &&
       (gOrphPhasedIn.object! bladeId).isOnBattlefield &&
       !(gOrphPhasedIn.object! bladeId).status.phasedOut)
  mustHold "3a.lkiCtrlFallbackAndPoSnapCtrl" item3aOk &&
  mustHold "3.replay"
    (replayOk #[gLkiPoPhasedIn]) &&
  mustHold "3b.postBatchPhasingAndOrphanedPhaseIn" item3bOk &&
  mustHold "3.replay"
    (replayOk #[gOrphPhasedIn])

#guard
  -- 3c(i)-(ii). `etbCostProspective?` forwarding, historical counter LKI, live `unattachFrom` counters & `count?.isNone`:
  let prospId : ObjectId := ⟨g4.nextObjectId⟩
  let dummyBid : BatchId := ⟨g4.nextBatchId⟩
  let gProspNested :=
    (((g4.change (.replacementOrder #[{ kind := .entersUntappedPayLife 2, object := some prospId }])).changes #[
        .pushContinuationFrame {},
        .pushTask
          (.work (.restorePausedBatch dummyBid 0 false (some (.costPayment .life p0 (some prospId)))
            { objects := g4.objects, players := g4.players, effects := g4.activeEffects, pending := .none, stack := g4.stack })),
        .popTask,
        .popContinuationFrame ])).record
      (GameEvent.life g4.turnNumber p0 2 (gained := false)
        (cause := .costPayment .life p0 (some prospId)))
  let preRealNestedIdx := gProspNested.events.size
  let gAfterNestedProsp := addPermanent gProspNested bear p0 p0
  let realNestedPerm := (gAfterNestedProsp.permanentsOf p0).back!
  let gDepCnt0 := addPermanent g4 bear p0 p0
  let depCntId := (gDepCnt0.permanentsOf p0)[0]!.id
  let gDepCnt1 := gDepCnt0.recordPutCounters depCntId .plusOnePlusOne 3 (some p0) (cause := some testCause)
  let gDepCntQuiet := (quiet gDepCnt1).ceaseToExist depCntId (cause := some testCause)
  let gUnatt0 :=
    (addPermanent (addPermanent g4 bear p0 p0) equipDef p0 p0)
  let uHostId := (gUnatt0.permanentsOf p0).find? (fun (o : GameObject) => o.name == bear.name) |>.get!.id
  let uBladeId := (gUnatt0.permanentsOf p0).find? (fun (o : GameObject) => o.name == equipDef.name) |>.get!.id
  let gPreUnatt := gUnatt0.attachSourceTo (gUnatt0.object! uBladeId) (gUnatt0.object! uHostId) (cause := some testCause)
  let gUnatt1 := gPreUnatt.recordPutCounters uBladeId .charge 2 (some p0) (cause := some testCause)
  let gUnatt2 := gUnatt1.unattachFrom uHostId (preState? := some gPreUnatt)
  let unattSnapCounters? :=
    gUnatt2.events.findSomeRev? fun ev =>
      match ev.change with
      | .rules (.permanent (.unattached eo _)) => if eo.id == some uBladeId then some eo.counters else none
      | _ => none
  let gCntGuard0 := quiet (addPermanent g4 bear p0 p0)
  let cgId := (gCntGuard0.permanentsOf p0)[0]!.id
  let gCntGuard1 :=
    (gCntGuard0.recordPutCounters cgId .charge 2 (some p0) (cause := some testCause)).record
      (GameEvent.tapped gCntGuard0.turnNumber { gCntGuard0.snapshot (gCntGuard0.object! cgId) with counters := #[(.charge, 9)] }
        (nowTapped := true) (cause := testCause))
  mustHold "3c_nestedProspectiveEtbCost"
    (realNestedPerm.id == prospId &&
     gAfterNestedProsp.objectZoneAndPhasedOutAt? prospId preRealNestedIdx == none &&
     gAfterNestedProsp.objectZoneAndPhasedOutAt? prospId gAfterNestedProsp.events.size == some (Zone.battlefield, false)) &&
  mustHold "3c_missingObjCountersUnattachAndCountGuard"
    (gDepCntQuiet.objectCounterCountAt depCntId .plusOnePlusOne 0 == 3 &&
     gDepCnt1.power (gDepCnt1.object! depCntId) == 5 &&
     unattSnapCounters? == some #[(CounterKind.charge, 2)] &&
     gCntGuard1.objectCounterCountAt cgId .charge 1 == 2) &&
  mustHold "3.replay" (replayOk #[gAfterNestedProsp, gUnatt2])

#guard
  let p1 : PlayerId := ⟨1⟩
  -- 3c(iii). `Phasing.departedNextTurnWouldHaveBegunSince` `prevClearEotExtra` guard when a non-starting
  --          player (`p1`) already had `leftTheGame == true` pre-log:
  let gPreDepT2 := g4.startNextTurnAndBegin
  let gPreDepT2Concede := mustApply gPreDepT2 p1 .concede
  let gPreDepT3 := gPreDepT2Concede.startNextTurnAndBegin
  let gPreDepT4 := gPreDepT3.startNextTurnAndBegin
  let gQuietT4 := quiet gPreDepT4
  let gPreDep0 :=
    ((addPermanent gQuietT4 bear p0 p0).createEffect
      (.playerRule p3 .cantCastSpells .untilEndOfTurn) (cause := some testCause))
  let preDepBearId := (gPreDep0.permanentsOf p0)[0]!.id
  let gPreDep1 :=
    mustApply
      ((gPreDep0.createEffect (.layered (.objects #[preDepBearId]) (.control p2) .indefinite)
          (cause := some testCause)).phaseOut (gPreDep0.object! preDepBearId) (cause := some testCause))
      p2 .concede
  let gPreDepEot := gPreDep1.clearEOT
  let gPreDepTurn5P0 := gPreDepEot.startNextTurnAndBegin
  let gPreDepTurn6P3 := gPreDepTurn5P0.startNextTurnAndBegin
  mustHold "3c_preLogDepartedNonStartTeamGuard"
    (gPreDepTurn5P0.activePlayer == p0 &&
     (gPreDepTurn5P0.object! preDepBearId).status.phasedOut &&
     gPreDepTurn6P3.activePlayer == p3 &&
     !(gPreDepTurn6P3.object! preDepBearId).status.phasedOut) &&
  mustHold "3.replay" (replayOk #[gPreDepT4])

end Part14G3


end Phase48Item3EventAlignment

section Phase48Item4EventAlignment

private def mustStepAgent48 (g : Game) (p : PlayerId) : Game :=
  match Agent.choose g p with
  | some act => mustApply g p act
  | none => panic! "Phase48Item4EventAlignment: Agent.choose returned none"

namespace Part14G4

private def p0 : PlayerId := ⟨0⟩

private def p2 : PlayerId := ⟨2⟩

private def g3 := emptyHand (miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })) p0

#guard
  -- 4a(i)-(ii). `finishManaAbilityMountainTrigger` provenance & `manaAbilityIndexFor` ranking / `ManaOutput.combination`:
  let flareSrcDef : CardDef := { name := "P48i4 FlareEnchantment", types := #[.enchantment] }
  let treasureMountainDef : CardDef := {
    mountain with
    name := "P48i4 TreasurePeak"
    types := #[.artifact, .land]
    subtypes := #[.mountain, .treasure]
  }
  let rrSpellDef : CardDef := {
    name := "P48i4 DoubleFlame"
    manaCost := { symbols := #[.colored .red, .colored .red] }
    types := #[.sorcery]
    spellAbility := some { effect := Effect.gainLife 2 }
  }
  let gMtn0 := addPermanent (addPermanent g3 flareSrcDef p0 p0) treasureMountainDef p0 p0
  let flareId := (gMtn0.permanentsOf p0).find? (·.name == flareSrcDef.name) |>.get!.id
  let peakObj := (gMtn0.permanentsOf p0).find? (·.name == treasureMountainDef.name) |>.get!
  let gMtn1 :=
    gMtn0.createEffect
      (.playerRule p0 (.mountainExtraRed 1) .untilEndOfTurn)
      (cause := some (.oneShotEffect none (some flareId) (some p0)))
  let mtnAvailPaysRR := (gMtn1.availableMana p0).canPay rrSpellDef.manaCost
  let mtnSourcesPayRR :=
    gMtn1.canPayFromSources ManaPool.empty rrSpellDef.manaCost (gMtn1.manaSources p0).toList
  let gMtnTapped := mustApply gMtn1 p0 (.tapForMana peakObj.id (.colored .red))
  let tappedUnits := (gMtnTapped.player p0).manaPool.units
  let dragonCavernDef : CardDef := {
    name := "P48i4 DragonCavern"
    types := #[.land]
    activatedAbilities := #[ActivatedAbility.manaAbility (.sequence #[(.colored .red, .const 1)]) (restriction := some .dragonSpell)]
  }
  let lanternDef : CardDef := {
    name := "P48i4 ChromaticLantern"
    types := #[.artifact]
    staticAbilities := #[.grantLandsTapAnyColor]
  }
  let gShadow0 := addPermanent (addPermanent g3 dragonCavernDef p0 p0) lanternDef p0 p0
  let cavernObj := (gShadow0.permanentsOf p0).find? (·.name == dragonCavernDef.name) |>.get!
  let gShadowTapped := mustApply gShadow0 p0 (.tapForMana cavernObj.id (.colored .red))
  let urComboLandDef : CardDef := {
    name := "P48i4 CascadeBluffs"
    types := #[.land]
    activatedAbilities := #[ActivatedAbility.manaAbility (.combination (.explicit #[.colored .blue, .colored .red]) (.const 2))]
  }
  let urSpellDef : CardDef :=
    creature "P48i4 IzzetMage" { symbols := #[.colored .blue, .colored .red] } #[.wizard] 2 2
  let gCombo0 := insertObject (addPermanent g3 urComboLandDef p0 p0) urSpellDef p0 (.hand p0)
  let comboSourcesPayUR :=
    gCombo0.canPayFromSources ManaPool.empty urSpellDef.manaCost (gCombo0.manaSources p0).toList
  let gComboProp := mustApply gCombo0 p0 (.cast (gCombo0.player p0).hand.back!)
  let gComboDone := mustStepAgent48 (mustStepAgent48 gComboProp p0) p0
  mustHold "4a_mountainExtraRedProvenanceAndPoolSim"
    (mtnAvailPaysRR &&
     mtnSourcesPayRR &&
     tappedUnits.size == 2 &&
     tappedUnits[0]!.source == some peakObj.id &&
     tappedUnits[0]!.fromTreasure &&
     tappedUnits[1]!.source == some flareId &&
     !tappedUnits[1]!.fromTreasure) &&
  mustHold "4a_manaAbilityRankingAndCombination"
    (gShadow0.manaAbilityIndexFor cavernObj (.colored .red) == some 1 &&
     (gShadowTapped.player p0).manaPool.red == 1 &&
     (gShadowTapped.player p0).manaPool.restrictedEntries.isEmpty &&
     comboSourcesPayUR &&
     gComboDone.stack.size == 1 &&
     gComboDone.pending == .none) &&
  mustHold "4.replay" (replayOk #[gMtnTapped, gShadowTapped, gComboDone])

#guard
  -- 4a(iii). `Agent.choose` `.chooseX` cost-preserving Crew / tap-pick search:
  let solGolemDef : CardDef := {
    creature "P48i4 SolGolem" ManaCost.empty #[.golem] 2 2 with
    types := #[.artifact, .creature]
    keywords := #[Keyword.haste]
    activatedAbilities := #[ActivatedAbility.manaAbility (.sequence #[(.colorless, .const 2)])]
  }
  let xTapAltarDef : CardDef := {
    name := "P48i4 XTapAltar"
    types := #[.enchantment]
    activatedAbilities := #[{
      cost := CostSpec.ofItems #[.mana { symbols := #[.x] }, .tapObjects (.exact 1) (.all #[.hasType .creature, .tapped false, .controlledBy .you])]
      effect := Effect.gainLife 3
    }]
  }
  let gXTap0 := addPermanent (addPermanent (addPermanent g3 solGolemDef p0 p0) bear p0 p0) xTapAltarDef p0 p0
  let xAltarId := (gXTap0.permanentsOf p0).find? (·.name == xTapAltarDef.name) |>.get!.id
  let gXTapProp := mustApply gXTap0 p0 (.activate xAltarId 0)
  let xTapChoseTwo :=
    match Agent.choose gXTapProp p0 with | some (.chooseX 2) => true | _ => false
  let gXTapPaid :=
    mustStepAgent48 (mustStepAgent48 (mustStepAgent48 (mustStepAgent48 gXTapProp p0) p0) p0) p0
  mustHold "4a_agentChooseXPreservesMultiManaSource" (xTapChoseTwo && gXTapPaid.stack.size == 1) &&
  mustHold "4.replay" (replayOk #[gXTapPaid])

#guard
  -- 4b(i). Strict `Event.isTreasureManaUnit` & `isTreasureSourceInLog` battlefield-departure LKI:
  let relicTrDef : CardDef := {
    name := "P48i4 ShiftingChest"
    types := #[.artifact]
    subtypes := #[.treasure]
    activatedAbilities := #[ActivatedAbility.manaAbility (.oneOf .anyColor (.const 1))]
  }
  let gShift0 := addPermanent g3 relicTrDef p0 p0
  let chestId := (gShift0.permanentsOf p0)[0]!.id
  let gShiftAct1 := mustApply gShift0 p0 (.tapForMana chestId (.colored .red))
  let gShiftUntapped :=
    (gShiftAct1.untapPermanent (gShiftAct1.object! chestId) (cause := some testCause)).createEffect
      (.layered (.objects #[chestId]) (.types .set #[.enchantment] #[] #[]) .untilEndOfTurn)
      (cause := some testCause)
  let gShiftAfterStrip := gShiftUntapped.addMana p0 (.colored .green) 1 (source := some chestId)
  let shiftUnits := (gShiftAfterStrip.player p0).manaPool.units
  let dummySpellTr : ObjectId := ⟨880001⟩
  let dummySpellNonTr : ObjectId := ⟨880002⟩
  let gShiftSpentCheck :=
    (gShiftAfterStrip.record (GameEvent.manaSpent gShiftAfterStrip.turnNumber p0 #[shiftUnits[0]!] (forObject := some dummySpellTr))).record
      (GameEvent.manaSpent gShiftAfterStrip.turnNumber p0 #[shiftUnits[1]!] (forObject := some dummySpellNonTr))
  let cardTreasureDef : CardDef := { name := "P48i4 GoldIngot", types := #[.artifact], subtypes := #[.treasure] }
  let gMovedTr0 := addPermanent g3 cardTreasureDef p0 p0
  let ingotId := (gMovedTr0.permanentsOf p0)[0]!.id
  let (gMovedTr1, _) := gMovedTr0.move ingotId (.graveyard p0) none (cause := some testCause)
  let gMovedTrMana := gMovedTr1.addMana p0 (.colored .blue) 1 (source := some ingotId)
  let (gCeasedTr0, ceasedTok) := g3.createOneToken p0 Catalog.treasureToken (cause := some testCause)
  let gCeasedTr1 := gCeasedTr0.ceaseToExist ceasedTok.id (cause := some testCause)
  let gCeasedTrMana := gCeasedTr1.addMana p0 (.colored .black) 1 (source := some ceasedTok.id)
  mustHold "4b_strictTreasureManaUnitAndDepartureLki"
    (shiftUnits.size == 2 &&
     GameEvent.treasureManaSpentOn gShiftSpentCheck.events dummySpellTr &&
     !GameEvent.treasureManaSpentOn gShiftSpentCheck.events dummySpellNonTr &&
     GameEvent.isTreasureSourceInLog gMovedTr1.events ingotId &&
     (gMovedTrMana.player p0).manaPool.units.all (·.fromTreasure) &&
     GameEvent.isTreasureSourceInLog gCeasedTr1.events ceasedTok.id &&
     (gCeasedTrMana.player p0).manaPool.units.all (·.fromTreasure)) &&
  mustHold "4.replay" (replayOk #[gShiftAfterStrip, gMovedTrMana, gCeasedTrMana])

#guard
  let p1 : PlayerId := ⟨1⟩
  -- 4b(ii). Modal `SpellResolution.runSpellModesAndEmpower` forwarding `lastKnownPower` / `lastKnownToughness`
  --         across `.continueSpellModes`, plus permanent-spell `chosenX` fallback on triggered abilities:
  let gLibSeeded := insertObject g3 forest p0 (.library p0)
  let modalToughTrigDef : CardDef := {
    creature "P48i4 ElderOak" ManaCost.empty #[.treefolk] 1 5 with
    triggeredAbilities := #[
      TriggeredAbility.mkModal .thisDies #[
        Effect.scry 1,
        { body := Instruction.addMana { spec := .sequence #[(.colored .green, .objectStat .toughness .this)] } }
      ]
    ]
  }
  let gOak0 := addPermanent gLibSeeded modalToughTrigDef p0 p0
  let oakObj := (gOak0.permanentsOf p0).find? (·.name == modalToughTrigDef.name) |>.get!
  let oakAb := modalToughTrigDef.triggeredAbilities[0]!
  let (gOakGone, _) := gOak0.move oakObj.id (.graveyard p0) none (cause := some testCause)
  let gOakStacked0 :=
    gOakGone.putTriggeredAbilityOnStack p0 oakObj oakAb "triggers"
      (lastKnownPower := some 1) (lastKnownToughness := some 5) (eventCause := some testCause)
      (abilityEffectOverride := some oakAb.modeEffects[0]!)
  let oakTopEntry := gOakStacked0.stack.back!
  let gOakStacked :=
    gOakStacked0.changes #[
      .popStack,
      .pushStack { oakTopEntry with chosenMode := some 0, extraModes := #[1] } ]
  let gOakResPaused := gOakStacked.resolveTop
  let gOakFinished := mustApply gOakResPaused p0 (.scry #[(gOakResPaused.player p0).library.back!] #[])
  let xPermManaDef : CardDef := {
    name := "P48i4 DynamoCore"
    manaCost := { symbols := #[.x] }
    types := #[.artifact]
    triggeredAbilities := #[
      TriggeredAbility.mkTrigger .thisEnters { body := Instruction.addMana { spec := .sequence #[(.colored .red, .chosenX)] } }
    ]
  }
  let gXPerm0 := (insertObject g3 xPermManaDef p0 (.hand p0)).addMana p0 .colorless 3
  let gXPermCast :=
    mustApply (mustApply (mustApply gXPerm0 p0 (.cast (gXPerm0.player p0).hand.back!)) p0 (.chooseX 3)) p0 .pay
  let gXPermEntered := mustApply (mustApply (mustApply gXPermCast p0 .pass) p1 .pass) p2 .pass
  let gXPermTrigRes := mustApply (mustApply (mustApply gXPermEntered p0 .pass) p1 .pass) p2 .pass
  mustHold "4b_modalTriggerLkiToughnessAndPermanentChosenX"
    ((match gOakResPaused.pending with | .scry q 1 _ => q == p0 | _ => false) &&
     (gOakFinished.player p0).manaPool.green == 5 &&
     (gXPermTrigRes.player p0).manaPool.red == 3) &&
  mustHold "4.replay" (replayOk #[gOakFinished, gXPermTrigRes])

end Part14G4


end Phase48Item4EventAlignment

end Mtg.Engine.EventTests.Shard1

-- Merged from Part15.lean
namespace Mtg.Engine.EventTests.Shard2
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

section Phase49Item1EventAlignment

namespace Part15G1

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def p3 : PlayerId := ⟨3⟩

private def g4 :=
  (miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })).change
    (.addPlayer { id := p3, name := "Jace" })

private def zeroInstDef : CardDef := {
  name := "P49i1 ZeroBolt"
  manaCost := ManaCost.zero
  types := #[.instant]
  spellAbility := some { effect := Effect.gainLife 1 }
}

private def bigSorcDef : CardDef := {
  name := "P49i1 HugeSorc"
  manaCost := ManaCost.ofGeneric 6
  types := #[.sorcery]
  spellAbility := some { effect := Effect.gainLife 1 }
}

private def oddEvenDef : CardDef := {
  name := "P49i1 OddStatue"
  types := #[.artifact]
  staticAbilities := #[.asEntersChooseOddEven]
}

private def payGen (q : PlayerId) (n : Nat) : Pending :=
  .resolutionChoice q (.chooseBool s!"may pay \{{n}}"
    (cost? := some (CostSpec.ofGeneric n))
    (defaultAns := .payManaForAgent) (kind := .interp true none))

#guard
  let zeroToughDef : CardDef := creature "P49i1 Germ" ManaCost.empty #[.germ] 0 0
  -- 1a(i). `Decisions.chooseReplacement` invokes `finishResolutionChoice` when `reopenDeferredExileCasts`
  --        ceases an exhausted/uncastable `pendingFreeCopies` stash (`pending == .none`),
  --        running SBA (`0/0` Germ dies), stacking waiting triggers, and granting priority:
  let gCopy0 := insertObject (addPermanent g4 zeroToughDef p1 p1) bigSorcDef p0 (.hand p0)
  let germId := (gCopy0.permanentsOf p1)[0]!.id
  let (gCopy1, copyExId) :=
    gCopy0.move (gCopy0.player p0).hand.back! .exile none (isCopy := some true) (cause := some testCause)
  let gCopyAnchor := addPermanent gCopy1 ({ name := "P49i1 Anchor", types := #[.artifact] }) p0 p0
  let anchorObj := (gCopyAnchor.permanentsOf p0).back!
  let wtGain1 : WaitingTrigger := {
    controller := p0
    source := anchorObj
    ability := TriggeredAbility.mkTrigger (.gainLife .you) { body := Instruction.gainLifeFixed 1 }
    eventCause := some testCause
  }
  let gRepEmpty0 := insertObject gCopyAnchor oddEvenDef p0 (.hand p0)
  let (gRepEmptyPaused, _) :=
    gRepEmpty0.putOntoBattlefield (gRepEmpty0.player p0).hand.back! p0 (cause := some testCause)
  let gRepEmptyDone :=
    mustApply
      (gRepEmptyPaused.changes (
        #[.enqueueWaitingTriggers #[wtGain1]] ++
        (if gRepEmptyPaused.continuations.isEmpty then #[.pushContinuationFrame {}] else #[]) ++
        #[.continuation (.pendingFreeCopies (some (p0, #[copyExId], 0, 0)))]))
      p0 (.chooseMode 0)
  -- 1a(ii). `Leaving.playerLeavesGameCore` / `Concede.stepConcedeTail` keep `pendingMayCastFromExile`
  --         intact and reopen it once a linked-exile return replacement (`oddEvenDef` returning to `p1`
  --         when `p2` concedes) finishes:
  let gLink0 := addPermanent (insertObject g4 zeroInstDef p0 .exile) oddEvenDef p1 p1
  let exInstId := (gLink0.objects.filter (fun (o : GameObject) => o.zone == .exile)).back!.id
  let oddPerm := (gLink0.permanentsOf p1).back!
  let gLink1 := addPermanent gLink0 ({ name := "P49i1 Cage", types := #[.artifact] }) p2 p2
  let cageId := (gLink1.permanentsOf p2).back!.id
  let gLink2 := gLink1.exileUntilSourceLeaves (some cageId) oddPerm (cause := some testCause)
  let gLink3 :=
    gLink2.changes #[
      .pushContinuationFrame { pendingMayCastFromExile := some (p0, #[exInstId], 1) },
      .pending (payGen p2 1) ]
  let gLinkPaused := mustApply gLink3 p2 .concede
  let gLinkReopened := mustApply gLinkPaused p1 (.chooseMode 0)
  mustHold "1a" (mustHold "1a_chooseReplacementEmptyStashFinishFraChoice"
      ((gRepEmptyDone.findObject? copyExId).isNone &&
       (gRepEmptyDone.findObject? germId).isNone &&
       (gRepEmptyDone.player p1).graveyard.any (fun id => (gRepEmptyDone.object! id).name == zeroToughDef.name) &&
       gRepEmptyDone.stack.size == 1 &&
       gRepEmptyDone.pending == .none)) &&
  mustHold "1.replay"
    (replayOk #[gRepEmptyDone]) &&
  mustHold "1a" (mustHold "1a_leavingPostBodyReplacementDeferredReopen"
      ((match gLinkPaused.pending with | .chooseReplacement q _ => q == p1 | _ => false) &&
       gLinkReopened.pending == .resolutionChoice p0 (.castDuringResolution (.exileCasts #[exInstId] 1)))) &&
  mustHold "1.replay"
    (replayOk #[gLinkPaused]) &&
  mustHold "1.replay"
    (replayOk #[gLinkReopened])

#guard
  -- 1a(iii)(a). `Casting.finishPostCast` & trampoline priority execution preserve cross-seat `pendingMayCastFromExile`,
  --             intercept in `stepReceivePriority`, and clear `pendingFreeCopies` before `beginResolutionChoice`:
  let gCross0 := insertObject (insertObject g4 zeroInstDef p0 .exile) zeroInstDef p1 (.hand p1)
  let crossExId := (gCross0.objects.filter (fun (o : GameObject) => o.zone == .exile)).back!.id
  let gCrossP1Prio :=
    (mustApply gCross0 p0 .pass).change
      (.pushContinuationFrame { pendingMayCastFromExile := some (p0, #[crossExId], 1) })
  let gCrossFinishRun :=
    (gCrossP1Prio.pushTask (.work (.finishPostCast p1 true))).runUntilIdleOrPrompt 0
  let gCrossAfterP1Cast := mustApply gCrossP1Prio p1 (.cast (gCrossP1Prio.player p1).hand.back!)
  let gEmptyStashP1 :=
    (mustApply gCross0 p0 .pass).change
      (.pushContinuationFrame { pendingMayCastFromExile := some (p0, #[], 1) })
  let gEmptyStashRun :=
    (gEmptyStashP1.pushTask (.work (.finishPostCast p1 true))).runUntilIdleOrPrompt 0
  let gFreeCopyCast0 := insertObject (insertObject g4 zeroInstDef p0 (.hand p0)) zeroInstDef p0 (.hand p0)
  let (gFreeCopyCast1, freeCopyId) :=
    gFreeCopyCast0.move (gFreeCopyCast0.player p0).hand.back! .exile none (isCopy := some true) (cause := some testCause)
  let gFreeCopyCast2 :=
    gFreeCopyCast1.change (.pushContinuationFrame { pendingFreeCopies := some (p0, #[freeCopyId], 5, 1) })
  let gAfterP0CastFreeCopy := mustApply gFreeCopyCast2 p0 (.cast (gFreeCopyCast2.player p0).hand.back!)
  mustHold "1a_crossSeatFinishPostCastAndFreeCopiesClear"
    (gCrossFinishRun.pending == .resolutionChoice p0 (.castDuringResolution (.exileCasts #[crossExId] 1)) &&
     gCrossFinishRun.pendingMayCastFromExile.isNone &&
     gCrossFinishRun.queuedPriorityRecipient? == some p1 &&
     gCrossAfterP1Cast.pending == .resolutionChoice p0 (.castDuringResolution (.exileCasts #[crossExId] 1)) &&
     gCrossAfterP1Cast.pendingMayCastFromExile.isNone &&
     gEmptyStashRun.pending == .none &&
     gEmptyStashRun.priority == p1 &&
     gEmptyStashRun.pendingMayCastFromExile.isNone &&
     gAfterP0CastFreeCopy.pending == .resolutionChoice p0 (.castDuringResolution (.freeCopies #[freeCopyId] 5 1)) &&
     gAfterP0CastFreeCopy.pendingFreeCopies.isNone) &&
  mustHold "1.replay" (replayOk #[gCrossFinishRun, gCrossAfterP1Cast, gEmptyStashRun, gAfterP0CastFreeCopy])

#guard
  -- 1a(iii)(b). Departed grantee (`!g.stillInGame p2`): `finishPostCast p2` clears `p2`'s own stashes & ceases copies:
  let gDepStash0 := mustApply (insertObject (insertObject g4 zeroInstDef p0 .exile) zeroInstDef p0 (.hand p0)) p2 .concede
  let depExInstId := (gDepStash0.objects.filter (fun (o : GameObject) => o.zone == .exile)).back!.id
  let (gDepStash1, depFreeCopyId) :=
    gDepStash0.move (gDepStash0.player p0).hand.back! .exile none (isCopy := some true) (cause := some testCause)
  let gDepStash2 :=
    gDepStash1.change
      (.pushContinuationFrame {
        pendingMayCastFromExile := some (p2, #[depExInstId], 1)
        pendingFreeCopies := some (p2, #[depFreeCopyId], 5, 1)
      })
  let gDepDirectRun :=
    (gDepStash2.pushTask (.work (.finishPostCast p2 true))).runUntilIdleOrPrompt 0
  let gDepInResRun :=
    (gDepStash2.changes #[
      .pushTask (.driver (.receivePriority p0)),
      .pushTask (.driver .finishResolution),
      .pushTask (.work (.finishPostCast p2 true)) ]).runUntilIdleOrPrompt 0
  let gDepPostCastDone :=
    (gDepStash2.finishPostCast p2 (grantPriority := false)).completeActiveResolutions
  mustHold "1a_departedGranteeFinishPostCastCleanup"
    (gDepDirectRun.pending == .none &&
     gDepDirectRun.priority == p3 &&
     (gDepDirectRun.findObject? depFreeCopyId).isNone &&
     gDepInResRun.pending == .none &&
     gDepInResRun.priority == p0 &&
     gDepInResRun.continuations.isEmpty &&
     (gDepInResRun.findObject? depFreeCopyId).isNone &&
     gDepPostCastDone.pending == .none &&
     gDepPostCastDone.pendingMayCastFromExile.isNone &&
     gDepPostCastDone.pendingFreeCopies.isNone &&
     (gDepPostCastDone.findObject? depFreeCopyId).isNone &&
     gDepPostCastDone.continuations.isEmpty) &&
  mustHold "1.replay" (replayOk #[gDepDirectRun, gDepInResRun, gDepPostCastDone])

#guard
  -- 1b(i). `StateBasedActions.checkSBACountedWithLeaves` restores `savedIn` (`payGen p1 1`)
  --        at fixpoint BEFORE lower queued `.work` (`.gainLife p0 3`) runs:
  let gSbaOuter0 :=
    (g4.loseLife p2 20 (cause := some testCause)).changes #[
      .pushContinuationFrame {},
      .pushTask (.work (.gainLife p0 3 (some testCause))) ]
  let (gSbaOuterPaused, _, _) :=
    gSbaOuter0.checkSBACountedWithLeaves (savedIn := some (payGen p1 1))
  let gSbaOuterAfterDecline := mustApply gSbaOuterPaused p1 .decline
  -- 1b(ii). `WorkStep.restorePending` on `.resolveRandom (.chooseObject #[onePermId, missingId])`
  --         (< 2 live objects -> auto-resolves without opening a prompt and resumes `.driver (.receivePriority p1)`)
  --         and `rewindProposal := true` unwinding `.proposalScope` to enclosing `.driver (.receivePriority p1)`:
  let gOnePerm := addPermanent g4 bear p0 p0
  let onePermId := (gOnePerm.permanentsOf p0)[0]!.id
  let gProbeRandomSingle0 :=
    gOnePerm.changes #[
      .pushContinuationFrame { afterRandom := .gainLife p0 1 },
      .pushTask (.driver (.receivePriority p1)) ]
  let gProbeRandomSingleRun :=
    (gProbeRandomSingle0.stepTaskFrame
      (.work (.restorePending (.resolveRandom (.chooseObject #[onePermId, ⟨999001⟩]))))).runUntilIdleOrPrompt 0
  let bigInstDef : CardDef := { bigSorcDef with name := "P49i1 HugeInst", types := #[.instant] }
  let gRewindBase0 := insertObject g4 bigInstDef p2 (.hand p2)
  let gRewindBaseP2 := (gRewindBase0.change (.priority p2)).pushTask (.driver (.receivePriority p1))
  let gRewindProposed := mustApply gRewindBaseP2 p2 (.cast (gRewindBaseP2.player p2).hand.back!)
  let gProbeRewindRun :=
    (gRewindProposed.changes (
      #[.pending .none] ++
      (if gRewindProposed.continuations.isEmpty then #[.pushContinuationFrame {}] else #[]) ++
      #[.pushTask (.work (.restorePending .none none #[p2] true))])).runUntilIdleOrPrompt 0
  -- 1b(iii). `WorkStep.move` & `.chooseReplacement` draining into an enclosing `.driver (.receivePriority p1)`:
  let gMoveProbe0 := insertObject g4 oddEvenDef p0 (.hand p0)
  let handOddId := (gMoveProbe0.player p0).hand.back!
  let (gMovePaused, _) := gMoveProbe0.putOntoBattlefield handOddId p0 (cause := some testCause)
  let gMovePausedSeq := gMovePaused.change (.insertTask 0 (.driver (.receivePriority p1)))
  let gMoveDone := mustApply gMovePausedSeq p0 (.chooseMode 0)
  let item1bOk :=
    mustHold "1b_sbaOuterAfterFolding"
      (gSbaOuterPaused.pending == payGen p1 1 &&
       (gSbaOuterPaused.player p2).leftTheGame &&
       (gSbaOuterPaused.player p0).life == 20 &&
       (gSbaOuterAfterDecline.player p0).life == 23) &&
    mustHold "1b_restorePendingRandomAndRewindExecution"
      (gProbeRandomSingleRun.pending == .none &&
       (gProbeRandomSingleRun.player p0).life == 21 &&
       gProbeRandomSingleRun.priority == p1 &&
       gProbeRewindRun.proposedSpell.isNone &&
       gProbeRewindRun.pending == .none &&
       gProbeRewindRun.priority == p1) &&
    mustHold "1b_moveAndReplacementOrderTrampolineDrain"
      ((match gMovePausedSeq.pending with | .chooseReplacement q _ => q == p0 | _ => false) &&
       gMovePausedSeq.queuedPriorityRecipient? == some p1 &&
       gMoveDone.pending == .none &&
       gMoveDone.priority == p1 &&
       (gMoveDone.permanentsOf p0).any (·.name == oddEvenDef.name))
  mustHold "1b" item1bOk &&
  mustHold "1.replay"
    (replayOk #[gSbaOuterPaused]) &&
  mustHold "1.replay"
    (replayOk #[gSbaOuterAfterDecline]) &&
  mustHold "1.replay"
    (replayOk #[gProbeRandomSingleRun]) &&
  mustHold "1.replay"
    (replayOk #[gProbeRewindRun]) &&
  mustHold "1.replay"
    (replayOk #[gMoveDone])

end Part15G1


end Phase49Item1EventAlignment

section Phase49Item2EventAlignment

private def mustStepAgent49i2 (g : Game) (p : PlayerId) : Game :=
  match Agent.choose g p with
  | some act => mustApply g p act
  | none => panic! "Phase49Item2EventAlignment: Agent.choose returned none"

namespace Part15G2

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def g3 := miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })

-- 2a(i). `Casting.paidResolutionOrigPerm?`:
--        - Off-turn sorcery without `ignoreTiming` does NOT splice `anyMana`;
--        - Continuous Flash (`Keywords.flash` granted via `.abilities`) allows splicing `anyMana` off-turn;
--        - `asAdventure := true` rejects `fromAdventure := true` permissions (`!pm.fromAdventure`):
private def advKnightDef : CardDef := {
  bear with
  name := "P49i2 AdvKnight"
  manaCost := { symbols := #[.colored .red, .colored .red] }
  subFaces := #[{
    kind := .adventure
    name := "P49i2 AdvQuest"
    manaCost := { symbols := #[.colored .red] }
    types := #[.instant]
    spellAbility := some { effect := Effect.gainLife 1 }
  }]
}

-- 2a(iii). `Costs.playManaCost` `freeRG` + `mayCastExiledBySource` `.asAnyMana` on colored `increase`
--          (vs non-grant `exiledBy`), `playsWithoutPayingManaCost` with Null Summoner vs unpayable `payLife`,
--          and `playPermissionFor?` `face?` mana-value parity on Adventure faces:
private def nullSummonerDef : CardDef := {
  bear with
  name := "P49i2 NullSummoner"
  staticAbilities := #[.castExiledWithSevenInGraveyard]
}

private def rgCreatureDef : CardDef := {
  bear with
  name := "P49i2 GruulBoar"
  manaCost := { symbols := #[.colored .red, .colored .green] }
}

private def gNull0 :=
  Id.run do
    let mut g := addPermanent (emptyHand g3 p0) nullSummonerDef p0 p0
    for _ in [0:7] do
      g := insertObject g bear p0 (.graveyard p0)
    return g

private def nullId := (gNull0.permanentsOf p0).find? (·.name == nullSummonerDef.name) |>.get!.id

private def gNullCage := addPermanent gNull0 ({ name := "P49i2 InertCage", types := #[.artifact] }) p0 p0

private def inertCageId := (gNullCage.permanentsOf p0).back!.id

private def gRgEx0 := insertObject (insertObject gNullCage rgCreatureDef p0 .exile) rgCreatureDef p0 .exile

private def rgExIds := (gRgEx0.objects.filter (fun (o : GameObject) => o.zone == .exile)).map (·.id)

private def rgByNullId := rgExIds[0]!

private def rgByCageId := rgExIds[1]!

private def gRgNoFree :=
  ((gRgEx0.changeObject rgByNullId (.exiledBy (some nullId))).changeObject
    rgByCageId (.exiledBy (some inertCageId))).loseLife p0 19

private def gRgEx1 :=
  gRgNoFree.createEffect (.pendingFreeRGCreatureThisTurn p0) (cause := some testCause)

#guard
  -- 2a(i)-(ii). `Casting.paidResolutionOrigPerm?` & `CastSpell` `hasMorphChoice` `prepareSource` guard:
  let toOffTurnP1 (g : Game) : Game :=
    (g.record (GameEvent.turnBegan g.turnNumber p1 false (cause := some testCause))).change (.priority p0)
  let gPaid0 := insertObject (toOffTurnP1 g3) advKnightDef p0 .exile
  let paidExId := (gPaid0.objects.filter (fun (o : GameObject) => o.zone == .exile)).back!.id
  let gPaidAnySorc :=
    gPaid0.createEffect
      (.permission (some p0) (.playFromExile paidExId { player := p0, anyMana := true, fromAdventure := true }) .untilEndOfTurn)
      (cause := some testCause)
  let offTurnNoFlashPerm := gPaidAnySorc.paidResolutionOrigPerm? p0 (gPaidAnySorc.object! paidExId)
  let gPaidWithFlash :=
    gPaidAnySorc.createEffect
      (.layered (.objects #[paidExId]) (.abilities { keywords := #[Keyword.flash] } .none) .untilEndOfTurn)
      (cause := some testCause)
  let offTurnFlashCreaturePerm := gPaidWithFlash.paidResolutionOrigPerm? p0 (gPaidWithFlash.object! paidExId)
  let offTurnFromAdvRejected :=
    gPaidWithFlash.paidResolutionOrigPerm? p0 (gPaidWithFlash.object! paidExId)
      (face? := some (advKnightDef.adventure.get!.toCardDef))
  let prepHostDef : CardDef := {
    bear with
    name := "P49i2 PrepHost"
    subFaces := #[{
      kind := .prepare
      name := "P49i2 PrepRally"
      manaCost := ManaCost.empty
      types := #[.instant]
      spellAbility := some { effect := Effect.gainLife 1 }
    }]
  }
  let morphLegalFrontDef : CardDef := {
    bear with
    name := "P49i2 MorphLegalFront"
    manaCost := ManaCost.ofGeneric 2
    keywords := #[.morph (CostSpec.ofGeneric 2)]
  }
  let morphBlockedFrontDef : CardDef := {
    bear with
    name := "P49i2 MorphBlockedFront"
    manaCost := ManaCost.ofGeneric 2
    staticAbilities := #[.castOnlyIfGraveyardAtLeast 3]
    keywords := #[.morph (CostSpec.ofGeneric 2)]
  }
  let gPrepBase0 := addPermanent g3 prepHostDef p0 p0
  let prepSrc := (gPrepBase0.permanentsOf p0).back!
  let gPrepBase1 :=
    insertObject (insertObject (gPrepBase0.becomePrepared prepSrc (cause := some testCause))
      morphLegalFrontDef p0 .exile) morphBlockedFrontDef p0 .exile
  let exMorphIds := (gPrepBase1.objects.filter (fun (o : GameObject) =>
    o.zone == .exile && (o.name == morphLegalFrontDef.name || o.name == morphBlockedFrontDef.name))).map (·.id)
  let legalPrepMorphId := exMorphIds[0]!
  let blockedPrepMorphId := exMorphIds[1]!
  let gPrepBoth :=
    (((gPrepBase1.createEffect
        (.permission (some p0) (.playFromExile legalPrepMorphId
          { player := p0, withoutManaCost := true, prepareSource := some prepSrc.id }) .untilEndOfTurn)
        (cause := some testCause)).createEffect
      (.permission (some p0) (.playFromExile legalPrepMorphId { player := p0 }) .untilEndOfTurn)
      (cause := some testCause)).createEffect
      (.permission (some p0) (.playFromExile blockedPrepMorphId
        { player := p0, withoutManaCost := true, prepareSource := some prepSrc.id }) .untilEndOfTurn)
      (cause := some testCause)).createEffect
      (.permission (some p0) (.playFromExile blockedPrepMorphId { player := p0 }) .untilEndOfTurn)
      (cause := some testCause)
  let gPrepOkCast := mustApply gPrepBoth p0 (.cast legalPrepMorphId)
  let gPrepFbCast := mustApply gPrepBoth p0 (.cast blockedPrepMorphId)
  mustHold "2a_paidResolutionOrigPerm"
    (offTurnNoFlashPerm.isNone &&
     offTurnFlashCreaturePerm.any (fun pm => pm.anyMana && !pm.ignoreTiming) &&
     offTurnFromAdvRejected.isNone) &&
  mustHold "2a_prepareSourceMorphGuard"
    (gPrepOkCast.pending != .chooseAlternativeCast p0 .morph &&
     gPrepOkCast.stack.size == 1 &&
     !(gPrepOkCast.object! gPrepOkCast.stack.back!.objectId).status.faceDown &&
     gPrepFbCast.pending == .chooseAlternativeCast p0 .morph) &&
  mustHold "2.replay" (replayOk #[gPrepOkCast, gPrepFbCast])

#guard
  -- 2a(iii). `Costs.playManaCost` `freeRG` + `mayCastExiledBySource` & Adventure face mana-value parity:
  let costByNullWithBlueTax :=
    gRgEx1.playManaCost { gRgEx1.object! rgByNullId with controller := some p0 } rgCreatureDef
      (increase := { symbols := #[.colored .blue] })
  let costByCageWithBlueTax :=
    gRgEx1.playManaCost { gRgEx1.object! rgByCageId with controller := some p0 } rgCreatureDef
      (increase := { symbols := #[.colored .blue] })
  let gNullWithUnpayableLife :=
    gRgNoFree.createEffect
      (.permission (some p0) (.playFromExile rgByNullId { player := p0, payLifeEqualManaValue := true }) .untilEndOfTurn)
      (cause := some testCause)
  let bigAdvDef : CardDef := {
    bear with
    name := "P49i2 GiantAdv"
    manaCost := ManaCost.ofGeneric 6
    subFaces := #[{
      kind := .adventure
      name := "P49i2 TinySpark"
      manaCost := { symbols := #[.colored .red] }
      types := #[.instant]
      spellAbility := some { effect := Effect.gainLife 1 }
    }]
  }
  let gAdvLife0 := (insertObject g3 bigAdvDef p0 .exile).loseLife p0 18
  let advLifeExId := (gAdvLife0.objects.filter (fun (o : GameObject) => o.zone == .exile)).back!.id
  let gAdvLife1 :=
    (gAdvLife0.createEffect
      (.permission (some p0) (.playFromExile advLifeExId { player := p0, payLifeEqualManaValue := true }) .untilEndOfTurn)
      (cause := some testCause)).createEffect
      (.permission (some p0) (.playFromExile advLifeExId { player := p0 }) .untilEndOfTurn)
      (cause := some testCause)
  let permCreatureAt2Life := gAdvLife1.playPermissionFor? p0 (gAdvLife1.object! advLifeExId)
  let permAdvAt2Life :=
    gAdvLife1.playPermissionFor? p0 (gAdvLife1.object! advLifeExId)
      (face? := some (bigAdvDef.adventure.get!.toCardDef))
  mustHold "2a_freeRGAnyManaMayCastExiledAndAdvFaceLife"
    ((ManaPool.empty.add (.colored .green) 1).canPay costByNullWithBlueTax &&
     !(ManaPool.empty.add (.colored .green) 1).canPay costByCageWithBlueTax &&
     !gNullWithUnpayableLife.playsWithoutPayingManaCost (gNullWithUnpayableLife.object! rgByNullId) &&
     permCreatureAt2Life.any (!·.payLifeEqualManaValue) &&
     permAdvAt2Life.any (·.payLifeEqualManaValue))

#guard
  -- 2b(i)-(ii). `Agent.choose` Morph split & live non-stack `stackCtrl?` / `latestExileToStackAfterController?`:
  let forbidFrontMorphDef : CardDef := {
    bear with
    name := "P49i2 ForbidFrontMorph"
    manaCost := ManaCost.ofGeneric 2
    staticAbilities := #[.castOnlyIfGraveyardAtLeast 3]
    keywords := #[.morph (CostSpec.ofGeneric 2)]
  }
  let gAgMorph2 :=
    insertObject (addPermanent (addPermanent (emptyHand g3 p0) forest p0 p0) forest p0 p0)
      forbidFrontMorphDef p0 (.hand p0)
  let gAgMorph3 := addPermanent gAgMorph2 forest p0 p0
  let agAt2Passes :=
    match Agent.choose gAgMorph2 p0 with | some .pass => true | _ => false
  let agAt3Casts :=
    match Agent.choose gAgMorph3 p0 with
    | some (.cast id) => id == (gAgMorph3.player p0).hand.back!
    | _ => false
  let gAgMorphCastDone :=
    mustStepAgent49i2 (mustStepAgent49i2 (mustStepAgent49i2 (mustStepAgent49i2 (mustStepAgent49i2 (mustStepAgent49i2 gAgMorph3 p0) p0) p0) p0) p0) p0
  let gLkiAdv0 := insertObject g3 advKnightDef p0 .exile
  let lkiExId0 := (gLkiAdv0.objects.filter (fun (o : GameObject) => o.zone == .exile)).back!.id
  let (gLkiStack, lkiStackId) := gLkiAdv0.move lkiExId0 .stack (some p1) (cause := some testCause)
  let (gLkiBounced, lkiHandId) := gLkiStack.move lkiStackId (.hand p0) none (cause := some testCause)
  let (gLkiReExiled, lkiReExId) := gLkiBounced.move lkiHandId .exile none (cause := some testCause)
  let gLkiReExWithOwnerGrant :=
    gLkiReExiled.createEffect
      (.permission (some p0) (.playFromExile lkiReExId { player := p0, fromAdventure := true }) .untilEndOfTurn)
      (cause := some testCause)
  let ghostId : ObjectId := ⟨777001⟩
  let ghostObj : GameObject := { id := ghostId, printed := advKnightDef, owner := p0, zone := .exile }
  let gSameId0 :=
    ((g3.record (GameEvent.moved g3.turnNumber
        { id := some ghostId, name := advKnightDef.name, owner := p0, zone := .exile }
        .exile .stack
        (after := some { id := some ghostId, name := advKnightDef.name, owner := p0, controller := some p1, zone := .stack })
        (cause := testCause))).record
      (GameEvent.moved g3.turnNumber
        { id := some ghostId, name := advKnightDef.name, owner := p0, controller := some p1, zone := .stack }
        .stack .exile
        (after := some { id := some ghostId, name := advKnightDef.name, owner := p0, zone := .exile })
        (cause := testCause))).createEffect
      (.permission (some p0) (.playFromExile ghostId { player := p0, fromAdventure := true }) .untilEndOfTurn)
      (cause := some testCause)
  mustHold "2b_agentMorphSplit"
    (agAt2Passes &&
     agAt3Casts &&
     gAgMorphCastDone.stack.size == 1 &&
     (gAgMorphCastDone.object! gAgMorphCastDone.stack.back!.objectId).status.faceDown) &&
  mustHold "2b_liveNonStackAndLatestExileStackLki"
    ((gLkiReExWithOwnerGrant.playPermissionsFor p1 (gLkiReExWithOwnerGrant.object! lkiReExId)).isEmpty &&
     (gSameId0.playPermissionsFor p1 ghostObj).isEmpty) &&
  mustHold "2.replay" (replayOk #[gAgMorphCastDone, gLkiReExWithOwnerGrant])

#guard
  -- 2b(iii)-(iv). Multi-stage `expireUntilNextTurnEffects` play-from-exile log & post-restore return-control name:
  let gTwoStage0 := mustApply (insertObject g3 bear p0 .exile) p2 .concede
  let twoStageId := (gTwoStage0.objects.filter (fun (o : GameObject) => o.zone == .exile)).back!.id
  let gTwoStage1 :=
    (gTwoStage0.createEffect
      (.permission (some p0) (.playFromExile twoStageId { player := p0 }) (.untilNextTurnOf p2))
      (cause := some testCause)).createEffect
      (.permission (some p0) (.playFromExile twoStageId { player := p0 }) (.untilEndOfNextTurnOf p2))
      (cause := some testCause)
  let gAfterTwoStageExp := gTwoStage1.expireUntilNextTurnEffects p2
  let logsAfterTwoStage :=
    gAfterTwoStageExp.events.filterMap fun
      | .engine _ (.logPlayFromExileExpired _ nm) _ => some s!"{nm} can no longer be played from exile"
      | .engine _ (.logMsg m) _ => if m.endsWith "can no longer be played from exile" then some m else none
      | _ => none
  let gNullSuppExp :=
    (gRgEx1.createEffect
      (.permission (some p0) (.playFromExile rgByNullId { player := p0 }) .untilEndOfTurn)
      (cause := some testCause)).clearEOT
  let nullSuppLogs :=
    gNullSuppExp.events.filterMap fun
      | .engine _ (.logPlayFromExileExpired _ nm) _ => some s!"{nm} can no longer be played from exile"
      | .engine _ (.logMsg m) _ => if m.endsWith "can no longer be played from exile" then some m else none
      | _ => none
  let dragonCopyDef : CardDef := creature "P49i2 MirrorDragon" (ManaCost.ofGeneric 4) #[.dragon] 4 4
  let gCopyCtrl0 :=
    addPermanent (addPermanent g3 bear p0 p0)
      ({ name := "P49i2 Puppeteer", types := #[.creature], power := some (.fixed 1), toughness := some (.fixed 1) }) p1 p1
  let origBearObj := (gCopyCtrl0.permanentsOf p0).find? (·.name == bear.name) |>.get!
  let puppeteerObj := (gCopyCtrl0.permanentsOf p1).find? (·.name == "P49i2 Puppeteer") |>.get!
  let gCopyCtrl1 :=
    (gCopyCtrl0.createEffect
      (.layered (.objects #[origBearObj.id]) (.copy dragonCopyDef) (.whileSourceOnBattlefield puppeteerObj.id))
      (cause := some testCause)).createEffect
      (.layered (.objects #[origBearObj.id]) (.control p1) (.whileSourceOnBattlefield puppeteerObj.id))
      (cause := some testCause)
  let gCopyCtrlRestored := gCopyCtrl1.ceaseToExist puppeteerObj.id (cause := some testCause)
  let hasTrueRestoredNameLog :=
    gCopyCtrlRestored.events.any fun
      | .engine _ (.logMsg m) _ => m.contains "control" && m.contains bear.name
      | _ => false
  let hasStaleCopyNameControlLog :=
    gCopyCtrlRestored.events.any fun
      | .engine _ (.logMsg m) _ => m.contains "control" && m.contains dragonCopyDef.name
      | _ => false
  mustHold "2b_multiStageExpirePlayFromExileAndMayCastSuppression"
    (logsAfterTwoStage.size == 1 && nullSuppLogs.isEmpty) &&
  mustHold "2b_postRestoreNameInReturnControlLog"
    (hasTrueRestoredNameLog && !hasStaleCopyNameControlLog) &&
  mustHold "2.replay" (replayOk #[gAfterTwoStageExp, gNullSuppExp, gCopyCtrlRestored])

end Part15G2


end Phase49Item2EventAlignment

section Phase49Item3EventAlignment

namespace Part15G3

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def p3 : PlayerId := ⟨3⟩

private def g4 :=
  (miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })).change
    (.addPlayer { id := p3, name := "Jace" })

#guard
  let p4 : PlayerId := ⟨4⟩
  let g5 := g4.change (.addPlayer { id := p4, name := "Chandra" })
  -- 3a(i). Phased-out CR 800.4a unrelated-player guard (`owner == p3` living, `fallback == p0` already departed,
  --        `p2` concedes -> Bear phased out under `p1` is NOT exiled when unrelated `p2` leaves; then when `p1`
  --        leaves with `p3` & `p4` still alive, Bear IS exiled with `prevCtrl == some p1`!):
  let gPo0 := addPermanent g5 bear p3 p0
  let poBearId := (gPo0.permanentsOf p0)[0]!.id
  let gPoStolen :=
    (gPo0.createEffect (.layered (.objects #[poBearId]) (.control p1) .indefinite)
      (cause := some testCause)).phaseOut (gPo0.object! poBearId) (cause := some testCause)
  let gP0Conceded := mustApply gPoStolen p0 .concede -- default controller `p0` leaves; Bear stays phased out under `p1` (`fallback == p0` departed)
  let gP2Conceded := mustApply gP0Conceded p2 .concede -- unrelated `p2` leaves; `fallback == p0 != p2`, so Bear MUST remain phased out!
  let gP1Conceded := mustApply gP2Conceded p1 .concede -- controller `p1` leaves; now Bear IS exiled with `before.controller == some p1`!
  let p1LeaveExileSnapCtrl? :=
    gP1Conceded.events.findSomeRev? fun
      | .rules _ (.zone (.moved before _ .battlefield .exile ..)) _ _ =>
        if before.id == some poBearId then some before.controller else none
      | _ => none
  -- 3a(ii). `Leaving.endControlEffectsSimultaneously` `!applied.isEmpty` `appliedChangedInPreExpire` guard:
  --         Phased-out Bear owned by living `p3` with departed default controller `p2`, with BOTH `.copy` and
  --         `.control p1` `.untilEndOfTurn` effects: when `clearEOT` expires `.copy` + `.control p1` simultaneously
  --         on the phased-out permanent (`applied` empty), `!applied.isEmpty` prevents `appliedChangedInPreExpire`
  --         from falsely claiming survival, exiling under CR 800.4a!
  let cloneSrcDef : CardDef := creature "P49i3 CloneTemplate" (ManaCost.ofGeneric 3) #[.shapeshifter] 3 3
  let gSim0 := addPermanent g4 bear p3 p2
  let simBearId := (gSim0.permanentsOf p2)[0]!.id
  let gSim1 :=
    ((gSim0.createEffect
        (.layered (.objects #[simBearId]) (.copy cloneSrcDef) .untilEndOfTurn)
        (cause := some testCause)).createEffect
      (.layered (.objects #[simBearId]) (.control p1) .untilEndOfTurn)
      (cause := some testCause)).phaseOut (gSim0.object! simBearId) (cause := some testCause)
  let gSimP2Gone := mustApply gSim1 p2 .concede -- default controller `p2` leaves; `simBearId` stays phased out under `p1`
  let gSimEot := gSimP2Gone.clearEOT -- `.copy` + `.control p1` expire simultaneously -> `fallback == p2` (departed) -> exiled!
  -- 3a(iii). `!phasedOut` LTB/ETB trigger suppression in `Core.matchTriggers` & `Event.matchesTrigger`:
  let ltbWatcherDef : CardDef := {
    bear with
    name := "P49i3 LeaveWatcher"
    triggeredAbilities := #[
      TriggeredAbility.ofPattern (.permanentLeaves (.all #[.hasType .creature, .controlledBy .you]))
        (Instruction.gainLifeFixed 2)
    ]
  }
  let dyingPoDef : CardDef := {
    bear with
    name := "P49i3 PhasedVictim"
    triggeredAbilities := #[
      TriggeredAbility.mkTrigger .thisLeaves { body := Instruction.gainLifeFixed 3 }
    ]
  }
  let gTrigPo0 := addPermanent (addPermanent g4 ltbWatcherDef p0 p0) dyingPoDef p0 p0
  let victimObj := (gTrigPo0.permanentsOf p0).find? (·.name == dyingPoDef.name) |>.get!
  let gTrigPo1 := gTrigPo0.phaseOut victimObj (cause := some testCause)
  let (gTrigPoMoved, _) := gTrigPo1.move victimObj.id .exile none (cause := some testCause)
  let item3aOk :=
    mustHold "3a_unrelatedPlayerGuardAndPrevCtrlLki"
      ((gP2Conceded.object! poBearId).isBattlefieldObject &&
       (gP2Conceded.object! poBearId).status.phasedOut &&
       (gP1Conceded.findObject? poBearId).isNone &&
       gP1Conceded.objects.any (fun o => o.zone == .exile && o.owner == p3) &&
       p1LeaveExileSnapCtrl? == some (some p1)) &&
    mustHold "3a_simultaneousPhasedOutCopyControlExpiryExiles"
      ((gSimP2Gone.object! simBearId).status.phasedOut &&
       (gSimEot.findObject? simBearId).isNone &&
       gSimEot.objects.any (fun o => o.zone == .exile && o.owner == p3)) &&
    mustHold "3a_phasedOutLtbTriggerSuppression"
      gTrigPoMoved.waitingTriggers.isEmpty
  mustHold "3a" item3aOk &&
  mustHold "3.replay"
    (replayOk #[gP2Conceded]) &&
  mustHold "3.replay"
    (replayOk #[gP1Conceded]) &&
  mustHold "3.replay"
    (replayOk #[gSimEot]) &&
  mustHold "3.replay"
    (replayOk #[gTrigPoMoved])

#guard
  let oddEvenDef : CardDef := {
    name := "P49i3 OddStatue"
    types := #[.artifact]
    staticAbilities := #[.asEntersChooseOddEven]
  }
  -- 3b(i). `Phasing` entry `sbaPausedOnPhasing` batch deferral (`phaseOut`, `phaseInControlled`, and indirect `phaseIn`):
  let gPhPause0 := insertObject (addPermanent g4 bear p0 p0) oddEvenDef p0 (.hand p0)
  let phBearId := (gPhPause0.permanentsOf p0)[0]!.id
  let (gPhPausedBase, _) :=
    gPhPause0.putOntoBattlefield (gPhPause0.player p0).hand.back! p0 (cause := some testCause)
  let gDeferredPhaseOut := gPhPausedBase.phaseOut (gPhPausedBase.object! phBearId) (cause := some testCause)
  let batchUnchangedWhilePaused := gDeferredPhaseOut.currentBatch == gPhPausedBase.currentBatch
  let bearStillPhasedInWhilePaused := !(gDeferredPhaseOut.object! phBearId).status.phasedOut
  let gAfterResumePhaseOut := mustApply gDeferredPhaseOut p0 (.chooseMode 0)
  let gPhInPaused0 := insertObject gAfterResumePhaseOut oddEvenDef p0 (.hand p0)
  let (gPhInPaused1, _) :=
    gPhInPaused0.putOntoBattlefield (gPhInPaused0.player p0).hand.back! p0 (cause := some testCause)
  let gDeferredPhaseInCtrl := gPhInPaused1.phaseInControlled p0
  let bearStillPhasedOutWhilePaused := (gDeferredPhaseInCtrl.object! phBearId).status.phasedOut
  let gAfterResumePhaseInCtrl := mustApply gDeferredPhaseInCtrl p0 (.chooseMode 0)
  let outerEqDef : CardDef := {
    name := "P49i3 Blade"
    types := #[.artifact]
    subtypes := #[.equipment]
  }
  let subAuraDef : CardDef := {
    name := "P49i3 Polish"
    types := #[.enchantment]
    subtypes := #[.aura]
    staticAbilities := #[.enchantArtifactOrNonAuraEnchantment]
  }
  let gAtt0 :=
    addPermanent (addPermanent (addPermanent g4 bear p0 p0) outerEqDef p0 p0) subAuraDef p0 p0
  let attHostObj := (gAtt0.permanentsOf p0).find? (·.name == bear.name) |>.get!
  let attEqObj := (gAtt0.permanentsOf p0).find? (·.name == outerEqDef.name) |>.get!
  let attSubObj := (gAtt0.permanentsOf p0).find? (·.name == subAuraDef.name) |>.get!
  let gAttPhasedOut :=
    ((gAtt0.attachSourceTo attEqObj attHostObj (cause := some testCause)).attachSourceTo
      attSubObj attEqObj (cause := some testCause)).phaseOut attHostObj (cause := some testCause)
  let gAttPaused0 := insertObject gAttPhasedOut oddEvenDef p0 (.hand p0)
  let (gAttPaused1, _) :=
    gAttPaused0.putOntoBattlefield (gAttPaused0.player p0).hand.back! p0 (cause := some testCause)
  let gDeferredAttPhaseIn :=
    gAttPaused1.phaseIn (gAttPaused1.object! attEqObj.id) (cause := some testCause)
  let attEqStillPhasedOutWhilePaused := (gDeferredAttPhaseIn.object! attEqObj.id).status.phasedOut
  let gAfterResumeAttPhaseIn := mustApply gDeferredAttPhaseIn p0 (.chooseMode 0)
  mustHold "3b_phasingEntryBatchDeferral"
    (batchUnchangedWhilePaused &&
     bearStillPhasedInWhilePaused &&
     (gAfterResumePhaseOut.object! phBearId).status.phasedOut &&
     bearStillPhasedOutWhilePaused &&
     !(gAfterResumePhaseInCtrl.object! phBearId).status.phasedOut &&
     attEqStillPhasedOutWhilePaused &&
     (gAfterResumeAttPhaseIn.object! attHostObj.id).status.phasedOut &&
     !(gAfterResumeAttPhaseIn.object! attEqObj.id).status.phasedOut &&
     !(gAfterResumeAttPhaseIn.object! attSubObj.id).status.phasedOut) &&
  mustHold "3.replay" (replayOk #[gAfterResumePhaseOut, gAfterResumePhaseInCtrl, gAfterResumeAttPhaseIn])

#guard
  -- 3b(ii). `Phasing.departedNextTurnWouldHaveBegunSince` `preLogRegSeat` mid-log departure handling:
  let gT2 := g4.startNextTurnAndBegin
  let gQuietT2 := quiet gT2
  let gMidDep0 := addPermanent gQuietT2 bear p0 p0
  let midBearId := (gMidDep0.permanentsOf p0)[0]!.id
  let gMidDep1 := mustApply gMidDep0 p1 .concede
  let gMidDepT3 := gMidDep1.startNextTurnAndBegin
  let gMidDepStolen :=
    mustApply
      ((gMidDepT3.createEffect (.layered (.objects #[midBearId]) (.control p2) .indefinite)
          (cause := some testCause)).phaseOut (gMidDepT3.object! midBearId) (cause := some testCause))
      p2 .concede
  let gMidDepT4P3 := gMidDepStolen.startNextTurnAndBegin
  let gMidDepT5P0 := gMidDepT4P3.startNextTurnAndBegin
  let gMidDepT6P3 := gMidDepT5P0.startNextTurnAndBegin
  mustHold "3b_midLogDeparturePreLogRegSeat"
    ((gMidDepT4P3.object! midBearId).status.phasedOut &&
     (gMidDepT5P0.object! midBearId).status.phasedOut &&
     !(gMidDepT6P3.object! midBearId).status.phasedOut)

end Part15G3


end Phase49Item3EventAlignment

end Mtg.Engine.EventTests.Shard2

-- Merged from Part15b.lean
namespace Mtg.Engine.EventTests.Shard3
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests


section Phase49Item4EventAlignment

namespace Part15G4

private def p0 : PlayerId := ⟨0⟩

private def p2 : PlayerId := ⟨2⟩

private def g3 := emptyHand (miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })) p0

#guard
  -- 4a(i)-(ii). `availableManaExceptIds` unrestricted selection, `hasUsableNonPlainManaAbility` reserved sources,
  --             and `Casting.hasCostPreservingPaymentSubset` Vehicle `prop.sourceId` `equivKey` (>20 sources):
  let dragonRockDef : CardDef := {
    name := "P49i4 DragonLantern"
    types := #[.land]
    activatedAbilities := #[ActivatedAbility.manaAbility (.sequence #[(.colored .red, .const 1)]) (restriction := some .dragonSpell)]
  }
  let lanternGrantDef : CardDef := {
    name := "P49i4 ChromaticOrb"
    types := #[.artifact]
    staticAbilities := #[.grantLandsTapAnyColor]
  }
  let gAvail0 := addPermanent (addPermanent g3 dragonRockDef p0 p0) lanternGrantDef p0 p0
  let availPaysGreen := (gAvail0.availableMana p0).canPay { symbols := #[.colored .green] }
  let tapCreatureManaArtDef : CardDef := {
    name := "P49i4 SpringleafDrum"
    types := #[.artifact]
    activatedAbilities := #[{
      cost := CostSpec.ofItems #[.tapSelf, .tapObjects (.exact 1) (.all #[.hasType .creature, .tapped false, .controlledBy .you])]
      effect := { body := Instruction.addSimpleMana #[.colored .blue] }
    }]
  }
  let gDrum0 := addPermanent (addPermanent g3 tapCreatureManaArtDef p0 p0) bear p0 p0
  let bearDrumId := (gDrum0.permanentsOf p0).find? (·.name == bear.name) |>.get!.id
  let drumUsableFree := gDrum0.hasUsableNonPlainManaAbility p0
  let dummyPropReservingBear : ProposedSpell := {
    caster := p0
    spellId := bearDrumId
    original := gDrum0.object! bearDrumId
    cost := ManaCost.ofGeneric 1
    teamworkCreatures := #[bearDrumId]
  }
  let gDrumReserved := gDrum0.change (.proposedSpell (some dummyPropReservingBear))
  let drumBlockedWhenReserved := !gDrumReserved.hasUsableNonPlainManaAbility p0 (prop? := some dummyPropReservingBear)
  let animVehicleManaDef : CardDef := {
    creature "P49i4 ManaSkiff" ManaCost.empty #[.vehicle] 3 3 with
    types := #[.artifact, .creature]
    keywords := #[Keyword.haste]
    activatedAbilities := #[
      { cost := CostSpec.ofItems #[.mana (ManaCost.ofGeneric 20), .tapObjects (.totalPowerAtLeast (.const 3)) (.all #[.otherThan .this, .hasType .creature, .tapped false, .controlledBy .you])]
        effect := Effect.gainLife 2 },
      ActivatedAbility.manaAbility (.sequence #[(.colorless, .const 1)])
    ]
  }
  let onePowManaElfDef : CardDef := {
    llanowarElves with
    name := "P49i4 QuickElf"
    power := some (.fixed 1)
    toughness := some (.fixed 1)
    keywords := #[Keyword.haste]
  }
  let gSkiff0 :=
    Id.run do
      let mut g := addPermanent g3 animVehicleManaDef p0 p0
      for _ in [0:22] do
        g := addPermanent g onePowManaElfDef p0 p0
      return g
  let skiffId := (gSkiff0.permanentsOf p0).find? (·.name == animVehicleManaDef.name) |>.get!.id
  let gSkiffProp := mustApply gSkiff0 p0 (.activate skiffId 0)
  let skiffProp := gSkiffProp.proposedSpell.get!
  let skiffSubsetPreserves3Elves :=
    gSkiffProp.hasCostPreservingPaymentSubset ManaPool.empty (ManaCost.ofGeneric 20)
      (gSkiffProp.manaSourcesForProposed p0 skiffProp) (gSkiffProp.proposedManaSpend skiffProp)
      (prop? := some (p0, skiffProp))
  mustHold "4a_availUnrestrictedAndNonPlainReserved"
    (availPaysGreen && drumUsableFree && drumBlockedWhenReserved) &&
  mustHold "4a_vehiclePropSourceEquivKey" skiffSubsetPreserves3Elves &&
  mustHold "4.replay" (replayOk #[gSkiffProp])

#guard
  -- 4a(iii)-(iv). `Agent.payGenericOrTapFirstSource` `.mountainExtraRed` & `Agent` `.chooseX` cost reduction / `.combination`:
  let restrictedMtnOrbDef : CardDef := {
    name := "P49i4 SpellMountainOrb"
    types := #[.artifact]
    activatedAbilities := #[ActivatedAbility.manaAbility (.oneOf .anyColor (.const 1)) (restriction := some .instantOrSorcery)]
  }
  let gMtnOrb0 := addPermanent g3 restrictedMtnOrbDef p0 p0
  let mtnOrbId := (gMtnOrb0.permanentsOf p0)[0]!.id
  let gMtnOrb1 :=
    (gMtnOrb0.createEffect
      (.layered (.objects #[mtnOrbId]) (.types .add #[] #[.mountain] #[]) .untilEndOfTurn)
      (cause := some testCause)).createEffect
      (.playerRule p0 (.mountainExtraRed 1) .untilEndOfTurn) (cause := some testCause)
  let payGen (q : PlayerId) (n : Nat) : Pending :=
    .resolutionChoice q (.chooseBool s!"may pay \{{n}}"
      (cost? := some (CostSpec.ofGeneric n))
      (defaultAns := .payManaForAgent) (kind := .interp true none))
  let gMayPay1 := gMtnOrb1.change (.pending (payGen p0 1))
  let gMayPay2 := gMtnOrb1.change (.pending (payGen p0 2))
  let agPicksTruePeak :=
    (match Agent.choose gMayPay1 p0 with
     | some (.tapForMana id _) => id == mtnOrbId
     | _ => false) &&
    (match Agent.choose gMayPay2 p0 with
     | some .decline => true
     | _ => false)
  let xSorcDef : CardDef := {
    name := "P49i4 MindBlaze"
    manaCost := { symbols := #[.x] }
    types := #[.sorcery]
    spellAbility := some { effect := Effect.gainLife 1 }
  }
  let gRedX0 :=
    insertObject (g3.grantTypeCostLessThisTurn p0 .sorcery 1) xSorcDef p0 (.hand p0)
  let gRedXProp := mustApply gRedX0 p0 (.cast (gRedX0.player p0).hand.back!)
  let redXChoseOne :=
    match Agent.choose gRedXProp p0 with | some (.chooseX 1) => true | _ => false
  let urComboLandDef : CardDef := {
    name := "P49i4 SteamFalls"
    types := #[.land]
    activatedAbilities := #[ActivatedAbility.manaAbility (.combination (.explicit #[.colored .blue, .colored .red]) (.const 2))]
  }
  let xUrSorcDef : CardDef := {
    name := "P49i4 SteamX"
    manaCost := { symbols := #[.x, .colored .blue, .colored .red] }
    types := #[.sorcery]
    spellAbility := some { effect := Effect.gainLife 1 }
  }
  let gComboX0 :=
    insertObject (addPermanent (addPermanent g3 urComboLandDef p0 p0) forest p0 p0) xUrSorcDef p0 (.hand p0)
  let gComboXProp := mustApply gComboX0 p0 (.cast (gComboX0.player p0).hand.back!)
  let comboXChoseOne :=
    match Agent.choose gComboXProp p0 with | some (.chooseX 1) => true | _ => false
  mustHold "4a_restrictedMountainExtraRedTapPick" agPicksTruePeak &&
  mustHold "4a_chooseXCostReducedAndCombination" (redXChoseOne && comboXChoseOne)

#guard
  let p1 : PlayerId := ⟨1⟩
  -- 4b(i) & 4b(iii). `chosenX` across trigger / tapAndStun / createTokens & `Event.isTreasureSourceInLog`:
  let xEtbLifeDef : CardDef := {
    creature "P49i4 XHydraLifegiver" { symbols := #[.x] } #[.hydra] 2 2 with
    triggeredAbilities := #[
      TriggeredAbility.mkTrigger .thisEnters { body := Instruction.gainLife .chosenX }
    ]
  }
  let gXEtb0 := (insertObject g3 xEtbLifeDef p0 (.hand p0)).addMana p0 .colorless 4
  let gXEtbCast :=
    mustApply (mustApply (mustApply gXEtb0 p0 (.cast (gXEtb0.player p0).hand.back!)) p0 (.chooseX 4)) p0 .pay
  let gXEtbEntered := mustApply (mustApply (mustApply gXEtbCast p0 .pass) p1 .pass) p2 .pass
  let gXEtbResolved := mustApply (mustApply (mustApply gXEtbEntered p0 .pass) p1 .pass) p2 .pass
  let stunRodDef : CardDef := {
    name := "P49i4 StunWand"
    types := #[.artifact]
    activatedAbilities := #[{
      cost := CostSpec.ofItems #[.mana { symbols := #[.x] }]
      effect := { targets := .creature, body := Instruction.tapAndStun (.target 0) .chosenX }
    }]
  }
  let gStun0 := (addPermanent (addPermanent g3 stunRodDef p0 p0) bear p1 p1).addMana p0 .colorless 3
  let wandId := (gStun0.permanentsOf p0).find? (·.name == stunRodDef.name) |>.get!.id
  let p1BearId := (gStun0.permanentsOf p1)[0]!.id
  let gStunAct :=
    mustApply (mustApply (mustApply (mustApply gStun0 p0 (.activate wandId 0)) p0 (.chooseX 3)) p0 (.target (.permanent p1BearId))) p0 .pay
  let gStunResolved := mustApply (mustApply (mustApply gStunAct p0 .pass) p1 .pass) p2 .pass
  let warriorsXEffect : Effect := {
    body := Instruction.createTokens .warrior .chosenX
  }
  let gWarriorsX := g3.applyEffect p0 warriorsXEffect #[] (chosenX := some 2)
  let trArtDef : CardDef := { name := "P49i4 Chest", types := #[.artifact], subtypes := #[.treasure] }
  let gPoTr0 := addPermanent g3 trArtDef p0 p0
  let poTrObj := (gPoTr0.permanentsOf p0)[0]!
  let gPoTr1 := (quiet gPoTr0).phaseOut poTrObj (cause := some testCause)
  let gPoTrMana := gPoTr1.addMana p0 (.colored .red) 1 (source := some poTrObj.id)
  let createdTrId : ObjectId := ⟨888001⟩
  let gCrTr0 :=
    (quiet g3).record (GameEvent.created g3.turnNumber p0
      { id := some createdTrId, name := "Treasure", owner := p0, controller := some p0,
        zone := .battlefield, types := #[.artifact], subtypes := #[.treasure], token := true }
      (cause := testCause))
  let gCrTrMana := gCrTr0.addMana p0 (.colored .blue) 1 (source := some createdTrId)
  let gGyTr0 := quiet (insertObject g3 trArtDef p0 (.graveyard p0))
  let gyTrId := (gGyTr0.player p0).graveyard.back!
  let gyTrSnap := gGyTr0.snapshot (gGyTr0.object! gyTrId)
  let gGyTrLogged :=
    gGyTr0.record (GameEvent.abilityActivated gGyTr0.turnNumber ⟨888002⟩ gyTrSnap p0 (.nonMana none false false false) (cause := some testCause))
  let gGyTrMana := gGyTrLogged.addMana p0 (.colored .black) 1 (source := some gyTrId)
  mustHold "4b_chosenXAcrossTriggerFraAndFrc"
    ((gXEtbResolved.player p0).life == 24 &&
     (gStunResolved.object! p1BearId).status.stun == 3 &&
     ((gWarriorsX.permanentsOf p0).filter (fun o => gWarriorsX.hasSubtype o .warrior || o.name.contains "Warrior")).size == 2) &&
  mustHold "4b_treasureSourceInLogPhasedOutCreatedAndBfZone"
    (GameEvent.isTreasureSourceInLog gPoTr1.events poTrObj.id &&
     (gPoTrMana.player p0).manaPool.units.all (·.fromTreasure) &&
     GameEvent.isTreasureSourceInLog gCrTr0.events createdTrId &&
     (gCrTrMana.player p0).manaPool.units.all (·.fromTreasure) &&
     !GameEvent.isTreasureSourceInLog gGyTrLogged.events gyTrId &&
     (gGyTrMana.player p0).manaPool.units.all (!·.fromTreasure)) &&
  mustHold "4.replay" (replayOk #[gXEtbResolved, gStunResolved, gWarriorsX])

#guard
  let p1 : PlayerId := ⟨1⟩
  -- 4b(ii). Unified `Interpreter` (`.chooseModes` singleton/or, `.ifCond`), `beginMay`/`acceptMay`,
  --         `beginSpellOr`/`chooseMode`, and `applyTriggeredAbility` Vision LKI forwarding:
  let rPow : Instruction := Instruction.loseLife (.objectStat .power .this) .opponents
  let rTgh : Instruction := Instruction.loseLife (.objectStat .toughness .this) .opponents
  let rChX : Instruction := Instruction.loseLife .chosenX .opponents
  let mkSpellEff (body : Instruction) : Effect := { body }
  let gOrSingleton :=
    g3.applyUnified p0 (mkSpellEff (.chooseModes { modes := #[{ body := rTgh }], chooseAtResolution := true })) #[]
      (lastKnownPower := some 4) (lastKnownToughness := some 6)
  let gIfGy :=
    g3.applyUnified p0 (mkSpellEff (Instruction.ifThen (.castPred (.castFrom .graveyard .this)) rPow)) #[]
      (castFromGraveyard := true) (lastKnownPower := some 4) (lastKnownToughness := some 6)
  let gIfElseGift :=
    g3.applyUnified p0 (mkSpellEff (.ifCond (.castPred (.giftPromised .this)) rChX (Instruction.loseLifeFixed 1 .opponents))) #[]
      (giftPromised := true) (chosenX := some 3) (lastKnownPower := some 4) (lastKnownToughness := some 6)
  let gMayPrompt :=
    g3.applyUnified p0 (mkSpellEff (Instruction.may .you none rTgh)) #[]
      (chosenX := some 3) (lastKnownPower := some 4) (lastKnownToughness := some 6)
  let gMayAccepted := mustApply gMayPrompt p0 .accept
  let gSpellOrPrompt :=
    g3.applyUnified p0 (mkSpellEff (.chooseModes { modes := #[{ body := rPow }, { body := rTgh }], chooseAtResolution := true })) #[]
      (chosenX := some 3) (lastKnownPower := some 4) (lastKnownToughness := some 6)
  let gSpellOrChosen :=
    match gSpellOrPrompt.apply p0 (.chooseMode 1) with
    | .ok g' => g'
    | .error msg => panic! s!"chooseMode failed: {msg}"
  let gVis0 := addPermanent g3 bear p0 p0
  let visId := (gVis0.permanentsOf p0)[0]!.id
  let visAb : TriggeredAbility := TriggeredAbility.mkTrigger .youCastSpell Effect.castingVisionModes
  let gVisOffered :=
    gVis0.applyTriggeredAbility p0 visAb (some visId) #[]
      (lastKnownPower := some 4) (lastKnownToughness := some 6)
  mustHold "4b_lkiForwardingAcrossUnifiedMaySpellOrAndVision"
    ((gOrSingleton.player p1).life == 14 &&
     (gIfGy.player p1).life == 16 &&
     (gIfElseGift.player p1).life == 17 &&
     (gMayAccepted.player p1).life == 14 &&
     (gSpellOrChosen.player p1).life == 14 &&
     gVisOffered.topInterp?.any (fun st => st.ctx.lastKnownPower == some 4 && st.ctx.lastKnownToughness == some 6)) &&
  mustHold "4.replay" (replayOk #[gOrSingleton, gIfGy, gIfElseGift, gMayAccepted, gSpellOrChosen, gVisOffered])

end Part15G4


end Phase49Item4EventAlignment

section Phase1AbilityAlignmentReview

namespace Part15G5

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def g0 := miniAfterDraw

private def exploreSelfEff : Effect := { body := .player (.explore .this) }

private def isExploreGraveyardPrompt (g : Game) (q : PlayerId) (cid : ObjectId) : Bool :=
  match g.pending with
  | .resolutionChoice p (.chooseBool _ _ _ _ (.exploreGraveyard id _) ..) => p == q && id == cid
  | _ => false

-- 2b. CR 701.44a noncreature & empty library; CR 701.44c departed permanent uses LKI controller
private def relicDef : CardDef := { name := "Explore Relic", types := #[.artifact] }

private def gRelic0 :=
  let g := addPermanent g0 relicDef p0 p0
  let g := addPermanent g bear p0 p0
  let topId := g.battlefield.back!.id
  (g.move topId (.library p0) none (libraryPosition := some .top)).1

private def relicObj := (gRelic0.permanentsOf p0).find? (·.name == "Explore Relic") |>.get!

private def gRelicExp := gRelic0.applyEffect p0 exploreSelfEff #[] (sourceId := some relicObj.id)

private def gRelicExpAccept := mustApply gRelicExp p0 .accept

private def gEmptyLib0 :=
  let g := addPermanent g0 bear p0 p0
  (g.player p0).library.foldl (fun acc id => (acc.move id .exile none).1) g

private def emptyBear := (gEmptyLib0.permanentsOf p0).find? (·.name == bear.name) |>.get!

private def gEmptyExp := gEmptyLib0.applyEffect p0 exploreSelfEff #[] (sourceId := some emptyBear.id)

-- Departed permanent: owned by p0, controlled by p1 on battlefield before leaving;
-- ability controller is p0, yet CR 701.44c reveals p1's library (LKI controller).
private def gStolen0 := addPermanent g0 bear p0 p1

private def stolenObj := (gStolen0.permanentsOf p1).find? (·.name == bear.name) |>.get!

private def _sharedTuple40 := gStolen0.move stolenObj.id (.graveyard p0) none
private def gDepartedBase := _sharedTuple40.1

private def gDepNonland0 :=
  let g := addPermanent gDepartedBase bear p1 p1
  let topId := g.battlefield.back!.id
  (g.move topId (.library p1) none (libraryPosition := some .top)).1

private def gDepNonland := gDepNonland0.applyEffect p0 exploreSelfEff #[] (sourceId := some stolenObj.id)

private def gDepNonlandAccept := mustApply gDepNonland p1 .accept

private def gDepLand0 :=
  let g := addPermanent gDepartedBase forest p1 p1
  let topId := g.battlefield.back!.id
  (g.move topId (.library p1) none (libraryPosition := some .top)).1

private def gDepLand := gDepLand0.applyEffect p0 exploreSelfEff #[] (sourceId := some stolenObj.id)

-- CR 400.3: top card of p0's library owned by p1 goes to p1's hand (land) or p1's graveyard (nonland)
private def gOwnBase := addPermanent g0 bear p0 p0

private def ownExplorer := (gOwnBase.permanentsOf p0).find? (·.name == bear.name) |>.get!

private def gOwnLand0 :=
  let g := addPermanent gOwnBase forest p1 p1
  let topId := g.battlefield.back!.id
  (g.move topId (.library p0) none (libraryPosition := some .top)).1

private def gOwnLand := gOwnLand0.applyEffect p0 exploreSelfEff #[] (sourceId := some ownExplorer.id)

private def gOwnNonland0 :=
  let g := addPermanent gOwnBase bear p1 p1
  let topId := g.battlefield.back!.id
  (g.move topId (.library p0) none (libraryPosition := some .top)).1

private def gOwnNonland := gOwnNonland0.applyEffect p0 exploreSelfEff #[] (sourceId := some ownExplorer.id)

private def gOwnNonlandAccept := mustApply gOwnNonland p0 .accept

-- 5. TokenSpec.copyOf: copies real object's copiable values + CR 707.9 mods (including 707.9d CDA strip);
--    nonexistent object creates no tokens (CR 111.12); instant/sorcery copy creates no tokens unless
--    CopyModification adds a permanent type (CR 111.5).
private def cdaLegendDef : CardDef := {
  name := "Multani Test"
  manaCost := ManaCost.ofGenericAndColors 2 [.green]
  supertypes := #[.legendary]
  types := #[.creature]
  subtypes := #[.elf]
  power := some (.fixed 0)
  toughness := some (.fixed 0)
  staticAbilities := #[.powerToughnessEqualLandsYouControl]
}

private def gCopy0 := addPermanent (addPermanent (addPermanent g0 cdaLegendDef p0 p0) forest p0 p0) forest p0 p0

private def origObj := (gCopy0.permanentsOf p0).find? (·.name == "Multani Test") |>.get!

private def copySpec : TokenSpec :=
  .copyOf (.target 0) #[
    .setName "Shadow Copy",
    .setBasePT 1 1,
    .removeSupertype .legendary,
    .addTypes #[.artifact],
    .addSubtypes #[.zombie],
    .addColors (ColorSet.singleton .black),
    .addKeywords #[Keyword.haste],
    .addAbilities #[.onAttackMayMill 1]
  ]

private def bfCountBeforeMissing := gCopy0.battlefield.size

-- 5b. CR 111.5 / 304.4 / 307.4: no token is created for a copy of an instant/sorcery
--     (even with CopyModification.addTypes #[.creature]) or any token with instant/sorcery type
private def testInstDef : CardDef := {
  name := "Test Bolt"
  manaCost := ManaCost.ofColors [.red]
  types := #[.instant]
}

private def testSorcDef : CardDef := {
  name := "Test Ritual"
  manaCost := ManaCost.ofColors [.black]
  types := #[.sorcery]
}

private def gInst0 := insertObject (insertObject g0 testInstDef p0 (.graveyard p0)) testSorcDef p0 (.graveyard p0)

private def instId := (gInst0.player p0).graveyard[0]!

private def gInstNone := gInst0.createKindTokens p0 (.copyOf (.target 0) #[]) 1 (copyEnv := { targetSlots := #[#[.card instId]] })

private def gInstWithCreatureNone :=
  gInst0.createKindTokens p0 (.copyOf (.target 0) #[.addTypes #[.creature], .setBasePT 2 2]) 1
    (copyEnv := { targetSlots := #[#[.card instId]] })

private def gCreatureAddInstNone :=
  gCopy0.createKindTokens p0 (.copyOf (.target 0) #[.addTypes #[.instant]]) 1
    (copyEnv := { targetSlots := #[#[.permanent origObj.id]] })

private def customInstSpec : TokenSpec := .custom {
  name? := some "Illegal Instant Token"
  types := #[.instant, .creature]
  power? := some (.const 1)
  toughness? := some (.const 1)
}

private def gCustomInstNone := g0.createKindTokens p0 customInstSpec 1

-- 7. StoredEvalEnv propagation across createAndMarkTokensAttacking (both holds arms &
--    across WorkStep pause), unified life-gained token creation, and
--    `chooseBool` + `InterpCont.onBoolChoice` optional token creation
private def gCopyAtk0 := gCopy0.beginStep .declareAttackers

private def atkCopyNoHolds :=
  gCopyAtk0.createAndMarkTokensAttacking p0 copySpec 1 false false
    (copyEnv := { targetSlots := #[#[.permanent origObj.id]] })

private def atkCopyHolds :=
  gCopyAtk0.createAndMarkTokensAttacking p0 copySpec 1 true true
    (copyEnv := { targetSlots := #[#[.permanent origObj.id]] })

private def atkCopySubjSpec : TokenSpec := .copyOf .triggerSubject #[.setName "Subject Copy", .setBasePT 2 2]

private def atkCopySubj :=
  gCopyAtk0.createAndMarkTokensAttacking p0 atkCopySubjSpec 1 true true
    (copyEnv := { triggerSubjectId := some origObj.id })

-- Replacement pause inside createAndMarkTokensAttacking preserves copyEnv across both
-- promptChooseReplacement and chainWork:
private def foodCopySpec : TokenSpec :=
  .copyOf (.target 0) #[.setName "Paused Copy", .setBasePT 1 1, .removeSupertype .legendary,
    .addTypes #[.artifact], .addSubtypes #[.food]]

private def chainedCopySpec : TokenSpec :=
  .copyOf (.target 0) #[.setName "Chained Copy", .setBasePT 3 3, .removeSupertype .legendary]

private def idPauseExtra : ReplacementId := { kind := .foodAlsoCreatesTreasure, player := some p0 }

private def idPauseBecome : ReplacementId := { kind := .artifactTokensBecome, player := some p0 }

private def bonusBearDef : CardDef := { bear with name := "Bonus Food Bear", isToken := true }

private def replacedArtDef : CardDef := { bear with name := "Replaced Artifact", isToken := true }

private def gPause0 :=
  (gCopyAtk0.createEffect (.replacement {
    id := idPauseExtra, affectedPlayer := p0,
    kind := .createExtraTokenWithFood p0 bonusBearDef
  })).createEffect (.replacement {
    id := idPauseBecome, affectedPlayer := p0,
    kind := .artifactTokensBecome p0 replacedArtDef
  })

private def gPause1 :=
  gPause0.createAndMarkTokensAttacking p0 foodCopySpec 1 true true
    (copyEnv := { targetSlots := #[#[.permanent origObj.id]] })

private def gPauseChained :=
  gPause1.createAndMarkTokensAttacking p0 chainedCopySpec 1 true true
    (copyEnv := { targetSlots := #[#[.permanent origObj.id]] })

private def gPauseDone := mustApply gPauseChained p0 (.chooseReplacement idPauseExtra)

-- Triggered caller (`applyTriggeredAbility`) forwards targets into attacking copy token creation:
private def atkSeqAb : TriggeredAbility :=
  TriggeredAbility.mkTrigger .thisAttacks {
    targets := .creature
    body := .create (.tokens .you (.const 1) copySpec { tapped := true, attacking := true })
  }

private def gSeqRes := gCopyAtk0.applyTriggeredAbility p0 atkSeqAb none #[.permanent origObj.id]

-- Unified `.create (.tokens ...)` with `.lifeGainedThisTurn` forwards copyEnv:
private def gLifeGain0 := gCopy0.gainLife p0 2

private def gLifeGainTok :=
  gLifeGain0.applyEffect p0 {
    targets := .creature
    body := .create (.tokens .you (.playerMetric .lifeGainedThisTurn .you) copySpec {})
  } #[.permanent origObj.id]

-- Optional token creation (`chooseBool` + `InterpCont.onBoolChoice`) forwards targetSlots:
private def gMayTok0 :=
  (gCopy0.chainTask (.interp {
    ctx := { controller := p0, targetSlots := #[#[.permanent origObj.id]] }
    queue := #[]
    stack := #[.onBoolChoice (.create (.tokens .you (.const 1) copySpec {})) .noop] })).beginResolutionChoice p0
      (.chooseBool "may create 1 token(s) (accept or decline)" (defaultAns := .accept))

private def gMayTokAccept := mustApply gMayTok0 p0 .accept

#guard
  -- 1. Incubator back face named "Phyrexian Token" (CR 111.10i)
  let transformSelfEff : Effect := { body := .permanent (.transform .this) }
  let gInc0 := g0.createKindTokens p0 .incubator 1
  let incObj := (gInc0.permanentsOf p0).find? (·.name == "Incubator") |>.get!
  let gIncTr := gInc0.withResolvingContext (some incObj.id) p0 (fun g =>
    g.applyEffect p0 transformSelfEff #[] (sourceId := some incObj.id))
  let incAfter := gIncTr.object! incObj.id
  let incubatorOk :=
    (Game.predefinedTokenPrinted .incubator).otherFace.map (·.name) == some "Phyrexian Token" &&
    incAfter.status.transformed &&
    incAfter.name == "Phyrexian Token" &&
    gIncTr.isArtifact incAfter && gIncTr.isCreature incAfter
  mustHold "1.incubatorName" incubatorOk

#guard
  -- 2. Map token (CR 111.10s) & Explore (CR 701.44a / 701.44c):
  --    sorcery speed, targets creature you control, explores targeted creature;
  --    nonland puts +1/+1 counter BEFORE offering optional graveyard put;
  --    noncreature permanent exploring nonland still gets +1/+1 counter + may-graveyard;
  --    empty library still puts +1/+1 counter on exploring permanent;
  --    departed permanent uses LKI controller (CR 701.44c) and still reveals/offers choice.
  let mapDef := Game.predefinedTokenPrinted .map
  let mapAb := mapDef.activatedAbilities[0]!
  let gMap0 := addPermanent (g0.createKindTokens p0 .map 1) bear p0 p0
  let gMap0 := addPermanent gMap0 bear p1 p1
  let myBear := (gMap0.permanentsOf p0).find? (·.name == bear.name) |>.get!
  let oppBear := (gMap0.permanentsOf p1).find? (·.name == bear.name) |>.get!
  let mapTok := (gMap0.permanentsOf p0).find? (·.name == "Map") |>.get!
  -- Nonland on top -> +1/+1 counter on targeted creature BEFORE `chooseBool ... (.exploreGraveyard ...)`
  let gMapNonland0 :=
    let g := addPermanent gMap0 bear p0 p0
    let topId := g.battlefield.back!.id
    (g.move topId (.library p0) none (libraryPosition := some .top)).1
  let topNonlandId := (gMapNonland0.player p0).library.back!
  let gyBeforeMap := (gMapNonland0.player p0).graveyard.size
  let gMapNonland :=
    gMapNonland0.applyEffect p0 mapAb.effect #[.permanent myBear.id] (sourceId := some mapTok.id)
  let gMapNonlandAccept := mustApply gMapNonland p0 .accept
  let gMapNonlandDecline := mustApply gMapNonland p0 .decline
  -- Land on top -> land moved into hand, no graveyard prompt
  let gMapLand0 :=
    let g := addPermanent gMap0 forest p0 p0
    let topId := g.battlefield.back!.id
    (g.move topId (.library p0) none (libraryPosition := some .top)).1
  let handBeforeLand := (gMapLand0.player p0).hand.size
  let gMapLand :=
    gMapLand0.applyEffect p0 mapAb.effect #[.permanent myBear.id] (sourceId := some mapTok.id)
  -- Illegal target (opponent's creature) -> no counter added, no prompt
  let gMapIllegal :=
    gMapNonland0.applyEffect p0 mapAb.effect #[.permanent oppBear.id] (sourceId := some mapTok.id)
  let mapOk :=
    mapAb.timing == .sorcery &&
    mapAb.cost == CostSpec.ofItems #[.mana (ManaCost.ofGeneric 1), .tapSelf, .sacrifice (.exact 1) .self] &&
    mapAb.effect.targetSpec == .creatureYouControl &&
    (gMapNonland.object! myBear.id).status.plusOnePlusOne == 1 &&
    isExploreGraveyardPrompt gMapNonland p0 topNonlandId &&
    gMapNonlandAccept.pending == .none &&
    (gMapNonlandAccept.player p0).graveyard.size == gyBeforeMap + 1 &&
    (gMapNonlandAccept.player p0).library.back? != some topNonlandId &&
    gMapNonlandDecline.pending == .none &&
    (gMapNonlandDecline.player p0).graveyard.size == gyBeforeMap &&
    (gMapNonlandDecline.player p0).library.back? == some topNonlandId &&
    (gMapLand.player p0).hand.size == handBeforeLand + 1 &&
    gMapLand.pending == .none &&
    (gMapIllegal.object! oppBear.id).status.plusOnePlusOne == 0 &&
    gMapIllegal.pending == .none
  let replayOk :=
    replayOk #[
      gMapNonland, gMapNonlandAccept, gMapNonlandDecline, gMapLand,
      gRelicExp, gRelicExpAccept, gEmptyExp,
      gDepNonland, gDepNonlandAccept, gDepLand,
      gOwnLand, gOwnNonland, gOwnNonlandAccept,
      gInstNone, gInstWithCreatureNone, gCreatureAddInstNone, gCustomInstNone,
      atkCopyNoHolds, atkCopyHolds, atkCopySubj, gPause1, gPauseDone, gSeqRes, gLifeGainTok,
      gMayTok0, gMayTokAccept
    ]
  mustHold "2.mapToken" mapOk &&
  mustHold "8.replayEquivalence" replayOk

#guard
  let relicTopId := (gRelic0.player p0).library.back!
  let p1TopNonland := (gDepNonland0.player p1).library.back!
  let p0LibSizeBefore := (gDepNonland0.player p0).library.size
  let p1GyBefore := (gDepNonland0.player p1).graveyard.size
  let p1HandBefore := (gDepLand0.player p1).hand.size
  let p0HandBeforeOwn := (gOwnLand0.player p0).hand.size
  let p1HandBeforeOwn := (gOwnLand0.player p1).hand.size
  let p0GyBeforeOwn := (gOwnNonland0.player p0).graveyard.size
  let p1GyBeforeOwn := (gOwnNonland0.player p1).graveyard.size
  let exploreCr70144Ok :=
    !gRelic0.isCreature relicObj &&
    (gRelicExp.object! relicObj.id).status.plusOnePlusOne == 1 &&
    isExploreGraveyardPrompt gRelicExp p0 relicTopId &&
    (gRelicExpAccept.player p0).graveyard.size == (gRelic0.player p0).graveyard.size + 1 &&
    (gEmptyLib0.player p0).library.isEmpty &&
    (gEmptyExp.object! emptyBear.id).status.plusOnePlusOne == 1 &&
    gEmptyExp.pending == .none &&
    isExploreGraveyardPrompt gDepNonland p1 p1TopNonland &&
    (gDepNonlandAccept.player p1).graveyard.size == p1GyBefore + 1 &&
    (gDepNonlandAccept.player p0).library.size == p0LibSizeBefore &&
    (gDepLand.player p1).hand.size == p1HandBefore + 1 &&
    gDepLand.pending == .none &&
    (gOwnLand.player p1).hand.size == p1HandBeforeOwn + 1 &&
    (gOwnLand.player p0).hand.size == p0HandBeforeOwn &&
    gOwnLand.log.any (·.contains "'s hand") &&
    (gOwnNonlandAccept.player p1).graveyard.size == p1GyBeforeOwn + 1 &&
    (gOwnNonlandAccept.player p0).graveyard.size == p0GyBeforeOwn &&
    gOwnNonlandAccept.log.any (·.contains "'s graveyard")
  mustHold "2b.exploreCr70144" exploreCr70144Ok

#guard
  -- 3. Junk (CR 111.10t), Lander (CR 111.10u), Mutagen (CR 111.10v)
  let junkDef := Game.predefinedTokenPrinted .junk
  let junkAb := junkDef.activatedAbilities[0]!
  let gJunk0 := g0.createKindTokens p0 .junk 1
  let topLibId := (gJunk0.player p0).library.back!
  let gJunk := gJunk0.applyEffect p0 junkAb.effect #[]
  let junkMoved? := gJunk.followMovedToZone? topLibId (· == .exile)
  let junkExiled := junkMoved?.isSome
  let junkPlayableThisTurn :=
    match junkMoved? with
    | none => false
    | some moved =>
      gJunk.activeEffects.any fun (_, s) =>
        match s with
        | .permission _ (.playFromExile oid perm) .untilEndOfTurn => oid == moved.id && perm.player == p0
        | _ => false
  let landerDef := Game.predefinedTokenPrinted .lander
  let landerAb := landerDef.activatedAbilities[0]!
  let gLander := (g0.createKindTokens p0 .lander 1).applyEffect p0 landerAb.effect #[]
  let landerSearches := match gLander.pending with
    | .resolutionChoice q (.chooseObjects { policy := .range _ 1 .., action := .finishSearch (.battlefield true) .., .. }) => q == p0
    | _ => false
  let mutagenDef := Game.predefinedTokenPrinted .mutagen
  let mutagenAb := mutagenDef.activatedAbilities[0]!
  let gMut0 := addPermanent (g0.createKindTokens p0 .mutagen 1) bear p0 p0
  let mutBear := (gMut0.permanentsOf p0).find? (·.name == bear.name) |>.get!
  let gMut := gMut0.applyEffect p0 mutagenAb.effect #[.permanent mutBear.id]
  let junkLanderMutagenOk :=
    mustHold "3a.junk" (junkAb.timing == .sorcery &&
      junkAb.cost == CostSpec.ofItems #[.tapSelf, .sacrifice (.exact 1) .self] &&
      junkExiled && junkPlayableThisTurn) &&
    mustHold "3b.lander" (landerAb.timing == .instant &&
      landerAb.cost == CostSpec.ofItems #[.mana (ManaCost.ofGeneric 2), .tapSelf, .sacrifice (.exact 1) .self] &&
      landerSearches) &&
    mustHold "3c.mutagen" (mutagenAb.timing == .sorcery &&
      mutagenAb.cost == CostSpec.ofItems #[.mana (ManaCost.ofGeneric 1), .tapSelf, .sacrifice (.exact 1) .self] &&
      mutagenAb.effect.targetSpec == .creature &&
      (gMut.object! mutBear.id).status.plusOnePlusOne == 1)
  -- 4. Moloid .onAttackMayMill 1 (and generalized n = 2) wired onto printed CardDef & runtime
  let gMol0 := g0.createKindTokens p0 .moloid 1
  let molObj := (gMol0.permanentsOf p0).find? (·.name == "Moloid") |>.get!
  let molAb := molObj.printed.triggeredAbilities[0]!
  let gyBeforeMol := (gMol0.player p0).graveyard.size
  let gMolPrompt := gMol0.applyTriggeredAbility p0 molAb (some molObj.id) #[]
  let gMolAccept := mustApply gMolPrompt p0 .accept
  let gMolDecline := mustApply gMolPrompt p0 .decline
  let mill2Spec : TokenSpec :=
    TokenSpec.creature #[.minion] 1 1 (ColorSet.singleton .green)
      (name? := some "Big Moloid") (abilities := #[.onAttackMayMill 2])
  let gMol20 := g0.createKindTokens p0 mill2Spec 1
  let mol2Obj := (gMol20.permanentsOf p0).find? (·.name == "Big Moloid") |>.get!
  let gMol2Accept :=
    mustApply (gMol20.applyTriggeredAbility p0 mol2Obj.printed.triggeredAbilities[0]! (some mol2Obj.id) #[])
      p0 .accept
  let moloidOk :=
    molObj.printed.triggeredAbilities.size == 1 &&
    molAb.firesOn .thisAttacks &&
    (match gMolPrompt.pending with | .resolutionChoice q (.chooseBool ..) => q == p0 | _ => false) &&
    (gMolAccept.player p0).graveyard.size == gyBeforeMol + 1 &&
    (gMolDecline.player p0).graveyard.size == gyBeforeMol &&
    (gMol2Accept.player p0).graveyard.size == gyBeforeMol + 2
  mustHold "3.junkLanderMutagen" junkLanderMutagenOk &&
  mustHold "4.moloidAttackMayMill" moloidOk

#guard
  let gCopyReal := gCopy0.createKindTokens p0 copySpec 1 (copyEnv := { targetSlots := #[#[.permanent origObj.id]] })
  let copyTok? := (gCopyReal.permanentsOf p0).find? (·.name == "Shadow Copy")
  let copyRealOk :=
    match copyTok? with
    | none => false
    | some tok =>
      tok.printed.isToken &&
      !gCopyReal.isLegendary tok &&
      gCopyReal.isArtifact tok && gCopyReal.isCreature tok &&
      gCopyReal.hasSubtype tok .elf && gCopyReal.hasSubtype tok .zombie &&
      (gCopyReal.colors tok).contains .green && (gCopyReal.colors tok).contains .black &&
      gCopyReal.hasHaste tok &&
      gCopyReal.power tok == 1 && gCopyReal.toughness tok == 1 &&
      tok.printed.triggeredAbilities.size == 1
  let gCopyMissing := gCopy0.createKindTokens p0 (.copyOf (.target 0) #[]) 2
  let gCopyBadId := gCopy0.createKindTokens p0 (.copyOf (.target 0) #[]) 2 (copyEnv := { targetSlots := #[#[.permanent ⟨999999⟩]] })
  let copyMissingOk :=
    (gCopy0.resolveTokenPrinted? (.copyOf (.target 0) #[]) 0 {}).isNone &&
    (Game.tokenPrinted? (.copyOf (.target 0) #[])).isNone &&
    gCopyMissing.battlefield.size == bfCountBeforeMissing &&
    gCopyMissing.recentTokenIds.isEmpty &&
    gCopyBadId.battlefield.size == bfCountBeforeMissing &&
    gCopyBadId.recentTokenIds.isEmpty
  mustHold "5.copyOfReal" copyRealOk &&
  mustHold "5.copyOfMissing" copyMissingOk

#guard
  let sorcId := (gInst0.player p0).graveyard[1]!
  let bfBeforeInst := gInst0.battlefield.size
  let gSorcNone := gInst0.createKindTokens p0 (.copyOf (.target 0) #[]) 1 (copyEnv := { targetSlots := #[#[.card sorcId]] })
  let gCreatureAddSorcNone :=
    gCopy0.createKindTokens p0 (.copyOf (.target 0) #[.addTypes #[.sorcery]]) 1
      (copyEnv := { targetSlots := #[#[.permanent origObj.id]] })
  let copyInstantSorceryOk :=
    (gInst0.resolveTokenPrinted? (.copyOf (.target 0) #[]) 0 { targetSlots := #[#[.card instId]] }).isNone &&
    (gInst0.resolveTokenPrinted? (.copyOf (.target 0) #[]) 0 { targetSlots := #[#[.card sorcId]] }).isNone &&
    (gInst0.resolveTokenPrinted? (.copyOf (.target 0) #[.addTypes #[.creature], .setBasePT 2 2]) 0
      { targetSlots := #[#[.card instId]] }).isNone &&
    (gCopy0.resolveTokenPrinted? (.copyOf (.target 0) #[.addTypes #[.instant]]) 0
      { targetSlots := #[#[.permanent origObj.id]] }).isNone &&
    (gCopy0.resolveTokenPrinted? (.copyOf (.target 0) #[.addTypes #[.sorcery]]) 0
      { targetSlots := #[#[.permanent origObj.id]] }).isNone &&
    (g0.resolveTokenPrinted? customInstSpec 0 {}).isNone &&
    gInstNone.battlefield.size == bfBeforeInst && gInstNone.recentTokenIds.isEmpty &&
    gSorcNone.battlefield.size == bfBeforeInst && gSorcNone.recentTokenIds.isEmpty &&
    gInstWithCreatureNone.battlefield.size == bfBeforeInst && gInstWithCreatureNone.recentTokenIds.isEmpty &&
    gCreatureAddInstNone.battlefield.size == bfCountBeforeMissing && gCreatureAddInstNone.recentTokenIds.isEmpty &&
    gCreatureAddSorcNone.battlefield.size == bfCountBeforeMissing && gCreatureAddSorcNone.recentTokenIds.isEmpty &&
    gCustomInstNone.battlefield.size == g0.battlefield.size && gCustomInstNone.recentTokenIds.isEmpty
  mustHold "5b.copyOfInstantSorceryCr1115" copyInstantSorceryOk

#guard
  -- 6. ManaSpendRestriction.notFromZone across graveyard, exile, hand, and live proposedManaSpend
  let gyRestrPool :=
    ManaPool.empty.addUnit { mana := .colorless, restriction := some (.notFromZone .graveyard) }
  let exileRestrPool :=
    ManaPool.empty.addUnit { mana := .colorless, restriction := some (.notFromZone .exile) }
  let gCastGy0 := insertObject g0 bear p0 (.graveyard p0)
  let gyBearId := (gCastGy0.player p0).graveyard.back!
  let gyBearObj := gCastGy0.object! gyBearId
  let fakeProp : ProposedSpell := {
    kind := .spell
    spellId := gyBearId
    caster := p0
    original := gyBearObj
    cost := ManaCost.ofGeneric 1
  }
  let gySpend := gCastGy0.proposedManaSpend fakeProp
  let notFromZoneOk :=
    !gyRestrPool.canPay (ManaCost.ofGeneric 1) (spend := { spell := true, castFromZone := some .graveyard }) &&
    gyRestrPool.canPay (ManaCost.ofGeneric 1) (spend := { spell := true, castFromZone := some .exile }) &&
    gyRestrPool.canPay (ManaCost.ofGeneric 1) (spend := { spell := true, fromHand := true, castFromZone := some .hand }) &&
    gyRestrPool.canPay (ManaCost.ofGeneric 1) (spend := { spell := false }) &&
    !exileRestrPool.canPay (ManaCost.ofGeneric 1) (spend := { spell := true, castFromZone := some .exile }) &&
    gySpend.castFromZone == some .graveyard &&
    !gySpend.fromHand &&
    !gCastGy0.restrictionAllowsProposed (some (.notFromZone .graveyard)) fakeProp &&
    gCastGy0.restrictionAllowsProposed (some .notSpellsFromHand) fakeProp
  mustHold "6.notFromZone" notFromZoneOk

#guard
  let lifeGainCopies := (gLifeGainTok.permanentsOf p0).filter (·.name == "Shadow Copy")
  let copyEnvSitesOk :=
    ((atkCopyNoHolds.permanentsOf p0).find? (·.name == "Shadow Copy")).any (fun o => !o.status.attacking) &&
    ((atkCopyHolds.permanentsOf p0).find? (·.name == "Shadow Copy")).any (fun o => o.status.attacking) &&
    ((atkCopySubj.permanentsOf p0).find? (·.name == "Subject Copy")).any (fun o => o.status.attacking) &&
    gPause1.pending == .chooseReplacement p0 #[idPauseExtra, idPauseBecome] &&
    ((gPauseDone.permanentsOf p0).find? (·.name == "Bonus Food Bear")).any (·.status.attacking) &&
    ((gPauseDone.permanentsOf p0).find? (·.name == "Replaced Artifact")).any (·.status.attacking) &&
    ((gPauseDone.permanentsOf p0).find? (·.name == "Chained Copy")).any (·.status.attacking) &&
    ((gSeqRes.permanentsOf p0).find? (·.name == "Shadow Copy")).any (fun o => o.status.attacking) &&
    lifeGainCopies.size == 2 &&
    ((gMayTokAccept.permanentsOf p0).find? (·.name == "Shadow Copy")).isSome
  mustHold "7.copyEnvSites" copyEnvSitesOk

end Part15G5


end Phase1AbilityAlignmentReview

end Mtg.Engine.EventTests.Shard3
