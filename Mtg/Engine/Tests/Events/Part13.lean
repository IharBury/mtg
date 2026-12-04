import Mtg.Engine.Agent
import Mtg.Engine.Tests.Builders
import Mtg.Engine.Tests.Events.Common

namespace Mtg.Engine.EventTests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

section Phase47Item1EventAlignment

namespace Part13G1

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def p3 : PlayerId := ⟨3⟩

private def g4 :=
  (miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })).change
    (.addPlayer { id := p3, name := "Jace" })

private def legBearDef : CardDef := { bear with name := "P47i1 LegBear", supertypes := #[.legendary] }

-- 1a(ii). Control-owner vs non-owner `.finishResolution` driver separation:
--         All-passed non-empty stack `.concedeTail` IS a control owner (`hasControlOwner == true`),
--         resolves the top spell (`resolveTop`) and grants priority to `activePlayer` (`p0`),
--         so `finishAndGrantPriority p2` does NOT insert `.receivePriority p2`:
private def zeroInstDef : CardDef := {
  name := "P47i1 Inst"
  manaCost := ManaCost.zero
  types := #[.instant]
  spellAbility := some { effect := Effect.gainLife 1 }
}

-- 1b(ii). Delimited `.proposalScope` unwind across cost reversal (`.resumeProposalCostAfterLeave`)
--         and `.restorePending .none` chaining into reversal:
private def sorc3Def : CardDef := {
  name := "P47i1 Sorc3"
  manaCost := ManaCost.ofGeneric 3
  types := #[.sorcery]
  spellAbility := some { effect := Effect.gainLife 2 }
}

#guard
  -- 1a(i). `Concede.runConcedeTail` direct execution (priority recipient vs combat damage prompt):
  let cplGrantsP1 : ConcedeTailState :=
    { remaining := #[p2], wasIdlePriority := true, savedPriority := some p1 }
  let cplCombatDmg : ConcedeTailState :=
    { remaining := #[p2], wasAssigningCombatDamage := some true }
  let gAtkReady := addPermanent g4 bear p0 p0
  let atkId := (gAtkReady.permanentsOf p0)[0]!.id
  let gWithAttacker :=
    gAtkReady.record (GameEvent.attacked gAtkReady.turnNumber p0 (gAtkReady.snapshot (gAtkReady.object! atkId)) p1)
  let gMultiBlocked0 := addPermanent (addPermanent gWithAttacker bear p1 p1) hero p1 p1
  let p1BlkIds := (gMultiBlocked0.permanentsOf p1).map (·.id)
  let gMultiBlocked :=
    (gMultiBlocked0.record
      (GameEvent.blockersDeclared gMultiBlocked0.turnNumber p1
        #[(gMultiBlocked0.snapshot (gMultiBlocked0.object! p1BlkIds[0]!), atkId),
          (gMultiBlocked0.snapshot (gMultiBlocked0.object! p1BlkIds[1]!), atkId)]
        (cause := some (.turnBased .declareBlockers)))).record
      (GameEvent.becameBlocked gMultiBlocked0.turnNumber
        (gMultiBlocked0.snapshot (gMultiBlocked0.object! atkId)) p1BlkIds
        (cause := some (.turnBased .declareBlockers)))
  let gCplGrant := g4.runConcedeTail cplGrantsP1
  let gCplNoGrant := gMultiBlocked.runConcedeTail cplCombatDmg
  mustHold "1a.concedeTailAndControlOwnerSeparation" (mustHold "1a_concedeTailExecution"
      ((gCplGrant.player p2).leftTheGame &&
       gCplGrant.pending == .none &&
       gCplGrant.priority == p1 &&
       (gCplNoGrant.player p2).leftTheGame &&
       gCplNoGrant.pending == .assignCombatDamage p0 true)) &&
  mustHold "1.replay" (replayOk #[gCplGrant]) &&
  mustHold "1.replay" (replayOk #[gCplNoGrant])

#guard
  let gStackHand := insertObject g4 zeroInstDef p0 (.hand p0)
  let gStackReady := mustApply gStackHand p0 (.cast (gStackHand.player p0).hand.back!)
  let gAllPassedStack := gStackReady.change (.consecutivePasses 4)
  let fcAllPassed : ConcedeTailState := { wasIdlePriority := true }
  let gAllPassedRun := gAllPassedStack.runConcedeTail fcAllPassed
  let gAllPassedQueued :=
    gAllPassedStack.changes #[
      .pushContinuationFrame {},
      .pushTask (.driver (.concedeTail fcAllPassed)) ]
  let preAllPassedLen := gAllPassedQueued.events.size
  let gAllPassedAfterGrant := gAllPassedQueued.finishAndGrantPriority p2
  let noAllPassedOverwrite :=
    !(gAllPassedAfterGrant.events.extract preAllPassedLen gAllPassedAfterGrant.events.size).any fun ev =>
      ev.change == .engine (.insertTask 0 (.driver (.receivePriority p2))) ||
        ev.change == .engine (.pushTask (.driver (.receivePriority p2)))
  -- Conversely, `.driver .finishResolution` alone is NOT a control owner (`!hasControlOwner`),
  -- so `finishAndGrantPriority p3` inserts `.receivePriority p3` beneath it and grants `p3`:
  let gFcImplicit0 :=
    g4.changes #[
      .pushContinuationFrame {},
      .pushTask (.driver .finishResolution) ]
  let gFcImplicitGranted := gFcImplicit0.finishAndGrantPriority p3
  -- `.beginStepCont .untap` grants no priority on its own (CR 502.4), and carries through to an enclosing `.upkeep` driver:
  let gUntapSolo := (g4.change (.priority p3)).runTurnStep (.beginStepCont .untap)
  let gUntapWithUpkeep :=
    (g4.changes #[
      .pushTask (.driver (.turnStep (.beginStepCont .upkeep))),
      .pushTask (.driver (.turnStep (.beginStepCont .untap))) ]).runUntilIdleOrPrompt 0
  let untapCarryOk :=
    gUntapSolo.step == .untap &&
    gUntapSolo.priority == p3 &&
    gUntapSolo.pending == .none &&
    !gUntapSolo.hasControlOwner &&
    gUntapWithUpkeep.step == .upkeep &&
    gUntapWithUpkeep.priority == p0 &&
    gUntapWithUpkeep.pending == .none
  mustHold "1a.concedeTailAndControlOwnerSeparation" (mustHold "1a_controlOwnerSeparation"
      (gAllPassedRun.stack.isEmpty &&
       (gAllPassedRun.player p0).life == 21 &&
       gAllPassedRun.pending == .none &&
       gAllPassedRun.priority == p0 &&
       gAllPassedQueued.hasControlOwner &&
       noAllPassedOverwrite &&
       gAllPassedAfterGrant.priority == p0 &&
       (gAllPassedAfterGrant.player p0).life == 21 &&
       !gFcImplicit0.hasControlOwner &&
       gFcImplicit0.hasDriver &&
       gFcImplicitGranted.priority == p3 &&
       untapCarryOk)) &&
  mustHold "1.replay" (replayOk #[gAllPassedAfterGrant]) &&
  mustHold "1.replay" (replayOk #[gFcImplicitGranted])

#guard
  -- 1a(iii). Open-resolution post-cast recipient (`activePlayer == p0`, not `caster == p2`),
  --          non-granting `finishPostCast` prompt (`pendingMayCastFromExile`), and `finishAndGrantPriority`
  --          preserving non-active `queuedPriorityRecipient?` (`some p2`) across `promptTriggerTargetsIfNeeded`:
  let gAnchorBase := addPermanent g4 ({ name := "P47i1 Anchor", types := #[.artifact] }) p0 p0
  let tgtTrigAnchor := (gAnchorBase.permanentsOf p0).back!
  let tgtTrigAb : TriggeredAbility :=
    TriggeredAbility.mkTrigger (.gainLife .you)
      { targets := .player, body := Instruction.gainLifeFixed 1 (.target 0) }
  let gWithUnannTrig :=
    gAnchorBase.putTriggeredAbilityOnStack p0 tgtTrigAnchor tgtTrigAb "triggers" (eventCause := some testCause)
  let gTrigTargetGranted := gWithUnannTrig.finishAndGrantPriority p2
  let gExCastPromptBase := insertObject g4 zeroInstDef p2 .exile
  let exCastPromptId := (gExCastPromptBase.objects.filter (fun (o : GameObject) => o.zone == Zone.exile)).back!.id
  let gFinishPostCastPrompt :=
    gExCastPromptBase.changes #[
      .pushContinuationFrame {},
      .pendingMayCastFromExile (some (p2, #[exCastPromptId], 1)) ]
  let gPcOpenContRun :=
    (g4.changes #[
      .pushContinuationFrame {},
      .pushTask (.driver (.receivePriority p0)),
      .pushTask (.driver .finishResolution),
      .pushTask (.work (.finishPostCast p2 true)) ]).runUntilIdleOrPrompt 0
  let gPcDirectP2Run := (g4.pushTask (.work (.finishPostCast p2 true))).runUntilIdleOrPrompt 0
  let gPcPromptRun := (gFinishPostCastPrompt.pushTask (.work (.finishPostCast p2 true))).runUntilIdleOrPrompt 0
  mustHold "1a.concedeTailAndControlOwnerSeparation" (mustHold "1a_openContTriggerTargetQueuedPriority"
      (gPcOpenContRun.pending == .none &&
       gPcOpenContRun.priority == p0 &&
       gPcDirectP2Run.pending == .none &&
       gPcDirectP2Run.priority == p2 &&
       gPcPromptRun.pending == .resolutionChoice p2 (.castDuringResolution (.exileCasts #[exCastPromptId] 1)) &&
       gTrigTargetGranted.pending == .chooseTargets p0 &&
       gTrigTargetGranted.queuedPriorityRecipient? == some p2)) &&
  mustHold "1.replay" (replayOk #[gTrigTargetGranted])

#guard
  -- 1b(i). Step / turn / cleanup runtime pauses & skipped-`.draw` execution:
  let gCsntNoBegin := (g4.change (.priority p3)).runTurnStep (.continueStartNextTurn p1 #[] false)
  let gBeginTurnP0 := (g4.change (.priority p3)).runTurnStep .beginTurnAfterStartExpiry
  let gP0Gone := mustApply g4 p0 .concede
  let gBeginTurnP0Gone := gP0Gone.runTurnStep .beginTurnAfterStartExpiry
  -- `continueStartNextTurn` (`runBeginTurn == true`) resumes after a `.chooseLegend` pause and grants `p1` priority:
  let gCsntLeg0 := addPermanent (addPermanent g4 legBearDef p0 p0) legBearDef p0 p0
  let csntLeg2Id := (gCsntLeg0.permanentsOf p0)[1]!.id
  let gCsntLeg1 :=
    mustApply
      (gCsntLeg0.createEffect (.layered (.objects #[csntLeg2Id]) (.control p2) (.untilNextTurnOf p2))
        (cause := some testCause))
      p2 .concede
  let gCsntLeg1Tasks := gCsntLeg1.tasks.filter (fun f => !f.isControlOwner)
  let gCsntLeg1Queued :=
    gCsntLeg1.change (.setTasks (#[.driver (.turnStep (.continueStartNextTurn p1 #[p2] true))] ++ gCsntLeg1Tasks))
  let gCsntLeg1StillPaused := gCsntLeg1Queued.runUntilIdleOrPrompt 0
  let csntLegKeepId :=
    match gCsntLeg1Queued.pending with
    | .chooseLegend _ _ ids => ids[0]!
    | _ => csntLeg2Id
  let gCsntLegDone := mustApply gCsntLeg1Queued p0 (.keepLegend csntLegKeepId)
  let csntLegendPauseOk :=
    gCsntLeg1Queued.hasControlOwner &&
    gCsntLeg1StillPaused.pending == gCsntLeg1Queued.pending &&
    gCsntLegDone.activePlayer == p1 &&
    gCsntLegDone.step == .upkeep &&
    gCsntLegDone.priority == p1 &&
    gCsntLegDone.pending == .none
  -- Turn 1 2-player upkeep (`started`) skips `.draw` -> `.precombatMain` grants priority to `p0`:
  let gSkippedDrawRun := started.runTurnStep (.beginStepCont .draw)
  let skippedDrawOk :=
    gSkippedDrawRun.step == .precombatMain &&
    gSkippedDrawRun.priority == p0 &&
    gSkippedDrawRun.pending == .none
  -- Cleanup drains queued `.endControlExileLoop` BEFORE `.cleanupAfterDiscard` so LTB triggers trigger CR 514.3a priority:
  let ltbBearDef : CardDef := {
    bear with
    name := "P47i1 LtbBear"
    triggeredAbilities := #[TriggeredAbility.mkTrigger .thisLeaves (Effect.gainLife 1)]
  }
  let gCleanupDrain0 := addPermanent g4 ltbBearDef p0 p0
  let ltbPerm := (gCleanupDrain0.permanentsOf p0)[0]!
  let gCleanupDrainPaused :=
    gCleanupDrain0.changes #[
      .pushContinuationFrame {},
      .pushTask (.driver (.turnStep .cleanupAfterDiscard)),
      .pushTask (.work (.endControlExileLoop #[(ltbPerm.id, ltbPerm.name, some p0)] (some testCause) none #[])) ]
  let gCleanupDrainRun := gCleanupDrainPaused.runUntilIdleOrPrompt 0
  let cleanupDrainOk :=
    gCleanupDrainRun.cleanupGivesPriority &&
    gCleanupDrainRun.priority == p0 &&
    gCleanupDrainRun.stack.size == 1 &&
    gCleanupDrainRun.pending == .none
  let g2pOver := mustApply started p0 .concede
  let g2pOverRun := g2pOver.runTurnStep .beginTurnAfterStartExpiry
  mustHold "1b.turnStepExecutionAndProposalScopeReversal" (mustHold "1b_stepTurnCleanupExecution"
      (gCsntNoBegin.activePlayer == p1 &&
       gCsntNoBegin.priority == p3 &&
       gCsntNoBegin.pending == .none &&
       !gCsntNoBegin.hasControlOwner &&
       gBeginTurnP0.step == .upkeep &&
       gBeginTurnP0.priority == p0 &&
       gBeginTurnP0.pending == .none &&
       gBeginTurnP0Gone.step == .upkeep &&
       gBeginTurnP0Gone.priority == p1 &&
       gBeginTurnP0Gone.pending == .none &&
       g2pOverRun.over &&
       g2pOverRun.events.size == g2pOver.events.size &&
       csntLegendPauseOk &&
       skippedDrawOk &&
       cleanupDrainOk)) &&
  mustHold "1.replay" (replayOk #[gCsntLegDone]) &&
  mustHold "1.replay" (replayOk #[gCleanupDrainRun])

#guard
  let gUnpayableBase := insertObject (emptyHand g4 p0) sorc3Def p0 (.hand p0)
  let unpayableHandId := (gUnpayableBase.player p0).hand.back!
  let revCostStep : TaskFrame :=
    .work (.finishPostStep (.resumeProposalCostAfterLeave p0 (.resolutionChoice p0 (.payProposalCost unpayableHandId .discardCard))))
  let mkUnpayableProp (outerTasks : Array TaskFrame) : Game :=
    let g0 := outerTasks.foldl (fun acc f => acc.pushTask f) gUnpayableBase
    (mustApply g0 p0 (.cast unpayableHandId)).change (.pending .none)
  -- Reversing inside `.proposalScope` discards speculative tasks above `.proposalScope` (`.receivePriority p3` / `gainLife`)
  -- and resumes the enclosing driver beneath `.proposalScope` (`p2` vs `p3`):
  let gSeqFinishFraLeft :=
    ((mkUnpayableProp #[.driver (.receivePriority p2), .driver .finishResolution]).changes #[
      .pushTask (.driver (.receivePriority p3)),
      .pushTask revCostStep ]).runUntilIdleOrPrompt 0
  let gSeqFinishFraRight :=
    ((mkUnpayableProp #[.driver (.receivePriority p2)]).changes #[
      .pushTask (.driver (.receivePriority p3)),
      .pushTask (.work (.gainLife p0 5 (some testCause))),
      .pushTask revCostStep ]).runUntilIdleOrPrompt 0
  let gSeqExplicitP3 :=
    ((mkUnpayableProp #[.driver (.receivePriority p3)]).changes #[
      .pushTask (.driver .finishResolution),
      .pushTask revCostStep ]).runUntilIdleOrPrompt 0
  -- `.restorePending .none` above `revCostStep` completes as a no-op, then `revCostStep` unwinds `.proposalScope`
  -- (discarding speculative `.receivePriority p3`) and resumes enclosing `.receivePriority p2`:
  let gRestorePopRev :=
    ((mkUnpayableProp #[.driver (.receivePriority p2)]).changes #[
      .pushContinuationFrame {},
      .pushTask (.driver (.receivePriority p3)),
      .pushTask revCostStep,
      .pushTask (.work (.restorePending .none)) ]).runUntilIdleOrPrompt 0
  mustHold "1b.turnStepExecutionAndProposalScopeReversal" (mustHold "1b_proposalScopeCostReversal"
      (gSeqFinishFraLeft.proposedSpell.isNone &&
       gSeqFinishFraLeft.priority == p2 &&
       gSeqFinishFraRight.proposedSpell.isNone &&
       gSeqFinishFraRight.priority == p2 &&
       (gSeqFinishFraRight.player p0).life == 20 &&
       gSeqExplicitP3.proposedSpell.isNone &&
       gSeqExplicitP3.priority == p3 &&
       gRestorePopRev.proposedSpell.isNone &&
       gRestorePopRev.priority == p2)) &&
  mustHold "1.replay" (replayOk #[gSeqFinishFraLeft]) &&
  mustHold "1.replay" (replayOk #[gSeqFinishFraRight]) &&
  mustHold "1.replay" (replayOk #[gSeqExplicitP3]) &&
  mustHold "1.replay" (replayOk #[gRestorePopRev])

#guard
  -- 1c(i). Stacked `.sbaFixpoint` frames preserve both saved prompts sequentially (LIFO) before running lower `.work` tail:
  let payGen (q : PlayerId) (n : Nat) : Pending :=
    .resolutionChoice q (.chooseBool s!"may pay \{{n}}"
      (cost? := some (CostSpec.ofGeneric n))
      (defaultAns := .payManaForAgent) (kind := .interp true none))
  let gLegBase := addPermanent (addPermanent g4 legBearDef p0 p0) legBearDef p0 p0
  let legIds := ((gLegBase.permanentsOf p0).filter (·.name == legBearDef.name)).map (·.id)
  let gMergeBoth0 :=
    gLegBase.changes #[
      .pushContinuationFrame {},
      .pushTask (.work (.gainLife p0 7 (some testCause))),
      .pushTask (.sbaFixpoint { savedPending := some (payGen p0 2), departed := #[p2] }),
      .pending (.chooseLegend p0 legBearDef.name legIds) ]
  let (gMergeBoth1, _, _) :=
    ((gMergeBoth0.record (GameEvent.playerLost gMergeBoth0.turnNumber p2 .lifeZeroOrLess)).record
      (GameEvent.playerLost gMergeBoth0.turnNumber p3 .lifeZeroOrLess)).checkSBACountedWithLeaves
      (savedIn := some (payGen p0 5)) (departedIn := #[p3])
  let gMergePrompt1 := mustApply gMergeBoth1 p0 (.keepLegend legIds[0]!)
  let gMergePrompt2 := mustApply gMergePrompt1 p0 .decline
  let gMergeDone := mustApply gMergePrompt2 p0 .decline
  -- 1c(ii). Deferred post-`curPending` `Leaving.playerLeavesGameCore` stash reopen (`reopenDeferredExileCasts`):
  let gStash0 := insertObject g4 sorc3Def p0 .exile
  let stashExId := (gStash0.objects.filter (fun (o : GameObject) => o.zone == Zone.exile)).back!.id
  let gStashBlockedByP2 :=
    gStash0.changes #[
      .pushContinuationFrame {},
      .continuation (.pendingMayCastFromExile (some (p0, #[stashExId], 1))),
      .pending (payGen p2 2) ]
  let gStashReopened := mustApply gStashBlockedByP2 p2 .concede
  let item1cOk :=
    mustHold "1c_stackedSbaFixpointBothPromptsAndTail"
      (gMergePrompt1.pending == payGen p0 5 &&
       gMergePrompt2.pending == payGen p0 2 &&
       gMergeDone.pending == .none &&
       (gMergeDone.player p0).life == 27 &&
       (gMergeDone.player p2).leftTheGame &&
       (gMergeDone.player p3).leftTheGame) &&
    mustHold "1c_reopenDeferredExileStash"
      (gStashReopened.pending == .resolutionChoice p0 (.castDuringResolution (.exileCasts #[stashExId] 1)) &&
       gStashReopened.pendingMayCastFromExile.isNone)
  mustHold "1c.stackedSbaFixpointAndDeferredStashReopen" item1cOk &&
  mustHold "1.replay" (replayOk #[gMergeDone]) &&
  mustHold "1.replay" (replayOk #[gStashReopened])

end Part13G1

end Phase47Item1EventAlignment

section Phase47Item2EventAlignment

namespace Part13G2

private def p0 : PlayerId := ⟨0⟩

private def p2 : PlayerId := ⟨2⟩

private def p3 : PlayerId := ⟨3⟩

private def g4 :=
  (miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })).change
    (.addPlayer { id := p3, name := "Jace" })

private def sorc3Def : CardDef := {
  name := "P47i2 Sorc3"
  manaCost := ManaCost.ofGeneric 3
  types := #[.sorcery]
  spellAbility := some { effect := Effect.gainLife 2 }
}

-- 2a(ii). CR 707.12 card-copy Adventure in `.exile -> .stack`, departed-stack tracing, and return-to-`.exile` stop:
private def advCardDef : CardDef := {
  bear with
  name := "P47i2 CopyKnight"
  manaCost := ManaCost.ofGeneric 3
  subFaces := #[{
    kind := .adventure
    name := "P47i2 CopyQuest"
    manaCost := ManaCost.ofGeneric 2
    types := #[.instant]
    spellAbility := some { effect := Effect.gainLife 1 }
  }]
}

-- 2a(iii). `CastSpell` `prepPerm` guard skipped when `mayCastExiledBySource` holds:
private def nullSummonerDef : CardDef := {
  bear with
  name := "P47i2 NullSummoner"
  staticAbilities := #[.castExiledWithSevenInGraveyard]
}

private def prepHostDef : CardDef := {
  bear with
  name := "P47i2 UnprepHost"
  subFaces := #[{ kind := .prepare, name := "P47i2 Prep", manaCost := ManaCost.zero, types := #[.instant], spellAbility := some { effect := Effect.gainLife 1 }}]
}

private def gNull0 :=
  Id.run do
    let mut g := addPermanent (addPermanent g4 nullSummonerDef p0 p0) prepHostDef p0 p0
    for _ in [0:7] do
      g := insertObject g bear p0 (.graveyard p0)
    return g

private def nullId := (gNull0.permanentsOf p0).find? (·.name == nullSummonerDef.name) |>.get!.id

#guard
  -- 2a(i). Strict live-exile vs historical `depIdx` `requireSubtype` filtering + `Turns` `hadPlayable` expiry logs:
  let gReqSub0 := insertObject g4 sorc3Def p0 .exile
  let reqExId := (gReqSub0.objects.filter (fun (o : GameObject) => o.zone == Zone.exile)).back!.id
  let gReqNoElf :=
    gReqSub0.createEffect
      (.permission (some p0)
        (.playFromExile reqExId { player := p0, withoutManaCost := true, requireSubtype := some .elf })
        .untilEndOfTurn)
      (cause := some testCause)
  let reqObjNoElf := gReqNoElf.object! reqExId
  let preNoElfEotLog := gReqNoElf.log.size
  let gReqNoElfEot := gReqNoElf.clearEOT
  let noElfEotLogs := gReqNoElfEot.log.extract preNoElfEotLog gReqNoElfEot.log.size
  -- Add an Elf: now playable, `clearEOT` logs `"can no longer be played from exile"`, AND if cast onto `.stack`
  -- before the Elf leaves, historical `depIdx` preserves `withoutManaCost` on `.stack`!
  let gReqWithElf := addPermanent gReqNoElf llanowarElves p0 p0
  let elfId := (gReqWithElf.permanentsOf p0).find? (·.name == llanowarElves.name) |>.get!.id
  let preWithElfEotLog := gReqWithElf.log.size
  let gReqWithElfEot := gReqWithElf.clearEOT
  let withElfEotLogs := gReqWithElfEot.log.extract preWithElfEotLog gReqWithElfEot.log.size
  let gReqOnStack := mustApply gReqWithElf p0 (.cast reqExId)
  let reqStackId := gReqOnStack.stack.back!.objectId
  let (gReqElfGoneOnStack, _) := gReqOnStack.move elfId .exile none (cause := some testCause)
  let gCopyAdvHand := insertObject g4 advCardDef p0 (.hand p0)
  let (gCopyAdv0, copyAdvExId) :=
    gCopyAdvHand.move (gCopyAdvHand.player p0).hand.back! .exile none (isCopy := some true) (cause := some testCause)
  let gCopyAdv1 :=
    gCopyAdv0.createEffect
      (.permission (some p0) (.playFromExile copyAdvExId { player := p0, withoutManaCost := true }) .untilEndOfTurn)
      (cause := some testCause)
  let gCopyAdvStack := mustApply gCopyAdv1 p0 (.castAdventure copyAdvExId)
  let copyAdvStackId := gCopyAdvStack.stack.back!.objectId
  let copyAdvStackObj := gCopyAdvStack.object! copyAdvStackId
  -- Departed-stack tracing (`reqStackId` moved `.stack -> .graveyard p0`) & return-to-`.exile` stop (`reqStackId` moved `.stack -> .exile`):
  let (gDepartedStack, _) := gReqOnStack.move reqStackId (.graveyard p0) none (cause := some testCause)
  let (gReturnedExile, reExiledId) := gReqOnStack.move reqStackId .exile none (cause := some testCause)
  mustHold "2a.strictExilePermsCopyAdvAndPrepGuard" (mustHold "2a_requireSubtypeStrictAndHistorical"
      ((gReqNoElf.playPermissionsFor p0 reqObjNoElf).isEmpty &&
       (gReqNoElf.activePlayPermissions reqObjNoElf).isEmpty &&
       (gReqNoElf.bestActivePlayPermission? reqObjNoElf).isNone &&
       !gReqNoElf.playsWithoutPayingManaCost reqObjNoElf &&
       gReqNoElf.playManaCost reqObjNoElf sorc3Def == ManaCost.ofGeneric 3 &&
       !noElfEotLogs.any (·.contains "can no longer be played from exile") &&
       withElfEotLogs.any (· == s!"{sorc3Def.name} can no longer be played from exile")) &&
  mustHold "2.replay" (replayOk #[gReqNoElfEot]) &&
  mustHold "2.replay" (replayOk #[gReqWithElfEot]) &&
  mustHold "2a.strictExilePermsCopyAdvAndPrepGuard" ((gReqElfGoneOnStack.playPermissionsFor p0 (gReqElfGoneOnStack.object! reqStackId)).any (·.withoutManaCost))) &&
  mustHold "2.replay" (replayOk #[gReqElfGoneOnStack]) &&
  mustHold "2a.strictExilePermsCopyAdvAndPrepGuard" (mustHold "2a_cardCopyAdvDepartedStackAndReExile"
      (copyAdvStackObj.isCopy &&
       copyAdvStackObj.isAdventureSpell &&
       (gCopyAdvStack.playPermissionEntriesOf copyAdvStackId).size == 1 &&
       (gCopyAdvStack.playPermissionFor? p0 copyAdvStackObj).any (·.withoutManaCost) &&
       (gDepartedStack.playPermissionEntriesOf reqStackId).size == 1 &&
       (gReturnedExile.playPermissionEntriesOf reExiledId).isEmpty)) &&
  mustHold "2.replay" (replayOk #[gCopyAdvStack]) &&
  mustHold "2.replay" (replayOk #[gDepartedStack]) &&
  mustHold "2.replay" (replayOk #[gReturnedExile])

#guard
  let unprepHostId := (gNull0.permanentsOf p0).find? (·.name == prepHostDef.name) |>.get!.id
  let zeroInstDef2 : CardDef := { name := "P47i2 ZeroBolt", manaCost := ManaCost.zero, types := #[.instant], spellAbility := some { effect := Effect.gainLife 1 }}
  let gNull1 := insertObject gNull0 zeroInstDef2 p0 (.hand p0)
  let handBoltId := (gNull1.player p0).hand.back!
  let (gNull2Raw, nullExId) := gNull1.move handBoltId .exile none (cause := some testCause)
  let gNull2 := gNull2Raw.changeObject nullExId (.exiledBy (some nullId))
  let gNullWithStalePrep :=
    gNull2.createEffect
      (.permission (some p0) (.playFromExile nullExId { player := p0, withoutManaCost := true, prepareSource := some unprepHostId }) .untilEndOfTurn)
      (cause := some testCause)
  let gNullCastOk := mustApply gNullWithStalePrep p0 (.cast nullExId)
  -- 2b. One-shot paid resolution casts (`paidResolutionOrigPerm?`, `ResolutionChoices` `.castDuringResolution`)
  --     vs unpayable `payLifeEqualManaValue`, plus `Impending` under clean `.playFromExile` & `Adventure` exile permissions:
  let gPaidRes0 := ((insertObject g4 sorc3Def p0 .exile).loseLife p0 18).addMana p0 .colorless 3
  let paidResExId := (gPaidRes0.objects.filter (fun (o : GameObject) => o.zone == Zone.exile)).back!.id
  let gPaidResUnpayableLife :=
    gPaidRes0.createEffect
      (.permission (some p0) (.playFromExile paidResExId { player := p0, payLifeEqualManaValue := true }) .untilEndOfTurn)
      (cause := some testCause)
  let gMayCastCardsPrompt :=
    gPaidResUnpayableLife.change (.pending (.resolutionChoice p0 (.castDuringResolution {
      eligible := #[paidResExId]
      withoutPaying := false
      exileInstantSorceryInstead := false
      defaultTryCast := true
      agentTryCast := true
      prompt := "may cast a spell, or decline"
    })))
  let gMayCastCardsProposed := mustApply gMayCastCardsPrompt p0 (.cast paidResExId)
  let gMayCastCardsPaid := mustApply gMayCastCardsProposed p0 .pay
  -- Conversely, when `p0` has 20 life, `paidResolutionOrigPerm?` DOES select `payLifeEqualManaValue`:
  let gPaidResHealthy0 := insertObject g4 sorc3Def p0 .exile
  let paidResHealthyId := (gPaidResHealthy0.objects.filter (fun (o : GameObject) => o.zone == Zone.exile)).back!.id
  let gPaidResHealthy :=
    gPaidResHealthy0.createEffect
      (.permission (some p0) (.playFromExile paidResHealthyId { player := p0, payLifeEqualManaValue := true }) .untilEndOfTurn)
      (cause := some testCause)
  mustHold "2a.strictExilePermsCopyAdvAndPrepGuard" (mustHold "2a_mayCastExiledBySourceSkipsStalePrep"
      (gNullCastOk.stack.size == 1)) &&
  mustHold "2.replay" (replayOk #[gNullCastOk]) &&
  mustHold "2b.paidResCastsImpendingAndAdvExile" (mustHold "2b_paidResSkipsUnpayableLifeGrant"
      (gPaidResUnpayableLife.paidResolutionOrigPerm? p0 (gPaidResUnpayableLife.object! paidResExId) == none &&
       gMayCastCardsPaid.stack.size == 1 &&
       (gMayCastCardsPaid.player p0).manaPool.colorless == 0 &&
       (gMayCastCardsPaid.player p0).life == 2 &&
       (gPaidResHealthy.paidResolutionOrigPerm? p0 (gPaidResHealthy.object! paidResHealthyId)).any (·.payLifeEqualManaValue))) &&
  mustHold "2.replay" (replayOk #[gMayCastCardsPaid])

#guard
  -- `Impending` under `.playFromExile` (with both `payLifeEqualManaValue` and clean permission):
  let impExDef : CardDef := {
    bear with
    name := "P47i2 ImpendingTitan"
    manaCost := ManaCost.ofGeneric 4
    keywords := #[.impending 2 (CostSpec.ofGeneric 1)]
  }
  let gImpEx0 := (insertObject g4 impExDef p0 .exile).addMana p0 .colorless 1
  let impExId := (gImpEx0.objects.filter (fun (o : GameObject) => o.zone == Zone.exile)).back!.id
  let gImpEx1 :=
    ((gImpEx0.createEffect
        (.permission (some p0) (.playFromExile impExId { player := p0, payLifeEqualManaValue := true }) .untilEndOfTurn)
        (cause := some testCause)).createEffect
      (.permission (some p0) (.playFromExile impExId { player := p0 }) .untilEndOfTurn)
      (cause := some testCause))
  let gImpProposed := mustApply gImpEx1 p0 (.cast impExId)
  let gImpChosen := mustApply gImpProposed p0 (.announceAlternativeCast true)
  let gImpPaid := mustApply gImpChosen p0 .pay
  mustHold "2b.paidResCastsImpendingAndAdvExile" (mustHold "2b_impendingCleanExileGrant"
      (gImpProposed.pending == .chooseAlternativeCast p0 .impending &&
       gImpChosen.proposedSpell.any (fun prop => prop.payLife == 0 && prop.cost == ManaCost.ofGeneric 1) &&
       gImpPaid.stack.size == 1 &&
       (gImpPaid.player p0).life == 20)) &&
  mustHold "2.replay" (replayOk #[gImpPaid])

#guard
  -- `adventureExileForbidsRecast` with `mayCastExiledBySource` & `Agent` `!·.fromAdventure`:
  let gAdvNull0 := insertObject gNull0 advCardDef p0 (.hand p0)
  let advHandId := (gAdvNull0.player p0).hand.back!
  let (gAdvNull1Raw, advNullExId) := gAdvNull0.move advHandId .exile none (cause := some testCause)
  let gAdvNull1 := gAdvNull1Raw.changeObject advNullExId (.exiledBy (some nullId))
  let gAdvNullFromAdv :=
    gAdvNull1.createEffect
      (.permission (some p0) (.playFromExile advNullExId { player := p0, fromAdventure := true }) .untilEndOfTurn)
      (cause := some testCause)
  let advNullObj := gAdvNullFromAdv.object! advNullExId
  let gAdvAgent0 := (insertObject (emptyHand g4 p0) advCardDef p0 .exile).addMana p0 .colorless 2
  let advAgentExId := (gAdvAgent0.objects.filter (fun (o : GameObject) => o.zone == Zone.exile)).back!.id
  let gAdvAgentForbidden :=
    gAdvAgent0.createEffect
      (.permission (some p0) (.playFromExile advAgentExId { player := p0, fromAdventure := true }) .untilEndOfTurn)
      (cause := some testCause)
  let gAdvAgentClean :=
    gAdvAgent0.createEffect
      (.permission (some p0) (.playFromExile advAgentExId { player := p0 }) .untilEndOfTurn)
      (cause := some testCause)
  let agentForbiddenPasses :=
    match Agent.choose gAdvAgentForbidden p0 with | some .pass => true | _ => false
  let agentCleanCastsAdv :=
    match Agent.choose gAdvAgentClean p0 with | some (.castAdventure id) => id == advAgentExId | _ => false
  mustHold "2b.paidResCastsImpendingAndAdvExile" (mustHold "2b_advExileRecastAndAgent"
      (!gAdvNullFromAdv.adventureExileForbidsRecast advNullObj (some p0) &&
       !gAdvNullFromAdv.adventureExileForbidsRecast advNullObj none &&
       agentForbiddenPasses &&
       agentCleanCastsAdv)) &&
  mustHold "2.replay" (replayOk #[gAdvNullFromAdv])

#guard
  let p1 : PlayerId := ⟨1⟩
  -- 2c. Phased-out `coDepartingIds` (`isBattlefieldObject`), copy-before-emblem in `beginTurn`,
  --     emblem-scoped `.copy`, transitive `.commandEmblem`, and multi-object `.copy` restoration logs:
  let embDef : CardDef := { name := "P47i2 Emblem", types := #[] }
  -- Phased-out permanent owned by living `p2` with underlying `.control p3 .indefinite` (departed `p3`, CR 800.4c)
  -- and `.control p0 .untilEndOfTurn` does NOT depart on `clearEOT`, so its copy-restoration log IS emitted!
  let gPhCo0 := addPermanent g4 bear p2 p2
  let phCoId := (gPhCo0.permanentsOf p2)[0]!.id
  let gPhCo1 :=
    mustApply
      ((((gPhCo0.createEffect (.layered (.objects #[phCoId]) (.control p3) .indefinite) (cause := some testCause)).createEffect
          (.layered (.objects #[phCoId]) (.control p0) .untilEndOfTurn) (cause := some testCause)).createEffect
         (.layered (.objects #[phCoId]) (.copy hero) .untilEndOfTurn) (cause := some testCause)).phaseOut
        (gPhCo0.object! phCoId) (cause := some testCause))
      p3 .concede
  let prePhCoLog := gPhCo1.log.size
  let gPhCoAfter := gPhCo1.clearEOT
  let phCoLogs := gPhCoAfter.log.extract prePhCoLog gPhCoAfter.log.size
  -- Copy-before-emblem in `beginTurn`:
  let gCbE0 := insertObject (addPermanent g4 bear p0 p0) embDef p0 .command (some p0)
  let cbeBearId := (gCbE0.permanentsOf p0)[0]!.id
  let cbeEmbId := (gCbE0.objects.filter (fun (o : GameObject) => o.zone == Zone.command))[0]!.id
  let gCbE1 :=
    ((gCbE0.createEffect (.layered (.objects #[cbeBearId]) (.copy hero) (.untilNextTurnOf p1))
        (cause := some testCause)).createEffect
      (.gameRule (.commandEmblem cbeEmbId) (.untilNextTurnOf p1)) (cause := some testCause))
  let preCbELog := gCbE1.log.size
  let gCbEAfter := gCbE1.startNextTurnAndBegin
  let cbeLogs := gCbEAfter.log.extract preCbELog gCbEAfter.log.size
  -- Emblem-scoped `.copy` (`emb1` vs `emb2`), transitive `.commandEmblem`, and multi-object `.copy`:
  let gTwoEmb0 :=
    insertObject (insertObject (addPermanent (addPermanent g4 bear p0 p0) ({ bear with name := "P47i2 BearTwo" }) p0 p0)
      embDef p0 .command (some p0)) embDef p0 .command (some p0)
  let b1Id := (gTwoEmb0.permanentsOf p0)[0]!.id
  let b2Id := (gTwoEmb0.permanentsOf p0)[1]!.id
  let embs := gTwoEmb0.objects.filter (fun (o : GameObject) => o.zone == Zone.command)
  let emb1Id := embs[0]!.id
  let emb2Id := embs[1]!.id
  let gTwoEmb1 :=
    ((gTwoEmb0.createEffect (.layered (.objects #[b1Id]) (.copy hero) (.whileInZone emb1Id .command))
        (cause := some testCause)).createEffect
      (.layered (.objects #[b2Id]) (.copy hero) (.whileInZone emb2Id .command))
      (cause := some testCause))
  let preTwoEmbLog := gTwoEmb1.log.size
  let gOneEmbCeased := gTwoEmb1.ceaseToExist emb1Id (cause := some testCause)
  let oneEmbLogs := gOneEmbCeased.log.extract preTwoEmbLog gOneEmbCeased.log.size
  -- Transitive `srcPerm -> embMid (.whileSourceOnBattlefield srcPerm) -> bTrans (.whileInZone embMid .command)`:
  let anchorDef2 : CardDef := { name := "P47i2 TransAnchor", types := #[.artifact] }
  let gTrans0 := insertObject (addPermanent (addPermanent g4 anchorDef2 p0 p0) bear p0 p0) embDef p0 .command (some p0)
  let transSrcId := ((gTrans0.permanentsOf p0).find? (fun (o : GameObject) => o.name == anchorDef2.name)).get!.id
  let transBearId := ((gTrans0.permanentsOf p0).find? (fun (o : GameObject) => o.name == bear.name)).get!.id
  let transEmbId := (gTrans0.objects.filter (fun (o : GameObject) => o.zone == Zone.command))[0]!.id
  let gTrans1 :=
    ((gTrans0.createEffect (.gameRule (.commandEmblem transEmbId) (.whileSourceOnBattlefield transSrcId))
        (cause := some testCause)).createEffect
      (.layered (.objects #[transBearId]) (.copy hero) (.whileInZone transEmbId .command))
      (cause := some testCause))
  let preTransLog := gTrans1.log.size
  let (gTransSrcGone, _) := gTrans1.move transSrcId .exile none (cause := some testCause)
  let transLogs := gTransSrcGone.log.extract preTransLog gTransSrcGone.log.size
  -- Multi-object `.copy`:
  let gMultiCopy :=
    gTwoEmb0.createEffect (.layered (.objects #[b1Id, b2Id]) (.copy hero) .untilEndOfTurn)
      (cause := some testCause)
  let preMultiCopyLog := gMultiCopy.log.size
  let gMultiCopyEot := gMultiCopy.clearEOT
  let multiCopyLogs := gMultiCopyEot.log.extract preMultiCopyLog gMultiCopyEot.log.size
  let item2cOk :=
    mustHold "2c_phasedOutCoDepartingLogsRestore"
      ((gPhCoAfter.object! phCoId).status.phasedOut &&
       phCoLogs.any (· == s!"{bear.name} is no longer a copy of {hero.name}")) &&
    mustHold "2c_copyBeforeEmblemBeginTurn"
      ((cbeLogs.filter (· == s!"{bear.name} is no longer a copy of {hero.name}")).size == 1 &&
       (gCbEAfter.findObject? cbeEmbId).isNone) &&
    mustHold "2c_emblemScopedTransitiveAndMultiCopy"
      (oneEmbLogs.any (· == s!"{bear.name} is no longer a copy of {hero.name}") &&
       !oneEmbLogs.any (· == "P47i2 BearTwo is no longer a copy of Event Hero") &&
       gOneEmbCeased.name (gOneEmbCeased.object! b2Id) == hero.name &&
       (gTransSrcGone.findObject? transEmbId).isNone &&
       transLogs.any (· == s!"{bear.name} is no longer a copy of {hero.name}") &&
       multiCopyLogs.any (· == s!"{bear.name} is no longer a copy of {hero.name}") &&
       multiCopyLogs.any (· == "P47i2 BearTwo is no longer a copy of Event Hero"))
  mustHold "2c.coDepartingEmblemAndMultiCopyLogs" item2cOk &&
  mustHold "2.replay" (replayOk #[gPhCoAfter]) &&
  mustHold "2.replay" (replayOk #[gCbEAfter]) &&
  mustHold "2.replay" (replayOk #[gOneEmbCeased]) &&
  mustHold "2.replay" (replayOk #[gTransSrcGone]) &&
  mustHold "2.replay" (replayOk #[gMultiCopyEot])

end Part13G2

end Phase47Item2EventAlignment

section Phase47Item3EventAlignment

namespace Part13G3

private def p0 : PlayerId := ⟨0⟩

private def p2 : PlayerId := ⟨2⟩

private def p3 : PlayerId := ⟨3⟩

private def g4 :=
  (miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })).change
    (.addPlayer { id := p3, name := "Jace" })

#guard
  let p1 : PlayerId := ⟨1⟩
  -- 3a(i). ETB `EventCause.costPayment (.life | .behold)` prospective scoping in `Core.isInitialMaterialize`
  --        vs live-source `payLifeCost`:
  let gWithElf := addPermanent g4 (creature "P47i3 Elf" ManaCost.empty #[.elf] 1 1) p0 p0
  let elfId := (gWithElf.permanentsOf p0)[0]!.id
  let prospId : ObjectId := ⟨gWithElf.nextObjectId⟩
  let gAbortedEtbCosts :=
    (((gWithElf.change
        (.replacementOrder #[
          { kind := .entersUntappedPayLife 2, object := some prospId },
          { kind := .entersUntappedBehold elfId .elf, object := some prospId } ])).record
        (GameEvent.life gWithElf.turnNumber p0 2 (gained := false)
          (cause := .costPayment .life p0 (some prospId)))).record
      (GameEvent.life gWithElf.turnNumber p0 1 (gained := true)
        (cause := .costPayment .behold p0 (some prospId))))
  let preRealIdx := gAbortedEtbCosts.events.size
  let gAfterAbortedCosts := addPermanent gAbortedEtbCosts bear p0 p0
  let realPerm := (gAfterAbortedCosts.permanentsOf p0)[1]!
  let gLivePay0 := quiet (addPermanent g4 bear p0 p0)
  let livePayPerm := (gLivePay0.permanentsOf p0)[0]!
  let gLivePay1 :=
    match gLivePay0.payLifeCost p0 1 (forObject := some livePayPerm.id) with
    | .ok g => g.change (.materializeObject livePayPerm)
    | .error e => panic! e
  -- 3a(ii). Post-departure `.ringBearer false` & `.removedOnResolution` `eventObjectIsLiveSubject` guards,
  --         non-initial `.materializeObject` overwrite in `abilitySourceLiveAt`, and `.materializeObject`
  --         counter registration in `preLogEffectsAndCounterSources`:
  let gRbDep0 := addPermanent g4 bear p0 p0
  let rbOldObj := (gRbDep0.permanentsOf p0)[0]!
  let rbOldSnap := gRbDep0.snapshot rbOldObj
  let (gRbDep1, _) := gRbDep0.move rbOldObj.id (.graveyard p0) none (cause := some testCause)
  let gRbDep2 :=
    gRbDep1.record (GameEvent.designation gRbDep1.turnNumber rbOldSnap .ringBearer false (cause := testCause))
  let gSpellRem0 := insertObject g4 ({ name := "P47i3 Inst", manaCost := ManaCost.zero, types := #[.instant], spellAbility := some { effect := Effect.gainLife 1 }}) p0 (.hand p0)
  let gSpellOnStack := mustApply gSpellRem0 p0 (.cast (gSpellRem0.player p0).hand.back!)
  let stackSpellObj := gSpellOnStack.object! gSpellOnStack.stack.back!.objectId
  let stackSpellSnap := gSpellOnStack.snapshot stackSpellObj
  let gSpellResolved :=
    mustApply (mustApply (mustApply (mustApply gSpellOnStack p0 .pass) p1 .pass) p2 .pass) p3 .pass
  let gSpellAfterRem :=
    gSpellResolved.record
      (GameEvent.rules gSpellResolved.turnNumber (.stackObject (.removedOnResolution stackSpellSnap)) testCause)
  -- Non-initial `.materializeObject` overwrite in `abilitySourceLiveAt`:
  let gNonInitMat0 := addPermanent (addPermanent g4 ({ name := "P47i3 SrcArt", types := #[.artifact] }) p0 p0) bear p0 p0
  let srcArt := (gNonInitMat0.permanentsOf p0).find? (·.name == "P47i3 SrcArt") |>.get!
  let buffBearId := (gNonInitMat0.permanentsOf p0).find? (·.name == bear.name) |>.get!.id
  let gNonInitMat1 :=
    ((gNonInitMat0.createEffect
        (.layered (.objects #[buffBearId]) (.ptModify 3 3) (.whileSourceOnBattlefield srcArt.id))
        (cause := some testCause)).record
      (GameEvent.abilityActivated gNonInitMat0.turnNumber ⟨gNonInitMat0.nextObjectId + 50⟩
        (gNonInitMat0.snapshot srcArt) p0 (.nonMana none false false false (some 0) false))).change
      (.materializeObject { srcArt with zone := .exile, controller := none })
  -- Counter persistence across non-initial `.materializeObject` + `objectCounterCountAt`:
  let gPreCnt0 := addPermanent (addPermanent g4 ({ name := "P47i3 CntSrc", types := #[.artifact] }) p0 p0) bear p0 p0
  let cntSrc0 := (gPreCnt0.permanentsOf p0).find? (·.name == "P47i3 CntSrc") |>.get!
  let cntBearId := (gPreCnt0.permanentsOf p0).find? (·.name == bear.name) |>.get!.id
  let gPreCnt1 :=
    (gPreCnt0.recordPutCounters cntSrc0.id .charge 1 (some p0) (cause := some testCause)).createEffect
      (.layered (.objects #[cntBearId]) (.ptModify 2 2) (.whileSourceHasCounter cntSrc0.id .charge))
      (cause := some testCause)
  let cntSrcWithCharge := gPreCnt1.object! cntSrc0.id
  let gPreCntQuiet :=
    (((quiet gPreCnt1).record
        (GameEvent.life gPreCnt1.turnNumber p0 1 (gained := false)
          (cause := .costPayment .tap p0 (some cntSrc0.id)))).change
      (.materializeObject cntSrcWithCharge)).ceaseToExist cntSrc0.id (cause := some testCause)
  let item3aOk :=
    mustHold "3a_etbProspectiveCostScoping"
      (realPerm.id == prospId &&
       gAfterAbortedCosts.objectZoneAndPhasedOutAt? prospId preRealIdx == none &&
       gAfterAbortedCosts.objectZoneAndPhasedOutAt? prospId gAfterAbortedCosts.events.size == some (.battlefield, false) &&
       gLivePay1.objectZoneAndPhasedOutAt? livePayPerm.id 0 == some (.battlefield, false)) &&
    mustHold "3a_liveSubjectAndMaterialize"
      (gRbDep2.objectZoneAndPhasedOutAt? rbOldObj.id gRbDep2.events.size == none &&
       gSpellAfterRem.objectZoneAndPhasedOutAt? stackSpellObj.id gSpellAfterRem.events.size == none &&
       gNonInitMat1.power (gNonInitMat1.object! buffBearId) == 2 &&
       gPreCnt1.power (gPreCnt1.object! cntBearId) == 4 &&
       gPreCntQuiet.objectCounterCountAt cntSrc0.id .charge 0 == 1)
  mustHold "3a.etbProspectiveAndMaterializeLiveness" item3aOk &&
  mustHold "3.replay" (replayOk #[gAfterAbortedCosts]) &&
  mustHold "3.replay" (replayOk #[gRbDep2]) &&
  mustHold "3.replay" (replayOk #[gSpellAfterRem]) &&
  mustHold "3.replay" (replayOk #[gNonInitMat1])

#guard
  -- 3b. Phased-out arrival (`poIdx + 1`) & controllerless newly phased-in CR 800.4c exile,
  --     paused `phaseInControlledLoop` `startEventIdx`, and forward `phaseOutBatchStartIdx`:
  let gP2Gone := mustApply g4 p2 .concede
  let anchor3 := ({ name := "P47i3 Anchor", types := #[.artifact] } : CardDef)
  -- Phased-out arrival (`status := { phasedOut := true }` on initial allocation, controlled by `p0` via `anchor3`,
  -- then `anchor3` leaves while phased out, then it phases in -> `poIdx + 1` sees `p0`'s prior control and exiles it!):
  let gPoArr0 := addPermanent gP2Gone anchor3 p0 p0
  let poArrAnchorId := (gPoArr0.permanentsOf p0)[0]!.id
  let (gPoArr1, poArrObj) := gPoArr0.allocObject bear p2 .battlefield none { phasedOut := true }
  let gPoArr2 :=
    gPoArr1.createEffect
      (.layered (.objects #[poArrObj.id]) (.control p0) (.whileSourceOnBattlefield poArrAnchorId))
      (cause := some testCause)
  let (gPoArrAnchorGone, _) := gPoArr2.move poArrAnchorId .exile none (cause := some testCause)
  let gPoArrPhasedIn := gPoArrAnchorGone.phaseIn (gPoArrAnchorGone.object! poArrObj.id)
  let gPoArrReconciled :=
    Game.reconcileControlAfterTransition gPoArrAnchorGone gPoArrPhasedIn (cause := some testCause)
  -- Controllerless newly phased-in permanent (`defaultController == none`, `owner == p2` departed, no control effect ever):
  let (gNoCtrlPh0, noCtrlPhObj) := gP2Gone.allocObject bear p2 .battlefield none { phasedOut := true }
  let gNoCtrlPhIn := gNoCtrlPh0.phaseIn (gNoCtrlPh0.object! noCtrlPhObj.id) (reconcile := false)
  let gNoCtrlReconciled :=
    Game.reconcileControlAfterTransition gNoCtrlPh0 gNoCtrlPhIn (cause := some testCause)
  -- Paused `phaseInControlledLoop` (`preCtrls` carried across `.phaseInControlledLoop #[] (some testCause) (some preCtrls)`):
  let gLoopResume0 := gNoCtrlPhIn
  let loopPreCtrls := gNoCtrlPh0.capturePreControlSnapshot
  let gLoopResumed :=
    (gLoopResume0.pushTask (.work (.phaseInControlledLoop #[] (some testCause) (some loopPreCtrls)))).runUntilIdleOrPrompt 0
  -- Forward `phaseOutBatchStartIdx` across an unbatched `.rules` event inside a paused batch:
  let gBatchGap0 := addPermanent (addPermanent g4 bear p0 p0) hero p0 p0
  let bg1 := (gBatchGap0.permanentsOf p0)[0]!
  let bg2 := (gBatchGap0.permanentsOf p0)[1]!
  let gapBid : BatchId := ⟨gBatchGap0.nextBatchId⟩
  let gBatchStep1 :=
    (gBatchGap0.change
      (.pauseBatch gapBid (some testCause) (some gBatchGap0.events.size) none)).phaseOut bg1 (cause := some testCause)
  let gBatchStep2 :=
    (gBatchStep1.change .clearPausedBatch).record
      (GameEvent.life gBatchStep1.turnNumber p0 1 (gained := true) (cause := testCause))
  let gBatchGap1 :=
    ((gBatchStep2.change
      (.pauseBatch gapBid (some testCause) (some gBatchStep2.events.size) none)).phaseOut
      (gBatchStep2.object! bg2.id) (cause := some testCause)).change .clearPausedBatch
  let bg1Idx? := gBatchGap1.events.findIdx? fun ev =>
    match ev.change with | .rules (.permanent (.phasedOut eo)) => eo.id == some bg1.id | _ => false
  let bg2Idx? := gBatchGap1.events.findIdx? fun ev =>
    match ev.change with | .rules (.permanent (.phasedOut eo)) => eo.id == some bg2.id | _ => false
  let item3bOk :=
    mustHold "3b_phasedOutArrivalControllerlessAndLoop"
      ((gPoArrReconciled.followMovedToZone? poArrObj.id (· == .exile)).isSome &&
       (gNoCtrlReconciled.followMovedToZone? noCtrlPhObj.id (· == .exile)).isSome &&
       (gLoopResumed.followMovedToZone? noCtrlPhObj.id (· == .exile)).isSome) &&
    mustHold "3b_phaseOutBatchStartIdxForward"
      (match bg1Idx?, bg2Idx? with
       | some i1, some i2 => i1 + 1 < i2 && gBatchGap1.phaseOutBatchStartIdx i2 == i1
       | _, _ => false)
  -- 3c. Authoritative `departedTurnSkipped` across `clearEOT` & `dropLost` extra-turn skip:
  let gRegT2 := g4.startNextTurnAndBegin
  let gExtraT3 :=
    (gRegT2.record (GameEvent.extraTurnAdded gRegT2.turnNumber p3 (cause := testCause))).startNextTurnAndBegin
  -- `dropLost` extra-turn skip: `p2` gets an extra turn on `p1`'s regular turn, then `p2` concedes
  -- before the turn ends; when `startNextTurnAndBegin` advances to `p3`'s regular turn (`extra := false`),
  -- a permanent phased out under `p2` on `p1`'s turn DOES phase in on `p3`'s turn (`p1 -> [p2 departed] -> p3`)!
  let gDropExtra0 := addPermanent gRegT2 bear p0 p0
  let dropPhId := (gDropExtra0.permanentsOf p0)[0]!.id
  let gDropExtra1 :=
    (gDropExtra0.createEffect (.layered (.objects #[dropPhId]) (.control p2) .indefinite)
      (cause := some testCause)).phaseOut (gDropExtra0.object! dropPhId) (cause := some testCause)
  let gDropExtraQuiet :=
    mustApply
      ((quiet gDropExtra1).record (GameEvent.extraTurnAdded gDropExtra1.turnNumber p2 (cause := testCause)))
      p2 .concede
  let gDropExtraP3Turn := gDropExtraQuiet.startNextTurnAndBegin
  let item3cOk :=
    mustHold "3c_4_dropExtraActiveP3"
      (gDropExtraP3Turn.activePlayer == p3) &&
    mustHold "3c_5_dropExtraPhasedIn"
      (!(gDropExtraP3Turn.object! dropPhId).status.phasedOut &&
       (gDropExtraP3Turn.object! dropPhId).isOnBattlefield)
  mustHold "3b.phasedOutArrivalAndBatchStartIdx" item3bOk &&
  mustHold "3.replay" (replayOk #[gPoArrReconciled]) &&
  mustHold "3.replay" (replayOk #[gNoCtrlReconciled]) &&
  mustHold "3.replay" (replayOk #[gLoopResumed]) &&
  mustHold "3.replay" (replayOk #[gBatchGap1]) &&
  mustHold "3c.preLogExtraTurnAndDropLost" item3cOk &&
  mustHold "3.replay" (replayOk #[gDropExtra1]) &&
  mustHold "3.replay" (replayOk #[gExtraT3])

end Part13G3

end Phase47Item3EventAlignment

section Phase47Item4EventAlignment

private def mustStepAgent47 (g : Game) (p : PlayerId) : Game :=
  match Agent.choose g p with
  | some act => mustApply g p act
  | none => panic! "Phase47Item4EventAlignment: Agent.choose returned none"

namespace Part13G4

private def p0 : PlayerId := ⟨0⟩

private def p2 : PlayerId := ⟨2⟩

private def g3 := emptyHand (miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })) p0

#guard
  -- 4a(i). `Game.manaTypesFromTap` mixed-type `.fixed` tap simulation (`{T}: Add {U}{R}`):
  let urLandDef : CardDef := {
    name := "P47i4 SteamBoiler"
    types := #[.land]
    activatedAbilities := #[ActivatedAbility.manaAbility (.sequence #[(.colored .blue, .const 1), (.colored .red, .const 1)])]
  }
  let urBoltDef : CardDef := {
    bear with
    name := "P47i4 SteamDrake"
    manaCost := { symbols := #[.colored .blue, .colored .red] }
  }
  let gUr0 := insertObject (addPermanent g3 urLandDef p0 p0) urBoltDef p0 (.hand p0)
  let urLandObj := (gUr0.permanentsOf p0)[0]!
  let urCost := urBoltDef.manaCost
  let gUrStep1 := mustStepAgent47 gUr0 p0 -- casts `urBoltDef`
  let gUrStep2 := mustStepAgent47 gUrStep1 p0 -- taps `urLandObj` once (adding `{U}{R}`)
  let gUrStep3 := mustStepAgent47 gUrStep2 p0 -- pays `{U}{R}`!
  -- 4a(ii). `canPayFromSources` & `preferredManaTap` pruning on 12 any-color sources:
  let anyRockDef : CardDef := {
    name := "P47i4 RainbowOrb"
    types := #[.artifact]
    activatedAbilities := #[ActivatedAbility.manaAbility (.oneOf .anyColor (.const 1))]
  }
  let gManyAny0 :=
    Id.run do
      let mut g := g3
      for _ in [0:12] do
        g := addPermanent g anyRockDef p0 p0
      return g
  let manySources := (gManyAny0.manaSources p0).toList
  let uSpell4Def : CardDef := {
    name := "P47i4 Wave4"
    manaCost := ManaCost.ofGenericAndColor 3 .blue
    types := #[.sorcery]
    spellAbility := some { effect := Effect.gainLife 1 }
  }
  let gManyAnyCast :=
    let g := insertObject gManyAny0 uSpell4Def p0 (.hand p0)
    mustApply g p0 (.cast (g.player p0).hand.back!)
  let manyPref? := gManyAnyCast.preferredManaTap p0 gManyAnyCast.proposedSpell.get!
  mustHold "4a.mixedTapPruningAndAgentCosts" (mustHold "4a_mixedFixedTap"
      (gUr0.manaTypesFromTap urLandObj (.colored .blue) == #[.colored .blue, .colored .red] &&
       (gUr0.availableManaExcept p0 none).canPay urCost &&
       gUr0.canPayFromSources ManaPool.empty urCost (gUr0.manaSources p0).toList &&
       gUrStep3.stack.size == 1)) &&
  mustHold "4.replay" (replayOk #[gUrStep3]) &&
  mustHold "4a.mixedTapPruningAndAgentCosts" (mustHold "4a_anyColorPruning"
      (manySources.length == 12 &&
       gManyAny0.canPayFromSources ManaPool.empty (ManaCost.ofGeneric 10) manySources &&
       !gManyAny0.canPayFromSources ManaPool.empty (ManaCost.ofGeneric 13) manySources &&
       manyPref?.any (fun (_, t) => t == .colored .blue)))

#guard
  -- 4a(iii). `Agent` `disjointFromAllPicks := false` on `.chooseX` + `.crew` + `sacrificeAnotherCreature`
  --          AND tap-pick color preservation (`{G}, Tap an untapped creature` with `hasteElf + bear` vs `hasteElf` alone):
  let xCrewSacVehDef : CardDef := {
    name := "P47i4 XSacSkiff"
    types := #[.artifact]
    subtypes := #[.vehicle]
    power := some (.fixed 4)
    toughness := some (.fixed 4)
    activatedAbilities := #[{
      cost := CostSpec.ofItems #[.mana { symbols := #[.x] }, .tapObjects (.totalPowerAtLeast (.const 2)) (.all #[.otherThan .this, .hasType .creature, .tapped false, .controlledBy .you]), .sacrifice (.exact 1) (.filter (.all #[.otherThan .this, .hasType .creature]))]
      effect := Effect.gainLife 2
    }]
  }
  let gXCrewSac0 :=
    addPermanent
      (addPermanent (addPermanent (addPermanent g3 xCrewSacVehDef p0 p0) bear p0 p0) forest p0 p0)
      forest p0 p0
  let xcsVehId := (gXCrewSac0.permanentsOf p0).find? (·.name == xCrewSacVehDef.name) |>.get!.id
  let xcsActOk :=
    match Agent.choose gXCrewSac0 p0 with | some (.activate id 0) => id == xcsVehId | _ => false
  let gXCrewSacProp := mustApply gXCrewSac0 p0 (.activate xcsVehId 0)
  let xcsXOk :=
    match Agent.choose gXCrewSacProp p0 with | some (.chooseX 2) => true | _ => false
  let gXCrewSacDone :=
    mustStepAgent47 (mustStepAgent47 (mustStepAgent47 (mustStepAgent47 (mustStepAgent47 (mustStepAgent47 gXCrewSacProp p0) p0) p0) p0) p0) p0
  let tapCreatureGDef : CardDef := {
    name := "P47i4 RiteAltar"
    types := #[.enchantment]
    activatedAbilities := #[{
      cost := CostSpec.ofItems #[.mana { symbols := #[.colored .green] }, .tapObjects (.exact 1) (.all #[.hasType .creature, .tapped false, .controlledBy .you])]
      effect := Effect.gainLife 2
    }]
  }
  let hasteElfDef : CardDef := { llanowarElves with name := "P47i4 HasteElf", keywords := #[Keyword.haste] }
  let gTapGOnlyElf := addPermanent (addPermanent g3 tapCreatureGDef p0 p0) hasteElfDef p0 p0
  let gTapGWithBear := addPermanent gTapGOnlyElf bear p0 p0
  let altarId := (gTapGWithBear.permanentsOf p0).find? (·.name == tapCreatureGDef.name) |>.get!.id
  let tapGWithBearActOk :=
    match Agent.choose gTapGWithBear p0 with | some (.activate id 0) => id == altarId | _ => false
  let gTapGDone :=
    mustStepAgent47 (mustStepAgent47 (mustStepAgent47 (mustStepAgent47 gTapGWithBear p0) p0) p0) p0
  mustHold "4a.mixedTapPruningAndAgentCosts" (mustHold "4a_agentSharedCrewSacAndTapColor"
      (xcsActOk &&
       xcsXOk &&
       gXCrewSacDone.stack.size == 1 &&
       (match Agent.choose gTapGOnlyElf p0 with | some (.activate _ _) => false | _ => true) &&
       tapGWithBearActOk &&
       gTapGDone.stack.size == 1)) &&
  mustHold "4.replay" (replayOk #[gXCrewSacDone]) &&
  mustHold "4.replay" (replayOk #[gTapGDone])

#guard
  -- 4b(i). `ManaAbilities` mana-cost `spend := ManaSpend.forAbility ...`:
  let gobFilterDef : CardDef := {
    creature "P47i4 GobAlchemist" ManaCost.empty #[.goblin] 1 1 with
    keywords := #[Keyword.haste]
    activatedAbilities := #[ActivatedAbility.manaAbility
      (.combination (.explicit #[.colored .blue]) (.const 2))
      (cost := CostSpec.ofItems #[.mana (ManaCost.ofGeneric 1), .tapSelf])]
  }
  let rockFilterDef : CardDef := {
    name := "P47i4 PlainFilter"
    types := #[.artifact]
    activatedAbilities := #[ActivatedAbility.manaAbility
      (.combination (.explicit #[.colored .blue]) (.const 2))
      (cost := CostSpec.ofItems #[.mana (ManaCost.ofGeneric 1), .tapSelf])]
  }
  let gGobFilt0 :=
    (addPermanent (addPermanent g3 gobFilterDef p0 p0) rockFilterDef p0 p0).addMana
      p0 (.colored .red) 1 (restriction := some (.subtypeSpellOrSource .goblin))
  let gobFiltObj := (gGobFilt0.permanentsOf p0).find? (·.name == gobFilterDef.name) |>.get!
  let rockFiltObj := (gGobFilt0.permanentsOf p0).find? (·.name == rockFilterDef.name) |>.get!
  let gGobFiltPaid : Game :=
    match gGobFilt0.activateManaAbility p0 gobFiltObj.id 0 #[.colored .blue, .colored .blue] with
    | .ok g => g
    | .error e => panic! e
  -- 4b(ii). `ManaPool` `.notSpellsFromHand` after narrow positive restrictions & `.colorless` before colored restricted mana:
  let poolNarrowVsHand : ManaPool :=
    ((ManaPool.empty.addUnit { mana := .colored .red, restriction := some (.subtypeSpell .goblin) }).addUnit
      { mana := .colored .blue, restriction := some .notSpellsFromHand })
  let poolAfterExileGob :=
    match poolNarrowVsHand.pay? (ManaCost.ofGeneric 1)
        (spend := { spell := true, fromHand := false, subtypes := #[.goblin] }) with
    | some p' => p'
    | none => panic! "expected poolNarrowVsHand payment"
  let poolColorlessFirst : ManaPool :=
    ((ManaPool.empty.addUnit { mana := .colored .red, restriction := some .notSpellsFromHand }).addUnit
      { mana := .colorless, restriction := some .notSpellsFromHand })
  let poolAfterGeneric :=
    match poolColorlessFirst.pay? (ManaCost.ofGeneric 1)
        (spend := { spell := true, fromHand := false }) with
    | some p' => p'
    | none => panic! "expected poolColorlessFirst payment"
  -- 4b(iii). `ManaUnit.fromTreasure` on restricted Treasure mana, live non-Treasure check in `addManaUnits`,
  --          and latest-entry `GameEvent.isTreasureSourceInLog`:
  let trRestrDef : CardDef := {
    name := "P47i4 RelicTreasure"
    types := #[.artifact]
    subtypes := #[.treasure]
    activatedAbilities := #[{
      cost := CostSpec.ofItems #[.tapSelf, .sacrifice (.exact 1) .self]
      effect := { Effect.addAnyColorSpendOnlyArtifactSpell with }
    }]
  }
  let gTrRestr0 := addPermanent g3 trRestrDef p0 p0
  let trRestrId := (gTrRestr0.permanentsOf p0)[0]!.id
  let gTrRestrTapped : Game :=
    match gTrRestr0.activateManaAbility p0 trRestrId 0 #[.colored .red] with
    | .ok g => g
    | .error e => panic! e
  -- Token created as a Treasure, then Layer 4 changes type to Enchantment (stripping `.treasure` subtype) while still on battlefield:
  let (gTrStripped0, strippedTok) := g3.createOneToken p0 treasureToken (cause := some testCause)
  let trSnapBeforeStrip := gTrStripped0.snapshot strippedTok
  let gTrStripped1 :=
    gTrStripped0.createEffect
      (.layered (.objects #[strippedTok.id]) (.types .set #[.enchantment] #[] #[]) .untilEndOfTurn)
      (cause := some testCause)
  let gTrStrippedMana := gTrStripped1.addMana p0 (.colored .green) 1 (source := some strippedTok.id)
  let trSnapAfterStrip := gTrStripped1.snapshot (gTrStripped1.object! strippedTok.id)
  let gTrTwoActs :=
    (gTrStripped1.record
      (GameEvent.abilityActivated gTrStripped1.turnNumber ⟨gTrStripped1.nextObjectId + 10⟩ trSnapBeforeStrip p0 .mana)).record
      (GameEvent.abilityActivated gTrStripped1.turnNumber ⟨gTrStripped1.nextObjectId + 11⟩ trSnapAfterStrip p0 .mana)
  let item4bOk :=
    mustHold "4b_manaAbSourceSubtypeSpend"
      (gGobFilt0.manaAbilityIndexFor gobFiltObj (.colored .blue) (plainOnly := false) == some 0 &&
       gGobFilt0.manaAbilityIndexFor rockFiltObj (.colored .blue) (plainOnly := false) == none &&
       (gGobFilt0.activateManaAbility p0 rockFiltObj.id 0 #[.colored .blue, .colored .blue]).toOption.isNone &&
       (gGobFiltPaid.player p0).manaPool.blue == 2 &&
       (gGobFiltPaid.player p0).manaPool.restrictedEntries.isEmpty) &&
    mustHold "4b_poolNotSpellsFromHandAndColorlessOrder"
      (poolAfterExileGob.restrictedEntries == #[(.colored .blue, .notSpellsFromHand)] &&
       poolAfterGeneric.restrictedEntries == #[(.colored .red, .notSpellsFromHand)]) &&
    mustHold "4b_restrictedTreasureAndLiveNonTreasure"
      ((gTrRestrTapped.player p0).manaPool.units.all (·.fromTreasure) &&
       !(gTrRestrTapped.player p0).manaPool.units.isEmpty &&
       (gTrStrippedMana.player p0).manaPool.units.all (!·.fromTreasure) &&
       !GameEvent.isTreasureSourceInLog gTrTwoActs.events strippedTok.id)
  mustHold "4b.manaAbSpendPoolOrderAndTreasure" item4bOk &&
  mustHold "4.replay" (replayOk #[gGobFiltPaid]) &&
  mustHold "4.replay" (replayOk #[gTrRestrTapped]) &&
  mustHold "4.replay" (replayOk #[gTrStrippedMana]) &&
  mustHold "4.replay" (replayOk #[gTrTwoActs])

#guard
  let p1 : PlayerId := ⟨1⟩
  -- 4c(i). `applyAddMana` `.chosenX` & `lastKnownToughness` forwarding:
  let xManaShrineDef : CardDef := {
    name := "P47i4 XGenerator"
    types := #[.artifact]
    activatedAbilities := #[{
      cost := CostSpec.ofItems #[.mana { symbols := #[.x] }]
      effect := {
        targets := .player
        body := Instruction.addMana { spec := .sequence #[(.colored .red, .chosenX)] }
      }
    }]
  }
  let gXMana0 := (addPermanent g3 xManaShrineDef p0 p0).addMana p0 .colorless 3
  let xGenId := (gXMana0.permanentsOf p0)[0]!.id
  let gXManaAct :=
    mustApply (mustApply (mustApply (mustApply gXMana0 p0 (.activate xGenId 0)) p0 (.chooseX 3)) p0 (.target (.player p0))) p0 .pay
  let gXManaRes := mustApply (mustApply (mustApply gXManaAct p0 .pass) p1 .pass) p2 .pass
  let toughDiesDef : CardDef := {
    creature "P47i4 WallSap" ManaCost.empty #[.plant] 1 4 with
    triggeredAbilities := #[
      TriggeredAbility.mkTrigger .thisDies { body := Instruction.addMana { spec := .sequence #[(.colored .green, .objectStat .toughness .this)] } }
    ]
  }
  let gTough0 := addPermanent g3 toughDiesDef p0 p0
  let wallId := (gTough0.permanentsOf p0)[0]!.id
  let gToughDestroyed := (gTough0.destroyPermanent (gTough0.object! wallId) (cause := some testCause)).receivePriority p0
  let gToughRes := mustApply (mustApply (mustApply gToughDestroyed p0 .pass) p1 .pass) p2 .pass
  -- 4c(ii). Layer 3 `TextChange` `PlayerOp.addMana` / unified mana restriction (`ManaSpendRestriction.dwarfEquipmentSagaSpell`)
  --         & unified per-subtype colorless mana parity:
  let countElfRitualDef : CardDef := {
    name := "P47i4 ElfRite"
    manaCost := ManaCost.zero
    types := #[.sorcery]
    spellAbility := some { effect := { body := Instruction.addMana { spec := .sequence #[(.colored .green, .count (.inZones .battlefield (.all #[.hasSubtype (.literal .elf), .controlledBy .you])))] } } }
  }
  let dwarfForgeDef : CardDef := {
    name := "P47i4 DwarfForge"
    types := #[.land]
    activatedAbilities := #[ActivatedAbility.manaAbility (.sequence #[(.colored .red, .const 1)]) (restriction := some .dwarfEquipmentSagaSpell)]
  }
  let elfTowerDef : CardDef := {
    name := "P47i4 ElfTower"
    types := #[.land]
    activatedAbilities := #[ActivatedAbility.manaAbility
      (.sequence #[(.colorless, .count (.inZones .battlefield (.all #[.hasSubtype (.literal .elf), .controlledBy .you])))])]
  }
  let gL3Base0 :=
    insertObject
      (addPermanent
        (addPermanent
          (addPermanent (addPermanent g3 bear p0 p0) bear p0 p0)
          dwarfForgeDef p0 p0)
        elfTowerDef p0 p0)
      countElfRitualDef p0 (.hand p0)
  let forgeId := (gL3Base0.permanentsOf p0).find? (·.name == dwarfForgeDef.name) |>.get!.id
  let towerId := (gL3Base0.permanentsOf p0).find? (·.name == elfTowerDef.name) |>.get!.id
  let riteHandId := (gL3Base0.player p0).hand.back!
  let gL3Text :=
    ((gL3Base0.createEffect
        (.layered (.objects #[forgeId]) (.text (.replaceCreatureType .dwarf .bear)) .untilEndOfTurn)
        (cause := some testCause)).createEffect
      (.layered (.objects #[towerId]) (.text (.replaceCreatureType .elf .bear)) .untilEndOfTurn)
      (cause := some testCause))
  let gForgeTapped : Game :=
    match gL3Text.activateManaAbility p0 forgeId 0 #[.colored .red] with
    | .ok g => g
    | .error e => panic! e
  let gTowerTapped : Game :=
    match gL3Text.activateManaAbility p0 towerId 0 #[.colorless, .colorless] with
    | .ok g => g
    | .error e => panic! e
  let gRiteCast := mustApply gL3Text p0 (.cast riteHandId)
  let riteStackId := gRiteCast.stack.back!.objectId
  let gRiteText :=
    gRiteCast.createEffect
      (.layered (.objects #[riteStackId]) (.text (.replaceCreatureType .elf .bear)) .indefinite)
      (cause := some testCause)
  let gRiteRes := mustApply (mustApply (mustApply gRiteText p0 .pass) p1 .pass) p2 .pass
  let item4cOk :=
    mustHold "4c_chosenXAndLkiToughness"
      ((gXManaRes.player p0).manaPool.red == 3 &&
       (gToughRes.player p0).manaPool.green == 4) &&
    mustHold "4c_layer3AddManaRestrictedAndColorlessPerSub"
      ((gForgeTapped.player p0).manaPool.restrictedEntries == #[(.colored .red, .subtypeEquipmentSagaSpell .bear)] &&
       ((gForgeTapped.player p0).manaPool.canPay (ManaCost.ofGeneric 1) (spend := { spell := true, subtypes := #[.bear] })) &&
       !((gForgeTapped.player p0).manaPool.canPay (ManaCost.ofGeneric 1) (spend := { spell := true, subtypes := #[.dwarf] })) &&
       (gTowerTapped.player p0).manaPool.colorless == 2 &&
       (gRiteRes.player p0).manaPool.green == 2 &&
       elfTowerDef.manaAbilities == #[.colorless])
  mustHold "4c.addManaChosenXToughnessAndLayer3" item4cOk &&
  mustHold "4.replay" (replayOk #[gXManaRes]) &&
  mustHold "4.replay" (replayOk #[gToughRes]) &&
  mustHold "4.replay" (replayOk #[gForgeTapped]) &&
  mustHold "4.replay" (replayOk #[gTowerTapped]) &&
  mustHold "4.replay" (replayOk #[gRiteRes])

end Part13G4

end Phase47Item4EventAlignment

end Mtg.Engine.EventTests
