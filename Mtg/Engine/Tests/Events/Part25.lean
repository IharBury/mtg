import Mtg.Engine.Agent
import Mtg.Engine.Catalog.Hobbit
import Mtg.Engine.Catalog.RealityFracture
import Mtg.Engine.Tests.Builders
import Mtg.Engine.Tests.Events.Common

-- Merged from Part25.lean
namespace Mtg.Engine.EventTests.Shard1
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Game
open Mtg.Engine.Tests

/-! ### Phase 59 Item 1: `drainProbePausedStep` rollback & `advanceLiveQueueStep` / `.seq a b`
`alreadyOrderedCycle` tail preservation and termination, `isDrainableProbeLeaf` priority-granting
classifiers, `stepCanReverseProposal` `gCur` pop & mana-ability / `.resume*TriggerModesAfterLeave`
reversal parity, `finishActivateManaAbilityPostSac` post-prompt probing & `resumeAfterBecomeCast`
empty-frame cleanup, paused `.crew`/`.costPicks`/`.zemoBoastExile` `needsSacrificeOther` & idle
`followedByFinishChoice` reversal priority, `.restorePending` `sbaPaused` explicit-priority /
`flushUnlessPaysWait` probe parity & `finishScry` behind `.logExpiredPlayFromExile`, and combat
direct-`receivePriority` / `dealAssignedCombatDamage` / `announceCombatDamage` `outerCont?` &
`Actions.Game.apply` `currentInterpWait?` -/
section Phase59Item1EventAlignment

namespace Part25G1

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def g3 := miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })

private def leyADef : CardDef := { name := "P59i1 LeyA", types := #[.enchantment] }

private def leyBDef : CardDef := { name := "P59i1 LeyB", types := #[.enchantment] }

private def gRep0 := addPermanent (addPermanent g3 leyADef p0 p0) leyBDef p0 p0

private def qLeyA := (gRep0.permanentsOf p0).find? (·.name == leyADef.name) |>.get!.id

private def qLeyB := (gRep0.permanentsOf p0).find? (·.name == leyBDef.name) |>.get!.id

private def dRidA : ReplacementId := { kind := .addNoncombatDamage, object := some qLeyA }

private def dRidB : ReplacementId := { kind := .multiplyDamage, object := some qLeyB }

private def gRep :=
  (gRep0.createEffect
    (.replacement {
      id := dRidA, source := some qLeyA, controller := some p0, affectedPlayer := p0,
      kind := .addNoncombatDamage none 1 }) (cause := some testCause)).createEffect
    (.replacement {
      id := dRidB, source := some qLeyB, controller := some p0, affectedPlayer := p0,
      kind := .multiplyDamage none 2 }) (cause := some testCause)

-- 1a. Pre-ordered `replacementOrder` drains `.work dmgStep` cleanly without spinning,
--     executing trailing drivers in exact LIFO stack order (`p1` before `p2`).
private def dmgStep : WorkStep := .dealDamageToPlayer p0 1 none false (some testCause) false

-- 1h. Idle proposal reversal by a non-active caster (`p1`) with `.driver .finishResolution`
--     underneath `.proposalScope` preserves priority for the non-active caster (`p1`).
private def nonActiveSpell : CardDef := {
  name := "P59i1 NonActiveInstant"
  manaCost := { symbols := #[.colored .blue] }
  types := #[.instant]
  spellAbility := some { effect := Effect.gainLife 1 }
}

private def gNonAct0 :=
  insertObject (g3.change (.priority p1)) nonActiveSpell p1 (.hand p1)

private def naHandId := (gNonAct0.player p1).hand.back!

#guard
  let gCyclePrio :=
    (gRep.change (.replacementOrder #[dRidA, dRidB])).pushTasks #[
      .work dmgStep,
      .driver (.receivePriority p2)
    ]
  let gCyclePrioRun := gCyclePrio.runUntilIdleOrPrompt 0
  let gCycleImplicit :=
    (gRep.change (.replacementOrder #[dRidA, dRidB])).pushTasks #[
      .work dmgStep,
      .driver .finishResolution
    ]
  let gCycleImplicitRun := gCycleImplicit.runUntilIdleOrPrompt 0
  let gCycleTailOuter :=
    (gRep.change (.replacementOrder #[dRidA, dRidB])).pushTasks #[
      .work dmgStep,
      .driver (.receivePriority p1),
      .driver (.receivePriority p2)
    ]
  let gCycleTailStep1 := gCycleTailOuter.runUntilIdleOrPrompt 1
  let gCycleTailDone := gCycleTailStep1.runUntilIdleOrPrompt 0
  let cycleTailOk :=
    gCyclePrio.hasControlOwner &&
    gCyclePrio.queuedPriorityRecipient? == some p2 &&
    gCyclePrioRun.pending == .none &&
    gCyclePrioRun.tasks.isEmpty &&
    gCyclePrioRun.priority == p2 &&
    gCycleImplicit.hasDriver &&
    !gCycleImplicit.hasControlOwner &&
    gCycleImplicit.queuedPriorityRecipient? == none &&
    gCycleImplicitRun.pending == .none &&
    gCycleImplicitRun.tasks.isEmpty &&
    gCycleTailStep1.priority == p1 &&
    gCycleTailStep1.queuedPriorityRecipient? == some p2 &&
    gCycleTailDone.pending == .none &&
    gCycleTailDone.tasks.isEmpty &&
    gCycleTailDone.priority == p2
  mustHold "1a_cycleTail" cycleTailOk &&
  mustHold "1.replay" (replayOk #[gCyclePrioRun]) &&
  mustHold "1.replay" (replayOk #[gCycleImplicitRun]) &&
  mustHold "1.replay" (replayOk #[gCycleTailDone])

#guard
  -- 1b. Replacement pauses do NOT leak into `replacementOrder`, and a `.work` step that pauses
  --     on `.chooseReplacement` ahead of `.driver (.receivePriority p2)` preserves `p2` until answered.
  let gDrainPauseAheadOfOuter :=
    gRep.pushTasks #[.work dmgStep, .driver (.receivePriority p2)]
  let gDrainPauseRun := gDrainPauseAheadOfOuter.runUntilIdleOrPrompt 0
  let gDrainPauseDone := mustApply gDrainPauseRun p0 (.chooseReplacement dRidA)
  let gDrainableQueuesPrio :=
    (gRep.change (.pending (.chooseReplacement p0 #[dRidA, dRidB]))).pushTasks #[
      .work dmgStep,
      .driver (.receivePriority p2)
    ]
  let gDrainableQueuesDone := mustApply gDrainableQueuesPrio p0 (.chooseReplacement dRidA)
  let gNonDrainablePaused :=
    (gRep.change (.pending (.chooseReplacement p0 #[dRidA, dRidB]))).pushTasks #[
      .driver (.receivePriority p1),
      .driver (.receivePriority p2)
    ]
  let gNonDrainableDrained := gNonDrainablePaused.drainPendingContinuations
  let drainableProbeOk :=
    gDrainPauseAheadOfOuter.hasControlOwner &&
    gDrainPauseAheadOfOuter.queuedPriorityRecipient? == some p2 &&
    (match gDrainPauseRun.pending with | .chooseReplacement q _ => q == p0 | _ => false) &&
    gDrainPauseRun.queuedPriorityRecipient? == some p2 &&
    gDrainPauseDone.pending == .none &&
    gDrainPauseDone.priority == p2 &&
    gDrainableQueuesPrio.queuedPriorityRecipient? == some p2 &&
    gDrainableQueuesDone.pending == .none &&
    gDrainableQueuesDone.priority == p2 &&
    (match gNonDrainableDrained.pending with | .chooseReplacement q _ => q == p0 | _ => false) &&
    gNonDrainableDrained.replacementOrder.isEmpty
  -- 1c. `resumeAfterBecomeCast` respects `g.afterRandom == .none` and pops empty `{}` carrier frames.
  let gEmptyCarrier :=
    g3.changes #[.pushContinuationFrame {}, .pushContinuationFrame {}]
  let gAfterResumeEmpty := gEmptyCarrier.resumeAfterBecomeCast
  let gAfterRandCarrier :=
    g3.changes #[
      .pushContinuationFrame { afterRandom := .gainLife p0 1 },
      .pushTask (.work (.logMessage "should-stay-while-afterRandom"))
    ]
  let gAfterResumeRand := gAfterRandCarrier.resumeAfterBecomeCast
  let resumeAfterBecomeCastOk :=
    gAfterResumeEmpty.continuations.isEmpty &&
    gAfterResumeRand.tasks == #[.work (.logMessage "should-stay-while-afterRandom")] &&
    !gAfterResumeRand.log.contains "should-stay-while-afterRandom"
  mustHold "1b_drainableProbe" drainableProbeOk &&
  mustHold "1.replay" (replayOk #[gDrainPauseDone]) &&
  mustHold "1.replay" (replayOk #[gDrainableQueuesDone]) &&
  mustHold "1.replay" (replayOk #[gNonDrainableDrained]) &&
  mustHold "1c_resumeAfterBecomeCast" resumeAfterBecomeCastOk &&
  mustHold "1.replay" (replayOk #[gAfterResumeEmpty]) &&
  mustHold "1.replay" (replayOk #[gAfterResumeRand])

#guard
  -- 1d. `finishScry` drains leading pure-log + `.finishPostCast` work steps before `.interp` in LIFO order.
  let gScry0 := insertObject (insertObject g3 bear p0 (.library p0)) bear p0 (.library p0)
  let topLibId := (gScry0.player p0).library.back!
  let interpWaitLife : InterpState :=
    { ctx := { controller := p0 }
      queue := #[Instruction.gainLifeFixed 5 .you]
      stack := #[] }
  let gScryPaused :=
    (gScry0.change (.pending (.scry p0 1 1))).pushTasks #[
      .work (.finishPostStep (.logCreatedTokensSummary p0 0)),
      .work (.finishPostCast p0 false),
      .interp interpWaitLife
    ]
  let gScryDone := mustApply gScryPaused p0 (.scry #[topLibId] #[])
  let finishScryLogPrefixOk :=
    gScryDone.pending == .none &&
    (gScryDone.player p0).life == (gScry0.player p0).life + 5 &&
    gScryDone.tasks.isEmpty &&
    gScryDone.topInterp?.isNone
  -- 1e. `Actions.Game.apply` drains suspended `.interp` frames on the trampoline when idle.
  let gActWait :=
    (g3.change (.pending (.resolutionChoice p0 (.chooseBool "may pay 2 life (accept or decline)"
      (cost? := some (CostSpec.ofItems #[.payLife (.const 2)])) (defaultAns := .decline))))).pushTask (.interp interpWaitLife)
  let gActWaitDone := mustApply gActWait p0 .decline
  let actionsInterpWaitOk :=
    gActWaitDone.pending == .none &&
    gActWaitDone.topInterp?.isNone &&
    (gActWaitDone.player p0).life == (g3.player p0).life + 5
  -- 1f. `.restorePending .none` followed by an `.unlessPays` `.interp` frame with `⟨999⟩` bound
  --     ahead of an outer `.work` opens the scry prompt cleanly, and `ensureControlOwner` while
  --     `sbaPaused` with `.driver (.receivePriority p2)` present does NOT duplicate `.receivePriority p1`!
  let unlessWait : InterpState :=
    { ctx := { controller := p0 }
      queue := #[]
      stack := #[.unlessPays p0 (Instruction.scry (.const 1) .you)] }
  let gFlushProbe :=
    gScry0.changes #[
      .pushContinuationFrame { stepEnv := #[(⟨999⟩, { succeeded := false })] },
      .pushTask (.work (.logMessage "after-restore")),
      .pushTask (.interp unlessWait),
      .pushTask (.work (.restorePending .none))
    ]
  let gFlushRuntime := gFlushProbe.drainPendingContinuations
  let gRestorePrioDedup :=
    ((gRep.changes #[
      .pending (.chooseReplacement p0 #[dRidA, dRidB]),
      .pushTask (.driver (.receivePriority p2))
    ]).ensureControlOwner p1).runUntilIdleOrPrompt 0
  let gRestorePrioDone := mustApply gRestorePrioDedup p0 (.chooseReplacement dRidA)
  let restoreFlushParityOk :=
    (match gFlushRuntime.pending with | .scry q 1 _ => q == p0 | _ => false) &&
    !gFlushRuntime.log.contains "after-restore" &&
    gRestorePrioDedup.tasks == #[.driver (.receivePriority p2)] &&
    gRestorePrioDedup.queuedPriorityRecipient? == some p2 &&
    gRestorePrioDone.pending == .none &&
    gRestorePrioDone.priority == p2
  mustHold "1d_finishScryLogPrefix" finishScryLogPrefixOk &&
  mustHold "1.replay" (replayOk #[gScryDone]) &&
  mustHold "1e_actionsInterpWait" actionsInterpWaitOk &&
  mustHold "1.replay" (replayOk #[gActWaitDone]) &&
  mustHold "1f_restoreFlushParity" restoreFlushParityOk &&
  mustHold "1.replay" (replayOk #[gFlushRuntime]) &&
  mustHold "1.replay" (replayOk #[gRestorePrioDone])

#guard
  -- 1g. Combat `declareAttackers` drains queued tasks via `finishAndGrantPriority`, and
  --     `dealAssignedCombatDamage` pausing on `.chooseReplacement` does not duplicate
  --     `.driver (.receivePriority ..)` when a control owner (`p2`) is already queued!
  let gAtkStep :=
    (g3.record (GameEvent.stepBegan g3.turnNumber .declareAttackers p0)).changes #[
      .pending .declareAttackers,
      .pushTask (.work (.logMessage "combat-queued-log"))
    ]
  let gAtkDone := mustApply gAtkStep p0 (.declareAttackers #[])
  let gCbt0 := addPermanent (addPermanent gRep0 bear p0 p0) hero p1 p1
  let cbtBearId := (gCbt0.permanentsOf p0).find? (·.name == bear.name) |>.get!.id
  let cbtBlkId := (gCbt0.permanentsOf p1).find? (·.name == hero.name) |>.get!.id
  let cbtRidB : ReplacementId := { kind := .multiplyDamage, object := some qLeyB }
  let gCbt1 :=
    ((((gCbt0.recordPutCounters cbtBlkId .shield 1 (byPlayer := some p1) (cause := some testCause)).createEffect
      (.replacement {
        id := cbtRidB, source := some qLeyB, controller := some p0, affectedPlayer := p1,
        kind := .multiplyDamage none 2 }) (cause := some testCause)).record
      (GameEvent.stepBegan gCbt0.turnNumber .combatDamage p0)).record
      (GameEvent.becameAttacking gCbt0.turnNumber (gCbt0.snapshot (gCbt0.object! cbtBearId))
        (.player p1) (.turnBased .declareAttackers))).record
      (GameEvent.combatDamageAssigned gCbt0.turnNumber true
        #[{ source := cbtBearId, toCreatures := #[(cbtBlkId, 2)], toPlayer := 0 }])
  let gCbtAssigned :=
    (gCbt1.pushTask (.driver (.receivePriority p2))).dealAssignedCombatDamage 0
  let cbtPrioDrivers :=
    gCbtAssigned.tasks.filter fun
      | .driver (.receivePriority ..) => true
      | _ => false
  let combatDrainOk :=
    gAtkDone.pending == .none &&
    gAtkDone.tasks.isEmpty &&
    gAtkDone.log.contains "combat-queued-log" &&
    (match gCbtAssigned.pending with | .chooseReplacement .. => true | _ => false) &&
    gCbtAssigned.queuedPriorityRecipient? == some p2 &&
    cbtPrioDrivers == #[.driver (.receivePriority p2)]
  let gNonActProp :=
    mustApply (gNonAct0.pushTask (.driver .finishResolution)) p1 (.cast naHandId)
  let gNonActRev :=
    gNonActProp.reverseProposedSpell (resumeContinuation := true)
  let nonActiveRevPrioOk :=
    gNonActRev.proposedSpell.isNone &&
    !gNonActRev.hasProposalScope &&
    gNonActRev.pending == .none &&
    gNonActRev.priority == p1
  mustHold "1g_combatDrain" combatDrainOk &&
  mustHold "1.replay" (replayOk #[gAtkDone]) &&
  mustHold "1.replay" (replayOk #[gCbtAssigned]) &&
  mustHold "1h_nonActiveRevPrio" nonActiveRevPrioOk &&
  mustHold "1.replay" (replayOk #[gNonActRev])

#guard
  -- 1i. Delimited `.proposalScope` reversal via `.resumeProposalCostAfterLeave` and deferred
  --     `.restorePending .none none #[p1] true` drops speculative tasks queued above `.proposalScope`,
  --     AND `finishActivateManaAbilityPostSac` preserves an existing `.driver (.receivePriority p2)`
  --     while inserting `.driver (.receivePriority p1)` beneath `.driver .finishResolution`.
  let gRevSeq0 := mustApply gNonAct0 p1 (.cast naHandId)
  let gRevSeq1 :=
    (gRevSeq0.change (.pending .none)).record (GameEvent.playerLeftGame gRevSeq0.turnNumber p1)
  let gRevSeqTrig :=
    (gRevSeq1.pushTasks #[
      .work (.finishPostStep (.resumeProposalCostAfterLeave p1 (.activateManaAbilities p1))),
      .work (.logMessage "should-drop-on-reversal")
    ]).runUntilIdleOrPrompt 0
  let gRevRestorePop :=
    (gRevSeq1.pushTasks #[
      .work (.restorePending .none none #[p1] true),
      .work (.logMessage "should-not-leak-after-pop")
    ]).runUntilIdleOrPrompt 0
  let leyASnap := gRep.snapshot (gRep.object! qLeyA)
  let kingpinChoice : ResolutionChoice :=
    .chooseBool "may pay 2 life (accept or decline)"
      (cost? := some (CostSpec.ofItems #[.payLife (.const 2)])) (defaultAns := .decline)
  let gPostSacPrompt :=
    (g3.changes #[
      .pending (.resolutionChoice p0 kingpinChoice),
      .pushTask (.driver (.receivePriority p2))
    ]).finishActivateManaAbilityPostSac p0 qLeyA leyADef.name leyASnap #[] false (some 0) none 0 false .none
  let gPostSacImplicit :=
    (g3.changes #[
      .pending (.resolutionChoice p1 kingpinChoice),
      .pushTask (.driver .finishResolution)
    ]).finishActivateManaAbilityPostSac p1 qLeyA leyADef.name leyASnap #[] false (some 0) none 0 false .none
  let revAndPostSacOk :=
    gRevSeqTrig.proposedSpell.isNone &&
    !gRevSeqTrig.hasProposalScope &&
    !gRevSeqTrig.log.contains "should-drop-on-reversal" &&
    gRevRestorePop.proposedSpell.isNone &&
    !gRevRestorePop.hasProposalScope &&
    !gRevRestorePop.log.contains "should-not-leak-after-pop" &&
    gPostSacPrompt.tasks == #[.driver (.receivePriority p2)] &&
    gPostSacPrompt.queuedPriorityRecipient? == some p2 &&
    gPostSacImplicit.tasks == #[.driver (.receivePriority p1), .driver .finishResolution] &&
    gPostSacImplicit.queuedPriorityRecipient? == some p1
  mustHold "1i_revAndPostSac" revAndPostSacOk &&
  mustHold "1.replay" (replayOk #[gRevSeqTrig]) &&
  mustHold "1.replay" (replayOk #[gRevRestorePop]) &&
  mustHold "1.replay" (replayOk #[gPostSacPrompt]) &&
  mustHold "1.replay" (replayOk #[gPostSacImplicit])

end Part25G1

end Phase59Item1EventAlignment

/-! ### Phase 59 Item 2: `emitExpiredPlayFromExileLogs` / `hasQueuedPfeEmitterAfter` `interpWait?`
& `afterRandom`, `isPlayFromExileDeferBoundaryLeaf` & `.checkSBA`, `hasPlayFromExileLoggedInSlice`
singleton-match `ambigEvents` retention, `expireEffectById`/`expireMatching` deferral,
`execCounterOpStep` `.moveAll`/`.moveOne` pause preservation, `markDamageOn` unpreventable-shield
departure & simultaneous damage deferral, non-untap-step `untapPermanentsLoop` / `.setTapped` &
cost `recordRemoveCounters` pauses, and remaining multi-object move loops -/
section Phase59Item2EventAlignment

namespace Part25G2

private def p0 : PlayerId := ⟨0⟩

private def g0 := emptyHand miniAfterDraw p0

#guard
  -- 2a. `pendingPfeCheck` retains an expired card across `interpWait?` / `.chooseReplacement` pause
  --     while another permission remains, without emitting premature logs or touching outer continuations:
  let nonBatchWait : InterpState :=
    { ctx := { controller := p0 }, queue := #[Instruction.gainLifeFixed 1 .you], stack := #[] }
  let gEx0 := insertObject (insertObject g0 bear p0 .exile) bear p0 .exile
  let exBears := gEx0.objects.filter (fun o => o.zone == .exile && o.name == bear.name)
  let exIdA := exBears[0]!.id
  let exIdB := exBears[1]!.id
  let gExPerms :=
    (gEx0.createEffect (.permission (some p0) (.playFromExile exIdA { player := p0 }) .untilEndOfTurn)
      (cause := some testCause)).createEffect
      (.permission (some p0) (.playFromExile exIdB { player := p0 }) .untilEndOfTurn)
      (cause := some testCause)
  let gPfeInterpBase :=
    (gExPerms.createEffect (.permission (some p0) (.playFromExile exIdA { player := p0 }) .untilEndOfTurn)
      (cause := some testCause)).changes #[
      .pushTask (.work (.logMessage "outer-after-interp")),
      .pushTask (.interp nonBatchWait),
      .pending (.chooseReplacement p0 #[])
    ]
  let effIdAFirst := (gPfeInterpBase.activeEffects.find? (fun (_, s) =>
    match s with | .permission _ (.playFromExile oid _) _ => oid == exIdA | _ => false)).get!.1
  let gPfeInterpMid := gPfeInterpBase.expireEffectById effIdAFirst
  let gPfeInterpExp := gPfeInterpMid.flushPendingPfeCheck (keepStillPlayable := true)
  let boundaryLeavesOk :=
    gPfeInterpExp.tasks == #[.work (.logMessage "outer-after-interp"), .interp nonBatchWait] &&
    gPfeInterpExp.pendingPfeCheck.contains exIdA
  -- 2b. `expireEffectById` emits `.playFromExile` expiry log immediately outside a batch,
  --     and `expireMatching` batches multiple expiring effects and logs once at end.
  let effIdA := (gExPerms.activeEffects.find? (fun (_, s) =>
    match s with | .permission _ (.playFromExile oid _) _ => oid == exIdA | _ => false)).get!.1
  let gExpOne := gExPerms.expireEffectById effIdA
  let gExpBoth := gExPerms.expireMatching (fun s =>
    match s with | .permission _ (.playFromExile _ _) _ => true | _ => false)
  let logCount (g : Game) : Nat :=
    (g.log.filter (· == s!"{bear.name} can no longer be played from exile")).size
  let expirePfeOk :=
    logCount gExpOne == 1 &&
    logCount gExpBoth == 2
  -- 2c. Authoritative `pendingPfeCheck` across phasing of `mayCastExiledBySource` (Null Summoner):
  --     two same-named exiled cards `A, B`: Null Summoner starts phased out, both `.playFromExile` expire
  --     (logs 2), Null Summoner phases in then back out without emitting a duplicate 3rd log!
  let g2cBase0 := addPermanent gExPerms Catalog.nullSummoner p0 p0
  let nsId := (g2cBase0.permanentsOf p0).find? (·.name == Catalog.nullSummoner.name) |>.get!.id
  let g2cBase :=
    (g2cBase0.changeObject exIdB (.exiledBy (some nsId))).record
      (GameEvent.phasedOut g2cBase0.turnNumber (g2cBase0.snapshot (g2cBase0.object! nsId)) (cause := testCause))
  let g2c1 :=
    g2cBase.expireMatching (fun s =>
      match s with | .permission _ (.playFromExile _ _) _ => true | _ => false)
  let g2c2 :=
    g2c1.record (GameEvent.phasedIn g2c1.turnNumber (g2c1.snapshot (g2c1.object! nsId)) (cause := testCause))
  let g2cEmit :=
    (g2c2.record (GameEvent.phasedOut g2c2.turnNumber (g2c2.snapshot (g2c2.object! nsId)) (cause := testCause)))
      |>.flushPendingPfeCheck
  let ambigRetentionOk :=
    logCount g2cEmit == 2
  -- 2d. `Damage.markDamageOn` unpreventable damage on a creature with a `.shield` counter
  --     does not panic.
  let gSh0 := addPermanent g0 bear p0 p0
  let shBearId := (gSh0.permanentsOf p0).find? (·.name == bear.name) |>.get!.id
  let gSh1 := gSh0.recordPutCounters shBearId .shield 1 (byPlayer := some p0) (cause := some testCause)
  let gShDmg :=
    gSh1.markDamageOn (gSh1.object! shBearId) 2 s!"{bear.name} takes 2 damage"
      (unpreventable := true) (cause := some testCause)
  let markDamageShieldOk :=
    (gShDmg.object! shBearId).status.damage == 2 &&
    (gShDmg.object! shBearId).status.shield == 0
  mustHold "2a_boundaryLeaves" boundaryLeavesOk &&
  mustHold "2.replay" (replayOk #[gPfeInterpExp]) &&
  mustHold "2b_expirePfe" expirePfeOk &&
  mustHold "2.replay" (replayOk #[gExpOne]) &&
  mustHold "2.replay" (replayOk #[gExpBoth]) &&
  mustHold "2c_ambigRetention" ambigRetentionOk &&
  mustHold "2.replay" (replayOk #[g2cEmit]) &&
  mustHold "2d_markDamageShield" markDamageShieldOk &&
  mustHold "2.replay" (replayOk #[gShDmg])

#guard
  let p1 : PlayerId := ⟨1⟩
  -- 2e. `Interpreter.execCounterOpStep` `.moveAll` preserves ALL removed counters across
  --     an actual CR 616.1 replacement pause via `InterpCont.afterMoveCountersPut`!
  let gMovC0 := addPermanent (addPermanent g0 bear p0 p0) hero p0 p0
  let srcCId := (gMovC0.permanentsOf p0).find? (·.name == bear.name) |>.get!.id
  let dstCId := (gMovC0.permanentsOf p0).find? (·.name == hero.name) |>.get!.id
  let cRepA : ReplacementId := { kind := .extraCounterOnPermanents, object := some srcCId }
  let cRepB : ReplacementId := { kind := .multiplyCountersPut, object := some dstCId }
  let gMovC1 :=
    (gMovC0.recordPutCounters srcCId .plusOnePlusOne 2 (byPlayer := some p0) (cause := some testCause)).recordPutCounters
      srcCId .flying 1 (byPlayer := some p0) (cause := some testCause)
  let gMovCRep :=
    (gMovC1.createEffect
      (.replacement {
        id := cRepA, source := some srcCId, controller := some p0, affectedPlayer := p0,
        kind := .modifyCountersPut (some dstCId) (some .plusOnePlusOne) 1 1 }) (cause := some testCause)).createEffect
      (.replacement {
        id := cRepB, source := some dstCId, controller := some p0, affectedPlayer := p0,
        kind := .modifyCountersPut (some dstCId) (some .plusOnePlusOne) 0 2 }) (cause := some testCause)
  let gMovCPaused :=
    gMovCRep.applyUnified p0
      { targets := TargetSpec.append TargetSpec.creature TargetSpec.creature
        body := .permanent (.modifyCounters (.moveAll (.target 0)) (.target 1)) }
      #[.permanent srcCId, .permanent dstCId]
  let gMovCDone :=
    match gMovCPaused.pending with
    | .chooseReplacement q choices =>
      let gStep1 := mustApply gMovCPaused q (.chooseReplacement choices[0]!)
      gStep1.drainPendingContinuations
    | _ => gMovCPaused
  let moveCountersOk :=
    (match gMovCPaused.pending with | .chooseReplacement .. => true | _ => false) &&
    gMovCDone.pending == .none &&
    (gMovCDone.object! srcCId).status.plusOnePlusOne == 0 &&
    (gMovCDone.object! srcCId).status.counterCount .flying == 0 &&
    (gMovCDone.object! dstCId).status.plusOnePlusOne > 2 &&
    (gMovCDone.object! dstCId).status.counterCount .flying == 1
  -- 2f. Non-untap-step simultaneous untaps (`Pumps.untapPermanentsLoop` & `Interpreter` `.setTapped false`)
  --     handle stun counters & defer `.playFromExile` logs across the batch.
  let gUnt0 := addPermanent (addPermanent g0 bear p0 p0) hero p0 p0
  let u1 := (gUnt0.permanentsOf p0).find? (·.name == bear.name) |>.get!.id
  let u2 := (gUnt0.permanentsOf p0).find? (·.name == hero.name) |>.get!.id
  let gUnt1 :=
    (((gUnt0.record (GameEvent.tapped gUnt0.turnNumber (gUnt0.snapshot (gUnt0.object! u1)) true (cause := testCause))).record
      (GameEvent.tapped gUnt0.turnNumber (gUnt0.snapshot (gUnt0.object! u2)) true (cause := testCause))).recordPutCounters
        u1 .stun 1 (byPlayer := some p0) (cause := some testCause))
  let gUntDone := gUnt1.untapPermanentsLoop #[u1, u2] (cause := some testCause) (logged := true)
  let gUntInterp :=
    gUnt1.applyUnified p0
      { body := .permanent (.setTapped (.inZones .battlefield (.hasType .creature)) false) } #[]
  let untapLoopOk :=
    (gUntDone.object! u1).status.tapped &&
    (gUntDone.object! u1).status.stun == 0 &&
    !(gUntDone.object! u2).status.tapped &&
    (gUntInterp.object! u1).status.tapped &&
    (gUntInterp.object! u1).status.stun == 0 &&
    !(gUntInterp.object! u2).status.tapped
  -- 2g. `theEaglesAreComing` kicked bounce+delayed trigger,
  --     `Choices.exileCardsLoop` & `ResolutionEffects.millOpponentsOnly` execute cleanly.
  let gEagles :=
    gUnt0.applyEffect p0 theEaglesAreComing.spellEffect.get! #[.permanent u1, .permanent u2] (kicked := true)
  let gMillOpps :=
    (insertObject g0 bear p1 (.library p1)).millOpponentsOnly #[p1] 1 (some testCause)
  let gExLoop := gUnt0.exileCardsLoop #[u1, u2] (cause := some testCause)
  let multiLoopsOk :=
    gEagles.delayedTriggers.any (fun dt =>
      dt.kind == .atNextStep .upkeep { body := Instruction.createTokensFixed .birdSoldier 2 }) &&
    (gEagles.player p0).hand.size == 2 &&
    (gMillOpps.player p1).graveyard.size == 1 &&
    (gExLoop.objects.filter (fun o => o.zone == .exile)).size == 2
  mustHold "2e_moveCounters" moveCountersOk &&
  mustHold "2.replay" (replayOk #[gMovCDone]) &&
  mustHold "2f_untapLoop" untapLoopOk &&
  mustHold "2.replay" (replayOk #[gUntDone]) &&
  mustHold "2.replay" (replayOk #[gUntInterp]) &&
  mustHold "2g_multiLoops" multiLoopsOk &&
  mustHold "2.replay" (replayOk #[gEagles]) &&
  mustHold "2.replay" (replayOk #[gMillOpps]) &&
  mustHold "2.replay" (replayOk #[gExLoop])

end Part25G2

end Phase59Item2EventAlignment

/-! ### Phase 59 Item 3: Layer 4–6 self-static `retainsBase` / `ownUncondDelta` /
`splitGrantedDeltas`, CR 305.7 static `hasActiveBasicLandSetEffect`, peer attached-host
`hasKwDepAttStatic`, non-battlefield Layer 6, expanded `Exalted`/`Decayed`/`Myriad`/`Undying`
& cumulative `.exalted` counters, Layer-6 Improvise, Layer-4 `.addAllCreatureTypes` & removals,
`HistGlobalState`/`mkHistoricalGameAt`/`mkHistoricalGameForObjAt` & `wasPreparedAtDeparture?`,
non-self `.lifeCantChange` expiry, temporary `PlayerRule.hexproof`, deduplicated protection
`ReplacementId`s, `.fromStep`/`.hexproof` source-bound & `playerProtectionRuleMatches` `you`,
face-down non-battlefield/non-stack unmasked `copiableValues`, Layer-6 spell cost mods &
single-pass Layer-3 `TextChange`, and cross-controller / nested `.nthResolutionThisTurn` -/
section Phase59Item3EventAlignment

namespace Part25G3

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def g0 := emptyHand miniAfterDraw p0

private def plainInstant : CardDef := {
  name := "P59i3 PlainInst"
  manaCost := ManaCost.ofGeneric 2
  types := #[.instant]
  spellAbility := some { effect := Effect.gainLife 1 }
}

private def legRedBearDef : CardDef := {
  creature "P59i3 LegRedBear" { symbols := #[.colored .red] } #[.bear] 2 2 with
  supertypes := #[.legendary]
}

private def gAllTypes0 := addPermanent g0 legRedBearDef p0 p0

private def atBearId := (gAllTypes0.permanentsOf p0).find? (·.name == legRedBearDef.name) |>.get!.id

#guard
  -- 3a. Self-static on a permanent entering AFTER Humility/Dress Down (`.abilities {} .all`)
  --     is suppressed (`retainsBase` respected in `evalStaticsFast` & `evalLayer6Aux`);
  --     earlier `.loseIndestructible` vs later printed self-static `.indestructible` respects timestamp;
  --     and `splitGrantedDeltas` does NOT keep a granted keyword-dependent static alive after `rem == .all`!
  let selfIndestDef : CardDef := {
    creature "P59i3 SelfIndest" ManaCost.zero #[.bear] 2 2 with
    staticAbilities := #[
      .continuous none { zones := .battlefield, pred := .sameAs .this } (.grantKeywords #[Keyword.indestructible])
    ]
  }
  let gDressDown0 :=
    g0.createEffect (.layered (.creaturesControlledBy p0) (.abilities {} .all) .untilEndOfTurn) (cause := some testCause)
  let gDressDown1 := addPermanent gDressDown0 selfIndestDef p0 p0
  let ddId := (gDressDown1.permanentsOf p0).find? (·.name == selfIndestDef.name) |>.get!.id
  let gTsSelf0 :=
    g0.createEffect (.layered (.creaturesControlledBy p0) (.abilities {} .loseIndestructible) .untilEndOfTurn)
      (cause := some testCause)
  let gTsSelf1 := addPermanent gTsSelf0 selfIndestDef p0 p0
  let tsSelfId := (gTsSelf1.permanentsOf p0).find? (·.name == selfIndestDef.name) |>.get!.id
  let gSplit0 := addPermanent g0 bear p0 p0
  let spId := (gSplit0.permanentsOf p0).find? (·.name == bear.name) |>.get!.id
  let grantedKwDepStatic : StaticAbility :=
    .continuous (some (.exists (.filter .this (.hasKeyword (.simple .flying)))))
      { zones := .battlefield, pred := .sameAs .this } (.grantKeywords #[Keyword.vigilance])
  let gSplit1 :=
    ((gSplit0.createEffect
      (.layered (.objects #[spId]) (.abilities { staticAbilities := #[grantedKwDepStatic] } .none) .untilEndOfTurn)
      (cause := some testCause)).createEffect
      (.layered (.objects #[spId]) (.abilities {} .all) .untilEndOfTurn) (cause := some testCause)).createEffect
      (.layered (.objects #[spId]) (.abilities { keywords := #[Keyword.flying] } .none) .untilEndOfTurn)
      (cause := some testCause)
  let selfStaticRetainsBaseOk :=
    !(gDressDown1.currentKeywords (gDressDown1.object! ddId)).contains Keyword.indestructible &&
    (gTsSelf1.currentKeywords (gTsSelf1.object! tsSelfId)).contains Keyword.indestructible &&
    (gSplit1.currentKeywords (gSplit1.object! spId)).contains Keyword.flying &&
    !(gSplit1.currentKeywords (gSplit1.object! spId)).contains Keyword.vigilance
  mustHold "3a_selfStaticRetainsBase" selfStaticRetainsBaseOk &&
  mustHold "3.replay" (replayOk #[gDressDown1]) &&
  mustHold "3.replay" (replayOk #[gTsSelf1]) &&
  mustHold "3.replay" (replayOk #[gSplit1])

#guard
  -- 3b. CR 305.7 static `.modifyTypes .set #[.island]` on an attached Aura sets
  --     `hasActiveBasicLandSetEffect` and strips the land's printed abilities;
  --     AND peer attached-host keyword-dependent static (`hasKwDepAttStatic`) works across `P != o`!
  let specialLandDef : CardDef := {
    name := "P59i3 SpecialLand"
    types := #[.land]
    keywords := #[Keyword.indestructible]
    activatedAbilities := #[ActivatedAbility.manaAbility (.fixed #[.colored .green])]
  }
  let spreadSeasDef : CardDef := {
    name := "P59i3 SpreadingSeas"
    types := #[.enchantment]
    subtypes := #[.aura]
    staticAbilities := #[
      .continuous none StaticAbility.scopeEnchantedPermanent
        (.modifyTypes { mode := .set, subtypes := #[.island] })
    ]
  }
  let gSeas0 := addPermanent (addPermanent g0 specialLandDef p0 p0) spreadSeasDef p0 p0
  let slId := (gSeas0.permanentsOf p0).find? (·.name == specialLandDef.name) |>.get!.id
  let auraId := (gSeas0.permanentsOf p0).find? (·.name == spreadSeasDef.name) |>.get!.id
  let gSeas1 :=
    gSeas0.record (GameEvent.attached gSeas0.turnNumber (gSeas0.snapshot (gSeas0.object! auraId)) slId (cause := testCause))
  let peerAuraDef : CardDef := {
    name := "P59i3 PeerKwAura"
    types := #[.enchantment]
    subtypes := #[.aura]
    staticAbilities := #[
      .continuous (some (.exists (.filter .attachedHost (.hasKeyword (.simple .flying)))))
        { zones := .battlefield, pred := .all #[.controlledBy .you, .hasType .creature] }
        (.grantKeywords #[Keyword.trample])
    ]
  }
  let gPeer0 := addPermanent (addPermanent (addPermanent g0 bear p0 p0) hero p0 p0) peerAuraDef p0 p0
  let peerHostId := (gPeer0.permanentsOf p0).find? (·.name == bear.name) |>.get!.id
  let peerOtherId := (gPeer0.permanentsOf p0).find? (·.name == hero.name) |>.get!.id
  let peerAuraId := (gPeer0.permanentsOf p0).find? (·.name == peerAuraDef.name) |>.get!.id
  let gPeer1 :=
    (gPeer0.record (GameEvent.attached gPeer0.turnNumber (gPeer0.snapshot (gPeer0.object! peerAuraId)) peerHostId (cause := testCause))).createEffect
      (.layered (.objects #[peerHostId]) (.abilities { keywords := #[Keyword.flying] } .none) .untilEndOfTurn)
      (cause := some testCause)
  let offBfGrantStatic : StaticAbility :=
    .continuous none { zones := .battlefield, pred := .sameAs .this } (.grantKeywords #[Keyword.vigilance])
  let offBfLandDef : CardDef := {
    name := "P59i3 OffBfStripLand"
    types := #[.land]
    staticAbilities := #[
      .continuous none { zones := { zones := #[.hand], owner := .ofPlayer .you }, pred := .hasType .creature }
        (.all #[.loseAllAbilities, .grantStatic #[offBfGrantStatic]])
    ]
  }
  let gOffBf0 :=
    insertObject (addPermanent (addPermanent g0 offBfLandDef p0 p0) spreadSeasDef p0 p0) bear p0 (.hand p0)
  let offLandId := (gOffBf0.permanentsOf p0).find? (·.name == offBfLandDef.name) |>.get!.id
  let offAuraId := (gOffBf0.permanentsOf p0).find? (·.name == spreadSeasDef.name) |>.get!.id
  let offHandId := (gOffBf0.player p0).hand.back!
  let gOffBf1 :=
    gOffBf0.record (GameEvent.attached gOffBf0.turnNumber (gOffBf0.snapshot (gOffBf0.object! offAuraId)) offLandId (cause := testCause))
  let cr3057AndPeerOk :=
    gSeas1.hasActiveBasicLandSetEffect &&
    !(gSeas1.currentKeywords (gSeas1.object! slId)).contains Keyword.indestructible &&
    (gSeas1.subtypes (gSeas1.object! slId)).contains .island &&
    (gPeer1.currentKeywords (gPeer1.object! peerOtherId)).contains Keyword.trample &&
    !gOffBf0.retainsPrintedAbilities (gOffBf0.object! offHandId) &&
    !(gOffBf0.staticAbilities (gOffBf0.object! offHandId)).isEmpty &&
    gOffBf1.retainsPrintedAbilities (gOffBf1.object! offHandId) &&
    (gOffBf1.staticAbilities (gOffBf1.object! offHandId)).isEmpty
  mustHold "3b_cr3057AndPeer" cr3057AndPeerOk &&
  mustHold "3.replay" (replayOk #[gSeas1]) &&
  mustHold "3.replay" (replayOk #[gPeer1]) &&
  mustHold "3.replay" (replayOk #[gOffBf1])

#guard
  -- 3c. Non-battlefield Layer 6 static grants a keyword to a card in hand, and
  --     expanded `Exalted`/`Decayed`/`Myriad`/`Undying` triggers + cumulative `.exalted` counters work!
  let handFlashLord : CardDef := {
    name := "P59i3 HandFlash"
    types := #[.enchantment]
    staticAbilities := #[
      .continuous none { zones := { zones := #[.hand], owner := .ofPlayer .you }, pred := .hasType .creature }
        (.grantKeywords #[Keyword.flash])
    ]
  }
  let gNonBf := insertObject (addPermanent g0 handFlashLord p0 p0) bear p0 (.hand p0)
  let handBear := gNonBf.object! (gNonBf.player p0).hand.back!
  let exaBearDef : CardDef := {
    creature "P59i3 ExaltedBear" ManaCost.zero #[.bear] 2 2 with
    keywords := #[Keyword.exalted, Keyword.undying]
  }
  let gExa0 := addPermanent g0 exaBearDef p0 p0
  let exaId := (gExa0.permanentsOf p0).find? (·.name == exaBearDef.name) |>.get!.id
  let gExa2 := gExa0.recordPutCounters exaId .exalted 2 (byPlayer := some p0) (cause := some testCause)
  let nonBfAndKeywordExpandOk :=
    (gNonBf.currentKeywords handBear).contains Keyword.flash &&
    ((gExa2.currentKeywords (gExa2.object! exaId)).filter (· == Keyword.exalted)).size == 3 &&
    (gExa2.triggeredAbilities (gExa2.object! exaId)).size ≥ 4
  -- 3d. Layer-6 Improvise (`Pumps.spellHasImprovise`) & Layer-4 `.addAllCreatureTypes` +
  --     `removeSubtypes`/`removeSupertypes`/`removeColors`:
  let impGrantDef : CardDef := {
    name := "P59i3 ImpGrant"
    types := #[.enchantment]
    staticAbilities := #[
      .continuous none { zones := .stack, pred := .controlledBy .you }
        (.grantKeywords #[Keyword.improvise])
    ]
  }
  let gImp0 := insertObject (addPermanent g0 impGrantDef p0 p0) plainInstant p0 .stack
  let impStackObj := (gImp0.objects.filter (fun o => o.zone == .stack)).back!
  let gAllTypes1 :=
    gAllTypes0.applyUnified p0
      { targets := TargetSpec.creature
        body := .seq #[
          .installEffect (.applyContinuous .untilEndOfTurn (.target 0) .addAllCreatureTypes),
          .installEffect (.applyContinuous .untilEndOfTurn (.target 0)
            (.modifyTypes { mode := .add, removeSubtypes := #[.goblin], removeSupertypes := #[.legendary] })),
          .installEffect (.applyContinuous .untilEndOfTurn (.target 0)
            (.modifyColors { mode := .add, removeColors := ColorSet.ofList [.red] }))
        ] }
      #[.permanent atBearId]
  let improviseAndAllTypesOk :=
    gImp0.spellHasImprovise (gImp0.baseCard impStackObj) p0 (spellObj? := some impStackObj) &&
    (gAllTypes1.subtypes (gAllTypes1.object! atBearId)).contains .wizard &&
    !(gAllTypes1.subtypes (gAllTypes1.object! atBearId)).contains .goblin &&
    !(gAllTypes1.supertypes (gAllTypes1.object! atBearId)).contains .legendary &&
    !(gAllTypes1.colors (gAllTypes1.object! atBearId)).contains .red &&
    !(gAllTypes1.currentKeywords (gAllTypes1.object! atBearId)).contains Keyword.changeling
  mustHold "3c_nonBfAndKeywordExpand" nonBfAndKeywordExpandOk &&
  mustHold "3.replay" (replayOk #[gNonBf]) &&
  mustHold "3.replay" (replayOk #[gExa2]) &&
  mustHold "3d_improviseAndAllTypes" improviseAndAllTypesOk &&
  mustHold "3.replay" (replayOk #[gImp0]) &&
  mustHold "3.replay" (replayOk #[gAllTypes1])

#guard
  -- 3e. Non-self `.lifeCantChange` expiry on `q'`'s turn, temporary `PlayerRule.hexproof`,
  --     and `Damage.replaceDamage` deduplicated `ReplacementId`s:
  let gLifeRule0 :=
    g0.createEffect (.playerRule p1 .lifeCantChange (.untilNextTurnOf p0)) (cause := some testCause)
  let gLifeRuleExp := gLifeRule0.expireUntilTurnCommandEffects p0
  let gHex0 :=
    g0.applyUnified p0
      { body := .installEffect (.applyRule .untilEndOfTurn (.player (.hexproof .you none))) } #[]
  let redSrcDef : CardDef := creature "P59i3 RedSrc" { symbols := #[.colored .red] } #[.goblin] 2 2
  let gProtDup0 := addPermanent g0 redSrcDef p1 p1
  let redSrcId := (gProtDup0.permanentsOf p1).find? (·.name == redSrcDef.name) |>.get!.id
  let gProtDup :=
    (gProtDup0.createEffect (.playerRule p0 (.protectionFrom (.color (.literal .red)) (some atBearId) (some p0)) .untilEndOfTurn)
      (cause := some testCause)).createEffect
      (.playerRule p0 (.protectionFrom (.color (.literal .red)) (some atBearId) (some p0)) .untilEndOfTurn)
      (cause := some testCause)
  let protDmgRes :=
    gProtDup.replaceDamage 3 (src? := some (gProtDup.object! redSrcId)) (recipientPlayer? := some p0)
  let rulesAndProtOk :=
    gLifeRuleExp.activeEffects.all (fun (_, s) =>
      match s with | .playerRule _ .lifeCantChange _ => false | _ => true) &&
    gHex0.playerHasHexproof p0 &&
    !gHex0.playerHasHexproof p1 &&
    protDmgRes.amount == 0 &&
    protDmgRes.choice?.isNone
  mustHold "3e_rulesAndProt" rulesAndProtOk &&
  mustHold "3.replay" (replayOk #[gLifeRuleExp]) &&
  mustHold "3.replay" (replayOk #[gHex0]) &&
  mustHold "3.replay" (replayOk #[gProtDup])

#guard
  -- 3f. Face-down exiled card has no characteristics per CR 406.3a (not masked as a 2/2 creature;
  --     `!isLand && !isCreature && name == ""`, while `unmaskedCopiableValues == forest`),
  --     whereas battlefield face-down IS masked as a 2/2 creature (CR 708.2a);
  --     AND Layer-6 granted Affinity reduces spell cost + non-idempotent Layer-3 `TextChange` applies once!
  let gFdEx0 := insertObject g0 forest p0 .exile
  let fdExId := (gFdEx0.objects.find? (fun o => o.zone == .exile && o.name == forest.name)).get!.id
  let gFdEx := gFdEx0.record (GameEvent.turnedFaceDown gFdEx0.turnNumber (gFdEx0.snapshot (gFdEx0.object! fdExId)) (cause := testCause))
  let gFdBf0 := addPermanent g0 forest p0 p0
  let fdBfId := (gFdBf0.permanentsOf p0).find? (·.name == forest.name) |>.get!.id
  let gFdBf := gFdBf0.record (GameEvent.turnedFaceDown gFdBf0.turnNumber (gFdBf0.snapshot (gFdBf0.object! fdBfId)) (cause := testCause))
  let affGrantDef : CardDef := {
    name := "P59i3 AffGrant", types := #[.enchantment]
    staticAbilities := #[
      .continuous none { zones := .stack, pred := .hasType .instant }
        (.grantKeywords #[.affinity { zones := .battlefield, pred := .all #[.controlledBy .you, .hasType .artifact] }])
    ]
  }
  let artDef : CardDef := { name := "P59i3 Art1", types := #[.artifact] }
  let gAff0 := insertObject (addPermanent (addPermanent g0 affGrantDef p0 p0) artDef p0 p0) plainInstant p0 (.hand p0)
  let affHandObj := gAff0.object! (gAff0.player p0).hand.back!
  -- Chained non-idempotent Layer 3 TextChange:
  -- Order 1: Goblin -> Elf, then Elf -> Zombie => single-pass turns Goblin -> Zombie (Elf does NOT reduce cost: {2}).
  -- Order 2: Elf -> Zombie, then Goblin -> Elf => single-pass turns Goblin -> Elf (Elf reduces cost to {1};
  --          a buggy double-pass would turn Elf -> Zombie on pass 2 and leave cost at {2}!).
  let gobAffSpell : CardDef := {
    name := "P59i3 GobAff"
    manaCost := ManaCost.ofGeneric 2
    types := #[.instant]
    keywords := #[.affinity { zones := .battlefield, pred := .all #[.controlledBy .you, .hasSubtype (.literal .goblin)] }]
    spellAbility := some { effect := Effect.gainLife 1 }
  }
  let elfPermDef : CardDef := creature "P59i3 ElfPerm" ManaCost.zero #[.elf] 1 1
  let gTc0 := insertObject (addPermanent g0 elfPermDef p0 p0) gobAffSpell p0 (.hand p0)
  let tcHandId := (gTc0.player p0).hand.back!
  let gTc1 :=
    (gTc0.createEffect (.layered (.objects #[tcHandId]) (.text (.replaceCreatureType .goblin .elf)) .untilEndOfTurn)
      (cause := some testCause)).createEffect
      (.layered (.objects #[tcHandId]) (.text (.replaceCreatureType .elf .zombie)) .untilEndOfTurn)
      (cause := some testCause)
  let gTcOrder :=
    (gTc0.createEffect (.layered (.objects #[tcHandId]) (.text (.replaceCreatureType .elf .zombie)) .untilEndOfTurn)
      (cause := some testCause)).createEffect
      (.layered (.objects #[tcHandId]) (.text (.replaceCreatureType .goblin .elf)) .untilEndOfTurn)
      (cause := some testCause)
  let tcOrderObj := gTcOrder.object! tcHandId
  let faceDownAndLayer36Ok :=
    !gFdEx.isLand (gFdEx.object! fdExId) &&
    !gFdEx.isCreature (gFdEx.object! fdExId) &&
    gFdEx.name (gFdEx.object! fdExId) == "" &&
    gFdEx.unmaskedCopiableValues (gFdEx.object! fdExId) == forest &&
    !gFdBf.isLand (gFdBf.object! fdBfId) &&
    gFdBf.isCreature (gFdBf.object! fdBfId) &&
    gAff0.playManaCost { affHandObj with controller := some p0 } (gAff0.baseCard affHandObj) == ManaCost.ofGeneric 1 &&
    gTc1.playManaCost { gTc1.object! tcHandId with controller := some p0 } (gTc1.baseCard (gTc1.object! tcHandId)) == ManaCost.ofGeneric 2 &&
    gTcOrder.playManaCost { tcOrderObj with controller := some p0 } (gTcOrder.baseCard tcOrderObj) == ManaCost.ofGeneric 1
  -- 3g. Authoritative state & replay preserve `faceDown`, `tapped`, `isNight`, `isMonarch`:
  let gHist0 := addPermanent g0 bear p0 p0
  let hBearId := (gHist0.permanentsOf p0).find? (·.name == bear.name) |>.get!.id
  let gHist1 :=
    (((gHist0.record (GameEvent.tapped gHist0.turnNumber (gHist0.snapshot (gHist0.object! hBearId)) true (cause := testCause))).record
      (GameEvent.turnedFaceDown gHist0.turnNumber (gHist0.snapshot (gHist0.object! hBearId)) (cause := testCause))).record
      (GameEvent.rules gHist0.turnNumber (.turn (.dayNightChanged true)) testCause)).record
      (GameEvent.becameMonarch gHist0.turnNumber p0 (cause := some testCause))
  let histReplayOk :=
    !(gHist0.object! hBearId).status.tapped &&
    !(gHist0.object! hBearId).status.faceDown &&
    !(gHist0.player p0).isMonarch &&
    (gHist1.object! hBearId).status.tapped &&
    (gHist1.object! hBearId).status.faceDown &&
    gHist1.isNight &&
    (gHist1.player p0).isMonarch &&
    replayOk #[gHist0, gHist1]
  -- 3h. `GameEvent.resolutions` counts across control changes when `sourceId.isSome`, AND
  --     nested `.optional` `.nthResolutionThisTurn` records `GameEvent.resolved`:
  let snapBear := gHist0.snapshot (gHist0.object! hBearId)
  let resEv1 := GameEvent.resolved 1 p0 1 snapBear (sourceId := some ⟨42⟩)
  let resEv2 := GameEvent.resolved 1 p1 2 snapBear (sourceId := some ⟨42⟩)
  let gNestedNth :=
    gHist0.applyUnified p0
      { body := .optional .you none
          (.ifCond (.turnHistory (.nthResolutionThisTurn 1)) (Instruction.gainLifeFixed 3 .you) .noop)
          .noop }
      #[] (sourceId := some hBearId)
  let nthResOk :=
    GameEvent.resolutions #[resEv1, resEv2] 1 p1 (sourceId := some ⟨42⟩) == 2 &&
    gNestedNth.events.any (fun e => match e.change with | .rules (.stackObject (.resolved ..)) => true | _ => false)
  mustHold "3f_faceDownAndLayer36" faceDownAndLayer36Ok &&
  mustHold "3.replay" (replayOk #[gFdEx]) &&
  mustHold "3.replay" (replayOk #[gFdBf]) &&
  mustHold "3.replay" (replayOk #[gAff0]) &&
  mustHold "3.replay" (replayOk #[gTc1]) &&
  mustHold "3.replay" (replayOk #[gTcOrder]) &&
  mustHold "3g_histReplay" histReplayOk &&
  mustHold "3.replay" (replayOk #[gHist1]) &&
  mustHold "3h_nthRes" nthResOk &&
  mustHold "3.replay" (replayOk #[gNestedNth])

end Part25G3

end Phase59Item3EventAlignment

/-! ### Phase 59 Item 4: `ManaCost.afterReduction` / `playManaCost` `{0}`–`{X}` / no-mana-cost alt,
`solveHybridsPay` tier priority, `ManaAbilities`/`LandsAndMana` `.custom (.tapObjects ..)` &
hand/graveyard reservations / `removeAnyNumberPlusOne` vs `prop.removePlusOneX` / `crewExcludesSelf`,
`PlayPermission.landsAllowed` cast-only exile exclusion, 3 `defaultChoiceAction` panic fixes,
`copyAndCast` / `asFlashback` `eligible` & graveyard `isDiscardableCard` guards -/
section Phase59Item4EventAlignment

namespace Part25G4

private def p0 : PlayerId := ⟨0⟩

private def g0 := emptyHand miniAfterDraw p0

-- 4c. `PlayPermission.landsAllowed := false` (including `grantWidowCast`) prevents playing
--     an exiled land (CR 305.9), while `landsAllowed := true` allows it.
private def gLand0 := insertObject (insertObject g0 forest p0 .exile) forest p0 .exile

#guard
  -- 4a. `ManaCost.afterReduction` and `Costs.playManaCost` on `{0}`, `{X}` (X=0),
  --     and no-mana-cost cards (normal = unpayable `empty`, alt cost = payable `zero`):
  let xCost : ManaCost := { symbols := #[.x] }
  let zeroSpellDef : CardDef := {
    name := "P59i4 ZeroSpell"
    manaCost := ManaCost.zero
    types := #[.instant]
    spellAbility := some { effect := Effect.gainLife 1 }
  }
  let xSpellDef : CardDef := {
    name := "P59i4 XSpell"
    manaCost := xCost
    types := #[.instant]
    spellAbility := some { effect := Effect.gainLife 1 }
  }
  let noCostSpellDef : CardDef := {
    name := "P59i4 NoCostSpell"
    manaCost := ManaCost.empty
    types := #[.sorcery]
    spellAbility := some { effect := Effect.gainLife 1 }
  }
  let gCost0 :=
    insertObject (insertObject (insertObject g0 zeroSpellDef p0 (.hand p0)) xSpellDef p0 (.hand p0))
      noCostSpellDef p0 (.hand p0)
  let hIds := (gCost0.player p0).hand
  let zeroObj := gCost0.object! hIds[0]!
  let xObj := gCost0.object! hIds[1]!
  let noCostObj := gCost0.object! hIds[2]!
  let freePerm : PlayPermission := { player := p0, withoutManaCost := true }
  let afterReductionAndPlayCostOk :=
    ManaCost.afterReduction ManaCost.zero ManaCost.empty == ManaCost.zero &&
    ManaCost.afterReduction xCost ManaCost.empty == ManaCost.zero &&
    ManaCost.afterReduction ManaCost.empty ManaCost.empty == ManaCost.empty &&
    gCost0.playManaCost { zeroObj with controller := some p0 } zeroSpellDef == ManaCost.zero &&
    (gCost0.playManaCost { xObj with controller := some p0 } xSpellDef).substituteX 0 == ManaCost.empty &&
    ManaCost.afterReduction xCost ((gCost0.playManaCost { xObj with controller := some p0 } xSpellDef).substituteX 0) == ManaCost.zero &&
    gCost0.playManaCost { noCostObj with controller := some p0 } noCostSpellDef == ManaCost.empty &&
    gCost0.playManaCost { noCostObj with controller := some p0 } noCostSpellDef (origPerm := some freePerm) == ManaCost.zero
  -- 4b. `solveHybridsPay` prefers the higher `spendOneUnit?`-tier color (spending restricted/rider/
  --     Treasure `{U}` over unrestricted `{W}` on `{W/U}`).
  let wuCost : ManaCost := { symbols := #[.hybrid .white .blue] }
  let poolWU : ManaPool := {
    units := #[
      { mana := .colored .white },
      { mana := .colored .blue, fromTreasure := true }
    ]
  }
  let hybridTierOk :=
    match poolWU.payUnits? wuCost {} with
    | some (rem, spent) =>
      spent.size == 1 && spent[0]!.fromTreasure && spent[0]!.mana == .colored .blue &&
      rem.units.size == 1 && rem.units[0]!.mana == .colored .white
    | none => false
  let exLands := gLand0.objects.filter (fun o => o.zone == .exile && o.name == forest.name)
  let castOnlyLand := exLands[0]!
  let playAllowedLand := exLands[1]!
  let gLand1 :=
    (gLand0.grantWidowCast p0 (some castOnlyLand.id) (cause := some testCause)).createEffect
      (.permission (some p0) (.playFromExile playAllowedLand.id { player := p0, landsAllowed := true })
        .untilEndOfTurn) (cause := some testCause)
  let landsAllowedOk :=
    !gLand1.mayPlayLand p0 castOnlyLand &&
    !(gLand1.apply p0 (.playLand castOnlyLand.id)).isOk &&
    gLand1.mayPlayLand p0 playAllowedLand &&
    (gLand1.apply p0 (.playLand playAllowedLand.id)).isOk
  mustHold "4a_afterReductionAndPlayCost" afterReductionAndPlayCostOk &&
  mustHold "4.replay" (replayOk #[gCost0]) &&
  mustHold "4b_hybridTier" hybridTierOk &&
  mustHold "4c_landsAllowed" landsAllowedOk &&
  mustHold "4.replay" (replayOk #[gLand1])

#guard
  -- 4d. Three `defaultChoiceAction` vs `answerResolutionChoice` panic fixes:
  --     (i) `.chooseCards ids max .creaturesToBattlefield` clamps to `max` without panicking;
  --     (ii) `.triggerModes` on missing `objId` handles cleanly without throwing `"Choose a mode"`;
  --     (iii) `.mayCastCards` aligns Morph with Layer-6 `currentKeywords` and excludes lands!
  let gCh0 := insertObject (insertObject g0 bear p0 (.hand p0)) hero p0 (.hand p0)
  let chIds := (gCh0.player p0).hand
  let chChoice : ResolutionChoice :=
    .chooseObjects {
      candidates := chIds
      prompt := "put any number of creature cards onto the battlefield"
      policy := .range 0 1 true
      defaultPick := .first 1
      action := .creaturesToBattlefield
      liveZone? := some .hand
    }
  let gChPaused := gCh0.change (.pending (.resolutionChoice p0 chChoice))
  let gChooseCardsClamped :=
    mustApply gChPaused p0 (defaultChoiceAction gChPaused p0 chChoice)
  let tmChoice : ResolutionChoice :=
    .chooseOption (.mode (.stackTrigger ⟨99993⟩ 1 1 #[]) #[] "choose one")
  let gTmPaused := g0.change (.pending (.resolutionChoice p0 tmChoice))
  let gTrigModesMissing :=
    mustApply gTmPaused p0 (defaultChoiceAction gTmPaused p0 tmChoice)
  let morphGrantDef : CardDef := {
    name := "P59i4 MorphGrant", types := #[.enchantment]
    staticAbilities := #[
      .continuous none { zones := { zones := #[.exile], owner := .ofPlayer .you }, pred := .hasType .creature }
        (.grantKeywords #[.morph (CostSpec.ofItems #[.mana (ManaCost.ofGeneric 2)])])
    ]
  }
  let bigBearDef : CardDef := creature "P59i4 BigBear" (ManaCost.ofGeneric 7) #[.bear] 5 5
  let gMayCast0 :=
    (insertObject (addPermanent g0 morphGrantDef p0 p0) bigBearDef p0 .exile).record
      (GameEvent.manaAdded g0.turnNumber p0 #[{ mana := .colorless }, { mana := .colorless }, { mana := .colorless }])
  let bigExId := (gMayCast0.objects.find? (fun o => o.zone == .exile && o.name == bigBearDef.name)).get!.id
  let mayCastChoice : ResolutionChoice :=
    .castDuringResolution {
      eligible := #[bigExId]
      withoutPaying := false
      exileInstantSorceryInstead := false
      defaultTryCast := true
      agentTryCast := true
    }
  let gMayCastPaused :=
    gMayCast0.change (.pending (.resolutionChoice p0 mayCastChoice))
  let gMayCastDone :=
    mustApply gMayCastPaused p0 (defaultChoiceAction gMayCastPaused p0 mayCastChoice)
  let defaultChoiceFixesOk :=
    gChooseCardsClamped.pending == .none &&
    (gChooseCardsClamped.permanentsOf p0).size == 1 &&
    gTrigModesMissing.pending == .none &&
    gMayCastDone.proposedSpell.isSome &&
    !gMayCastDone.stack.isEmpty
  mustHold "4d_defaultChoiceFixes" defaultChoiceFixesOk &&
  mustHold "4.replay" (replayOk #[gChooseCardsClamped]) &&
  mustHold "4.replay" (replayOk #[gTrigModesMissing]) &&
  mustHold "4.replay" (replayOk #[gMayCastDone])

#guard
  -- 4e. `copyAndCast` / `asFlashback` obey `eligible` (`landsAllowed := false`) and graveyard
  --     `isDiscardableCard` excludes non-card tokens in `drawPerSevenCardGraveyard` /
  --     `returnFromGyTappedAttackingFinality`.
  let nonlandTokDef : CardDef := {
    creature "P59i4 GyTok" ManaCost.empty #[.goblin] 1 1 with
    isToken := true
  }
  let gGyTok0 :=
    insertObject (insertObject (insertObject (insertObject (insertObject (insertObject
      (insertObject g0 bear p0 (.library p0))
      bear p0 (.graveyard p0)) bear p0 (.graveyard p0)) bear p0 (.graveyard p0))
      bear p0 (.graveyard p0)) bear p0 (.graveyard p0)) bear p0 (.graveyard p0)
  let (gGyTok1, tokObj) := gGyTok0.createOneToken p0 nonlandTokDef (cause := some testCause)
  let (gGyTok2, _) := gGyTok1.move tokObj.id (.graveyard p0) none (cause := some testCause)
  let gDrawSeven := gGyTok2.applyEffect p0
    { body := .player (.drawCards .you (.playerMetric .one (.matching .anyPlayer (.metric .graveyardSize .ge (.const 7))))) } #[]
  let gExLandCopy :=
    gLand0.applyUnified p0
      { body := .stack (.mayCastOrPlay (.inZones { zones := #[.exile], owner := .any } .anyObject)
          { duration := .untilEndOfTurn, copyAndCast := true, landsAllowed := false, freeCast := true }) }
      #[]
  let eligibleAndGyNonCardOk :=
    (gDrawSeven.player p0).hand.isEmpty &&
    gExLandCopy.pending == .none
  -- 4f. `Agent.payManaOrTapFirstSource` pays colored and `.combination` Ward costs,
  --     `activateManaAbility` allows `.custom (.tapObjects ..)` tapping a non-tap-reserved
  --     proposed source!
  let bounceLandDef : CardDef := {
    name := "P59i4 BounceWUB"
    types := #[.land]
    activatedAbilities := #[
      ActivatedAbility.manaAbility
        (.combination (.explicit #[.colored .white, .colored .blue, .colored .black]) (.const 2))
    ]
  }
  let gWard0 := addPermanent g0 bounceLandDef p0 p0
  let bounceId := (gWard0.permanentsOf p0).find? (·.name == bounceLandDef.name) |>.get!.id
  let wardAct := Agent.payManaOrTapFirstSource gWard0 p0 { symbols := #[.colored .white, .colored .blue] }
  let tapPickManaDef : CardDef := {
    name := "P59i4 TapPickMana"
    types := #[.artifact]
    activatedAbilities := #[{
      cost := CostSpec.ofItems #[.tapObjects (.exact 1) (.all #[.hasType .creature, .tapped false, .controlledBy .you])]
      effect := Effect.addMana #[.colored .green]
    }]
  }
  let sacSelfCreDef : CardDef := {
    creature "P59i4 SacSelfCre" ManaCost.zero #[.bear] 2 2 with
    activatedAbilities := #[{
      cost := CostSpec.ofItems #[.mana (ManaCost.ofColor .green), .sacrifice (.exact 1) .self]
      effect := Effect.gainLife 2
    }]
  }
  let gTapPick0 := addPermanent (addPermanent g0 tapPickManaDef p0 p0) sacSelfCreDef p0 p0
  let tapPickSrcId := (gTapPick0.permanentsOf p0).find? (·.name == tapPickManaDef.name) |>.get!.id
  let sacSelfId := (gTapPick0.permanentsOf p0).find? (·.name == sacSelfCreDef.name) |>.get!.id
  let gTapPickProp := mustApply gTapPick0 p0 (.activate sacSelfId 0)
  let tapPickOk := (gTapPickProp.apply p0 (.activateManaAbility tapPickSrcId 0 #[.colored .green] #[sacSelfId])).isOk
  let wardAndManaResOk :=
    (match wardAct with
     | some (.activateManaAbility sid 0 mana #[]) =>
       sid == bounceId && mana.contains (.colored .white) && mana.contains (.colored .blue)
     | _ => false) &&
    tapPickOk
  mustHold "4e_eligibleAndGyNonCard" eligibleAndGyNonCardOk &&
  mustHold "4.replay" (replayOk #[gDrawSeven]) &&
  mustHold "4.replay" (replayOk #[gExLandCopy]) &&
  mustHold "4f_wardAndManaRes" wardAndManaResOk &&
  mustHold "4.replay" (replayOk #[gWard0]) &&
  mustHold "4.replay" (replayOk #[gTapPickProp])

end Part25G4

end Phase59Item4EventAlignment

end Mtg.Engine.EventTests.Shard1

-- Merged from Part26.lean
namespace Mtg.Engine.EventTests.Shard2
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Game
open Mtg.Engine.Tests

/- ### Phase 60 Item 1: `continuationSettlesControlFlow` `.seq` `alreadyOrderedCycle` +
`afterRandom`, `hasNestedManaAbilityPostStep` `.endProposalAction true` + `.restorePending` &
`advanceProbeOnResumeCore` nested-checkpoint reversal, `stepCanReverseProposal` stacked
`.restorePending .none true` / multi-frame `outerDepth` & reversing-leaf priority-flag
propagation, `followedByFinishChoice` non-active caster priority stash, semantic post-prompt
priority check replacing syntactic `endsWithPriorityGrant` & `!g.sbaPaused` stash parity,
`afterFlushed` `outerPendingReplacements`/`currentInterpWait?`, and paused `crewIds`
`isCreature`/power revalidation -/
section Phase60Item1EventAlignment

namespace Part26G1

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def g3 := miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })

private def leyADef : CardDef := { name := "P60i1 LeyA", types := #[.enchantment] }

private def leyBDef : CardDef := { name := "P60i1 LeyB", types := #[.enchantment] }

private def gRep0 := addPermanent (addPermanent g3 leyADef p0 p0) leyBDef p0 p0

private def qLeyA := (gRep0.permanentsOf p0).find? (·.name == leyADef.name) |>.get!.id

private def qLeyB := (gRep0.permanentsOf p0).find? (·.name == leyBDef.name) |>.get!.id

private def dRidA : ReplacementId := { kind := .addNoncombatDamage, object := some qLeyA }

private def dRidB : ReplacementId := { kind := .multiplyDamage, object := some qLeyB }

private def gRep :=
  (gRep0.createEffect
    (.replacement {
      id := dRidA, source := some qLeyA, controller := some p0, affectedPlayer := p0,
      kind := .addNoncombatDamage none 1 }) (cause := some testCause)).createEffect
    (.replacement {
      id := dRidB, source := some qLeyB, controller := some p0, affectedPlayer := p0,
      kind := .multiplyDamage none 2 }) (cause := some testCause)

-- 1b. Nested mana-ability `.proposalScope` closes cleanly via `.endProposalAction true`,
--     reversing an unpayable outer spell proposal unwinds the outer `.proposalScope` and drops
--     trailing speculative work, while preserving an outer `.driver (.receivePriority p2)`!
private def nonActSpell : CardDef := {
  name := "P60i1 NonActInstant"
  manaCost := ManaCost.ofColor .blue
  types := #[.instant]
  spellAbility := some { effect := Effect.gainLife 2 }
}

private def gNonAct0 :=
  (insertObject (emptyHand g3 p0) nonActSpell p1 (.hand p1)).change (.priority p1)

private def naHandId := (gNonAct0.player p1).hand.back!

private def gOuterProp := mustApply gNonAct0 p1 (.cast naHandId)

private def outerSpellId := gOuterProp.proposedSpell.get!.spellId

private def gOuterPropP2 :=
  mustApply (gNonAct0.pushTask (.driver (.receivePriority p2))) p1 (.cast naHandId)

#guard
  -- 1a. `runUntilIdleOrPrompt` stops immediately when `afterRandom != .none`, leaving queued
  --     tasks untouched until the random decision resolves.
  let gCycleRand :=
    (gRep.changes #[
      .replacementOrder #[dRidA],
      .pushContinuationFrame { afterRandom := .gainLife p0 1 }
    ]).pushTasks #[
      .work (.restorePending (.chooseReplacement p0 #[dRidA, dRidB])),
      .work (.logMessage "after-cycle-rand")
    ]
  let gCycleRandRun := gCycleRand.runUntilIdleOrPrompt 0
  let cycleAfterRandSettlesOk :=
    gCycleRandRun.afterRandom != .none &&
    gCycleRandRun.pending == .none &&
    !gCycleRandRun.log.contains "after-cycle-rand" &&
    gCycleRandRun.tasks.size == 2
  let gNestedCkpt :=
    (gOuterProp.pushProposalScope p1 (.manaAbility (.activateManaAbilities p1))).change
      (.beginProposalAction .manaAbility)
  let gNestedUnpayable :=
    ((gNestedCkpt.change (.pending .none)).move outerSpellId (.graveyard p1) none (cause := some testCause)).1
  let gNestedRev :=
    (gNestedUnpayable.pushTasks #[
      .work (.endProposalAction true),
      .work (.restorePending (.activateManaAbilities p1) none #[p1]),
      .work (.logMessage "p60-must-drop-nested-tail")
    ]).runUntilIdleOrPrompt 0
  let outerSpellIdP2 := gOuterPropP2.proposedSpell.get!.spellId
  let gNestedUnpayableP2 :=
    (((gOuterPropP2.pushProposalScope p1 (.manaAbility (.activateManaAbilities p1))).change (.pending .none)).move
      outerSpellIdP2 (.graveyard p1) none (cause := some testCause)).1
  let gNestedP2Run :=
    (gNestedUnpayableP2.pushTask
      (.work (.restorePending (.activateManaAbilities p1) none #[p1]))).runUntilIdleOrPrompt 0
  let nestedManaRevOk :=
    gNestedCkpt.hasActiveManaProposalScope &&
    gNestedCkpt.isNestedManaProposalScope &&
    gNestedRev.proposedSpell.isNone &&
    !gNestedRev.hasProposalScope &&
    !gNestedRev.log.contains "p60-must-drop-nested-tail" &&
    gNestedP2Run.proposedSpell.isNone &&
    !gNestedP2Run.hasProposalScope &&
    gNestedP2Run.priority == p2
  mustHold "1a_cycleAfterRandSettles" cycleAfterRandSettlesOk &&
  mustHold "1.replay" (replayOk #[gCycleRandRun]) &&
  mustHold "1b_nestedManaRev" nestedManaRevOk &&
  mustHold "1.replay" (replayOk #[gNestedRev]) &&
  mustHold "1.replay" (replayOk #[gNestedP2Run])

#guard
  -- 1c. Stacked `.restorePending .none` frames across multi-frame `continuations` still reverse
  --     the delimited `.proposalScope` and drop trailing work; AND reversing a departed caster's
  --     proposal across `.resumeTriggerModesAfterLeave` or `.finishActivateManaAbilityPicks`
  --     preserves an enclosing `.driver (.receivePriority p2)`!
  let gOuterLeft :=
    ((gOuterProp.change (.pending .none)).move outerSpellId (.graveyard p1) none (cause := some testCause)).1
  let gMultiFrame :=
    ((gOuterLeft.changes #[
      .pushContinuationFrame {},
      .pushContinuationFrame {}
    ]).pushTasks #[
      .work (.restorePending .none),
      .work (.restorePending .none),
      .work (.restorePending (.activateManaAbilities p1) none #[p1]),
      .work (.logMessage "p60-must-drop-stacked-restore")
    ]).runUntilIdleOrPrompt 0
  let gRevTrigPrioBase :=
    (gOuterPropP2.change (.pending .none)).record
      (.rules gOuterPropP2.turnNumber (.player (.leftGame p1)) (.gameRule .playerLeftGame))
  let gRevTrigPrio :=
    (gRevTrigPrioBase.pushTask
      (.work (.finishPostStep (.resumeTriggerModesAfterLeave p1 ⟨99992⟩ 1 1 #[])))).runUntilIdleOrPrompt 0
  let manaRevStep : WorkStep :=
    .finishActivateManaAbilityPicks p1 ⟨99993⟩ "GoneRock" #[.colored .blue] #[] #[]
      false false (some 0) none 0 false (.activateManaAbilities p1)
  let gRevManaPrio :=
    (gRevTrigPrioBase.pushTask (.work manaRevStep)).runUntilIdleOrPrompt 0
  let stackedAndFlagsOk :=
    gMultiFrame.proposedSpell.isNone &&
    !gMultiFrame.hasProposalScope &&
    !gMultiFrame.log.contains "p60-must-drop-stacked-restore" &&
    gRevTrigPrioBase.queuedPriorityRecipient? == some p2 &&
    gRevTrigPrio.proposedSpell.isNone &&
    !gRevTrigPrio.hasProposalScope &&
    gRevTrigPrio.priority == p2 &&
    gRevManaPrio.proposedSpell.isNone &&
    !gRevManaPrio.hasProposalScope &&
    gRevManaPrio.priority == p2
  -- 1d. CR 117.3c non-active caster priority preservation across `.driver .finishResolution`
  --     reversals (both idle and via `.restorePending` / `reverseProposedSpell`).
  let gOuterPropFc :=
    mustApply (gNonAct0.pushTask (.driver .finishResolution)) p1 (.cast naHandId)
  let outerSpellIdFc := gOuterPropFc.proposedSpell.get!.spellId
  let gOuterLeftFc :=
    ((gOuterPropFc.change (.pending .none)).move outerSpellIdFc (.graveyard p1) none (cause := some testCause)).1
  let gFcIdleRev :=
    (gOuterLeftFc.pushTask
      (.work (.restorePending (.activateManaAbilities p1) none #[p1]))).runUntilIdleOrPrompt 0
  let gFcAliveRev :=
    ((gOuterPropFc.change (.pending .none)).pushTask
      (.work (.restorePending (.resolutionChoice p1 (.payProposalCost naHandId .sacrificeArtifactOrCreature))))).runUntilIdleOrPrompt 0
  let gFcSbaBase :=
    ((gOuterProp.change (.pending .none)).change (.pushContinuationFrame {})).changes #[
      .pending (.chooseReplacement p0 #[dRidA, dRidB])
    ]
  let gFcDirectRev :=
    gOuterPropFc.reverseProposedSpell (resumeContinuation := true)
  let nonActFcStashOk :=
    gFcAliveRev.proposedSpell.isNone &&
    gFcAliveRev.playersReceivePriority &&
    gFcAliveRev.priority == p1 &&
    gFcDirectRev.proposedSpell.isNone &&
    gFcDirectRev.priority == p1 &&
    gFcIdleRev.proposedSpell.isNone &&
    gFcIdleRev.priority == p1 &&
    gFcSbaBase.sbaPaused
  mustHold "1c_stackedAndFlags" stackedAndFlagsOk &&
  mustHold "1.replay" (replayOk #[gMultiFrame]) &&
  mustHold "1.replay" (replayOk #[gRevTrigPrio]) &&
  mustHold "1.replay" (replayOk #[gRevManaPrio]) &&
  mustHold "1d_nonActFcStash" nonActFcStashOk &&
  mustHold "1.replay" (replayOk #[gFcIdleRev]) &&
  mustHold "1.replay" (replayOk #[gFcAliveRev]) &&
  mustHold "1.replay" (replayOk #[gFcDirectRev])

#guard
  -- 1e. `hasControlOwner` sees `.driver (.receivePriority p2)` beneath `.work (.restorePending .none)`
  --     without duplicating `.receivePriority` when `sbaPaused`; AND reversing a proposal over an
  --     enclosing non-`sbaPaused` prompt (`chooseBool`) leaves the prompt open while keeping
  --     `.driver (.receivePriority p2)` queued at bottom!
  let gSemBase0 :=
    gRep.pushTasks #[.work (.restorePending .none), .driver (.receivePriority p2)]
  let gSemSba := gSemBase0.change (.pending (.chooseReplacement p0 #[dRidA, dRidB]))
  let gSemSbaEnsured := gSemSba.ensureControlOwner p1
  let gSemSbaDone := mustApply gSemSbaEnsured p0 (.chooseReplacement dRidA)
  let semGrants :=
    gSemSba.hasControlOwner &&
    gSemSba.queuedPriorityRecipient? == some p2 &&
    gSemSbaEnsured.tasks == #[.driver (.receivePriority p2), .work (.restorePending .none)] &&
    gSemSbaDone.pending == .none &&
    gSemSbaDone.priority == p2
  let mayBoolP0 : Pending := .resolutionChoice p0 (.chooseBool "may resolve")
  let gNonSbaRandBase :=
    (((insertObject (emptyHand g3 p0) nonActSpell p1 (.hand p1)).change (.priority p1)).change
      (.pending mayBoolP0)).pushTask (.driver (.receivePriority p2))
  let naRandId := (gNonSbaRandBase.player p1).hand.back!
  let gNonSbaRandProp :=
    (gNonSbaRandBase.pushProposalScope p1 (.spell true)).changes #[
      .proposedSpell (some {
        caster := p1, cost := ManaCost.ofColor .blue, spellId := naRandId,
        original := gNonSbaRandBase.object! naRandId,
        originalSnapshot := gNonSbaRandBase.snapshot (gNonSbaRandBase.object! naRandId) }),
      .pending .none
    ]
  let gNonSbaRandRev :=
    (gNonSbaRandProp.pushTask
      (.work (.restorePending (.resolutionChoice p1 (.payProposalCost naRandId .sacrificeArtifactOrCreature))))).runUntilIdleOrPrompt 0
  let semanticAndStashOk :=
    semGrants &&
    gNonSbaRandRev.proposedSpell.isNone &&
    !gNonSbaRandRev.hasProposalScope &&
    !gNonSbaRandRev.sbaPaused &&
    gNonSbaRandRev.pending == mayBoolP0 &&
    gNonSbaRandRev.queuedPriorityRecipient? == some p2
  mustHold "1e_semanticAndStash" semanticAndStashOk &&
  mustHold "1.replay" (replayOk #[gSemSbaDone]) &&
  mustHold "1.replay" (replayOk #[gNonSbaRandRev])

#guard
  -- 1f. `.work (.restorePending .none)` drains cleanly into outer `.work` and `.driver (.receivePriority p2)`
  --     both when idle and after answering `.chooseReplacement`.
  let gAfterFlushedOuter :=
    g3.pushTasks #[.work (.restorePending .none), .driver (.receivePriority p2)]
  let gAfterFlushedOuterRun := gAfterFlushedOuter.runUntilIdleOrPrompt 0
  let gAfterFlushedBehindInner :=
    g3.pushTasks #[
      .work (.restorePending .none),
      .work (.logMessage "after-flushed-inner"),
      .driver (.receivePriority p2)
    ]
  let gAfterFlushedBehindInnerRun := gAfterFlushedBehindInner.runUntilIdleOrPrompt 0
  let gAfterFlushedRepl :=
    (gRep.change (.pending (.chooseReplacement p0 #[dRidA, dRidB]))).pushTasks #[
      .work (.restorePending .none),
      .driver (.receivePriority p2)
    ]
  let gAfterFlushedReplDone := mustApply gAfterFlushedRepl p0 (.chooseReplacement dRidA)
  let afterFlushedOk :=
    gAfterFlushedOuter.hasControlOwner &&
    gAfterFlushedOuter.queuedPriorityRecipient? == some p2 &&
    gAfterFlushedOuterRun.pending == .none &&
    gAfterFlushedOuterRun.priority == p2 &&
    gAfterFlushedBehindInnerRun.pending == .none &&
    gAfterFlushedBehindInnerRun.log.contains "after-flushed-inner" &&
    gAfterFlushedBehindInnerRun.priority == p2 &&
    gAfterFlushedRepl.hasControlOwner &&
    gAfterFlushedReplDone.pending == .none &&
    gAfterFlushedReplDone.priority == p2
  -- 1g. Paused `crewIds` revalidation checks `g.isCreature` and total power (`crewPower?`):
  let crewManaDef : CardDef := {
    name := "P60i1 CrewManaRock"
    types := #[.artifact]
    activatedAbilities := #[{
      cost := CostSpec.ofItems #[.tapObjects (.totalPowerAtLeast (.const 2)) (.all #[.hasType .creature, .tapped false, .controlledBy .you])]
      effect := Effect.addMana #[.colored .green]
    }]
  }
  let gCrew0 := addPermanent (addPermanent g3 crewManaDef p0 p0) bear p0 p0
  let rockId := (gCrew0.permanentsOf p0).find? (·.name == crewManaDef.name) |>.get!.id
  let crewBearId := (gCrew0.permanentsOf p0).find? (·.name == bear.name) |>.get!.id
  let gCrewNonCreature := gCrew0.createEffect (ContinuousEffectSpec.onlyFoodArtifact crewBearId) (cause := some testCause)
  let gCrewWeak := gCrew0.createEffect (.layered (.objects #[crewBearId]) (.ptModify (-1) 0) .untilEndOfTurn) (cause := some testCause)
  let gCrewNonCreDone :=
    gCrewNonCreature.finishActivateManaAbilityPicks p0 rockId crewManaDef.name #[.colored .green]
      #[] #[] false false (some 0) none 0 false .none (crewIds := #[crewBearId]) (crewPower? := some 2)
  let gCrewWeakDone :=
    gCrewWeak.finishActivateManaAbilityPicks p0 rockId crewManaDef.name #[.colored .green]
      #[] #[] false false (some 0) none 0 false .none (crewIds := #[crewBearId]) (crewPower? := some 2)
  let gCrewValidDone :=
    gCrew0.finishActivateManaAbilityPicks p0 rockId crewManaDef.name #[.colored .green]
      #[] #[] false false (some 0) none 0 false .none (crewIds := #[crewBearId]) (crewPower? := some 2)
  let pausedCrewRevalOk :=
    (gCrewNonCreDone.player p0).manaPool.units.isEmpty &&
    !(gCrewNonCreDone.object! crewBearId).status.tapped &&
    (gCrewWeakDone.player p0).manaPool.units.isEmpty &&
    !(gCrewWeakDone.object! crewBearId).status.tapped &&
    (gCrewValidDone.player p0).manaPool.units.size == 1 &&
    (gCrewValidDone.object! crewBearId).status.tapped
  mustHold "1f_afterFlushed" afterFlushedOk &&
  mustHold "1.replay" (replayOk #[gAfterFlushedOuterRun]) &&
  mustHold "1.replay" (replayOk #[gAfterFlushedBehindInnerRun]) &&
  mustHold "1.replay" (replayOk #[gAfterFlushedReplDone]) &&
  mustHold "1g_pausedCrewReval" pausedCrewRevalOk &&
  mustHold "1.replay" (replayOk #[gCrewNonCreDone]) &&
  mustHold "1.replay" (replayOk #[gCrewWeakDone]) &&
  mustHold "1.replay" (replayOk #[gCrewValidDone])

end Part26G1

end Phase60Item1EventAlignment

/-! ### Phase 60 Item 2: `applyRiddlesToHandLoop` / `execInspectLibrary` batch closing &
`.sphinxsApproach` paused log, `markDamageOn` `healsOther` premature/duplicate
`damageMarkedCleared` & standalone unpreventable `.shield`+`.loyalty` deferral,
`fightCreatures` & mixed/`trackExcess` `execDamage` pause-safety/deferral, 6 missing
`isPlayFromExileDeferBoundaryLeaf` leaves & lower-frame `afterRandom` order,
`interpContAnyObjId` `.afterMoveLoop` 6th arg & `.afterMoveCountersPut` remapping,
`expireMatching` `some pre` / `payCostPick` `.custom (.tapObjects ..)` / `untapPermanent`
`sbaPaused` & lazy `emitExpiredPlayFromExileLogsLazy` loops -/
section Phase60Item2EventAlignment

namespace Part26G2

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def g0 := emptyHand miniAfterDraw p0

private def sphReplA : ReplacementId := { kind := .addNoncombatDamage, object := some ⟨701⟩ }

private def sphReplB : ReplacementId := { kind := .multiplyDamage, object := some ⟨702⟩ }

-- 2c. `fightCreatures` & mixed/`trackExcess` `execDamage` pause-safety & deferral:
private def bigBear : CardDef := creature "P60i2 BigBear" ManaCost.zero #[.bear] 4 4

private def gFight0 := addPermanent (addPermanent g0 bigBear p0 p0) hero p1 p1

private def fSrcId := (gFight0.permanentsOf p0).find? (·.name == bigBear.name) |>.get!.id

#guard
  -- 2a. `applyRiddlesToHandLoop` closes batch `B1` before moving `toGy` in a fresh batch `B2`,
  --     `execInspectLibrary` chains `.finishInspectLibraryRest` cleanly, and `.sphinxsApproach`
  --     handles exile log properly!
  let gRid0 := insertObject (insertObject g0 bear p0 .exile) hero p0 .exile
  let ridIds := gRid0.objects.filter (fun o => o.zone == .exile) |>.map (·.id)
  let ridHandId := ridIds[0]!
  let ridGyId := ridIds[1]!
  let gRidResumed :=
    gRid0.applyRiddlesToHandLoop p0 #[ridHandId] #[ridGyId]
  let ridBatchIds : Array BatchId :=
    gRidResumed.events.filterMap fun ev =>
      match ev.change with
      | .rules (.zone (.moved _ _ .exile (.hand _) ..))
      | .rules (.zone (.moved _ _ .exile (.graveyard _) ..)) => ev.batch
      | _ => none
  let gInsp0 := insertObject (insertObject (insertObject g0 bear p0 (.library p0)) hero p0 (.library p0)) forest p0 (.library p0)
  let gInspDone :=
    gInsp0.applyUnified p0
      { body := .player (.inspectLibrary {
          source := .topCards .you (.const 3) false
          action := .takeMatching (.hasType .creature) (.upTo (.const 1)) (.hand .controller)
          rest := .graveyard }) } #[]
  let gInspAns :=
    match gInspDone.pending with
    | .resolutionChoice q ch => mustApply gInspDone q (defaultChoiceAction gInspDone q ch)
    | _ => gInspDone
  let sphinxDef : CardDef := {
    name := "Sphinx's Approach", manaCost := ManaCost.ofGeneric 2, types := #[.sorcery]
    spellAbility := some { effect := Effect.gainLife 1 }
  }
  let gSph0 :=
    insertObject (insertObject (insertObject (insertObject (insertObject g0
      sphinxDef p0 (.graveyard p0)) sphinxDef p0 (.graveyard p0)) sphinxDef p0 (.graveyard p0))
      sphinxDef p0 (.graveyard p0)) sphinxDef p0 (.graveyard p0)
  let gSphPausedBase :=
    (gSph0.change (.pending (.resolutionChoice p0 (.chooseBool
      "may exile Sphinx's Approach and four cards named Sphinx's Approach from your graveyard (accept), or decline"
      (cost? := some (CostSpec.ofItems #[.exile (.exact 1) .stack .self]))
      (defaultAns := .accept)
      (sourceId := some ⟨99995⟩))))).pushTask
      (.work (.logMessage "after-sphinx"))
  let gSphDone := mustApply gSphPausedBase p0 .accept
  let sphExpectedLog := s!"{(g0.player p0).name} exiles five cards named Sphinx's Approach"
  let gSphRestCheck :=
    gInsp0.stepPostStep (.finishInspectLibraryRest p0 .graveyard ((gInsp0.player p0).library.extract 0 2) testCause)
  let batchAndSphinxOk :=
    ridBatchIds.size == 2 &&
    ridBatchIds[0]! != ridBatchIds[1]! &&
    (gRidResumed.player p0).hand.size == 1 &&
    (gRidResumed.player p0).graveyard.size == 1 &&
    (gInspAns.player p0).hand.size == 1 &&
    (gInspAns.player p0).graveyard.size == 2 &&
    gSphDone.log.contains sphExpectedLog &&
    (gSphRestCheck.player p0).graveyard.size == 2
  mustHold "2a_batchAndSphinx" batchAndSphinxOk &&
  mustHold "2.replay" (replayOk #[gRidResumed]) &&
  mustHold "2.replay" (replayOk #[gInspAns]) &&
  mustHold "2.replay" (replayOk #[gSphDone]) &&
  mustHold "2.replay" (replayOk #[gSphRestCheck])

#guard
  -- 2b. `Damage.markDamageOn`: `healsOther` emits `damageMarkedCleared` exactly once on
  --     unpreventable hit and 0 times when target already departed; standalone unpreventable
  --     damage removes both `.shield` and `.loyalty` cleanly!
  let healPwDef : CardDef := {
    creature "P60i2 HealShieldPW" ManaCost.zero #[.bear] 4 4 with
    types := #[.creature, .planeswalker]
    loyalty := some 3
    staticAbilities := #[
      .replacement none (.healOtherDamageWhenDealt .self)
    ]
  }
  let gDmg0 := addPermanent g0 healPwDef p0 p0
  let hpwId := (gDmg0.permanentsOf p0).find? (·.name == healPwDef.name) |>.get!.id
  let gDmg1 :=
    ((gDmg0.recordPutCounters hpwId .shield 1 (byPlayer := some p0) (cause := some testCause)).recordPutCounters
      hpwId .loyalty 3 (byPlayer := some p0) (cause := some testCause)).record
      (GameEvent.damageMarked gDmg0.turnNumber hpwId 1 (cause := testCause))
  let gDmgHit :=
    gDmg1.markDamageOn (gDmg1.object! hpwId) 2 "takes 2 unpreventable"
      (unpreventable := true) (cause := some testCause)
  let healClearedCount :=
    (gDmgHit.events.filter fun ev =>
      match ev.change with | .rules (.damage (.markedCleared _)) => true | _ => false).size
  let (gDmgGone0, _) := gDmg1.move hpwId (.graveyard p0) none (cause := some testCause)
  let gDmgGoneHit :=
    (gDmgGone0.pushTask
      (.work (.markDamageOn hpwId 2 "gone" false none false true (some testCause) false))).runUntilIdleOrPrompt 0
  let goneClearedCount :=
    (gDmgGoneHit.events.filter fun ev =>
      match ev.change with | .rules (.damage (.markedCleared _)) => true | _ => false).size
  let markDamageOk :=
    healClearedCount == 1 &&
    (gDmgHit.object! hpwId).status.shield == 0 &&
    (gDmgHit.object! hpwId).status.damage == 2 &&
    (gDmgHit.object! hpwId).status.counterCount .loyalty == 1 &&
    goneClearedCount == 0
  let fDstId := (gFight0.permanentsOf p1).find? (·.name == hero.name) |>.get!.id
  let gFightSba :=
    (gFight0.change (.pending (.chooseReplacement p0 #[sphReplA, sphReplB]))).fightCreatures
      (gFight0.object! fSrcId) (gFight0.object! fDstId) (cause := some testCause)
  let gFightDone := gFight0.fightCreatures (gFight0.object! fSrcId) (gFight0.object! fDstId) (cause := some testCause)
  let dmgRepA : ReplacementId := { kind := .addNoncombatDamage, object := some fSrcId }
  let dmgRepB : ReplacementId := { kind := .multiplyDamage, object := some fDstId }
  let gMix0 :=
    (gFight0.createEffect
      (.replacement {
        id := dmgRepA, source := some fSrcId, controller := some p0, affectedPlayer := p1,
        kind := .addNoncombatDamage none 1 }) (cause := some testCause)).createEffect
      (.replacement {
        id := dmgRepB, source := some fDstId, controller := some p0, affectedPlayer := p1,
        kind := .multiplyDamage none 2 }) (cause := some testCause)
  let excessVar : VarId := ⟨7⟩
  let gMixPaused :=
    gMix0.applyUnifiedAbility p0
      { body := .bind excessVar
          (.damage (.deal .this (.objects (.inZones .battlefield (.controlledBy .opponent))) (.const 5) { trackExcess := true }))
          (.life (.gain .you (.stepMetric .excessDamage excessVar))) } #[] (some fSrcId)
  let gMixDone :=
    match gMixPaused.pending with
    | .chooseReplacement q choices =>
      (mustApply gMixPaused q (.chooseReplacement choices[0]!)).drainPendingContinuations
    | _ => gMixPaused
  let fightAndMixedOk :=
    (gFightSba.tasks.any fun | .work (.finishPostStep (.fightCreatures ..)) => true | _ => false) &&
    (gFightDone.object! fSrcId).status.damage == 2 &&
    (gFightDone.object! fDstId).status.damage == 4 &&
    (match gMixPaused.pending with | .chooseReplacement .. => true | _ => false) &&
    gMixDone.pending == .none &&
    (gMixDone.player p0).life > (20 : Int)
  mustHold "2b_markDamage" markDamageOk &&
  mustHold "2.replay" (replayOk #[gDmgHit]) &&
  mustHold "2.replay" (replayOk #[gDmgGoneHit]) &&
  mustHold "2c_fightAndMixed" fightAndMixedOk &&
  mustHold "2.replay" (replayOk #[gFightSba]) &&
  mustHold "2.replay" (replayOk #[gFightDone]) &&
  mustHold "2.replay" (replayOk #[gMixDone])

#guard
  -- 2d. `pendingPfeCheck` queues and retains expired `.playFromExile` under lower-frame `afterRandom` pause
  --     and flushes cleanly once unpaused:
  let gEx0 := insertObject g0 bear p0 .exile
  let exId := (gEx0.objects.find? (fun o => o.zone == .exile && o.name == bear.name)).get!.id
  let gLowerRand :=
    (gEx0.createEffect (.permission (some p0) (.playFromExile exId { player := p0 }) .untilEndOfTurn)
      (cause := some testCause)).changes #[
      .pushContinuationFrame { afterRandom := .gainLife p0 1 },
      .pushContinuationFrame {},
      .pushTask (.work (.logMessage "after-lower-rand")),
      .pending (.chooseReplacement p0 #[])
    ]
  let lowerEffId := (gLowerRand.activeEffects.find? (fun (_, s) =>
    match s with | .permission _ (.playFromExile oid _) _ => oid == exId | _ => false)).get!.1
  let gLowerMid := gLowerRand.expireEffectById lowerEffId
  let gLowerEmit := (gLowerMid.change (.pending .none)).flushPendingPfeCheck
  let pfeBoundariesOk :=
    gLowerMid.pendingPfeCheck.contains exId &&
    !(gLowerMid.log.any (·.endsWith "can no longer be played from exile")) &&
    gLowerEmit.pendingPfeCheck.isEmpty &&
    gLowerEmit.log.any (·.endsWith "can no longer be played from exile") &&
    gLowerEmit.tasks == #[.work (.logMessage "after-lower-rand")]
  -- 2e. `interpContAnyObjId` `.afterMoveLoop` and `.afterMoveCountersPut`
  --     remapping verified end-to-end via proposal-reversal checkpoint replay!
  let moveLoopCont : InterpCont :=
    .afterMoveLoop #[fSrcId] .graveyard .put {} testCause
  let moveCtrsCont : InterpCont :=
    .afterMoveCountersPut fSrcId #[(.plusOnePlusOne, 2)] testCause
  let contWaitState : InterpState :=
    { ctx := { controller := p0 }, queue := #[], stack := #[moveLoopCont, moveCtrsCont] }
  let gRemap0 :=
    ((gFight0.pushProposalScope p0 (.spell true)).change
      (.proposedSpell (some {
        caster := p0, cost := ManaCost.ofColor .green, spellId := fSrcId,
        original := gFight0.object! fSrcId,
        originalSnapshot := gFight0.snapshot (gFight0.object! fSrcId) }))).pushTask
      (.interp contWaitState)
  let gRemapRev := gRemap0.reverseProposedSpell (resumeContinuation := false)
  let contObjIdOk :=
    gRemapRev.tasks.isEmpty &&
    gRemapRev.topInterp?.isNone &&
    gRemap0.topInterp?.any (fun st => st.stack.size == 2)
  -- 2f. `expireMatching` passes `some pre`, `ActivationCosts.payCostPick` handles
  --     `.custom (.tapObjects ..)` as non-bf-sacrifice, and `Pumps.untapPermanent` chains on `sbaPaused`!
  let gExTwo0 := insertObject (insertObject g0 bear p0 .exile) hero p0 .exile
  let exTwoIds := gExTwo0.objects.filter (fun o => o.zone == .exile) |>.map (·.id)
  let gExTwo :=
    (gExTwo0.createEffect (.permission (some p0) (.playFromExile exTwoIds[0]! { player := p0 }) .untilEndOfTurn)
      (cause := some testCause)).createEffect
      (.permission (some p0) (.playFromExile exTwoIds[1]! { player := p0 }) .untilEndOfTurn)
      (cause := some testCause)
  let gExTwoDone := gExTwo.expireMatching fun s =>
    match s with | .permission _ (.playFromExile _ _) _ => true | _ => false
  let gUntSbaBase :=
    (gFight0.record (GameEvent.tapped gFight0.turnNumber (gFight0.snapshot (gFight0.object! fSrcId)) true (cause := testCause))).change
      (.pending (.chooseReplacement p0 #[sphReplA, sphReplB]))
  let gUntSba := gUntSbaBase.untapPermanent (gUntSbaBase.object! fSrcId) (cause := some testCause)
  let tapPickRes :=
    gFight0.payCostPick p0 none none (.custom (.tapObjects (.exact 1) (.hasType .creature))) #[fSrcId]
  let minorFixesOk :=
    (gExTwoDone.log.filter (·.endsWith "can no longer be played from exile")).size == 2 &&
    (gUntSba.object! fSrcId).status.tapped &&
    (gUntSba.tasks.any fun | .work (.untapPermanent ..) => true | _ => false) &&
    (match tapPickRes with
     | .ok gTap => (gTap.object! fSrcId).isOnBattlefield && (gTap.object! fSrcId).status.tapped
     | .error _ => false)
  mustHold "2d_pfeBoundaries" pfeBoundariesOk &&
  mustHold "2.replay" (replayOk #[gLowerEmit]) &&
  mustHold "2e_contObjId" contObjIdOk &&
  mustHold "2.replay" (replayOk #[gRemapRev]) &&
  mustHold "2f_minorFixes" minorFixesOk &&
  mustHold "2.replay" (replayOk #[gExTwoDone]) &&
  mustHold "2.replay" (replayOk #[gUntSba])

end Part26G2

end Phase60Item2EventAlignment

/-! ### Phase 60 Item 3: static-granted `.grantStatic` self-execution, expanded `Decayed`
end-of-combat sacrifice & `Myriad` non-defending-opponent end-of-combat exile, `PerObjHistState`
`.stack` `fd` / multi-player `.goaded` / Ring-bearer re-choice & control-change & `.ringTempted` /
`.command` emblem `rc?`, `wardCostsOn` face-down `.stack` Ward / `activatedAbilitiesOf` `.stack`
Morph / `coreSorceryTimingOk` Layer-6 statics / `.lki` face-down zone gate / `specAnyObjId`
`.playerRule`, and Layer-6 Flashback/Morph/Sneak + `applyKickerToProposed` `noSourceSentinelId` &
single-pass Layer-3 -/
section Phase60Item3EventAlignment

namespace Part26G3

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def g0 := emptyHand miniAfterDraw p0

private def g3 := g0.change (.addPlayer { id := p2, name := "Liliana" })

-- 3a. Static-granted `.grantStatic` self-execution on recipient `o` (both `currentKeywords`
--     fast path `kwOnly == true` AND full `evalLayer6`).
private def selfFlyStatic : StaticAbility :=
  .continuous none { zones := .battlefield, pred := .sameAs .this } (.grantKeywords #[Keyword.flying])

private def grantStaticLord : CardDef := {
  name := "P60i3 GrantStaticLord"
  types := #[.enchantment]
  staticAbilities := #[
    .continuous none { zones := .battlefield, pred := .all #[.controlledBy .you, .hasType .creature] }
      (.grantStatic #[selfFlyStatic])
  ]
}

private def gGs := addPermanent (addPermanent g0 grantStaticLord p0 p0) bear p0 p0

private def gsBearId := (gGs.permanentsOf p0).find? (·.name == bear.name) |>.get!.id

-- 3c. Authoritative state checks for face-down stack Morph, multi-player goad, Ring-bearer,
--     and `.command` emblem creation (replaces retired `mkHistoricalGameAt` checks):
private def morphDef : CardDef := {
  creature "P60i3 MorphCard" (ManaCost.ofGenericAndColor 3 .green) #[.beast] 4 4 with
  keywords := #[.morph (CostSpec.ofItems #[.mana (ManaCost.ofGeneric 2)])]
}

private def gStackFd0 := insertObject g0 morphDef p0 .stack

private def stFdId := (gStackFd0.objects.find? (fun o => o.zone == .stack)).get!.id

private def gStackFd1 := gStackFd0.record (GameEvent.turnedFaceDown gStackFd0.turnNumber (gStackFd0.snapshot (gStackFd0.object! stFdId)) (cause := testCause))

#guard
  let grantStaticSelfExecOk :=
    (gGs.currentKeywords (gGs.object! gsBearId)).contains Keyword.flying &&
    !(gGs.staticAbilities (gGs.object! gsBearId)).isEmpty
  -- 3b. Expanded `Decayed` creates `.endOfCombatSacrifice` (no leaked command emblem) and
  --     sacrifices at `.endOfCombat`; expanded `Myriad` excludes defending player and creates
  --     `.endOfCombatExile` delayed trigger that exiles at `.endOfCombat`!
  let decayedDef : CardDef := {
    creature "P60i3 DecayedZombie" ManaCost.zero #[.zombie] 2 2 with
    keywords := #[.simple .decayed]
  }
  let gDec0 := addPermanent g0 decayedDef p0 p0
  let decId := (gDec0.permanentsOf p0).find? (·.name == decayedDef.name) |>.get!.id
  let decTrig := (gDec0.triggeredAbilities (gDec0.object! decId))[0]!
  let gDecResolved := gDec0.applyUnifiedAbility p0 decTrig.effect #[] (some decId)
  let gDecEoc := gDecResolved.beginStep .endOfCombat
  let gDecAfter := if !gDecEoc.stack.isEmpty then gDecEoc.resolveTop else gDecEoc
  let myriadDef : CardDef := {
    creature "P60i3 MyriadKnight" ManaCost.zero #[.knight] 3 3 with
    keywords := #[.simple .myriad]
  }
  -- 2-player game: defending player is `p1`, so NO other opponent exists -> Myriad creates 0 tokens!
  let gMyr2p0 := addPermanent g0 myriadDef p0 p0
  let myr2Id := (gMyr2p0.permanentsOf p0).find? (·.name == myriadDef.name) |>.get!.id
  let gMyr2Atk := gMyr2p0.record (GameEvent.attacked gMyr2p0.turnNumber p0 (gMyr2p0.snapshot (gMyr2p0.object! myr2Id)) p1)
  let myr2Trig := (gMyr2Atk.triggeredAbilities (gMyr2Atk.object! myr2Id))[0]!
  let gMyr2Res := gMyr2Atk.applyUnifiedAbility p0 myr2Trig.effect #[] (some myr2Id)
  -- 3-player game: attacking `p1` creates 1 token for `p2` and registers `.endOfCombatExile`!
  let gMyr3p0 := (addPermanent g3 myriadDef p0 p0).record (GameEvent.stepBegan g3.turnNumber .declareAttackers)
  let myr3Id := (gMyr3p0.permanentsOf p0).find? (·.name == myriadDef.name) |>.get!.id
  let gMyr3Atk := gMyr3p0.record (GameEvent.attacked gMyr3p0.turnNumber p0 (gMyr3p0.snapshot (gMyr3p0.object! myr3Id)) p1)
  let myr3Trig := (gMyr3Atk.triggeredAbilities (gMyr3Atk.object! myr3Id))[0]!
  let gMyr3Res := gMyr3Atk.applyUnifiedAbility p0 myr3Trig.effect #[] (some myr3Id)
  let gMyr3Accept :=
    match gMyr3Res.pending with
    | .resolutionChoice q _ => mustApply gMyr3Res q .accept
    | _ => gMyr3Res
  let gMyr3Tok :=
    match gMyr3Accept.pending with
    | .resolutionChoice q ch => mustApply gMyr3Accept q (defaultChoiceAction gMyr3Accept q ch)
    | _ => gMyr3Accept
  let gMyr3Eoc := gMyr3Tok.beginStep .endOfCombat
  let gMyr3After := if !gMyr3Eoc.stack.isEmpty then gMyr3Eoc.resolveTop else gMyr3Eoc
  let decayedAndMyriadOk :=
    gDecResolved.delayedTriggers.any (fun dt => dt.kind == .endOfCombatSacrifice decId) &&
    !(gDecResolved.objects.any (·.zone == .command)) &&
    !(gDecAfter.findObject? decId).any (·.isOnBattlefield) &&
    gMyr2Res.pending == .none &&
    (gMyr2Res.permanentsOf p0).size == 1 &&
    gMyr3Tok.delayedTriggers.any (fun dt => match dt.kind with | .endOfCombatExile _ => true | _ => false) &&
    (gMyr3Tok.permanentsOf p0).size == 2 &&
    (gMyr3After.permanentsOf p0).size == 1
  mustHold "3a_grantStaticSelfExec" grantStaticSelfExecOk &&
  mustHold "3b_decayedAndMyriad" decayedAndMyriadOk &&
  mustHold "3.replay" (replayOk #[gDecAfter]) &&
  mustHold "3.replay" (replayOk #[gMyr2Res]) &&
  mustHold "3.replay" (replayOk #[gMyr3After])

#guard
  let gStackFd2 := gStackFd1.record (GameEvent.turnedFaceUp gStackFd1.turnNumber (gStackFd1.snapshot (gStackFd1.object! stFdId)) (cause := testCause))
  let gGoad0 := addPermanent g3 bear p0 p0
  let goadId := (gGoad0.permanentsOf p0).find? (·.name == bear.name) |>.get!.id
  let gGoad1 := gGoad0.record (GameEvent.designation gGoad0.turnNumber (gGoad0.snapshot (gGoad0.object! goadId)) (.goaded p1 true) true testCause)
  let gGoad1Dup := gGoad1.record (GameEvent.designation gGoad1.turnNumber (gGoad1.snapshot (gGoad1.object! goadId)) (.goaded p1 true) true testCause)
  let gGoad1Perm := gGoad1Dup.record (GameEvent.designation gGoad1Dup.turnNumber (gGoad1Dup.snapshot (gGoad1Dup.object! goadId)) (.goaded p1 false) true testCause)
  let gGoad2 := gGoad1Perm.record (GameEvent.designation gGoad1Perm.turnNumber (gGoad1Perm.snapshot (gGoad1Perm.object! goadId)) (.goaded p2 true) true testCause)
  let gRing0 := addPermanent g0 bear p0 p0
  let ringId := (gRing0.permanentsOf p0).find? (·.name == bear.name) |>.get!.id
  let gRing1 := gRing0.setRingBearer p0 ringId
  let gRing2 := (gRing1.setRingBearer p0 ringId).record
    (GameEvent.ringTempted gRing1.turnNumber p0 (some ringId) 2 (cause := some testCause))
  let gRingCtrl :=
    (gRing2.createEffect (.control ringId p1) (cause := some testCause)).checkSBA
  let embDef : CardDef := { name := "P60i3 Emblem", types := #[] }
  let embId : ObjectId := ⟨g0.nextObjectId⟩
  let embObj : GameObject := {
    id := embId, printed := embDef, owner := p0, controller := some p0, zone := .command,
    timestamp := g0.timestamp + 1
  }
  let gEmb1 := g0.record (GameEvent.created g0.turnNumber p0 (g0.snapshot embObj) (cause := testCause))
  let gEmb2 := gEmb1.gainLife p0 1 (cause := some testCause)
  let histLkiOk :=
    (gStackFd1.object! stFdId).status.faceDown &&
    gStackFd1.name (gStackFd1.object! stFdId) == "" &&
    !(gStackFd2.object! stFdId).status.faceDown &&
    (gGoad1.object! goadId).status.goaded &&
    (gGoad1.object! goadId).status.goadedBy == #[p1] &&
    (gGoad1.object! goadId).status.goadedUntilNextTurnOf == #[p1] &&
    (gGoad1Dup.object! goadId).status.goaded &&
    (gGoad1Dup.object! goadId).status.goadedBy == #[p1] &&
    (gGoad1Dup.object! goadId).status.goadedUntilNextTurnOf == #[p1] &&
    (gGoad1Perm.object! goadId).status.goaded &&
    (gGoad1Perm.object! goadId).status.goadedBy == #[p1] &&
    (gGoad1Perm.object! goadId).status.goadedUntilNextTurnOf == #[] &&
    (gGoad2.object! goadId).status.goadedBy == #[p1, p2] &&
    (gRing1.player p0).ringBearerId == some ringId &&
    (gRing2.player p0).ringBearerId == some ringId &&
    (gRingCtrl.player p0).ringBearerId == none &&
    (gEmb2.object! embId).controller == some p0
  mustHold "3c_histLki" histLkiOk &&
  mustHold "3.replay" (replayOk #[gStackFd2]) &&
  mustHold "3.replay" (replayOk #[gGoad2]) &&
  mustHold "3.replay" (replayOk #[gRingCtrl]) &&
  mustHold "3.replay" (replayOk #[gEmb2])

#guard
  -- 3d. `wardCostsOn` face-down `.stack` Ward, `activatedAbilitiesOf` `.stack` Morph exclusion,
  --     `coreSorceryTimingOk` Layer-6 static, `.lki` face-down zone gate, and `.playerRule`
  --     `srcId?` proposal-reversal tracking (`specAnyObjId`)!
  let gStackWard :=
    gStackFd1.createEffect
      (.layered (.objects #[stFdId]) (.abilities { keywords := #[.ward (CostSpec.ofItems #[.mana (ManaCost.ofGeneric 2)])] } .none) .untilEndOfTurn)
      (cause := some testCause)
  let wardOnStackFd := gStackWard.wardCostsOn (gStackWard.object! stFdId)
  let actOnStackFd := gStackFd1.activatedAbilitiesOf (gStackFd1.object! stFdId)
  let sorcDef : CardDef := {
    name := "P60i3 SlowSorc", manaCost := ManaCost.ofGeneric 1, types := #[.sorcery]
    spellAbility := some { effect := Effect.gainLife 1 }
  }
  let selfFlashStatic : StaticAbility :=
    .ruleModifying none (.play (.castAsThoughFlash .you .anyObject true none))
  let gSorc0 :=
    ((insertObject g0 sorcDef p0 (.hand p0)).record (GameEvent.stepBegan g0.turnNumber .combatDamage)).record
      (GameEvent.manaAdded g0.turnNumber p0 #[{ mana := .colorless }])
  let sorcHandId := (gSorc0.player p0).hand.back!
  let gSorcFlash :=
    gSorc0.createEffect
      (.layered (.objects #[sorcHandId]) (.abilities { staticAbilities := #[selfFlashStatic] } .none) .untilEndOfTurn)
      (cause := some testCause)
  let fdExileEo : EventObject := {
    id := some ⟨888⟩, owner := p0, zone := .exile, name := "VisibleExile",
    printed := some { bear with name := "VisibleExile", manaCost := ManaCost.ofGeneric 4 },
    manaValue := 4, keywords := #[Keyword.flying], faceDown := true
  }
  let fdLkiObj := lkiEventObjectAsGameObject fdExileEo
  let protRuleSpec : ContinuousEffectSpec :=
    .playerRule p0 (.protectionFrom (.color (.literal .red)) (some gsBearId) (some p0)) .untilEndOfTurn
  let gProtRuleProp :=
    ((gGs.pushProposalScope p0 (.spell true)).change
      (.proposedSpell (some {
        caster := p0, cost := ManaCost.ofColor .red, spellId := gsBearId,
        original := gGs.object! gsBearId,
        originalSnapshot := gGs.snapshot (gGs.object! gsBearId) }))).createEffect
      protRuleSpec (cause := some testCause)
  let gProtRuleRev := gProtRuleProp.reverseProposedSpell (resumeContinuation := false)
  let faceDownAndFastPathOk :=
    wardOnStackFd.size == 1 &&
    actOnStackFd.isEmpty &&
    !gSorc0.timingAllowsCast p0 sorcDef (card? := some (gSorc0.object! sorcHandId)) &&
    gSorcFlash.timingAllowsCast p0 sorcDef (card? := some (gSorcFlash.object! sorcHandId)) &&
    fdLkiObj.printed.name == "" &&
    fdLkiObj.printed.types.isEmpty &&
    EvalExpr.viewManaCost g0 (.lki fdExileEo) == ManaCost.ofGeneric 4 &&
    EvalExpr.viewHasKeyword g0 (.lki fdExileEo) (.simple .flying) &&
    gProtRuleRev.activeEffects.size == gGs.activeEffects.size
  mustHold "3d_faceDownAndFastPath" faceDownAndFastPathOk &&
  mustHold "3.replay" (replayOk #[gGs]) &&
  mustHold "3.replay" (replayOk #[gStackWard]) &&
  mustHold "3.replay" (replayOk #[gSorcFlash])

#guard
  -- 3e. Layer-6 Flashback (`Costs` + `Timing`), Layer-6 Morph (`mayPlayFromLibraryTop`),
  --     Layer-6 Sneak (`CastSpell.announceX`), and `applyKickerToProposed` `noSourceSentinelId`!
  let gySpellDef : CardDef := {
    name := "P60i3 GyBolt", manaCost := ManaCost.ofGenericAndColor 4 .red, types := #[.sorcery]
    spellAbility := some { effect := Effect.gainLife 1 }
  }
  let gyFlashbackLord : CardDef := {
    name := "P60i3 GyFlashbackLord", types := #[.enchantment]
    staticAbilities := #[
      .continuous none { zones := { zones := #[.graveyard], owner := .ofPlayer .you }, pred := .hasType .sorcery }
        (.grantKeywords #[.flashback (CostSpec.ofItems #[.mana (ManaCost.ofColor .red)])])
    ]
  }
  let gFb := insertObject (addPermanent g0 gyFlashbackLord p0 p0) gySpellDef p0 (.graveyard p0)
  let fbId := (gFb.player p0).graveyard.back!
  let fbObj := gFb.object! fbId
  let fbMana := gFb.playManaCost { fbObj with controller := some p0 } (gFb.baseCard fbObj)
  let libMorphLord : CardDef := {
    name := "P60i3 LibMorphLord", types := #[.enchantment]
    staticAbilities := #[
      .continuous none { zones := { zones := #[.library], owner := .ofPlayer .you }, pred := .hasType .sorcery }
        (.grantKeywords #[.morph (CostSpec.ofItems #[.mana (ManaCost.ofGeneric 2)])]),
      .ruleModifying none (.play (.mayPlayFrom .you .library (.hasType .creature) false))
    ]
  }
  let gLibMorph := insertObject (addPermanent g0 libMorphLord p0 p0) gySpellDef p0 (.library p0)
  let libTopObj := gLibMorph.object! (gLibMorph.player p0).library.back!
  let redTaxDef : CardDef := {
    name := "P60i3 RedTax", types := #[.enchantment]
    staticAbilities := #[
      .costModifier none (.spells .any (.hasColor (.literal .red))) (.increaseGeneric (.const 4))
    ]
  }
  let gMorphKick0 :=
    (insertObject (addPermanent g0 redTaxDef p0 p0) morphDef p0 (.hand p0)).record
      (GameEvent.manaAdded g0.turnNumber p0 #[{ mana := .colorless }, { mana := .colorless }])
  let mkHandId := (gMorphKick0.player p0).hand.back!
  let gMorphKickCol :=
    gMorphKick0.createEffect
      (.layered (.objects #[mkHandId]) (.colors .set (ColorSet.ofList [.red])) .indefinite)
      (cause := some testCause)
  let gMorphProposed := mustApply gMorphKickCol p0 (.cast mkHandId)
  let gMorphAnnounced := mustApply gMorphProposed p0 (.announceAlternativeCast true)
  let sneakXDef : CardDef := {
    creature "P60i3 SneakX" { symbols := #[.x, .colored .blue] } #[.ninja] 2 2 with
    types := #[.creature]
  }
  let sneakLordDef : CardDef := {
    name := "P60i3 SneakLord", types := #[.enchantment]
    staticAbilities := #[
      .continuous none { zones := { zones := #[.hand], owner := .ofPlayer .you }, pred := .hasType .creature }
        (.grantKeywords #[.sneak (CostSpec.ofItems #[.mana { symbols := #[.x, .colored .black] }])])
    ]
  }
  let gSneak0 :=
    (addPermanent (insertObject (addPermanent g0 sneakLordDef p0 p0) sneakXDef p0 (.hand p0)) bear p0 p0).record
      (GameEvent.stepBegan g0.turnNumber .declareBlockers)
  let snHandId := (gSneak0.player p0).hand.back!
  let snBearId := (gSneak0.permanentsOf p0).find? (·.name == bear.name) |>.get!.id
  let gSneakAtk :=
    gSneak0.record (GameEvent.attacked gSneak0.turnNumber p0 (gSneak0.snapshot (gSneak0.object! snBearId)) p1)
  let (gSneakStack, snStackId) := gSneakAtk.move snHandId .stack (some p0) (cause := some testCause)
  let gSneakProp :=
    (gSneakStack.pushProposalScope p0 (.spell true)).changes #[
      .proposedSpell (some {
        caster := p0, cost := { symbols := #[.x, .colored .black] },
        spellId := snStackId, original := gSneakAtk.object! snHandId,
        originalSnapshot := gSneakAtk.snapshot (gSneakAtk.object! snHandId),
        sneakAttacker := some snBearId }),
      .pending (.chooseX p0)
    ]
  let gSneakX := mustApply gSneakProp p0 (.chooseX 2)
  let layer6CastingOk :=
    gFb.mayPlayFromGraveyard p0 fbObj &&
    fbMana == ManaCost.ofColor .red &&
    gLibMorph.mayPlayFromLibraryTop p0 libTopObj &&
    gMorphAnnounced.proposedSpell.any (fun pr => pr.cost == ManaCost.ofGeneric 3) &&
    gSneakX.proposedSpell.any (fun pr => pr.cost == { symbols := #[.generic 2, .colored .black] })
  mustHold "3e_layer6Casting" layer6CastingOk &&
  mustHold "3.replay" (replayOk #[gFb]) &&
  mustHold "3.replay" (replayOk #[gLibMorph]) &&
  mustHold "3.replay" (replayOk #[gMorphAnnounced]) &&
  mustHold "3.replay" (replayOk #[gSneakX])

end Part26G3

end Phase60Item3EventAlignment

/-! ### Phase 60 Item 4: no-mana-cost `flashbackUntilEot` / taxed-without-alt `playManaCost`,
origin-zone Layer-6 Morph/Impending across `Part25.lean:917–938` & Layer-6
`beginResolutionCastTargets`, `solveHybridsPay` global multi-hybrid tier optimization, non-mana
`crewExcludesSelf`, `removeAnyNumberPlusOne` at `X = 0` & Layer-6 hand/gy mana abilities,
`PlayPermission.landsAllowed` `anyManaColor` & `mayCastStyle`, empty-option `defaultChoiceAction` /
`maxTimes == 0` / `.mayCastCards` `forcedPerm`, and `copyAndCast` `freeCast := false` /
`grantPlayPermToMoved` / `mayCastExiledElseDamage` / hand-graveyard `isDiscardableCard` -/
section Phase60Item4EventAlignment

namespace Part26G4

private def p0 : PlayerId := ⟨0⟩

private def g0 := emptyHand miniAfterDraw p0

#guard
  -- 4a. No-mana-cost `flashbackUntilEot` and taxed-without-alt `playManaCost` both return
  --     unpayable `ManaCost.empty` (CR 118.6 / 702.34a / 601.2f).
  let noCostSpell : CardDef := {
    name := "P60i4 NoCostSorc", manaCost := ManaCost.empty, types := #[.sorcery]
    spellAbility := some { effect := Effect.gainLife 1 }
  }
  let taxAllDef : CardDef := {
    name := "P60i4 TaxAll", types := #[.enchantment]
    staticAbilities := #[
      .costModifier none (.spells .any .anyObject) (.increaseGeneric (.const 1))
    ]
  }
  let gNc0 := insertObject (addPermanent g0 taxAllDef p0 p0) noCostSpell p0 (.graveyard p0)
  let ncId := (gNc0.player p0).graveyard.back!
  let gNcFb := gNc0.createEffect (ContinuousEffectSpec.flashbackUntilEot ncId) (cause := some testCause)
  let ncObj := gNcFb.object! ncId
  let noCostHolesOk :=
    gNcFb.playManaCost { ncObj with controller := some p0 } noCostSpell == ManaCost.empty &&
    gNc0.playManaCost { ncObj with controller := some p0 } noCostSpell == ManaCost.empty
  -- 4b. Origin-zone Layer-6 Morph/Impending stays visible after moving to `.stack` (opening
  --     `.chooseKicker p0` and casting face-down cleanly), AND `beginResolutionCastTargets`
  --     reads Layer-6 granted `kicker`!
  let morphGrantExDef : CardDef := {
    name := "P60i4 MorphGrantEx", types := #[.enchantment]
    staticAbilities := #[
      .continuous none { zones := { zones := #[.exile], owner := .ofPlayer .you }, pred := .hasType .creature }
        (.grantKeywords #[.morph (CostSpec.ofItems #[.mana (ManaCost.ofGeneric 2)])])
    ]
  }
  let bigBearDef : CardDef := creature "P60i4 BigBear" (ManaCost.ofGeneric 7) #[.bear] 5 5
  let gOrigMorph0 :=
    (insertObject (addPermanent g0 morphGrantExDef p0 p0) bigBearDef p0 .exile).record
      (GameEvent.manaAdded g0.turnNumber p0 #[{ mana := .colorless }, { mana := .colorless }, { mana := .colorless }])
  let bigExId := (gOrigMorph0.objects.find? (fun o => o.zone == .exile && o.name == bigBearDef.name)).get!.id
  let origMorphChoice : ResolutionChoice :=
    .castDuringResolution {
      eligible := #[bigExId]
      withoutPaying := false
      exileInstantSorceryInstead := false
      defaultTryCast := true
      agentTryCast := true
    }
  let gOrigMorphPrompt :=
    gOrigMorph0.change (.pending (.resolutionChoice p0 origMorphChoice))
  let gOrigMorphCast :=
    mustApply gOrigMorphPrompt p0 (defaultChoiceAction gOrigMorphPrompt p0 origMorphChoice)
  let gOrigMorphFaceDown := mustApply gOrigMorphCast p0 (.announceAlternativeCast true)
  let kickerLordDef : CardDef := {
    name := "P60i4 KickerLord", types := #[.enchantment]
    staticAbilities := #[
      .continuous none { zones := { zones := #[.stack], owner := .ofPlayer .you }, pred := .hasType .instant }
        (.grantKeywords #[.kicker (CostSpec.ofItems #[.mana (ManaCost.ofGeneric 1)])])
    ]
  }
  let plainInst : CardDef := {
    name := "P60i4 PlainInst", manaCost := ManaCost.zero, types := #[.instant]
    spellAbility := some { effect := Effect.gainLife 1 }
  }
  let gResKick0 := insertObject (addPermanent g0 kickerLordDef p0 p0) plainInst p0 .exile
  let resKickId := (gResKick0.objects.find? (fun o => o.zone == .exile && o.name == plainInst.name)).get!.id
  let gResKickPrompt := gResKick0.castAsPartOfResolution p0 resKickId (withoutManaCost := true)
  let originMorphAndResKickOk :=
    gOrigMorphCast.pending == .chooseAlternativeCast p0 .morph &&
    gOrigMorphFaceDown.proposedSpell.any (fun pr => (gOrigMorphFaceDown.object! pr.spellId).status.faceDown) &&
    gResKickPrompt.pending == .chooseKicker p0
  mustHold "4a_noCostHoles" noCostHolesOk &&
  mustHold "4.replay" (replayOk #[gNcFb]) &&
  mustHold "4b_originMorphAndResKick" originMorphAndResKickOk &&
  mustHold "4.replay" (replayOk #[gOrigMorphFaceDown]) &&
  mustHold "4.replay" (replayOk #[gResKickPrompt])

#guard
  -- 4c. `solveHybridsPay` global multi-hybrid tier optimization:
  --     cost `{U/W}{U/B}`, pool `{W}(restricted), {U}(restricted), {B}(unrestricted)` spends
  --     BOTH restricted `{W}` (for `{U/W}`) and restricted `{U}` (for `{U/B}`), leaving `{B}`!
  let hybridCost : ManaCost := { symbols := #[.hybrid .blue .white, .hybrid .blue .black] }
  let restr : ManaSpendRestriction := .onlyForSpells (.hasType .instant)
  let pool : ManaPool := {
    units := #[
      { mana := .colored .white, restriction := some restr },
      { mana := .colored .blue, restriction := some restr },
      { mana := .colored .black }
    ]
  }
  let spendCtx : ManaSpend := { spell := true, types := #[.instant] }
  let globalHybridOk :=
    match pool.payUnits? hybridCost spendCtx with
    | some (remPool, _) => remPool.units == #[{ mana := .colored .black }]
    | none => false
  -- 4d. Non-mana `crewExcludesSelf`: custom `.tapObjects (.totalPowerAtLeast 2)` WITHOUT
  --     `.otherThan .this` allows a 2/2 creature to tap itself when `!ab.cost.tap`!
  let selfCrewDef : CardDef := {
    creature "P60i4 SelfCrew" ManaCost.zero #[.bear] 2 2 with
    activatedAbilities := #[{
      cost := CostSpec.ofItems #[.tapObjects (.totalPowerAtLeast (.const 2)) (.all #[.hasType .creature, .tapped false, .controlledBy .you])]
      effect := Effect.gainLife 2
    }]
  }
  let gSelfCrew0 := addPermanent g0 selfCrewDef p0 p0
  let selfCrewId := (gSelfCrew0.permanentsOf p0).find? (·.name == selfCrewDef.name) |>.get!.id
  let gSelfCrewPrompt := mustApply gSelfCrew0 p0 (.activate selfCrewId 0)
  let gSelfCrewDone :=
    match gSelfCrewPrompt.pending with
    | .resolutionChoice q ch => mustApply gSelfCrewPrompt q (defaultChoiceAction gSelfCrewPrompt q ch)
    | _ => gSelfCrewPrompt
  let selfCrewOk :=
    (match gSelfCrewPrompt.pending with | .resolutionChoice _ (.payProposalCost _ (.crew ..)) => true | _ => false) &&
    gSelfCrewDone.pending == .none &&
    (gSelfCrewDone.object! selfCrewId).status.tapped &&
    !gSelfCrewDone.stack.isEmpty
  -- 4e. `removeAnyNumberPlusOne` usable at `X = 0` (`LandsAndMana.hasUsableNonPlainManaAbility`) &
  --     Layer-6 hand/graveyard mana abilities (`LandsAndMana.hasUsableNonPlainManaAbility`)!
  let zeroPlusOneManaDef : CardDef := {
    name := "P60i4 ZeroPlusOneMana", types := #[.artifact]
    activatedAbilities := #[{
      cost := CostSpec.ofItems #[.tapSelf, .removeCounters .anyNumber (some .plusOnePlusOne) .self]
      effect := Effect.addMana #[.colored .green]
    }]
  }
  let gZpo0 := addPermanent g0 zeroPlusOneManaDef p0 p0
  let zpoId := (gZpo0.permanentsOf p0).find? (·.name == zeroPlusOneManaDef.name) |>.get!.id
  let zpoProp : ProposedSpell := {
    caster := p0
    cost := ManaCost.ofColor .green
    spellId := zpoId
    original := gZpo0.object! zpoId
    originalSnapshot := gZpo0.snapshot (gZpo0.object! zpoId)
    sourceId := some zpoId
    removePlusOneX := true
  }
  let handManaGrantDef : CardDef := {
    name := "P60i4 HandManaGrant", types := #[.enchantment]
    staticAbilities := #[
      .continuous none { zones := { zones := #[.hand], owner := .ofPlayer .you }, pred := .hasType .creature }
        (.grantActivated #[{
          cost := CostSpec.ofItems #[.exile (.exact 1) .yourHand .self]
          effect := Effect.addMana #[.colored .red]
        }])
    ]
  }
  let gHandMana0 := insertObject (addPermanent g0 handManaGrantDef p0 p0) bear p0 (.hand p0)
  let zeroPlusAndHandManaOk :=
    gZpo0.hasUsableNonPlainManaAbility p0 &&
    gZpo0.hasUsableNonPlainManaAbility p0 (prop? := some zpoProp) &&
    gHandMana0.hasUsableNonPlainManaAbility p0
  mustHold "4c_globalHybrid" globalHybridOk &&
  mustHold "4d_selfCrew" selfCrewOk &&
  mustHold "4.replay" (replayOk #[gSelfCrewDone]) &&
  mustHold "4e_zeroPlusAndHandMana" zeroPlusAndHandManaOk &&
  mustHold "4.replay" (replayOk #[gZpo0]) &&
  mustHold "4.replay" (replayOk #[gHandMana0])

#guard
  -- 4f. `PlayPermission.landsAllowed` preserved with `anyManaColor := true` AND set to
  --     `!mayCastStyle` in `exileTopForPlayLoop`!
  let gExLandPlay0 := insertObject (insertObject g0 forest p0 .exile) mountain p0 .exile
  let gExLandAnyMana :=
    gExLandPlay0.applyUnified p0
      { body := .stack (.mayCastOrPlay (.inZones { zones := #[.exile], owner := .any } .anyObject)
          { duration := .untilEndOfTurn, anyManaColor := true, landsAllowed := true, freeCast := false }) } #[]
  let exLandPermCount :=
    (gExLandAnyMana.activeEffects.filter fun (_, s) =>
      match s with | .permission _ (.playFromExile _ pm) _ => pm.landsAllowed && pm.anyMana | _ => false).size
  let gExTopCast0 := insertObject g0 bear p0 (.library p0)
  let gExTopCast := gExTopCast0.applyUnified p0
    { body := .moveZone (.topOfLibrary .you (.const 1)) .exile .exile
        { grantPlayPerm? := some { duration := .untilEndOfTurn, landsAllowed := false } } } #[]
  let exTopCastPerm :=
    gExTopCast.activeEffects.findSome? fun (_, s) =>
      match s with | .permission _ (.playFromExile _ pm) _ => some pm | _ => none
  let gExTopLandCast0 := insertObject g0 forest p0 (.library p0)
  let gExTopLandCast := gExTopLandCast0.applyUnified p0
    { body := .moveZone (.topOfLibrary .you (.const 1)) .exile .exile
        { grantPlayPerm? := some { duration := .untilEndOfTurn, landsAllowed := false } } } #[]
  let landsAllowedFixOk :=
    exLandPermCount == 2 &&
    exTopCastPerm.any (!·.landsAllowed) &&
    !gExTopLandCast.activeEffects.any fun (_, s) =>
      match s with | .permission _ (.playFromExile ..) _ => true | _ => false
  mustHold "4f_landsAllowedFix" landsAllowedFixOk &&
  mustHold "4.replay" (replayOk #[gExLandAnyMana]) &&
  mustHold "4.replay" (replayOk #[gExTopCast])

#guard
  -- 4g. Empty-option `defaultChoiceAction` vs `answerResolutionChoice` (all 6 arms),
  --     `chooseBool` with `maxTimes == 0`, and `castDuringResolution` `forcedPerm`!
  let emptyChoices : Array ResolutionChoice := #[
    .chooseOption (.mode (.interp false "top" none true 0 none) #[] "choose an alliance mode"),
    .chooseOption (.mode (.interp false "top" none false 0 none) #[] "choose a mode"),
    .chooseOption (.mode (.stackTriggerUnused ⟨99996⟩ none false) #[] "choose an unused mode"),
    .chooseOption (.mode (.stackTrigger ⟨99996⟩ 0 1 #[]) #[] "choose up to 1 mode"),
    .chooseObjects {
      candidates := #[]
      prompt := "choose an Army to amass Orcs 1"
      policy := .range 0 1 true
      defaultPick := .newest
      action := .amassArmy .orc 1 none
      liveZone? := some .battlefield
    },
    .chooseObjects {
      candidates := #[]
      prompt := "choose an object to copy"
      policy := .range 1 1 false
      defaultPick := .first 1
      action := .createTokenCopy #[] 1 false false none #[] none none #[]
      autoResolveOnSingle := true
    }
  ]
  let emptyDeclineAllOk :=
    emptyChoices.all fun ch =>
      let gP := g0.change (.pending (.resolutionChoice p0 ch))
      let act := defaultChoiceAction gP p0 ch
      match gP.apply p0 act with
      | .ok gDone => gDone.pending == .none
      | .error _ => false
  let gRefZero :=
    g0.record (GameEvent.manaAdded g0.turnNumber p0 #[{ mana := .colorless }])
  let refZeroCh : ResolutionChoice :=
    .chooseBool "may pay {1} up to 0 times"
      (cost? := some (CostSpec.ofMana (ManaCost.ofGeneric 1)))
      (maxTimes := 0)
      (defaultAns := .acceptIfPayable)
  let refZeroAct := defaultChoiceAction gRefZero p0 refZeroCh
  let morphLandDef : CardDef := {
    name := "P60i4 ForcedMorphLand", manaCost := ManaCost.empty, types := #[.land]
    keywords := #[.morph (CostSpec.ofItems #[.mana (ManaCost.ofGeneric 2)])]
  }
  let gForced0 :=
    (insertObject g0 morphLandDef p0 .exile).record
      (GameEvent.manaAdded g0.turnNumber p0 #[{ mana := .colorless }, { mana := .colorless }, { mana := .colorless }])
  let forcedExId := (gForced0.objects.find? (fun o => o.zone == .exile && o.name == morphLandDef.name)).get!.id
  let gForced1 :=
    gForced0.createEffect
      (.permission (some p0) (.playFromExile forcedExId { player := p0, withoutManaCost := true }) .untilEndOfTurn)
      (cause := some testCause)
  let forcedChoice : ResolutionChoice :=
    .castDuringResolution {
      eligible := #[forcedExId]
      withoutPaying := false
      exileInstantSorceryInstead := false
      defaultTryCast := true
      agentTryCast := true
    }
  let gForcedPrompt := gForced1.change (.pending (.resolutionChoice p0 forcedChoice))
  let forcedDefAct := defaultChoiceAction gForcedPrompt p0 forcedChoice
  let gForcedCast := mustApply gForcedPrompt p0 forcedDefAct
  let forcedManualErr :=
    match gForcedPrompt.apply p0 (.cast forcedExId) with
    | .error _ => true
    | .ok _ => false
  let choiceSoundnessOk :=
    emptyDeclineAllOk &&
    (match refZeroAct with | .decline => true | _ => false) &&
    (match forcedDefAct with | .decline => true | _ => false) &&
    forcedManualErr &&
    gForcedCast.pending == .none
  mustHold "4g_choiceSoundness" choiceSoundnessOk &&
  mustHold "4.replay" (replayOk #[gForcedCast])

#guard
  -- 4h. `copyAndCast` `freeCast := false` (both single-copy & multi-copy `castDuringResolution`
  --     require paying mana!) and hand/graveyard `isDiscardableCard`!
  let paidCopySpell : CardDef := {
    name := "P60i4 PaidCopySpell", manaCost := ManaCost.ofGenericAndColor 1 .blue, types := #[.instant]
    spellAbility := some { effect := Effect.gainLife 2 }
  }
  let gCopySingle0 := insertObject g0 paidCopySpell p0 .exile
  let gCopySinglePrompt :=
    gCopySingle0.applyUnified p0
      { body := .stack (.mayCastOrPlay (.inZones { zones := #[.exile], owner := .any } .anyObject)
          { duration := .untilEndOfTurn, copyAndCast := true, freeCast := false, maxCasts? := some 1 }) } #[]
  let gCopySingleAccept :=
    match gCopySinglePrompt.pending with
    | .resolutionChoice q (.castDuringResolution { cleanup := .ceaseCopy, .. }) => mustApply gCopySinglePrompt q .accept
    | _ => gCopySinglePrompt
  let gCopyMulti0 := insertObject (insertObject g0 paidCopySpell p0 .exile) paidCopySpell p0 .exile
  let gCopyMultiPrompt :=
    gCopyMulti0.applyUnified p0
      { body := .stack (.mayCastOrPlay (.inZones { zones := #[.exile], owner := .any } .anyObject)
          { duration := .untilEndOfTurn, copyAndCast := true, freeCast := false }) } #[]
  let gCopyMultiCast :=
    match gCopyMultiPrompt.pending with
    | .resolutionChoice q (.castDuringResolution { eligible := ids, cleanup := .multiFreeCopies .., .. }) =>
      mustApply gCopyMultiPrompt q (.cast ids[0]!)
    | _ => gCopyMultiPrompt
  let nonCardTok : CardDef := {
    creature "P60i4 NonCardTok" ManaCost.empty #[.goblin] 1 1 with
    isToken := true
  }
  let (gTokZone0, tokObj) := g0.createOneToken p0 nonCardTok (cause := some testCause)
  let (gTokGy, tokGyId) := gTokZone0.move tokObj.id (.graveyard p0) none (cause := some testCause)
  let (gTokHand0, tokObj2) := g0.createOneToken p0 nonCardTok (cause := some testCause)
  let (gTokHand, _) := gTokHand0.move tokObj2.id (.hand p0) none (cause := some testCause)
  -- `grantPlayPermToMoved` skips non-castable tokens moved to exile:
  let gTokExGrant :=
    gTokZone0.applyUnified p0
      { body := .moveZone (.inZones .battlefield (.isToken true)) .exile .exile
          { grantPlayPerm? := some { duration := .untilEndOfTurn, landsAllowed := true } } } #[]
  -- `putToBattlefieldLoop` (`onlyFoodArtifact := true`) skips non-card tokens in graveyard (CR 111.8):
  let gTokFoodPut := gTokGy.putToBattlefieldLoop p0 #[tokGyId] (onlyFoodArtifact := true)
  -- `mayCastOrPlay` (`castNow := true`) respects `perm.filter?` and `perm.maxTotalManaValue?`:
  let gElseDmg0 := insertObject g0 paidCopySpell p0 .exile
  let gElseDmgFiltered :=
    gElseDmg0.applyUnified p0
      { body := .bind ⟨3⟩
          (.stack (.mayCastOrPlay (.inZones { zones := #[.exile], owner := .any } .anyObject)
            { duration := .untilEndOfTurn, castNow := true, filter? := some (.hasType .creature),
              maxTotalManaValue? := some (.const 1) }))
          (.ifCond (.not (.stepSucceeded ⟨3⟩))
            (.damage (.deal .this (.players (.matching .opponent .any)) (.const 2) {}))
            .noop) } #[]
  let copyAndDiscardableOk :=
    gCopySingleAccept.pending == .activateManaAbilities p0 &&
    gCopySingleAccept.proposedSpell.any (fun pr => pr.cost == ManaCost.ofGenericAndColor 1 .blue) &&
    gCopyMultiCast.pending == .activateManaAbilities p0 &&
    gCopyMultiCast.proposedSpell.any (fun pr => pr.cost == ManaCost.ofGenericAndColor 1 .blue) &&
    gTokGy.gyCreatureCards p0 == 0 &&
    EvalExpr.evalValue gTokGy { controller := p0 } (.playerMetric .graveyardSize .you) == 0 &&
    EvalExpr.evalValue gTokHand { controller := p0 } (.playerMetric .handSize .you) == 0 &&
    (EvalExpr.evalObjects gTokGy { controller := p0 } (.inZones { zones := #[.graveyard], owner := .ofPlayer .you } .anyObject)).isEmpty &&
    (EvalExpr.evalObjects gTokHand { controller := p0 } (.inZones { zones := #[.hand], owner := .ofPlayer .you } .anyObject)).isEmpty &&
    !(gTokExGrant.activeEffects.any fun (_, s) => match s with | .permission _ (.playFromExile _ _) _ => true | _ => false) &&
    (gTokFoodPut.permanentsOf p0).isEmpty &&
    gElseDmgFiltered.pending == .none &&
    (gElseDmgFiltered.player ⟨1⟩).life == (18 : Int)
  mustHold "4h_copyAndDiscardable" copyAndDiscardableOk &&
  mustHold "4.replay" (replayOk #[gCopySingleAccept]) &&
  mustHold "4.replay" (replayOk #[gCopyMultiCast]) &&
  mustHold "4.replay" (replayOk #[gTokGy]) &&
  mustHold "4.replay" (replayOk #[gTokHand]) &&
  mustHold "4.replay" (replayOk #[gTokExGrant]) &&
  mustHold "4.replay" (replayOk #[gTokFoodPut]) &&
  mustHold "4.replay" (replayOk #[gElseDmgFiltered])

end Part26G4

end Phase60Item4EventAlignment

end Mtg.Engine.EventTests.Shard2

-- Merged from Part27.lean
namespace Mtg.Engine.EventTests.Shard3
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Game
open Mtg.Engine.Tests

/- ### Phase 61 Item 1: `probeRestorePendingCore.afterFlushed` `.seq` ordering / multi-entry
`outerPendingReplacements` / cycle `queued` parity, recursive `isManaAbilityContinuation` &
left-nested `.seq (.seq a b) c` `openedNewPrompt` probes, `hasNestedManaAbilityPostStep` /
`advanceProbeOnResumeCore` nested-checkpoint reversal across the 7 `resume*AfterLeave`/
`afterTriggerTargetsChosen` post-steps and 6 proposal-completion leaves while keeping
`.payCostPickItems`/`.finishActivationExtraCosts`/`.finishResolutionChoice`/`.receivePriority`/
`.afterWardResolved` on `(false, gCur)`, `PostStep.emitExpiredPlayFromExileFrom.isPurePostLog`,
`prepareReverseInRestorePending` deferred idle priority, CR 117.3b–c `resolutionCast` vs
non-resolution `Casting.lean:1417` & `poppedTail?` priority stashes, semantic
`ensureEndsWithFinishResolutionChoice`/`chainProposalOuterCont` checks, and CR 601.2h Teamwork
total-power revalidation -/
section Phase61Item1EventAlignment

namespace Part27G1

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def g3 := miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })

-- 1c. Nested mana-ability `.proposalScope` reversal across the 10 direct reversing `WorkStep`
--     leaves (dropping speculative tails above `.proposalScope`) and the 3 trigger-mode
--     `resume*TriggerModesAfterLeave` leaves (reversing at the `.proposalScope` boundary),
--     while non-reversing drivers/work keep a live proposal and run subsequent work!
private def nonActSpell : CardDef := {
  name := "P61i1 NonActInstant"
  manaCost := ManaCost.ofColor .blue
  types := #[.instant]
  spellAbility := some { effect := Effect.gainLife 2 }
}

private def gNonAct0 :=
  (insertObject (emptyHand g3 p0) nonActSpell p1 (.hand p1)).change (.priority p1)

private def naHandId := (gNonAct0.player p1).hand.back!

-- 1e. Deferred idle priority on proposal reversal: when an action occurred during proposal
--     casting, reversing inside `.restorePending` over an enclosing `.driver (.receivePriority p2)`
--     or `.driver .finishResolution` emits `EngineChange.priority` EXACTLY ONCE (no duplicate)!
private def gNonActWithP2 := gNonAct0.pushTask (.driver (.receivePriority p2))

private def gOuterPropP2 := mustApply gNonActWithP2 p1 (.cast naHandId)

private def outerSpellIdP2 := gOuterPropP2.proposedSpell.get!.spellId

private def gUnrevGoneP2 :=
  (((gOuterPropP2.gainLife p0 1 (cause := some testCause)).change (.pending .none)).move
    outerSpellIdP2 (.graveyard p1) none (cause := some testCause)).1

private def gRevExpl :=
  (gUnrevGoneP2.pushTask
    (.work (.restorePending (.activateManaAbilities p1) none #[p1]))).runUntilIdleOrPrompt 0

#guard
  -- 1a. `.restorePending .none` chaining into `.restorePending (.mayResolve p0)` pauses
  --     ahead of `.driver (.receivePriority p2)` / `.driver .finishResolution`, and stacked
  --     `.restorePending .none` frames without a driver drain cleanly to idle without spinning!
  let mayBoolP : Pending := .resolutionChoice p0 (.chooseBool "may resolve")
  let gSeqOrderRun :=
    (g3.pushTasks #[
      .work (.restorePending .none),
      .work (.restorePending mayBoolP),
      .driver (.receivePriority p2)
    ]).runUntilIdleOrPrompt 0
  let gMultiOuterRun :=
    (g3.pushTasks #[
      .work (.restorePending .none),
      .work (.restorePending mayBoolP),
      .driver .finishResolution
    ]).runUntilIdleOrPrompt 0
  let gCycleSelfRun :=
    (g3.pushTasks #[
      .work (.restorePending .none),
      .work (.restorePending .none)
    ]).runUntilIdleOrPrompt 0
  let afterFlushedFixOk :=
    gSeqOrderRun.pending == mayBoolP &&
    gSeqOrderRun.priority == p0 &&
    gSeqOrderRun.queuedPriorityRecipient? == some p2 &&
    gMultiOuterRun.pending == mayBoolP &&
    gMultiOuterRun.hasDriver &&
    !gMultiOuterRun.hasControlOwner &&
    gCycleSelfRun.pending == .none &&
    gCycleSelfRun.tasks.isEmpty &&
    !gCycleSelfRun.hasControlOwner
  mustHold "1a_afterFlushedFix" afterFlushedFixOk &&
  mustHold "1.replay" (replayOk #[gSeqOrderRun]) &&
  mustHold "1.replay" (replayOk #[gMultiOuterRun]) &&
  mustHold "1.replay" (replayOk #[gCycleSelfRun])

#guard
  let leyADef : CardDef := { name := "P61i1 LeyA", types := #[.enchantment] }
  let leyBDef : CardDef := { name := "P61i1 LeyB", types := #[.enchantment] }
  let gRep0 := addPermanent (addPermanent g3 leyADef p0 p0) leyBDef p0 p0
  let qLeyA := (gRep0.permanentsOf p0).find? (·.name == leyADef.name) |>.get!.id
  let qLeyB := (gRep0.permanentsOf p0).find? (·.name == leyBDef.name) |>.get!.id
  let dRidA : ReplacementId := { kind := .addNoncombatDamage, object := some qLeyA }
  let dRidB : ReplacementId := { kind := .multiplyDamage, object := some qLeyB }
  let gRep :=
    (gRep0.createEffect
      (.replacement {
        id := dRidA, source := some qLeyA, controller := some p0, affectedPlayer := p0,
        kind := .addNoncombatDamage none 1 }) (cause := some testCause)).createEffect
      (.replacement {
        id := dRidB, source := some qLeyB, controller := some p0, affectedPlayer := p0,
        kind := .multiplyDamage none 2 }) (cause := some testCause)
  -- 1b. Pure post-log + mana ability post-sac / silent `.finishPostCast` / replacement pause
  --     all preserve an enclosing `.driver (.receivePriority p2)` on the trampoline!
  let manaPostSac : WorkStep :=
    .finishActivateManaAbilityPostSac p0 ⟨99910⟩ "Rock" {} #[ManaType.colored .green] false (some 0) none 0 false .none
  let gNestedManaQueued :=
    g3.pushTasks #[
      .work (.finishPostStep (.logExiledIfInExile ⟨99911⟩ "exiled")),
      .work manaPostSac,
      .driver (.receivePriority p2)
    ]
  let gNestedManaRun := gNestedManaQueued.runUntilIdleOrPrompt 0
  let gSilentPostCastQueued :=
    g3.pushTasks #[
      .work (.finishPostStep (.logExiledIfInExile ⟨99911⟩ "exiled")),
      .work (.finishPostCast p0 false),
      .driver (.receivePriority p2)
    ]
  let gSilentPostCastRun := gSilentPostCastQueued.runUntilIdleOrPrompt 0
  let gLeftNestedQueued :=
    gRep.pushTasks #[
      .work (.restorePending (.chooseReplacement p0 #[dRidA, dRidB])),
      .work (.logMessage "mid"),
      .driver (.receivePriority p2)
    ]
  let gLeftNestedPaused := gLeftNestedQueued.runUntilIdleOrPrompt 0
  let gLeftNestedDone := mustApply gLeftNestedPaused p0 (.chooseReplacement dRidA)
  let seqProbesOk :=
    gNestedManaQueued.queuedPriorityRecipient? == some p2 &&
    gNestedManaRun.pending == .none &&
    gNestedManaRun.priority == p2 &&
    (gNestedManaRun.player p0).manaPool.units.size == 1 &&
    gSilentPostCastQueued.queuedPriorityRecipient? == some p2 &&
    gSilentPostCastRun.pending == .none &&
    gSilentPostCastRun.priority == p2 &&
    gLeftNestedPaused.pending == .chooseReplacement p0 #[dRidA, dRidB] &&
    gLeftNestedPaused.queuedPriorityRecipient? == some p2 &&
    gLeftNestedDone.pending == .none &&
    gLeftNestedDone.log.contains "mid" &&
    gLeftNestedDone.priority == p2
  mustHold "1b_seqProbes" seqProbesOk &&
  mustHold "1.replay" (replayOk #[gNestedManaRun]) &&
  mustHold "1.replay" (replayOk #[gSilentPostCastRun]) &&
  mustHold "1.replay" (replayOk #[gLeftNestedDone])

#guard
  let gOuterProp := mustApply gNonAct0 p1 (.cast naHandId)
  let outerSpellId := gOuterProp.proposedSpell.get!.spellId
  let gNestedCkpt :=
    (gOuterProp.pushProposalScope p1 (.manaAbility (.activateManaAbilities p1))).change
      (.beginProposalAction .manaAbility)
  let gNestedGone :=
    ((gNestedCkpt.change (.pending .none)).move outerSpellId (.graveyard p1) none (cause := some testCause)).1
  let revLeaves10 : Array WorkStep := #[
    .finishPostStep (.resumeChooseModeAfterLeave p1),
    .finishPostStep (.resumeChooseTargetsAfterLeave p1),
    .finishPostStep .afterTriggerTargetsChosen,
    .finishPostStep (.resumeProposalCostAfterLeave p1 (.activateManaAbilities p1)),
    .finishBecomeCast p1 outerSpellId true,
    .finishProposedSpellCosts .finalize true,
    .completeActivation,
    .finishBecomeActivated p1 "Src" none none (some outerSpellId) none none,
    .finishPostLoyaltyActivated p1 "Src" none none (some outerSpellId) none none,
    .finishTurnFaceUp p1 outerSpellId
  ]
  let revTrigLeaves3 : Array WorkStep := #[
    .finishPostStep (.resumeTriggerModesAfterLeave p1 ⟨99920⟩ 1 1 #[]),
    .finishPostStep (.resumeTriggerModesAfterLeave p1 ⟨99920⟩ 0 1 #[])
  ]
  -- Each of the 10 direct reversing leaves unwinds the outer proposal under a nested mana
  -- `.proposalScope` and drops a trailing `.logMessage` queued above `.proposalScope`!
  let revLeaves10Ok :=
    revLeaves10.all fun leaf =>
      let gR :=
        (gNestedGone.pushTasks #[
          .work leaf,
          .work (.logMessage "p61-must-drop-leaf-tail")
        ]).runUntilIdleOrPrompt 0
      gR.proposedSpell.isNone && !gR.hasProposalScope && !gR.log.contains "p61-must-drop-leaf-tail"
  -- Each of the 3 trigger-mode leaves hands back to the trampoline, which reverses the orphaned
  -- outer proposal cleanly at the `.proposalScope` boundary!
  let revTrigLeaves3Ok :=
    revTrigLeaves3.all fun leaf =>
      let gR := (gNestedGone.pushTask (.work leaf)).runUntilIdleOrPrompt 0
      gR.proposedSpell.isNone && !gR.hasProposalScope
  let revLeaves13Ok := revLeaves10Ok && revTrigLeaves3Ok
  -- Conversely, non-reversing drivers & work steps on a live proposal MUST run subsequent
  -- `.work (.logMessage "p61-keep-tail")` without unwinding `.proposalScope`:
  let gKeepTail1 :=
    ((gNestedCkpt.change (.pending .none)).pushTasks #[
      .driver (.receivePriority p2),
      .work (.logMessage "p61-keep-tail")
    ]).runUntilIdleOrPrompt 0
  let gKeepTail2 :=
    ((gNestedCkpt.change (.pending .none)).pushTasks #[
      .driver .finishResolution,
      .work (.logMessage "p61-keep-tail")
    ]).runUntilIdleOrPrompt 0
  let gKeepTail3 :=
    ((gNestedCkpt.change (.pending .none)).pushTasks #[
      .driver .afterWard,
      .work (.logMessage "p61-keep-tail")
    ]).runUntilIdleOrPrompt 0
  let gKeepTail4 :=
    ((gNestedCkpt.change (.pending .none)).pushTasks #[
      .work (.payCostPickItems p1 none (some ⟨99921⟩) .discardACard #[]),
      .work (.logMessage "p61-keep-tail")
    ]).runUntilIdleOrPrompt 0
  let gKeepTail5 :=
    ((gNestedCkpt.change (.pending .none)).pushTasks #[
      .work (.finishActivationExtraCosts p1 ⟨99921⟩ none false false),
      .work (.logMessage "p61-keep-tail")
    ]).runUntilIdleOrPrompt 0
  let nonRevKeptOk :=
    gKeepTail1.log.contains "p61-keep-tail" &&
    gKeepTail2.log.contains "p61-keep-tail" &&
    gKeepTail3.log.contains "p61-keep-tail" &&
    gKeepTail4.log.contains "p61-keep-tail" &&
    gKeepTail5.log.contains "p61-keep-tail"
  mustHold "1c_revLeaves13" revLeaves13Ok &&
  mustHold "1c_nonRevKept" nonRevKeptOk

#guard
  -- 1d. Pure post-log `.work` leaf preserves priority/resolution drivers without clobbering control flow!
  let pfePostLog : WorkStep := .finishPostStep (.logCreatedTokensSummary p0 0)
  let gPfeLogBeforeP2 :=
    (g3.pushTasks #[.work pfePostLog, .driver (.receivePriority p2)]).runUntilIdleOrPrompt 0
  let gPfeLogAfterP2 :=
    (g3.pushTasks #[.driver (.receivePriority p2), .work pfePostLog]).runUntilIdleOrPrompt 0
  let gPfeLogFc :=
    (g3.pushTasks #[.work pfePostLog, .driver .finishResolution]).runUntilIdleOrPrompt 0
  let pfePurePostLogOk :=
    gPfeLogBeforeP2.priority == p2 &&
    gPfeLogBeforeP2.tasks.isEmpty &&
    gPfeLogAfterP2.priority == p2 &&
    gPfeLogAfterP2.tasks.isEmpty &&
    gPfeLogFc.tasks.isEmpty &&
    !gPfeLogFc.hasControlOwner
  let preEvCountP2 := gNonActWithP2.events.size
  let explPrioEvs :=
    (gRevExpl.events.extract preEvCountP2 gRevExpl.events.size).filter fun
      | .engine _ (.priority _) _ => true
      | _ => false
  let gNonActWithFc := gNonAct0.pushTask (.driver .finishResolution)
  let gOuterPropFc := mustApply gNonActWithFc p1 (.cast naHandId)
  let outerSpellIdFc := gOuterPropFc.proposedSpell.get!.spellId
  let gUnrevGoneFc :=
    (((gOuterPropFc.gainLife p0 1 (cause := some testCause)).change (.pending .none)).move
      outerSpellIdFc (.graveyard p1) none (cause := some testCause)).1
  let preEvCountFc := gNonActWithFc.events.size
  let gRevFc :=
    (gUnrevGoneFc.pushTask
      (.work (.restorePending (.activateManaAbilities p1) none #[p1]))).runUntilIdleOrPrompt 0
  let fcPrioEvs :=
    (gRevFc.events.extract preEvCountFc gRevFc.events.size).filter fun
      | .engine _ (.priority _) _ => true
      | _ => false
  let deferredIdlePrioOk :=
    gRevExpl.proposedSpell.isNone &&
    gRevExpl.priority == p2 &&
    explPrioEvs.size == 1 &&
    gRevFc.proposedSpell.isNone &&
    gRevFc.priority == p1 &&
    fcPrioEvs.size == 1
  mustHold "1d_pfePurePostLog" pfePurePostLogOk &&
  mustHold "1.replay" (replayOk #[gPfeLogBeforeP2]) &&
  mustHold "1.replay" (replayOk #[gPfeLogAfterP2]) &&
  mustHold "1e_deferredIdlePrio" deferredIdlePrioOk &&
  mustHold "1.replay" (replayOk #[gRevFc])

#guard
  -- 1f. CR 117.3b–c `resolutionCast := true` vs non-resolution proposal reversal:
  --     (i) Non-active player `p1` reversing a `resolutionCast := true` spell over `.driver .finishResolution`
  --         must NOT stash `p1`; priority returns to `p0` (`activePlayer`, CR 117.3b)!
  let gResCast0 :=
    (insertObject (emptyHand g3 p0) nonActSpell p1 .exile).pushTask (.driver .finishResolution)
  let resExId := (gResCast0.objects.filter (·.zone == .exile)).back!.id
  let gResCastProp := gResCast0.castAsPartOfResolution p1 resExId (withoutManaCost := false)
  let resSpellId := gResCastProp.proposedSpell.get!.spellId
  let gResCastGone :=
    ((gResCastProp.change (.pending .none)).move resSpellId (.graveyard p1) none (cause := some testCause)).1
  let resCastCorePrio :=
    match gResCastGone.reverseProposedSpellCore? (resumeContinuation := true) with
    | .ok (gCore, _, _) => gCore.queuedPriorityRecipient?
    | .error _ => some p1
  let gResCastRevDirect :=
    gResCastGone.reverseProposedSpell (resumeContinuation := true)
  let gResCastRevRestore :=
    (gResCastGone.pushTask
      (.work (.restorePending (.activateManaAbilities p1) none #[p1]))).runUntilIdleOrPrompt 0
  --     (ii) Non-resolution cast (`!prop.resolutionCast`) reversing with open non-settling work
  --          beneath `.proposalScope` STILL inserts `.driver (.receivePriority p1)` (CR 117.3c)!
  let gNonActWithLog :=
    gNonAct0.pushTask (.work (.logMessage "open-non-settling"))
  let gNonResOpenProp := mustApply gNonActWithLog p1 (.cast naHandId)
  let nonResOpenCorePrio :=
    match (gNonResOpenProp.change (.pending .none)).reverseProposedSpellCore?
        (resumeContinuation := true) with
    | .ok (gCore, _, _) => gCore.queuedPriorityRecipient?
    | .error _ => none
  let gNonResRevOpenCont :=
    (gNonResOpenProp.change (.pending .none)).reverseProposedSpell (resumeContinuation := true)
  --     (iii) Outer work + `.driver .finishResolution` beneath `.proposalScope` returns priority
  --           to `p1` after running outer work; explicit `.driver (.receivePriority p2)` beneath
  --           `.proposalScope` grants priority to `p2` ONCE without duplicating!
  let gPoppedFcBase :=
    mustApply (gNonAct0.pushTasks #[.work (.logMessage "popped-tail"), .driver .finishResolution])
      p1 (.cast naHandId)
  let poppedFcSpellId := gPoppedFcBase.proposedSpell.get!.spellId
  let gPoppedFc :=
    ((((gPoppedFcBase.gainLife p0 1 (cause := some testCause)).change (.pending .none)).move
      poppedFcSpellId (.graveyard p1) none (cause := some testCause)).1.pushTask
        (.work (.restorePending (.activateManaAbilities p1) none #[p1]))).runUntilIdleOrPrompt 0
  let prePoppedExplEv := gNonActWithP2.events.size
  let gPoppedExpl := gRevExpl
  let poppedExplPrioEvs :=
    (gPoppedExpl.events.extract prePoppedExplEv gPoppedExpl.events.size).filter fun
      | .engine _ (.priority _) _ => true
      | _ => false
  let cr117StashOk :=
    gResCastProp.proposedSpell.any (·.resolutionCast) &&
    resCastCorePrio == none &&
    gResCastRevDirect.proposedSpell.isNone &&
    gResCastRevDirect.priority == p0 &&
    gResCastRevRestore.proposedSpell.isNone &&
    gResCastRevRestore.priority == p0 &&
    nonResOpenCorePrio == some p1 &&
    gNonResRevOpenCont.proposedSpell.isNone &&
    gNonResRevOpenCont.log.contains "open-non-settling" &&
    gNonResRevOpenCont.priority == p1 &&
    gPoppedFc.proposedSpell.isNone &&
    gPoppedFc.log.contains "popped-tail" &&
    gPoppedFc.priority == p1 &&
    gPoppedExpl.proposedSpell.isNone &&
    gPoppedExpl.priority == p2 &&
    poppedExplPrioEvs.size == 1
  mustHold "1f_cr117Stash" cr117StashOk &&
  mustHold "1.replay" (replayOk #[gRevExpl]) &&
  mustHold "1.replay" (replayOk #[gResCastRevDirect]) &&
  mustHold "1.replay" (replayOk #[gResCastRevRestore]) &&
  mustHold "1.replay" (replayOk #[gNonResRevOpenCont]) &&
  mustHold "1.replay" (replayOk #[gPoppedFc]) &&
  mustHold "1.replay" (replayOk #[gPoppedExpl])

#guard
  -- 1g. `ensureControlOwner` respects existing control owners (`.driver (.turnStep .advanceAfterStepEnded)`
  --     and `.driver (.receivePriority p2)`) without appending duplicate drivers!
  let outerAdv : TaskFrame := .driver (.turnStep .advanceAfterStepEnded)
  let gChainedAdv := (g3.pushTask outerAdv).ensureControlOwner p1
  let gChainedSeqP2 :=
    (g3.pushTasks #[.work (.logMessage "after-p2"), .driver (.receivePriority p2)]).ensureControlOwner p1
  let semanticChainOk :=
    gChainedAdv.hasControlOwner &&
    gChainedAdv.tasks == #[outerAdv] &&
    gChainedSeqP2.hasControlOwner &&
    gChainedSeqP2.tasks == #[.driver (.receivePriority p2), .work (.logMessage "after-p2")] &&
    gChainedSeqP2.queuedPriorityRecipient? == some p2
  -- 1h. CR 601.2h Teamwork total-power revalidation: shrink chosen Teamwork creature's power
  --     during CR 601.2g -> both `finishProposedSpell` AND `tapTeamworkCreaturesForProposed`
  --     reject/reverse when total power drops below `need`!
  let teamworkSpellDef : CardDef := {
    name := "P61i1 TeamworkBolt"
    manaCost := ManaCost.ofGeneric 2
    types := #[.sorcery]
    keywords := #[.teamwork 4]
    spellAbility := some { effect := Effect.gainLife 3 }
  }
  let bigCreDef : CardDef := creature "P61i1 BigHelper" ManaCost.empty #[.giant] 4 4
  let gTw0 :=
    (insertObject (addPermanent (emptyHand g3 p0) bigCreDef p0 p0) teamworkSpellDef p0 (.hand p0)).record
      (GameEvent.manaAdded g3.turnNumber p0 #[{ mana := .colorless }, { mana := .colorless }])
  let helperId := (gTw0.permanentsOf p0).find? (·.name == bigCreDef.name) |>.get!.id
  let twHandId := (gTw0.player p0).hand.back!
  let gTwCast := mustApply gTw0 p0 (.cast twHandId)
  let gTwAnnounced :=
    mustApply (mustApply gTwCast p0 (.announceTeamwork true)) p0 (.choosePermanents #[helperId])
  -- Now shrink `helperId` from 4/4 to 1/4 during CR 601.2g mana-ability window!
  let gTwShrunk :=
    gTwAnnounced.createEffect
      (.layered (.objects #[helperId]) (.ptModify (-3) 0) .untilEndOfTurn)
      (cause := some testCause)
  let gTwPayFinish :=
    match gTwShrunk.apply p0 .pay with
    | .ok g => g
    | .error _ => gTwShrunk
  let twDirectTapErr :=
    match gTwShrunk.tapTeamworkCreaturesForProposed gTwShrunk.proposedSpell.get! with
    | .error _ => true
    | .ok _ => false
  let teamworkRevalOk :=
    gTwAnnounced.proposedSpell.any (fun pr => pr.teamworkCreatures == #[helperId]) &&
    gTwPayFinish.proposedSpell.isNone &&
    gTwPayFinish.stack.isEmpty &&
    !(gTwPayFinish.object! helperId).status.tapped &&
    twDirectTapErr
  mustHold "1g_semanticChain" semanticChainOk &&
  mustHold "1.replay" (replayOk #[gChainedAdv]) &&
  mustHold "1.replay" (replayOk #[gChainedSeqP2]) &&
  mustHold "1h_teamworkReval" teamworkRevalOk &&
  mustHold "1.replay" (replayOk #[gTwPayFinish])

end Part27G1

end Phase61Item1EventAlignment

/-! ### Phase 61 Item 2: `withBatchCoreReturn` `keepOpen` with `g1.pending == .none`,
`splitAfterCloseBatchFor?` paused `.finishLinkedExileMove`, `.afterCopyAndCastExileLoop`
copy-outside-batch, immediate flicker multi-target/single-target batch separation & log name,
multi-object counter-put single-batch pause, `.revealUntil` `exileWhileRevealing` pause
continuation, `execDamage` `trackExcess` lifelink pause + multi-pause synthetic frame cleanup +
deathtouch `lethalDamageThreshold`, `sheHulkAfterDamage` paused `optionalOnceActed`, 6 new
`isPlayFromExileDeferBoundaryLeaf` leaves, `DelayedTrigger.stepEnv` AnyObjId/remapping, and
`Damage.dealDamageToPermanent` under `.chooseLegend` `sbaPaused` + lazy
`emitExpiredPlayFromExileLogsLazy` loops -/
section Phase61Item2EventAlignment

namespace Part27G2

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def g0 := emptyHand miniAfterDraw p0

private def leyADef : CardDef := { name := "P61i2 LeyA", types := #[.enchantment] }

private def leyBDef : CardDef := { name := "P61i2 LeyB", types := #[.enchantment] }

private def gRep0 := addPermanent (addPermanent g0 leyADef p0 p0) leyBDef p0 p0

private def qLeyA := (gRep0.permanentsOf p0).find? (·.name == leyADef.name) |>.get!.id

private def qLeyB := (gRep0.permanentsOf p0).find? (·.name == leyBDef.name) |>.get!.id

private def dRidA : ReplacementId := { kind := .addNoncombatDamage, object := some qLeyA }

private def dRidB : ReplacementId := { kind := .multiplyDamage, object := some qLeyB }

private def gRep :=
  (gRep0.createEffect
    (.replacement {
      id := dRidA, source := some qLeyA, controller := some p0, affectedPlayer := p0,
      kind := .addNoncombatDamage none 1 }) (cause := some testCause)).createEffect
    (.replacement {
      id := dRidB, source := some qLeyB, controller := some p0, affectedPlayer := p0,
      kind := .multiplyDamage none 2 }) (cause := some testCause)

-- 2c. Immediate flicker (single-target & multi-target `.owner`): separate exile and return
--     `BatchId`s and non-duplicated permanent name in log; plus paused `dstP != o.owner` and
--     `.returnThenExileAtEndStep` still return after replacement choice!
private def bear2Def : CardDef := creature "P61i2 FlickerCub" ManaCost.empty #[.bear] 2 2

-- 2f. `execDamage`:
--     (i) `trackExcess` lifelink pause preserves `excessDamage` in `.bind` (`StepOutcome`);
--     (ii) top-level multi-pause `.bind` cleans up synthetic `stepEnv` frame (`continuations.isEmpty`);
--     (iii) deathtouch `lethalDamageThreshold` (`1` for deathtouch source, `0` when `deathtouchDealtSinceLastSba`)!
private def llSrcDef : CardDef := {
  creature "P61i2 LifelinkBoltSrc" ManaCost.empty #[.wizard] 2 2 with
  keywords := #[Keyword.lifelink]
}

#guard
  -- 2a. `withBatchCoreReturn` `keepOpen` with pre-existing queued work and `g1.pending == .none`
  --     MUST close the batch cleanly instead of leaking `currentBatch`!
  let gPrePr := g0.pushTask (.work (.logMessage "pre-existing"))
  let (gAfterBatch, _) := gPrePr.withBatchCoreReturn none fun gB => (gB.gainLife p0 1 (cause := some testCause), ())
  -- `indexBelowCloseBatch?` keeps paused `.finishLinkedExileMove` with non-default trailing fields
  -- grouped with `.closeBatch`!
  let targetBid : BatchId := ⟨42⟩
  let flFull : WorkStep :=
    .finishLinkedExileMove #[⟨7⟩] (some #[]) (some (⟨8⟩, .battlefield)) #[⟨8⟩]
  let gSplitDirect := g0.pushTasks #[.work (.closeBatch targetBid 0), .work flFull]
  let gSplitWithTail :=
    g0.pushTasks #[.work (.closeBatch targetBid 0), .work flFull, .work (.logMessage "after-close")]
  let batchAndSplitOk :=
    gAfterBatch.currentBatch.isNone &&
    gSplitDirect.indexBelowCloseBatch? targetBid == some 0 &&
    gSplitWithTail.indexBelowCloseBatch? targetBid == some 1
  -- 2b. `.afterCopyAndCastExileLoop` copy-outside-batch: pause during exile, resume -> exile batch
  --     closes BEFORE copy creation (separate `BatchId`s)!
  let copySpellDef : CardDef := {
    name := "P61i2 CopyBolt", manaCost := ManaCost.ofColor .red, types := #[.instant]
    spellAbility := some { effect := Effect.gainLife 2 }
  }
  let gCopyEx0 := insertObject gRep copySpellDef p0 (.graveyard p0)
  let gCopyExPaused :=
    (gCopyEx0.change (.pending (.chooseReplacement p0 #[dRidA, dRidB]))).applyUnified p0
      { body := .moveZone (.inZones { zones := #[.graveyard], owner := .ofPlayer .you } .anyObject)
          .exile .exile
          { grantPlayPerm? := some {
              duration := .untilEndOfTurn, copyAndCast := true, freeCast := true, maxCasts? := some 1 } } } #[]
  let gCopyExResumed := mustApply gCopyExPaused p0 (.chooseReplacement dRidA)
  let copyExileBatches :=
    gCopyExResumed.events.filterMap fun
      | .rules _ (.zone (.moved _ _ (.graveyard _) .exile ..)) _ b => b
      | _ => none
  let copyCreateBatches :=
    gCopyExResumed.events.filterMap fun
      | .rules _ (.zone (.created eo _)) _ b => if eo.zone == .exile then b else none
      | _ => none
  let copyOutsideBatchOk :=
    gCopyExPaused.currentBatch.isSome &&
    gCopyExResumed.currentBatch.isNone &&
    !copyExileBatches.isEmpty &&
    !copyCreateBatches.isEmpty &&
    copyExileBatches.back! != copyCreateBatches.back! &&
    (match gCopyExResumed.pending with
     | .resolutionChoice _ (.castDuringResolution { cleanup := .ceaseCopy, .. }) => true
     | _ => false)
  mustHold "2a_batchAndSplit" batchAndSplitOk &&
  mustHold "2.replay" (replayOk #[gAfterBatch]) &&
  mustHold "2b_copyOutsideBatch" copyOutsideBatchOk &&
  mustHold "2.replay" (replayOk #[gCopyExResumed])

#guard
  let gFlk1 := addPermanent g0 bear2Def p0 p0
  let gFlk1Done :=
    gFlk1.applyUnified p0
      { body := .moveZone (.inZones .battlefield (.hasType .creature)) .exile .exile
          { delayedReturn? := some (.immediately false .owner) } } #[]
  let flk1ExileB :=
    gFlk1Done.events.filterMap fun
      | .rules _ (.zone (.moved _ _ .battlefield .exile ..)) _ b => b
      | _ => none
  let flk1RetB :=
    gFlk1Done.events.filterMap fun
      | .rules _ (.zone (.moved _ _ .exile .battlefield ..)) _ b => b
      | _ => none
  let flk1NoDupName := !gFlk1Done.log.any (fun s => (s.splitOn "P61i2 FlickerCub").length > 2)
  let gFlk2 := addPermanent gFlk1 bear2Def p0 p0
  let gFlk2Done :=
    gFlk2.applyUnified p0
      { body := .moveZone (.inZones .battlefield (.hasType .creature)) .exile .exile
          { delayedReturn? := some (.immediately false .owner) } } #[]
  let flk2ExileB :=
    gFlk2Done.events.filterMap fun
      | .rules _ (.zone (.moved _ _ .battlefield .exile ..)) _ b => b
      | _ => none
  let flk2RetB :=
    gFlk2Done.events.filterMap fun
      | .rules _ (.zone (.moved _ _ .exile .battlefield ..)) _ b => b
      | _ => none
  -- Paused non-owner return (`dstP := p0 != o.owner := p1`) and `.returnThenExileAtEndStep`:
  let gFlkSteal0 := addPermanent gRep bear2Def p1 p1
  let gFlkStealPaused :=
    (gFlkSteal0.change (.pending (.chooseReplacement p0 #[dRidA, dRidB]))).applyUnified p0
      { body := .moveZone (.inZones .battlefield (.hasType .creature)) .exile .exile
          { delayedReturn? := some (.immediately false .controller) } } #[]
  let gFlkStealDone := mustApply gFlkStealPaused p0 (.chooseReplacement dRidA)
  let gFlkTempPaused :=
    (gFlkSteal0.change (.pending (.chooseReplacement p0 #[dRidA, dRidB]))).applyUnified p0
      { body := .moveZone (.inZones .battlefield (.hasType .creature)) .exile .exile
          { delayedReturn? := some (.returnThenExileAtEndStep false .controller) } } #[]
  let gFlkTempDone := mustApply gFlkTempPaused p0 (.chooseReplacement dRidA)
  let flickerOk :=
    flk1ExileB.size == 1 && flk1RetB.size == 1 && flk1ExileB[0]! != flk1RetB[0]! &&
    flk1NoDupName &&
    flk2ExileB.size == 2 && flk2RetB.size == 2 &&
    flk2ExileB[0]! == flk2ExileB[1]! && flk2RetB[0]! == flk2RetB[1]! &&
    flk2ExileB[0]! != flk2RetB[0]! &&
    (gFlkStealDone.permanentsOf p0).any (·.name == bear2Def.name) &&
    (gFlkTempDone.permanentsOf p0).any (·.name == bear2Def.name) &&
    gFlkTempDone.delayedTriggers.any (fun dt => match dt.kind with | .endStepExile _ => true | _ => false)
  -- 2d. Multi-object counter-put (`.permanent (.modifyCounters (.put ..))`) shares ONE `BatchId`
  --     across replacement pause!
  let gCnt2 := addPermanent (addPermanent gRep bear p0 p0) bear2Def p0 p0
  let gCntPaused :=
    (gCnt2.change (.pending (.chooseReplacement p0 #[dRidA, dRidB]))).applyUnified p0
      { body := .permanent (.modifyCounters (.put .plusOnePlusOne (.const 1))
          (.inZones .battlefield (.hasType .creature))) } #[]
  let gCntDone := mustApply gCntPaused p0 (.chooseReplacement dRidA)
  let cntPutBatches :=
    gCntDone.events.filterMap fun
      | .rules _ (.permanent (.counters _ .plusOnePlusOne _ _)) _ b => b
      | _ => none
  let multiCounterBatchOk :=
    cntPutBatches.size == 2 && cntPutBatches[0]! == cntPutBatches[1]! &&
    gCntDone.currentBatch.isNone
  mustHold "2c_flicker" flickerOk &&
  mustHold "2.replay" (replayOk #[gFlk1Done]) &&
  mustHold "2.replay" (replayOk #[gFlk2Done]) &&
  mustHold "2.replay" (replayOk #[gFlkStealDone]) &&
  mustHold "2.replay" (replayOk #[gFlkTempDone]) &&
  mustHold "2d_multiCounterBatch" multiCounterBatchOk &&
  mustHold "2.replay" (replayOk #[gCntDone])

#guard
  -- 2e. `.revealUntil` `exileWhileRevealing := true` pauses on replacement, resumes to find hit,
  --     binds `StepOutcome` on `.bindClose`, and executes the `.bind` body!
  let gRevLib0 :=
    insertObject (insertObject gRep bear2Def p0 (.library p0)) forest p0 (.library p0)
  let gRevPaused :=
    (gRevLib0.change (.pending (.chooseReplacement p0 #[dRidA, dRidB]))).applyUnified p0
      { body := .bind ⟨0⟩
          (.player (.inspectLibrary {
            source := .revealUntil .you (.hasType .creature) (.const 1) true
            action := .none
            rest := .leaveInPlace
          }))
          (.ifCond (.stepSucceeded ⟨0⟩) (.life (.gain .you (.const 5))) .noop) } #[]
  let gRevDone := mustApply gRevPaused p0 (.chooseReplacement dRidA)
  let revealUntilPauseOk :=
    gRevPaused.pending == .chooseReplacement p0 #[dRidA, dRidB] &&
    gRevDone.pending == .none &&
    (gRevDone.player p0).life == (gRevLib0.player p0).life + 5 &&
    gRevDone.objects.any (fun o => o.zone == .exile && o.name == bear2Def.name)
  let dtSrcDef : CardDef := {
    creature "P61i2 DeathtouchSrc" ManaCost.empty #[.snake] 1 1 with
    keywords := #[Keyword.deathtouch]
  }
  let tough4Def : CardDef := creature "P61i2 ToughFour" ManaCost.empty #[.beast] 4 4
  let llRidA : ReplacementId := { kind := .multiplyLifeGain, object := some qLeyA }
  let llRidB : ReplacementId := { kind := .addLifeGain, object := some qLeyB }
  let gExDmg0 :=
    ((addPermanent (addPermanent (addPermanent gRep0 llSrcDef p0 p0) dtSrcDef p0 p0) tough4Def p1 p1).createEffect
      (.replacement {
        id := llRidA, source := some qLeyA, controller := some p0, affectedPlayer := p0,
        kind := .modifyLifeGain p0 0 2 }) (cause := some testCause)).createEffect
      (.replacement {
        id := llRidB, source := some qLeyB, controller := some p0, affectedPlayer := p0,
        kind := .modifyLifeGain p0 1 1 }) (cause := some testCause)
  let llSrcId := (gExDmg0.permanentsOf p0).find? (·.name == llSrcDef.name) |>.get!.id
  let dtSrcId := (gExDmg0.permanentsOf p0).find? (·.name == dtSrcDef.name) |>.get!.id
  let tough4Id := (gExDmg0.permanentsOf p1).find? (·.name == tough4Def.name) |>.get!.id
  let gExDmgPaused :=
    gExDmg0.applyUnified p0
      { body := .bind ⟨0⟩
          (.damage (.deal .this
            (.objects (.inZones .battlefield (.named (.literal tough4Def.name))))
            (.const 6) { trackExcess := true }))
          (.life (.gain .you (.stepMetric .excessDamage ⟨0⟩))) }
      #[] (sourceId := some llSrcId)
  let gExDmgDone :=
    match gExDmgPaused.pending with
    | .chooseReplacement q cs =>
      -- Resolve lifelink replacement pause; second pause on the `.bind` life-gain also triggers!
      let g1 := mustApply gExDmgPaused q (.chooseReplacement cs[0]!)
      match g1.pending with
      | .chooseReplacement q2 cs2 => mustApply g1 q2 (.chooseReplacement cs2[0]!)
      | _ => g1
    | _ => gExDmgPaused
  let tough4Obj := gExDmg0.object! tough4Id
  let gDtMarked :=
    gExDmg0.dealDamageToPermanent tough4Obj 1 (some (gExDmg0.snapshot (gExDmg0.object! dtSrcId)))
      (cause := some testCause)
  let execDamageOk :=
    (match gExDmgPaused.pending with | .chooseReplacement _ _ => true | _ => false) &&
    gExDmgDone.pending == .none &&
    -- 6 damage to 4/4 => 2 excess damage => after lifelink (+13 life) + excess life gain (+5 or +6):
    (gExDmgDone.player p0).life > (gExDmg0.player p0).life + 13 &&
    gExDmgDone.continuations.isEmpty &&
    gExDmg0.lethalDamageThreshold tough4Obj (deathtouch := false) == 4 &&
    gExDmg0.lethalDamageThreshold tough4Obj (deathtouch := true) == 1 &&
    gDtMarked.lethalDamageThreshold (gDtMarked.object! tough4Id) (deathtouch := false) == 0
  mustHold "2e_revealUntilPause" revealUntilPauseOk &&
  mustHold "2.replay" (replayOk #[gRevDone]) &&
  mustHold "2f_execDamage" execDamageOk &&
  mustHold "2.replay" (replayOk #[gExDmgDone])

#guard
  -- 2g. `PostStep.sheHulkAfterDamage` records BOTH `sheHulkDealtDamage` and `optionalOnceActed`
  --     after replacement pause!
  let shSourceId : ObjectId := qLeyA
  let gShPrompt :=
    gRep.runInstruction
      { controller := p0, sourceId := some shSourceId,
        targets := #[.player p0], targetSlots := #[#[.player p0]],
        lastKnownPower := some 3 }
      (.optional .you none (.damage (.deal .this (.targetSlot 0) .eventAmount {})) .noop)
  let gShPaused := mustApply gShPrompt p0 .accept
  let gShDone := mustApply gShPaused p0 (.chooseReplacement dRidA)
  let shActedRecorded :=
    gShDone.events.any fun e =>
      e.turn == gShDone.turnNumber &&
        match e.change with
        | .rules (.player (.optionalOnceActed _ sid)) => sid == shSourceId
        | _ => false
  let sheHulkPauseOk :=
    (match gShPaused.pending with | .chooseReplacement _ _ => true | _ => false) &&
    gShDone.pending == .none &&
    GameEvent.sheHulkDealtDamageThisTurn gShDone.events gShDone.turnNumber &&
    shActedRecorded
  -- 2h. Authoritative `pendingPfeCheck` queue/clear/flush round-trip!
  let pfeOid : ObjectId := ⟨99⟩
  let gPfeQ := (g0.change (.queuePfeCheck pfeOid)).change (.clearPfeCheck #[pfeOid])
  let pfeBoundariesOk :=
    (g0.change (.queuePfeCheck pfeOid)).pendingPfeCheck == #[pfeOid] &&
    gPfeQ.pendingPfeCheck.isEmpty
  -- 2i. `DelayedTrigger.stepEnv` checked by `delayedTriggerAnyObjId` and remapped by
  --     `ensureDelayedTrigger` during `reverseProposedSpell`!
  let dtSpell : CardDef := {
    name := "P61i2 DtSpell", manaCost := ManaCost.ofColor .blue, types := #[.instant]
    spellAbility := some { effect := Effect.gainLife 1 }
  }
  let gDt0 := addPermanent (insertObject g0 dtSpell p0 (.hand p0)) bear p0 p0
  let dtHandId := (gDt0.player p0).hand.back!
  let gDtProp := mustApply gDt0 p0 (.cast dtHandId)
  let dtSpellId := gDtProp.proposedSpell.get!.spellId
  -- Record an irreversible action (drawing a card) that installs a delayed trigger whose `stepEnv`
  -- references `dtSpellId` (the post-proposal stack `ObjectId`): reversal must keep the delayed
  -- trigger AND remap `dt.stepEnv` from `dtSpellId` back to `dtHandId`!
  let dtRefsProp : DelayedTrigger := {
    controller := p0
    kind := .copyNextInstantSorceryThisTurn
    cause := testCause
    instruction? := some .noop
    stepEnv := #[(⟨0⟩, { objects := #[dtSpellId] })]
  }
  let gDtWithIrrev :=
    ((((gDtProp.change (.beginProposalAction (.manaAbility none))).draw p0 1).record
      (.rules gDtProp.turnNumber (.delayedTrigger (.created dtRefsProp)) testCause)).change
      .endProposalAction)
  let gDtReversed := gDtWithIrrev.reverseProposedSpell (resumeContinuation := false)
  let delayedStepEnvOk :=
    dtSpellId != dtHandId &&
    gDtReversed.proposedSpell.isNone &&
    !gDtReversed.delayedTriggers.any (fun dt => dt.stepEnv.any (fun (_, o) => o.objects.contains dtSpellId)) &&
    gDtReversed.delayedTriggers.any (fun dt => dt.stepEnv.any (fun (_, o) => o.objects.contains dtHandId))
  -- 2j. `Damage.dealDamageToPermanent` under `.chooseLegend` (`g.sbaPaused`) defers damage &
  --     lifelink instead of bypassing `markDamageOn`!
  let legDef : CardDef := { bear with name := "P61i2 Legend", supertypes := #[.legendary] }
  let gLegSba0 := addPermanent (addPermanent (addPermanent g0 llSrcDef p0 p0) legDef p1 p1) legDef p1 p1
  let legIds := (gLegSba0.permanentsOf p1).filter (·.name == legDef.name) |>.map (·.id)
  let llId2 := (gLegSba0.permanentsOf p0).find? (·.name == llSrcDef.name) |>.get!.id
  let gLegPaused := gLegSba0.change (.pending (.chooseLegend p1 legDef.name legIds))
  let gLegDmg :=
    gLegPaused.dealDamageToPermanent (gLegPaused.object! legIds[0]!) 2
      (some (gLegPaused.snapshot (gLegPaused.object! llId2))) (cause := some testCause)
  let legendSbaDeferOk :=
    gLegPaused.sbaPaused &&
    (gLegDmg.object! legIds[0]!).status.damage == 0 &&
    (gLegDmg.player p0).life == (gLegSba0.player p0).life &&
    (gLegDmg.tasks.any fun | .work (.dealDamageToPermanent ..) => true | _ => false)
  mustHold "2g_sheHulkPause" sheHulkPauseOk &&
  mustHold "2.replay" (replayOk #[gShDone]) &&
  mustHold "2h_pfeBoundaries" pfeBoundariesOk &&
  mustHold "2i_delayedStepEnv" delayedStepEnvOk &&
  mustHold "2.replay" (replayOk #[gDtReversed]) &&
  mustHold "2j_legendSbaDefer" legendSbaDeferOk &&
  mustHold "2.replay" (replayOk #[gLegDmg])

end Part27G2

end Phase61Item2EventAlignment

/-! ### Phase 61 Item 3: CR 613.7a self-executed `.grantStatic` `maxTs` timestamps, Layer 7b/7c
static-granted `.grantStatic` P/T CDAs & timestamps, Myriad attacking non-defending opponent &
planeswalker choice, `.endOfCombatSacrifice`/`.endStepSacrifice` after control change,
`mkHistoricalGameAt`/`objectCounterCountAt` on `.cast .announced` Morph & Impending, face-down
`.exile` across `Movement.move` / `applyZoneEvent .moved` / `mkHistoricalGameAt`, and origin-zone
Layer-6 Flash / Aura Layer-3 `TextChange` / Layer-6 `lockInTargetCostReduction` -/
section Phase61Item3EventAlignment

namespace Part27G3

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def g0 := emptyHand miniAfterDraw p0

#guard
  -- 3a. CR 613.7a self-executed `.grantStatic` `maxTs` timestamps:
  --     Grantor `A` (earlier ts) grants all creatures `.continuous none .self (.grantKeywords #[.indestructible])`;
  --     intermediate effect `B` removes indestructible from all creatures;
  --     recipient `o` enters AFTER `B` -> `grantTs = max(o.timestamp, A.timestamp) > B.timestamp`,
  --     so `o` MUST have Indestructible in BOTH `evalLayer6Aux` and `evalStaticsFast`!
  let grantIndStatic : StaticAbility :=
    .continuous none { zones := .battlefield, pred := .hasType .creature }
      (.grantStatic #[.continuous none { zones := .battlefield, pred := .sameAs .this }
        (.grantKeywords #[Keyword.indestructible])])
  let grantorADef : CardDef := {
    name := "P61i3 GrantorA", types := #[.enchantment]
    staticAbilities := #[grantIndStatic]
  }
  -- Early creature enters BEFORE `B` (loses indestructible to `B`); late creature enters AFTER `B` (keeps it)!
  let gTs0 := addPermanent g0 grantorADef p0 p0
  let gTs1 := addPermanent gTs0 bear p0 p0
  let earlyBearId := (gTs1.permanentsOf p0).find? (·.name == bear.name) |>.get!.id
  let gTs2 :=
    gTs1.createEffect
      (.layered (.creaturesControlledBy p0) (.abilities {} .loseIndestructible) .indefinite)
      (cause := some testCause)
  let lateBearDef : CardDef := creature "P61i3 LateBear" ManaCost.empty #[.bear] 2 2
  let gTs3 := addPermanent gTs2 lateBearDef p0 p0
  let lateBearId := (gTs3.permanentsOf p0).find? (·.name == lateBearDef.name) |>.get!.id
  -- Also test `evalStaticsFast` path (no activeEffects Layer-6 effect, nested `.grantStatic` self-execution):
  let nestedSelfGrantDef : CardDef := {
    name := "P61i3 NestedGrantor", types := #[.enchantment]
    staticAbilities := #[
      .continuous none { zones := .battlefield, pred := .hasType .creature }
        (.grantStatic #[.continuous none { zones := .battlefield, pred := .sameAs .this }
          (.grantStatic #[.continuous none { zones := .battlefield, pred := .sameAs .this }
            (.modifyPT (.const 2) (.const 2))])])
    ]
  }
  let gTsFast0 := addPermanent g0 nestedSelfGrantDef p0 p0
  let gTsFast1 := addPermanent gTsFast0 bear p0 p0
  let fastBearId := (gTsFast1.permanentsOf p0).find? (·.name == bear.name) |>.get!.id
  let grantStaticTsOk :=
    !gTs3.hasKeyword (gTs3.object! earlyBearId) (· == Keyword.indestructible) &&
    gTs3.hasKeyword (gTs3.object! lateBearId) (· == Keyword.indestructible) &&
    gTsFast1.power (gTsFast1.object! fastBearId) == 4
  -- 3b. Layer 7b static-granted `.grantStatic` P/T CDA & Layer 7c static-granted P/T-dependent `.modifyPT`!
  let cdaGrantorDef : CardDef := {
    name := "P61i3 CdaGrantor", types := #[.enchantment]
    staticAbilities := #[
      .continuous none { zones := .battlefield, pred := .hasType .creature }
        (.grantStatic #[.characteristicDefining (.setPT (some (.const 6)) (some (.const 6)))])
    ]
  }
  let gCda := addPermanent (addPermanent g0 cdaGrantorDef p0 p0) bear p0 p0
  let cdaBear := (gCda.permanentsOf p0).find? (·.name == bear.name) |>.get!
  let ptDepGrantorDef : CardDef := {
    name := "P61i3 PtDepGrantor", types := #[.enchantment]
    staticAbilities := #[
      .continuous none { zones := .battlefield, pred := .hasType .creature }
        (.grantStatic #[.continuous none { zones := .battlefield, pred := .hasType .creature }
          (.modifyPT (.objectStat .power .this) (.const 0))])
    ]
  }
  let gPtDep := addPermanent (addPermanent g0 ptDepGrantorDef p0 p0) bear p0 p0
  let ptDepBear := (gPtDep.permanentsOf p0).find? (·.name == bear.name) |>.get!
  let layer7bcGrantStaticOk :=
    gCda.power cdaBear == 6 && gCda.toughness cdaBear == 6 &&
    gPtDep.power ptDepBear == 4
  mustHold "3a_grantStaticTs" grantStaticTsOk &&
  mustHold "3.replay" (replayOk #[gTs3]) &&
  mustHold "3.replay" (replayOk #[gTsFast1]) &&
  mustHold "3b_layer7bcGrantStatic" layer7bcGrantStaticOk &&
  mustHold "3.replay" (replayOk #[gCda]) &&
  mustHold "3.replay" (replayOk #[gPtDep])

#guard
  let p2 : PlayerId := ⟨2⟩
  let g3 := g0.change (.addPlayer { id := p2, name := "Liliana" })
  -- 3c. Myriad CR 702.116a attacking non-defending opponent `p2` (not `p1`) in 3-player game,
  --     AND prompting/choosing `p2`'s planeswalker!
  let myriadDef : CardDef := {
    creature "P61i3 MyriadScout" ManaCost.empty #[.scout] 2 2 with
    keywords := #[Keyword.myriad]
  }
  let pwDef : CardDef := {
    name := "P61i3 OppWalker", types := #[.planeswalker], loyalty := some 4
  }
  let gMyr0 := addPermanent g3 myriadDef p0 p0
  let myrId := (gMyr0.permanentsOf p0).find? (·.name == myriadDef.name) |>.get!.id
  let gMyrAtk := mustApply (gMyr0.beginStep .declareAttackers) p0 (.declareAttackers #[myrId] (some p1))
  let gMyrMay := mustApply (mustApply (mustApply gMyrAtk p0 .pass) p1 .pass) p2 .pass
  let gMyrRes := mustApply gMyrMay p0 .accept
  let myrToks := (gMyrRes.permanentsOf p0).filter (·.printed.isToken)
  let gMyrPw0Raw := addPermanent gMyr0 pwDef p2 p2
  let pwId := (gMyrPw0Raw.permanentsOf p2).find? (·.name == pwDef.name) |>.get!.id
  let gMyrPw0 := gMyrPw0Raw.recordPutCounters pwId .loyalty 4 (some p2) (cause := some testCause)
  let gMyrPwAtk := mustApply (gMyrPw0.beginStep .declareAttackers) p0 (.declareAttackers #[myrId] (some p1))
  let gMyrPwMay := mustApply (mustApply (mustApply gMyrPwAtk p0 .pass) p1 .pass) p2 .pass
  let gMyrPwPrompt := mustApply gMyrPwMay p0 .accept
  let gMyrPwChosen := mustApply gMyrPwPrompt p0 (.choosePermanents #[pwId])
  let myrPwToks := (gMyrPwChosen.permanentsOf p0).filter (·.printed.isToken)
  let myriadOk :=
    myrToks.size == 1 &&
    myrToks[0]!.status.attacking &&
    myrToks[0]!.status.attackingTarget == some (.player p2) &&
    (match gMyrPwPrompt.pending with | .resolutionChoice q (.chooseEnteringAttackTarget ..) => q == p0 | _ => false) &&
    myrPwToks.size == 1 &&
    myrPwToks[0]!.status.attacking &&
    myrPwToks[0]!.status.attackingTarget == some (.planeswalker pwId)
  -- 3d. `.endOfCombatSacrifice` (Decayed) & `.endStepSacrifice` do NOT sacrifice after control change
  --     (`CR 701.21a / 702.147a`)!
  let gSacCtrl0 := addPermanent (addPermanent g0 bear p0 p0) bear p0 p0
  let sacCre1 := (gSacCtrl0.permanentsOf p0)[0]!.id
  let sacCre2 := (gSacCtrl0.permanentsOf p0)[1]!.id
  let gSacCtrl1 :=
    gSacCtrl0.createEffect (.layered (.objects #[sacCre1, sacCre2]) (.control p1) .indefinite)
      (cause := some testCause)
  let gSacAfterEoc := gSacCtrl1.resolveDelayedTrigger p0 (.endOfCombatSacrifice sacCre1) testCause
  let gSacAfterEnd := gSacAfterEoc.resolveDelayedTrigger p0 (.endStepSacrifice sacCre2) testCause
  let sacCtrlOk :=
    (gSacAfterEnd.findObject? sacCre1).any (·.isOnBattlefield) &&
    (gSacAfterEnd.findObject? sacCre2).any (·.isOnBattlefield)
  mustHold "3c_myriad" myriadOk &&
  mustHold "3.replay" (replayOk #[gMyrRes]) &&
  mustHold "3.replay" (replayOk #[gMyrPwChosen]) &&
  mustHold "3d_sacCtrl" sacCtrlOk &&
  mustHold "3.replay" (replayOk #[gSacAfterEnd])

#guard
  -- 3e. Authoritative state & `objectCounterCountAt` on real `.cast .announced` Morph & Impending!
  let morphDef : CardDef := {
    creature "P61i3 RealMorph" (ManaCost.ofGeneric 5) #[.beast] 4 4 with
    keywords := #[.morph (CostSpec.ofItems #[.mana (ManaCost.ofGeneric 2)])]
  }
  let impDef : CardDef := {
    creature "P61i3 RealImp" (ManaCost.ofGeneric 5) #[.avatar] 5 5 with
    types := #[.enchantment, .creature]
    keywords := #[.impending 4 (CostSpec.ofItems #[.mana (ManaCost.ofGeneric 2)])]
  }
  let gM0 :=
    (insertObject g0 morphDef p0 (.hand p0)).record
      (GameEvent.manaAdded g0.turnNumber p0 #[{ mana := .colorless }, { mana := .colorless }, { mana := .colorless }])
  let gMProp := mustApply gM0 p0 (.cast (gM0.player p0).hand.back!)
  let gMAnn := mustApply gMProp p0 (.announceAlternativeCast true)
  let gMCast := mustApply gMAnn p0 .pay
  let mStackId := gMCast.stack.back!.objectId
  let mHistIdx := gMCast.events.size
  let gMCastAfter := gMCast.logMsg "p61-hist-morph"
  let gI0 :=
    (insertObject g0 impDef p0 (.hand p0)).record
      (GameEvent.manaAdded g0.turnNumber p0 #[{ mana := .colorless }, { mana := .colorless }])
  let gIProp := mustApply gI0 p0 (.cast (gI0.player p0).hand.back!)
  let gIAnn := mustApply gIProp p0 (.announceAlternativeCast true)
  let gICast := mustApply gIAnn p0 .pay
  let iStackId := gICast.stack.back!.objectId
  let iHistIdx := gICast.events.size
  let gICastAfter := gICast.logMsg "p61-hist-imp"
  let castAnnouncedHistOk :=
    mHistIdx < gMCastAfter.events.size &&
    iHistIdx < gICastAfter.events.size &&
    (gMCastAfter.findObject? mStackId).any (fun o => o.zone == .stack && o.status.faceDown) &&
    gICastAfter.objectCounterCountAt iStackId .time iHistIdx == 4 &&
    (gICastAfter.findObject? iStackId).any (fun o => o.zone == .stack && o.status.counterCount .time == 4)
  -- 3f. Face-down `.exile` preserved across `Movement.move`, `applyZoneEvent .moved`, and `replayEvents`
  --     (while `isFaceDownMasked` stays `false` in `.exile`)!
  let gFdEx0 := insertObject g0 bear p0 (.hand p0)
  let fdHandId := (gFdEx0.player p0).hand.back!
  let (gFdEx1, fdExId) := gFdEx0.move fdHandId .exile none (faceDown? := some true) (cause := some testCause)
  let fdExObj := gFdEx1.object! fdExId
  let fdExHistIdx := gFdEx1.events.size
  let gFdExAfter := gFdEx1.logMsg "p61-hist-fdex"
  let faceDownExileOk :=
    fdExHistIdx < gFdExAfter.events.size &&
    fdExObj.zone == .exile &&
    fdExObj.status.faceDown &&
    !Game.isFaceDownMasked fdExObj &&
    (gFdExAfter.findObject? fdExId).any (fun o => o.zone == .exile && o.status.faceDown)
  mustHold "3e_castAnnouncedHist" castAnnouncedHistOk &&
  mustHold "3.replay" (replayOk #[gMCast]) &&
  mustHold "3.replay" (replayOk #[gICast]) &&
  mustHold "3f_faceDownExile" faceDownExileOk &&
  mustHold "3.replay" (replayOk #[gFdEx1])

#guard
  -- 3g. Origin-zone Layer-6 Flash (`timingAllowsCast` + `coreSorceryTimingOk` via `playPermissionFor?`),
  --     Aura Layer-3 `TextChange` (`legalAuraTargets`/`castFaceHasLegalTarget`/`beginResolutionCastTargets`),
  --     and Layer-6 `lockInTargetCostReduction`!
  let handFlashGrantDef : CardDef := {
    name := "P61i3 HandFlash", types := #[.enchantment]
    staticAbilities := #[
      .continuous none { zones := { zones := #[.hand, .exile], owner := .ofPlayer .you }, pred := .hasType .creature }
        (.grantKeywords #[Keyword.flash])
    ]
  }
  let gFlash0 :=
    (insertObject (insertObject (addPermanent g0 handFlashGrantDef p0 p0) bear p0 (.hand p0)) bear p0 .exile).record
      (GameEvent.stepBegan g0.turnNumber .upkeep)
  let flashBearObj := gFlash0.object! (gFlash0.player p0).hand.back!
  let flashExObj := (gFlash0.objects.filter (·.zone == .exile)).back!
  -- Exile card with `withoutManaCost := true, ignoreTiming := false` AND `withoutManaCost := false, ignoreTiming := true`:
  -- during upkeep, `coreSorceryTimingOk` sees origin-zone `.exile` Flash so `playPermissionFor?` picks the free perm!
  let gFlashExPerms :=
    (gFlash0.createEffect
      (.permission (some p0) (.playFromExile flashExObj.id { player := p0, withoutManaCost := true, ignoreTiming := false })
        .untilEndOfTurn) (cause := some testCause)).createEffect
      (.permission (some p0) (.playFromExile flashExObj.id { player := p0, withoutManaCost := false, ignoreTiming := true })
        .untilEndOfTurn) (cause := some testCause)
  -- Aura enchanting "Goblin" changed via Layer-3 `TextChange` to "Bear":
  let goblinAuraDef : CardDef := {
    name := "P61i3 GoblinAura"
    manaCost := ManaCost.zero
    types := #[.enchantment], subtypes := #[.aura]
    staticAbilities := #[.enchantRestriction { domain := .object .battlefield (.hasSubtype (.literal .goblin)) }]
  }
  let gAura0 := addPermanent (insertObject g0 goblinAuraDef p0 (.hand p0)) bear p0 p0
  let auraHandId := (gAura0.player p0).hand.back!
  let auraBearId := (gAura0.permanentsOf p0).find? (·.name == bear.name) |>.get!.id
  let bearTc : TextChange := .replaceCreatureType .goblin .bear
  let gAuraTc :=
    gAura0.createEffect (.layered (.objects #[auraHandId]) (.text bearTc) .indefinite)
      (cause := some testCause)
  let gAuraCast := mustApply gAuraTc p0 (.cast auraHandId)
  -- Layer-6 granted target cost reduction (`lockInTargetCostReduction`):
  let redGrantDef : CardDef := {
    name := "P61i3 TargetDiscountLord", types := #[.enchantment]
    staticAbilities := #[
      .continuous none { zones := .stack, pred := .hasType .instant }
        (.grantStatic #[.costModifier (some (.exists (.filter (.target 0) (.hasType .creature))))
          .thisSpell (.reduceGeneric (.const 2))])
    ]
  }
  let bolt3Def : CardDef := {
    name := "P61i3 ThreeBolt", manaCost := ManaCost.ofGeneric 3, types := #[.instant]
    spellAbility := some {
      effect := {
        targets := { slots := #[{ domain := .anyTarget }] }
        body := .damage (.deal .this (.targetSlot 0) (.const 1) {})
      }
    }
  }
  let gDisc0 :=
    addPermanent (insertObject (addPermanent g0 redGrantDef p0 p0) bolt3Def p0 (.hand p0)) bear p1 p1
  let discBearId := (gDisc0.permanentsOf p1).find? (·.name == bear.name) |>.get!.id
  let gDiscCast := mustApply gDisc0 p0 (.cast (gDisc0.player p0).hand.back!)
  let gDiscTargeted := mustApply gDiscCast p0 (.target (.permanent discBearId))
  let layer36CastOk :=
    gFlash0.timingAllowsCast p0 bear (card? := some flashBearObj) &&
    (gFlashExPerms.playPermissionFor? p0 flashExObj).any (·.withoutManaCost) &&
    (gAuraTc.legalAuraTargets p0 goblinAuraDef (tcs := #[bearTc])) == #[.permanent auraBearId] &&
    gAuraTc.castFaceHasLegalTarget p0 goblinAuraDef #[bearTc] (some auraHandId) &&
    gAuraCast.pending == .chooseTargets p0 &&
    gDiscTargeted.proposedSpell.any (fun pr => pr.cost == ManaCost.ofGeneric 1)
  mustHold "3g_layer36Cast" layer36CastOk &&
  mustHold "3.replay" (replayOk #[gFlashExPerms]) &&
  mustHold "3.replay" (replayOk #[gAuraCast]) &&
  mustHold "3.replay" (replayOk #[gDiscTargeted])

end Part27G3

end Phase61Item3EventAlignment

/-! ### Phase 61 Item 4: `playManaCost` `flashbackUntilEot` on `.stack` without `freeSelf`/`freeRG`
stacking, Layer-6 Morph/Kicker/Gift/Teamwork across `announceKicker`/`announceTeamwork`/`announceX`/
`afterModesChosen`/`afterAdditionalCostAnnounced`/`afterOptionalAdditionalCost`,
`castExiledAsAbilityResolves`/`mayCastExiledElseDamage` Morph-land & `!forcedPerm`,
`castAsPartOfResolution`/`copyAndCast` land rejection, `copyAndCast`/`castFreeCopy`
`anyMana`/`payLife`/`castsLeft == 0`, `grantPlayPermToMoved` `maxTotalManaValue?`/`asFlashback` &
Widow guards, Tarmogoyf/`graveyardCardsOfSubtype`/`instantSorceryInGraveyard` `isDiscardableCard`,
and `ResolutionChoices` `defaultChoiceAction` vs `answerResolutionChoice` panic/stale/empty/
`max == 0` safety -/
section Phase61Item4EventAlignment

namespace Part27G4

private def p0 : PlayerId := ⟨0⟩

private def g0 := emptyHand miniAfterDraw p0

-- 4a. `Costs.playManaCost` `flashbackUntilEot` on `.stack` does NOT stack `freeSelf`/`freeRG`
--     (`CR 118.9a / 702.34a`)!
private def freeSelfSpell : CardDef := {
  name := "P61i4 FreeSelfFb", manaCost := ManaCost.ofGenericAndColor 2 .white, types := #[.instant]
  staticAbilities := #[.costModifier none .thisSpell .alternativeFree]
  spellAbility := some { effect := Effect.gainLife 2 }
}

private def gFb0 := insertObject g0 freeSelfSpell p0 (.graveyard p0)

private def fbGyId := (gFb0.player p0).graveyard.back!

private def gFb1 := gFb0.createEffect (ContinuousEffectSpec.flashbackUntilEot fbGyId) (cause := some testCause)

private def gFbCast := mustApply gFb1 p0 (.cast fbGyId)

-- 4d. `copyAndCast` & `castDuringResolution`: `anyMana`, `payLifeEqualManaValue` -> `prop.payLife`,
--     `maxCasts? == some 0`, and `castsLeft == 0` error!
private def copyLifeSpell : CardDef := {
  name := "P61i4 CopyLifeSpell", manaCost := ManaCost.ofGenericAndColor 2 .blue, types := #[.instant]
  spellAbility := some { effect := Effect.gainLife 1 }
}

#guard
  let fbNoStackOk :=
    gFbCast.pending == .activateManaAbilities p0 &&
    gFbCast.proposedSpell.any (fun pr => pr.cost == ManaCost.ofGenericAndColor 2 .white)
  mustHold "4a_fbNoStack" fbNoStackOk

#guard
  -- 4b(i)–(ii). Layer-6 Morph & Teamwork on a `{X}` spell across `announceKicker`, `announceX`, `announceTeamwork`:
  let xCreatureDef : CardDef := {
    creature "P61i4 XBear" { symbols := #[.x, .colored .green] } #[.bear] 2 2 with
    types := #[.creature]
  }
  let morphHandLord : CardDef := {
    name := "P61i4 MorphHandLord", types := #[.enchantment]
    staticAbilities := #[
      .continuous none { zones := { zones := #[.hand], owner := .ofPlayer .you }, pred := .hasType .creature }
        (.grantKeywords #[.morph (CostSpec.ofItems #[.mana (ManaCost.ofGeneric 2)])])
    ]
  }
  let gMorphX0 :=
    (insertObject (addPermanent g0 morphHandLord p0 p0) xCreatureDef p0 (.hand p0)).record
      (GameEvent.manaAdded g0.turnNumber p0
        #[{ mana := .colorless }, { mana := .colorless }, { mana := .colorless }, { mana := .colored .green }])
  let gMorphXCast := mustApply gMorphX0 p0 (.cast (gMorphX0.player p0).hand.back!)
  let gMorphXAccept := mustApply gMorphXCast p0 (.announceAlternativeCast true)
  let gMorphXDecline := mustApply gMorphXCast p0 (.announceAlternativeCast false)
  let twLordDef : CardDef := {
    name := "P61i4 TwStackLord", types := #[.enchantment]
    staticAbilities := #[
      .continuous none { zones := .stack, pred := .hasType .creature }
        (.grantKeywords #[.teamwork 2])
    ]
  }
  let gTwX0 :=
    addPermanent (insertObject (addPermanent g0 twLordDef p0 p0) xCreatureDef p0 (.hand p0)) bear p0 p0
  let twBearId := (gTwX0.permanentsOf p0).find? (·.name == bear.name) |>.get!.id
  let gTwXCast := mustApply gTwX0 p0 (.cast (gTwX0.player p0).hand.back!)
  let gTwXChosen := mustApply gTwXCast p0 (.chooseX 1)
  let gTwXAnnounced :=
    mustApply (mustApply gTwXChosen p0 (.announceTeamwork true)) p0 (.choosePermanents #[twBearId])
  mustHold "4b_morphCastPending" (gMorphXCast.pending == .chooseAlternativeCast p0 .morph) &&
  mustHold "4b_morphAcceptLog" (gMorphXAccept.log.any (fun s => (s.splitOn "face down").length > 1)) &&
  mustHold "4b_morphNoKicksLog" (!gMorphXAccept.log.any (fun s => (s.splitOn "kicks").length > 1)) &&
  mustHold "4b_morphDeclineChooseX" (gMorphXDecline.pending == .chooseX p0) &&
  mustHold "4b_twXChosen" (gTwXChosen.pending == .chooseTeamwork p0) &&
  mustHold "4b_twXAnnounced" (gTwXAnnounced.proposedSpell.any (fun pr => pr.teamworkCreatures == #[twBearId])) &&
  mustHold "4.replay" (replayOk #[gMorphXAccept, gMorphXDecline, gTwXAnnounced])

#guard
  -- 4b(iii). Layer-6 Kicker/Teamwork after `afterModesChosen`, `afterAdditionalCostAnnounced`, `afterOptionalAdditionalCost`:
  let kickStackLord : CardDef := {
    name := "P61i4 KickStackLord", types := #[.enchantment]
    staticAbilities := #[
      .continuous none { zones := .stack, pred := .hasType .sorcery }
        (.grantKeywords #[.kicker (CostSpec.ofItems #[.mana (ManaCost.ofGeneric 1)])])
    ]
  }
  let modalSorcDef : CardDef := {
    name := "P61i4 ModalSorc", manaCost := ManaCost.zero, types := #[.sorcery]
    spellAbility := some {
      effect := { body := .chooseModes {
        modes := #[Effect.gainLife 1, Effect.gainLife 2]
      } }
    }
  }
  let addCostSorcDef : CardDef := {
    name := "P61i4 AddCostSorc", manaCost := ManaCost.zero, types := #[.sorcery]
    spellAbility := some {
      effect := Effect.gainLife 1
      additionalCosts := #[AdditionalCostSpec.mandatory (CostSpec.discardCardOrPayGeneric 2)]
    }
  }
  let optCostSorcDef : CardDef := {
    name := "P61i4 OptCostSorc", manaCost := ManaCost.zero, types := #[.sorcery]
    keywords := #[.kicker (CostSpec.ofItems #[.mana (ManaCost.ofGeneric 1)])]
    spellAbility := some { effect := Effect.gainLife 1 }
  }
  let twSorcLordDef : CardDef := {
    name := "P61i4 TwSorcLord", types := #[.enchantment]
    staticAbilities := #[
      .continuous none { zones := .stack, pred := .hasType .sorcery }
        (.grantKeywords #[.teamwork 2])
    ]
  }
  let gModK0 := insertObject (addPermanent g0 kickStackLord p0 p0) modalSorcDef p0 (.hand p0)
  let gModKCast := mustApply gModK0 p0 (.cast (gModK0.player p0).hand.back!)
  let gModKChosen := mustApply gModKCast p0 (.chooseMode 0)
  let gAddK0 := insertObject (insertObject (addPermanent g0 kickStackLord p0 p0) forest p0 (.hand p0)) addCostSorcDef p0 (.hand p0)
  let gAddKCast := mustApply gAddK0 p0 (.cast (gAddK0.player p0).hand.back!)
  let gAddKAfter := mustApply gAddKCast p0 (.chooseAdditionalCost true)
  let gOptK0 := addPermanent (insertObject (addPermanent g0 twSorcLordDef p0 p0) optCostSorcDef p0 (.hand p0)) bear p0 p0
  let gOptKCast := mustApply gOptK0 p0 (.cast (gOptK0.player p0).hand.back!)
  let gOptKAfter := mustApply gOptKCast p0 (.announceKicker false)
  mustHold "4b_modKChosen" (gModKChosen.pending == .chooseKicker p0) &&
  mustHold "4b_addKAfter" (gAddKAfter.pending == .chooseKicker p0) &&
  mustHold "4b_optKAfter" (gOptKAfter.pending == .chooseTeamwork p0) &&
  mustHold "4.replay" (replayOk #[gModKChosen, gAddKAfter, gOptKAfter])

#guard
  -- 4c. `castExiledAsAbilityResolves` & `mayCastExiledElseDamage` Morph-land & `!forcedPerm`,
  --     and `castAsPartOfResolution` / `copyAndCast` reject non-Morph lands (`CR 305.9 / 707.12`)!
  let morphLandDef : CardDef := {
    name := "P61i4 MorphLand", manaCost := ManaCost.empty, types := #[.land]
    keywords := #[.morph (CostSpec.ofItems #[.mana (ManaCost.ofGeneric 2)])]
  }
  let gExML0 :=
    (insertObject g0 morphLandDef p0 .exile).record
      (GameEvent.manaAdded g0.turnNumber p0 #[{ mana := .colorless }, { mana := .colorless }, { mana := .colorless }])
  let exMLId := (gExML0.objects.filter (·.zone == .exile)).back!.id
  let exMLChoice : ResolutionChoice :=
    .castDuringResolution {
      eligible := #[exMLId]
      withoutPaying := false
      acceptSingle := true
      defaultTryCast := false
      agentTryCast := true
    }
  let gExMLPrompt := gExML0.change (.pending (.resolutionChoice p0 exMLChoice))
  let gExMLCast :=
    match gExMLPrompt.apply p0 (.cast exMLId) with
    | .ok g => g
    | .error e => panic! s!"gExMLCast failed: {e}"
  let gExMLForcedPrompt :=
    (gExML0.createEffect
      (.permission (some p0) (.playFromExile exMLId { player := p0, withoutManaCost := true }) .untilEndOfTurn)
      (cause := some testCause)).change (.pending (.resolutionChoice p0 exMLChoice))
  let exMLForcedErr :=
    match gExMLForcedPrompt.apply p0 (.cast exMLId) with
    | .error _ => true
    | .ok _ => false
  -- `mayCastOrPlay` (`castNow := true`) offers Morph-land when `!payLifeInsteadOfMana`, and does NOT offer
  -- casting when `payLifeInsteadOfMana := true`!
  let gElseMLOffer :=
    gExML0.applyUnified p0
      { body := .bind ⟨3⟩
          (.stack (.mayCastOrPlay (.inZones { zones := #[.exile], owner := .any } .anyObject)
            { duration := .untilEndOfTurn, landsAllowed := false, freeCast := false, castNow := true }))
          (.ifCond (.not (.stepSucceeded ⟨3⟩))
            (.damage (.deal .this (.players (.matching .opponent .any)) (.const 2) {}))
            .noop) } #[]
  let gElseMLPayLife :=
    gExML0.applyUnified p0
      { body := .bind ⟨3⟩
          (.stack (.mayCastOrPlay (.inZones { zones := #[.exile], owner := .any } .anyObject)
            { duration := .untilEndOfTurn, landsAllowed := false, payLifeInsteadOfMana := true, castNow := true }))
          (.ifCond (.not (.stepSucceeded ⟨3⟩))
            (.damage (.deal .this (.players (.matching .opponent .any)) (.const 2) {}))
            .noop) } #[]
  -- `castAsPartOfResolution` and `copyAndCast` reject plain lands even with `landsAllowed := true`!
  let gExForest := insertObject g0 forest p0 .exile
  let exForestId := (gExForest.objects.filter (·.zone == .exile)).back!.id
  let gResLand := gExForest.castAsPartOfResolution p0 exForestId (withoutManaCost := true)
  let gCopyLand :=
    gExForest.applyUnified p0
      { body := .stack (.mayCastOrPlay (.inZones { zones := #[.exile], owner := .any } .anyObject)
          { duration := .untilEndOfTurn, copyAndCast := true, landsAllowed := true, freeCast := true }) } #[]
  let morphAndLandCastOk :=
    gExMLCast.pending == .chooseAlternativeCast p0 .morph &&
    exMLForcedErr &&
    (match gElseMLOffer.pending with | .resolutionChoice _ (.castDuringResolution ..) => true | _ => false) &&
    !(match gElseMLPayLife.pending with | .resolutionChoice _ (.castDuringResolution ..) => true | _ => false) &&
    gResLand.pending == .none && gResLand.stack.isEmpty &&
    gCopyLand.pending == .none
  mustHold "4c_morphAndLandCast" morphAndLandCastOk &&
  mustHold "4.replay" (replayOk #[gExMLCast]) &&
  mustHold "4.replay" (replayOk #[gElseMLPayLife])

#guard
  let gCopyLife0 := insertObject (insertObject g0 copyLifeSpell p0 .exile) copyLifeSpell p0 .exile
  let gCopyLifePrompt :=
    gCopyLife0.applyUnified p0
      { body := .stack (.mayCastOrPlay (.inZones { zones := #[.exile], owner := .any } .anyObject)
          { duration := .untilEndOfTurn, copyAndCast := true, anyManaColor := true,
            payLifeInsteadOfMana := true }) } #[]
  let copyLifeIds :=
    match gCopyLifePrompt.pending with
    | .resolutionChoice _ (.castDuringResolution { eligible := ids, cleanup := .multiFreeCopies .., .. }) => ids
    | _ => #[]
  let gCopyLifeCast := mustApply gCopyLifePrompt p0 (.cast copyLifeIds[0]!)
  let copyLifePerm :=
    gCopyLifePrompt.activeEffects.findSome? fun (_, s) =>
      match s with | .permission _ (.playFromExile cid pm) _ => if cid == copyLifeIds[0]! then some pm else none | _ => none
  -- `maxCasts? == some 0` skips copy creation/cast offers:
  let gCopyZeroMax :=
    gCopyLife0.applyUnified p0
      { body := .stack (.mayCastOrPlay (.inZones { zones := #[.exile], owner := .any } .anyObject)
          { duration := .untilEndOfTurn, copyAndCast := true, freeCast := true, maxCasts? := some 0 }) } #[]
  -- `castDuringResolution` rejects `castsLeft == 0`:
  let gZeroLeftPrompt :=
    gCopyLifePrompt.change (.pending (.resolutionChoice p0 (.castDuringResolution (.freeCopies copyLifeIds 10 0))))
  let zeroLeftErr :=
    match gZeroLeftPrompt.apply p0 (.cast copyLifeIds[0]!) with
    | .error _ => true
    | .ok _ => false
  let copyAndFreeCopyOk :=
    copyLifePerm.any (fun pm => pm.anyMana && pm.payLifeEqualManaValue) &&
    gCopyLifeCast.proposedSpell.any (fun pr => pr.payLife == 3) &&
    gCopyZeroMax.pending == .none &&
    zeroLeftErr
  mustHold "4d_copyAndFreeCopy" copyAndFreeCopyOk &&
  mustHold "4.replay" (replayOk #[gCopyLifeCast])

#guard
  -- 4e. `grantPlayPermToMoved` `maxTotalManaValue?` & `asFlashback` (`isDiscardableCard`),
  --     and Widow shortcut guards (`payLifeInsteadOfMana := true`, `condition?.isSome`)!
  let mv5Spell : CardDef := {
    name := "P61i4 MvFive", manaCost := ManaCost.ofGeneric 5, types := #[.sorcery]
    spellAbility := some { effect := Effect.gainLife 1 }
  }
  let gMvEx0 := insertObject g0 mv5Spell p0 (.hand p0)
  let gMvExDone :=
    gMvEx0.applyUnified p0
      { body := .moveZone (.inZones { zones := #[.hand], owner := .ofPlayer .you } .anyObject)
          .exile .exile
          { grantPlayPerm? := some {
              duration := .untilEndOfTurn, maxTotalManaValue? := some (.const 3) } } } #[]
  let gMv3Ex0 := insertObject g0 copyLifeSpell p0 (.hand p0)
  let gMv3ExDone :=
    gMv3Ex0.applyUnified p0
      { body := .moveZone (.inZones { zones := #[.hand], owner := .ofPlayer .you } .anyObject)
          .exile .exile
          { grantPlayPerm? := some {
              duration := .untilEndOfTurn, maxTotalManaValue? := some (.const 3) } } } #[]
  -- Copy moved to exile (`isCastableObject == true`, `isDiscardableCard == false`) must NOT receive
  -- `asFlashback` permission, whereas a real card moved to exile does:
  let copyObjId : ObjectId := ⟨g0.nextObjectId⟩
  let copyCardObj : GameObject := {
    id := copyObjId, printed := copyLifeSpell, owner := p0, controller := some p0
    zone := .stack, timestamp := g0.timestamp + 1, isCopy := true
  }
  let gCopyFb0 := g0.record (GameEvent.created g0.turnNumber p0 (g0.snapshot copyCardObj) (cause := testCause))
  let gCopyFbDone :=
    gCopyFb0.applyUnified p0
      { body := .moveZone (.inZones { zones := #[.stack], owner := .any } .anyObject) .exile .exile
          { grantPlayPerm? := some { duration := .untilEndOfTurn, asFlashback := true } } } #[]
  let gCardFbDone :=
    gMv3Ex0.applyUnified p0
      { body := .moveZone (.inZones { zones := #[.hand], owner := .ofPlayer .you } .anyObject)
          .exile .exile
          { grantPlayPerm? := some { duration := .untilEndOfTurn, asFlashback := true } } } #[]
  -- Widow shortcut must NOT drop `payLifeInsteadOfMana := true` or `condition?.isSome`!
  let gWidowBase := insertObject g0 copyLifeSpell p0 .exile
  let gWidowPayLife :=
    gWidowBase.applyUnified p0
      { body := .stack (.mayCastOrPlay (.inZones { zones := #[.exile], owner := .any } .anyObject)
          { duration := .untilEndOfTurn, anyManaColor := true, landsAllowed := false,
            freeCast := false, payLifeInsteadOfMana := true }) } #[]
  let gWidowCond :=
    gWidowBase.applyUnified p0
      { body := .stack (.mayCastOrPlay (.inZones { zones := #[.exile], owner := .any } .anyObject)
          { duration := .untilEndOfTurn, anyManaColor := true, landsAllowed := false,
            freeCast := false,
            condition? := some (.exists (.inZones .battlefield
              (.all #[.hasSubtype (.literal .goblin), .controlledBy .you]))) }) } #[]
  let grantAndWidowOk :=
    !(gMvExDone.activeEffects.any fun (_, s) => match s with | .permission _ (.playFromExile _ _) _ => true | _ => false) &&
    (gMv3ExDone.activeEffects.any fun (_, s) => match s with | .permission _ (.playFromExile _ _) _ => true | _ => false) &&
    gCopyFbDone.objects.any (·.zone == .exile) &&
    !(gCopyFbDone.activeEffects.any fun (_, s) => match s with | .permission _ (.flashback _ _) _ => true | _ => false) &&
    (gCardFbDone.activeEffects.any fun (_, s) => match s with | .permission _ (.flashback _ _) _ => true | _ => false) &&
    gWidowPayLife.activeEffects.any (fun (_, s) => match s with | .permission _ (.playFromExile _ pm) _ => pm.payLifeEqualManaValue && pm.anyMana | _ => false) &&
    gWidowCond.activeEffects.any (fun (_, s) => match s with | .permission _ (.playFromExile _ pm) _ => pm.requireSubtype == some .goblin && pm.anyMana | _ => false)
  mustHold "4e_grantAndWidow" grantAndWidowOk &&
  mustHold "4.replay" (replayOk #[gMvExDone]) &&
  mustHold "4.replay" (replayOk #[gMv3ExDone]) &&
  mustHold "4.replay" (replayOk #[gCopyFbDone]) &&
  mustHold "4.replay" (replayOk #[gCardFbDone]) &&
  mustHold "4.replay" (replayOk #[gWidowPayLife]) &&
  mustHold "4.replay" (replayOk #[gWidowCond])

#guard
  -- 4f. Tarmogoyf (`graveyardCardTypeCount`), `graveyardCardsOfSubtype`, and
  --     `instantSorceryInGraveyard` ignore dead tokens (`isDiscardableCard`, CR 108.2b / 111.6)!
  let tokInstDef : CardDef := {
    name := "P61i4 InstTok", types := #[.instant, .creature], subtypes := #[.goblin], isToken := true
  }
  let (gGyTok0, tokGyObj) := g0.createOneToken p0 tokInstDef (cause := some testCause)
  let (gGyTok, _) := gGyTok0.move tokGyObj.id (.graveyard p0) none (cause := some testCause)
  let gyNonCardOk :=
    gGyTok.graveyardCardTypeCount == 0 &&
    (gGyTok.graveyardCardsOfSubtype p0 .goblin).isEmpty &&
    gGyTok.instantSorceryInGraveyard p0 == 0
  mustHold "4f_gyNonCard" gyNonCardOk &&
  mustHold "4.replay" (replayOk #[gGyTok])

#guard
  let p1 : PlayerId := ⟨1⟩
  -- 4g. `ResolutionChoices` `defaultChoiceAction` vs `answerResolutionChoice` panic/stale/empty/
  --     `max == 0` safety across declarative choice variants!
  let staleId : ObjectId := ⟨99988⟩
  let gEmptyBoth := emptyHand g0 p1
  let safeChoices : Array ResolutionChoice := #[
    .chooseObjects {
      candidates := #[staleId]
      prompt := "choose a card to put into your opponent's hand"
      policy := .range 1 1 false
      defaultPick := .first 1
      action := .extrapolatePick p0
    },
    .chooseObjects {
      candidates := #[staleId]
      prompt := "may reveal a card and put it into your hand, or decline"
      policy := .range 0 1 true
      defaultPick := .first 1
      action := .resumeInterp
    },
    .chooseObjects {
      candidates := #[staleId]
      prompt := "choose a creature to sacrifice"
      policy := .range 1 1 false
      defaultPick := .first 1
      action := .resumeInterp
      acceptSacrificeAlias := true
      liveZone? := some .battlefield
    },
    .chooseObjects {
      candidates := #[staleId]
      prompt := "choose an Army to amass Orcs 1"
      policy := .range 0 1 true
      defaultPick := .newest
      action := .amassArmy .orc 1 none
      liveZone? := some .battlefield
    },
    .chooseObjects {
      candidates := #[staleId]
      prompt := "choose an Army to amass Orcs 1"
      policy := .range 0 0 true
      defaultPick := .newest
      action := .amassArmy .orc 1 none
      liveZone? := some .battlefield
    },
    .chooseObjects {
      candidates := #[staleId]
      prompt := "choose one card for your hand"
      policy := .range 1 0 false
      defaultPick := .first 0
      action := .toHand
    },
    .chooseObjects {
      candidates := #[staleId]
      prompt := "choose 2 card(s) to discard"
      policy := .range 2 2 false
      defaultPick := .last 2
      action := .resumeInterp
      acceptDiscardAlias := true
      liveZone? := some .hand
    },
    .chooseObjects {
      candidates := #[]
      prompt := "choose a card from the revealed hand to discard"
      policy := .range 1 1 false
      defaultPick := .first 1
      action := .discardFromRevealedHand p1 false
      subjectPlayer? := some p1
    },
    .chooseObjects {
      candidates := #[]
      prompt := "may discard a card, or decline"
      policy := .range 1 1 true
      defaultPick := .decline
      action := .payPickThen CostPick.discardACard .noop none
      acceptDiscardAlias := true
    },
    .chooseObjects {
      candidates := #[]
      prompt := "choose a nonland card from the revealed hand to exile"
      policy := .range 1 1 false
      defaultPick := .first 1
      action := .resumeInterp
      subjectPlayer? := some p1
    },
    .chooseOption (.keyword staleId #[] "choose a keyword"),
    .chooseObjects {
      candidates := #[]
      prompt := "choose a creature to sacrifice"
      policy := .range 1 1 false
      defaultPick := .first 1
      action := .resumeInterp
      acceptSacrificeAlias := true
      liveZone? := some .battlefield
    },
    .chooseOption (.subtype #[] false "choose a creature type"),
    .chooseObjects {
      candidates := #[staleId]
      prompt := "choose a least-power creature to sacrifice"
      policy := .range 1 1 false
      defaultPick := .first 1
      action := .sacrificeOne " (least power)"
      acceptSacrificeAlias := true
      liveZone? := some .battlefield
      autoResolveOnSingle := true
    },
    .chooseObjects {
      candidates := #[]
      prompt := "choose a nontoken creature to sacrifice"
      policy := .range 1 1 false
      defaultPick := .first 1
      action := .resumeInterp
      acceptSacrificeAlias := true
      liveZone? := some .battlefield
    },
    .chooseObjects {
      candidates := #[]
      prompt := "discard a card, then draw a card"
      policy := .range 1 1 false
      defaultPick := .last 1
      action := .discardChain #[] (drawAfter := 1)
      acceptDiscardAlias := true
    },
    .chooseObjects {
      candidates := #[staleId]
      prompt := "choose a creature you control to remove a counter from"
      policy := .range 1 1 false
      defaultPick := .first 1
      action := .resumeInterp
      liveZone? := some .battlefield
    },
    .chooseOption (.subtype #[] true "choose a creature type"),
    .chooseOption (.player #[] (some staleId) "choose a player"),
    .chooseEnteringAttackTarget #[] #[] none
  ]
  -- Test `.payProposalCost _ (.costPicks #[] true)` with an active `proposedSpell`:
  let emptyCostPicks : ResolutionChoice := .payProposalCost staleId (.costPicks #[] true)
  let gCostPicksP := gFbCast.change (.pending (.resolutionChoice p0 emptyCostPicks))
  let costPicksDone? :=
    gCostPicksP.apply p0 (defaultChoiceAction gCostPicksP p0 emptyCostPicks)
  let resChoicesSafeOk :=
    safeChoices.all (fun ch =>
      let gP := gEmptyBoth.change (.pending (.resolutionChoice p0 ch))
      let act := defaultChoiceAction gP p0 ch
      match gP.apply p0 act with
      | .ok gDone => gDone.pending == .none
      | .error _ => false) &&
    (match costPicksDone? with
     | .ok gDone => gDone.pending == .none && gDone.proposedSpell.isNone
     | .error _ => false)
  mustHold "4g_resChoicesSafe" resChoicesSafeOk &&
  mustHold "4.replay" (replayOk #[gFbCast])

end Part27G4

end Phase61Item4EventAlignment

end Mtg.Engine.EventTests.Shard3
