import Mtg.Engine.Agent
import Mtg.Engine.Catalog.Hobbit
import Mtg.Engine.Catalog.RealityFracture
import Mtg.Engine.Tests.Builders
import Mtg.Engine.Tests.Events.Common

namespace Mtg.Engine.EventTests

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
  -- 3f. Face-down exiled card is NOT masked as a 2/2 creature by `copiableValues` (CR 708.2 applies
  --     only on `.battlefield`/`.stack`), while battlefield face-down IS masked as 2/2;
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
    gFdEx.isLand (gFdEx.object! fdExId) &&
    gFdEx.name (gFdEx.object! fdExId) == forest.name &&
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

end Mtg.Engine.EventTests
