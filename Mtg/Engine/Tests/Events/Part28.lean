import Mtg.Engine.Tests.Events.Base

namespace Mtg.Engine.EventTests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Game
open Mtg.Engine.Tests

/-! ### Phase 62 Item 1: `continuationSettlesControlFlowExport` / `chainProposalOuterCont` with
live `proposedSpell.isSome`, `probeRestorePendingCore` outer-queue visibility & `poppedTail?`
idle-priority restoration, `.restorePending`/`.leavePlayersWhoLost` `.paused` `.chooseReplacement`
priority-grant probes, `hasNestedManaAbilityPostStep`/`advanceProbeOnResumeCore` orphaned-proposal
reversals & post-`.leavePlayersWhoLost` checkpoint clearing, `Leaving.ensureDeferredExileReopen`
semantic settling, `.returnStackSpell`/`.counterStackSpell` `isPurePostLog`/`isDrainableProbeLeaf`,
CR 601.2h `teamworkNeed` persistence, signed-`Int` Crew validation, and `payBeamMeUp` pause deferral -/
section Phase62Item1EventAlignment

private def mustHold62i1 (label : String) (ok : Bool) : Bool :=
  if ok then true else panic! s!"Phase62Item1EventAlignment failed: {label}"

private def replayOk62i1 (gs : Array Game) : Bool :=
  gs.all (fun g => Game.replayEvents g.events == g && allRulesEventsClassified g)

#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let p2 : PlayerId := ⟨2⟩
  let g3 := (emptyHand afterDraw p0).change (.addPlayer { id := p2, name := "Liliana" })
  let leyADef : CardDef := { name := "P62i1 LeyA", types := #[.enchantment] }
  let leyBDef : CardDef := { name := "P62i1 LeyB", types := #[.enchantment] }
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

  -- 1a. `chainProposalOuterCont` while `g.proposedSpell.isSome`: clearing `gProbe.proposedSpell`
  --     in `continuationSettlesControlFlowExport` / `continuationUsesImplicitPendingPriorityExport`
  --     keeps `.receivePriority p2` unwrapped (no duplicate `.finishResolutionChoice` stealing priority)!
  let nonActSpell : CardDef := {
    name := "P62i1 NonActInstant", manaCost := ManaCost.ofColor .blue, types := #[.instant]
    spellAbility := some { effect := Effect.gainLife 2 }
  }
  let gNonAct0 :=
    ((insertObject g3 nonActSpell p1 (.hand p1)).change (.priority p1)).change (.pendingPriority none)
  let naHandId := (gNonAct0.player p1).hand.back!
  let gOuterProp := mustApply gNonAct0 p1 (.cast naHandId)
  let gChainedLiveProp := gOuterProp.chainProposalOuterCont p1 (.receivePriority p2)
  let gChainedLiveFc := gOuterProp.chainProposalOuterCont p1 .finishResolutionChoice
  let chainLivePropOk :=
    gOuterProp.proposedSpell.isSome &&
    gOuterProp.continuationSettlesControlFlowFwd (.receivePriority p2) &&
    gChainedLiveProp.pendingReplacement == some (.receivePriority p2) &&
    gChainedLiveProp.pendingPriority.isNone &&
    gChainedLiveFc.pendingReplacement == some .finishResolutionChoice

  -- 1b. `probeRestorePendingCore` non-settling `comb`/`rawRun` with settling `outerPendingReplacements`
  --     and `poppedTail? = some tailSeq` idle-priority restoration (`needsIdlePriority`/`g.priority != casterTarget`)!
  let outerSpellId := gOuterProp.proposedSpell.get!.spellId
  let gUnrevProp :=
    (insertObject gOuterProp forest p1 (.library p1)).withProposalAction .manaAbility (fun g => g.draw p1 1)
  let gUnrevGone :=
    ((gUnrevProp.change (.pending .none)).move outerSpellId (.graveyard p1) none (cause := some testCause)).1
  let gOuterSettlesNone :=
    gUnrevGone.changes #[
      .pushContinuationFrame {
        outerPendingReplacements := #[.receivePriority p2]
        pendingReplacement := some (.logMessage "non-settling-comb")
      }
    ]
  let gOuterSettlesPopped0 :=
    gNonAct0.change (.pushContinuationFrame {
      pendingReplacement := some (.receivePriority p2)
    })
  let gOuterSettlesPoppedProp := mustApply gOuterSettlesPopped0 p1 (.cast naHandId)
  let poppedSpellId := gOuterSettlesPoppedProp.proposedSpell.get!.spellId
  let gOuterSettlesPopped :=
    ((((gOuterSettlesPoppedProp.gainLife p0 1 (cause := some testCause)).change (.pending .none)).move
      poppedSpellId (.graveyard p1) none (cause := some testCause)).1).change
      (.pushContinuationFrame { outerPendingReplacements := #[.logMessage "popped-non-settling"] })
  -- Runtime & probe idle-priority restoration in `poppedTail? = some tailSeq` when
  -- `!followedByFinishChoice && followedByExplicitPriority?.isNone`:
  let gPoppedIdleFrame :=
    gUnrevGone.change (.pushContinuationFrame {
      outerPendingReplacements := #[.logMessage "popped-tail-idle"]
    })
  let nonPoppedRestorePr : PendingReplacement :=
    .restorePending (.activateManaAbilities p1) false none #[p1] none
  let poppedRestorePr : PendingReplacement :=
    .restorePending (.activateManaAbilities p1) true none #[p1] none
  let preIdleEv := gNonAct0.events.size
  let gPoppedIdleDone := gPoppedIdleFrame.resumePendingReplacement poppedRestorePr
  let idlePrioEvs :=
    (gPoppedIdleDone.events.extract preIdleEv gPoppedIdleDone.events.size).filter fun
      | .engine _ (.priority _) _ => true
      | _ => false
  -- Also test `g.priority != casterTarget` without unreversed actions (`g.priority == p0`, `caster == p1`):
  let gWrongPrioGone :=
    (((gOuterProp.change (.priority p0)).change (.pending .none)).move outerSpellId (.graveyard p1) none
      (cause := some testCause)).1
  let gPoppedWrongPrio :=
    (gWrongPrioGone.change (.pushContinuationFrame {
      outerPendingReplacements := #[.logMessage "popped-tail-restore-prio"]
    })).resumePendingReplacement poppedRestorePr
  -- PR #726 review (Comment 1): `poppedTail? = some tailSeq` with a settling non-priority outer
  -- frame (`.closeBatch` that opens a trigger-target prompt) still appends `.receivePriority casterTarget`
  -- when `needsIdlePriority` is true, and when `needsIdlePriority` is false does NOT rewrite to
  -- `.finishResolutionChoice` (no spurious active-player grant); meanwhile `anyContinuationGrantsPriority`
  -- walks surviving outer `.receivePriority p2` after reversal!
  let etbTrigDef : CardDef := {
    name := "P62i1 EtbTargeter", types := #[.enchantment]
    triggeredAbilities := #[{
      pattern := TriggerPattern.permanentEnters .anyObject
      effect := Effect.dealDamage 1
    }]
  }
  let mkSettlingOuterBase (withIdle : Bool) : Game :=
    let g0 := addPermanent gNonAct0 etbTrigDef p0 p0
    let bStart := g0.events.size
    let bId : BatchId := ⟨g0.nextBatchId⟩
    let g1 := g0.change (.pauseBatch bId (some testCause) g0.objects g0.players g0.activeEffects g0.pending g0.stack)
    let g2 := (g1.createOneToken p0 bear (cause := some testCause)).1
    let g3 := g2.change (.pushContinuationFrame {
      pendingReplacement := if withIdle then some (.logMessage "orig-consumed") else none
      outerPendingReplacements := #[.closeBatch bId bStart]
    })
    let gProp := mustApply g3 p1 (.cast (g3.player p1).hand.back!)
    let spId := gProp.proposedSpell.get!.spellId
    let gMid :=
      if withIdle then
        (gProp.change (.pendingReplacement none)).change (.priority p0)
      else
        gProp.change (.priority p0)
    let gGone :=
      ((gMid.change (.pending .none)).move spId (.graveyard p1) none (cause := some testCause)).1
    gGone.change (.pushOuterPendingReplacement (.logMessage "popped-tail-settling-outer"))
  let gPoppedIdleSettlingOuter := mkSettlingOuterBase true
  let gPoppedNoIdleSettlingOuter := mkSettlingOuterBase false
  let gPoppedSurvivingOuterGrant :=
    let g0 := gNonAct0.change (.pushContinuationFrame {
      outerPendingReplacements := #[.receivePriority p2]
    })
    let gProp := mustApply g0 p1 (.cast (g0.player p1).hand.back!)
    let spId := gProp.proposedSpell.get!.spellId
    let gGone :=
      (((gProp.change (.priority p0)).change (.pending .none)).move spId (.graveyard p1) none
        (cause := some testCause)).1
    (gGone.change (.pushOuterPendingReplacement (.logMessage "popped-tail-survive-outer"))).change
      (.pendingReplacement (some poppedRestorePr))
  let gPoppedIdleSettlingRun := gPoppedIdleSettlingOuter.resumePendingReplacement poppedRestorePr
  let probeRestoreFixOk :=
    mustHold62i1 "1b_noneSettles" (gOuterSettlesNone.continuationSettlesControlFlow false nonPoppedRestorePr) &&
    mustHold62i1 "1b_noneGrants" (gOuterSettlesNone.continuationGrantsPriority false nonPoppedRestorePr) &&
    mustHold62i1 "1b_noneRecip" (gOuterSettlesNone.priorityRecipientOfContinuation? false nonPoppedRestorePr == some p2) &&
    mustHold62i1 "1b_noneFirst" (gOuterSettlesNone.firstPriorityGrantRecipient? false nonPoppedRestorePr == some (some p2)) &&
    mustHold62i1 "1b_popSettles" (gOuterSettlesPopped.continuationSettlesControlFlow false poppedRestorePr) &&
    mustHold62i1 "1b_popGrants" (gOuterSettlesPopped.continuationGrantsPriority false poppedRestorePr) &&
    mustHold62i1 "1b_popRecip" (gOuterSettlesPopped.priorityRecipientOfContinuation? false poppedRestorePr == some p2) &&
    mustHold62i1 "1b_idleGrants" (gPoppedIdleFrame.continuationGrantsPriority false poppedRestorePr) &&
    mustHold62i1 "1b_idleRecip" (gPoppedIdleFrame.priorityRecipientOfContinuation? false poppedRestorePr == some p1) &&
    mustHold62i1 "1b_idleDone" (gPoppedIdleDone.proposedSpell.isNone && gPoppedIdleDone.priority == p1 &&
      gPoppedIdleDone.log.contains "popped-tail-idle" && idlePrioEvs.size == 1) &&
    mustHold62i1 "1b_wrongPrio" (gPoppedWrongPrio.proposedSpell.isNone && gPoppedWrongPrio.priority == p1 &&
      gPoppedWrongPrio.log.contains "popped-tail-restore-prio") &&
    mustHold62i1 "1b_idleSettlingOuterRun" (gPoppedIdleSettlingRun.proposedSpell.isNone &&
      gPoppedIdleSettlingRun.pending == .chooseTargets p0 &&
      gPoppedIdleSettlingRun.pendingPriority == some p1 &&
      gPoppedIdleSettlingOuter.continuationSettlesControlFlow false poppedRestorePr) &&
    mustHold62i1 "1b_noIdleNoSpuriousFc"
      (!gPoppedNoIdleSettlingOuter.continuationGrantsPriority false poppedRestorePr &&
        gPoppedNoIdleSettlingOuter.priorityRecipientOfContinuation? false poppedRestorePr == none) &&
    mustHold62i1 "1b_survivingOuterGrant"
      (gPoppedSurvivingOuterGrant.anyContinuationGrantsPriority &&
        gPoppedSurvivingOuterGrant.firstContinuationPriorityGrant? == some (some p2))

  -- 1c. `.restorePending` & `.leavePlayersWhoLost` `.paused` `.chooseReplacement` priority-grant probes:
  --     `continuationGrantsPriority`, `priorityRecipientOfContinuation?`, `firstPriorityGrantRecipient?`
  --     all see `.receivePriority p2` behind `.paused` `.chooseReplacement`!
  let gPausedRestore :=
    gRep.change (.pushContinuationFrame { pendingReplacement := some (.receivePriority p2) })
  let pausedRestorePr : PendingReplacement :=
    .restorePending (.chooseReplacement p0 #[dRidA, dRidB]) false
  let gPausedLeave :=
    gRep.change (.pushContinuationFrame { pendingReplacement := some (.receivePriority p2) })
  let pausedLeavePr : PendingReplacement :=
    .leavePlayersWhoLost (some (.chooseReplacement p0 #[dRidA, dRidB])) false #[]
  let pausedReplProbesOk :=
    gPausedRestore.continuationSettlesControlFlow false pausedRestorePr &&
    gPausedRestore.continuationGrantsPriority false pausedRestorePr &&
    gPausedRestore.priorityRecipientOfContinuation? false pausedRestorePr == some p2 &&
    gPausedRestore.firstPriorityGrantRecipient? false pausedRestorePr == some (some p2) &&
    gPausedLeave.continuationSettlesControlFlow false pausedLeavePr &&
    gPausedLeave.continuationGrantsPriority false pausedLeavePr &&
    gPausedLeave.priorityRecipientOfContinuation? false pausedLeavePr == some p2 &&
    gPausedLeave.firstPriorityGrantRecipient? false pausedLeavePr == some (some p2)

  -- 1d. `hasNestedManaAbilityPostStep` & `advanceProbeOnResumeCore` orphaned-proposal reversals
  --     and post-`.leavePlayersWhoLost` checkpoint clearing!
  let gNestedCkpt :=
    (gOuterProp.change .saveProposalCheckpoint).change (.beginProposalAction .manaAbility)
  -- Orphan the proposal by ceasing `outerSpellId` so `(g.findObject? prop.spellId).isNone`:
  let outerSpellSnap := gNestedCkpt.snapshot (gNestedCkpt.object! outerSpellId)
  let gNestedOrphaned :=
    (gNestedCkpt.change (.pending .none)).record
      (GameEvent.ceasedToExist gNestedCkpt.turnNumber outerSpellSnap (cause := testCause))
  let gOrphFc :=
    gNestedOrphaned.resumePendingReplacement (.seq .finishResolutionChoice (.logMessage "p62-drop-orph-tail"))
  let gOrphPrio :=
    gNestedOrphaned.resumePendingReplacement (.seq (.receivePriority p2) (.logMessage "p62-drop-orph-tail"))
  let gOrphWard :=
    gNestedOrphaned.resumePendingReplacement (.seq .afterWardResolved (.logMessage "p62-drop-orph-tail"))
  -- PR #726 review (Comment 2): when an orphaned proposal still has queued continuations that
  -- pause on `.chooseReplacement` (for `.finishResolutionChoice`/`.receivePriority`) or any
  -- queued outer frame (for `.afterWardResolved`), `advanceProbeOnResumeCore` must NOT prematurely
  -- reverse and drop the `.seq` tail!
  let gOrphReplBase :=
    let g0 := addPermanent (addPermanent gNestedOrphaned leyADef p0 p0) leyBDef p0 p0
    let rA := (g0.permanentsOf p0).find? (·.name == leyADef.name) |>.get!.id
    let rB := (g0.permanentsOf p0).find? (·.name == leyBDef.name) |>.get!.id
    let ridA : ReplacementId := { kind := .addNoncombatDamage, object := some rA }
    let ridB : ReplacementId := { kind := .multiplyDamage, object := some rB }
    let g1 :=
      (g0.createEffect (.replacement {
          id := ridA, source := some rA,
          controller := some p0, affectedPlayer := p0, kind := .addNoncombatDamage none 1 })
        (cause := some testCause)).createEffect (.replacement {
          id := ridB, source := some rB,
          controller := some p0, affectedPlayer := p0, kind := .multiplyDamage none 2 })
        (cause := some testCause)
    (g1, ridA, ridB)
  let (gOrphReplSetup, orphRidA, orphRidB) := gOrphReplBase
  let orphOpenRepl : PendingReplacement :=
    .restorePending (.chooseReplacement p0 #[orphRidA, orphRidB]) false
  let gOrphReplPaused :=
    gOrphReplSetup.change (.pushContinuationFrame { pendingReplacement := some orphOpenRepl })
  let orphFcSeqTail : PendingReplacement := .seq .finishResolutionChoice (.receivePriority p2)
  let gOrphFcPausedRun := gOrphReplPaused.resumePendingReplacement orphFcSeqTail
  let gOrphFcAfterAns := mustApply gOrphFcPausedRun p0 (.chooseReplacement orphRidA)
  let gOrphWardQueued :=
    gOrphReplSetup.change (.pushContinuationFrame { outerPendingReplacements := #[orphOpenRepl] })
  let orphWardSeqTail : PendingReplacement := .seq .afterWardResolved (.receivePriority p2)
  let gOrphWardQueuedRun := gOrphWardQueued.resumePendingReplacement orphWardSeqTail
  let gOrphWardAfterAns := mustApply gOrphWardQueuedRun p0 (.chooseReplacement orphRidA)
  let orphWardNestedTail : PendingReplacement :=
    .seq (.seq .afterWardResolved .finishResolutionChoice) (.receivePriority p2)
  let gOrphWardNestedRun := gOrphWardQueued.resumePendingReplacement orphWardNestedTail
  let gOrphWardNestedAns := mustApply gOrphWardNestedRun p0 (.chooseReplacement orphRidA)
  let gOrphWardPending :=
    gOrphReplSetup.change (.pushContinuationFrame { pendingReplacement := some orphOpenRepl })
  let gOrphWardPendingRun := gOrphWardPending.resumePendingReplacement orphWardNestedTail
  let gOrphWardPendingAns := mustApply gOrphWardPendingRun p0 (.chooseReplacement orphRidA)
  let gOrphWardOpenRepl :=
    gOrphReplSetup.change (.pending (.chooseReplacement p0 #[orphRidA, orphRidB]))
  let gOrphWardOpenRun := gOrphWardOpenRepl.resumePendingReplacement orphWardNestedTail
  let gOrphWardOpenAns := mustApply gOrphWardOpenRun p0 (.chooseReplacement orphRidA)
  let orphWardSrcId := (gOrphReplSetup.permanentsOf p0).find? (·.name == leyADef.name) |>.get!.id
  let gOrphWardIwOpen :=
    (gOrphReplSetup.change (.pushContinuationFrame {
      interpWait? := some {
        ctx := { controller := p0, sourceId := some orphWardSrcId }
        queue := #[Instruction.gainLifeFixed 1]
        stack := #[]
      }
      outerPendingReplacements := #[.logMessage "existing-outer"]
    })).change (.pending (.chooseReplacement p0 #[orphRidA, orphRidB]))
  let gOrphWardIwOpenRun := gOrphWardIwOpen.resumePendingReplacement orphWardNestedTail
  let gOrphWardIwOpenAns := mustApply gOrphWardIwOpenRun p0 (.chooseReplacement orphRidA)
  let gOrphWardIwScry :=
    gOrphReplSetup.change (.pushContinuationFrame {
      interpWait? := some {
        ctx := { controller := p0, sourceId := some orphWardSrcId }
        queue := #[Instruction.scry (.const 1) .you, Instruction.gainLifeFixed 1]
        stack := #[]
      }
      pendingReplacement := some (.logMessage "stashed-ward-p")
    })
  let gOrphWardIwScryRun := gOrphWardIwScry.resumePendingReplacement orphWardNestedTail
  let gOrphWardIwScryDone :=
    mustApply gOrphWardIwScryRun p0 (.scry #[(gOrphWardIwScryRun.player p0).library.back!] #[])
  -- Post-`.leavePlayersWhoLost` reversal under nested mana checkpoint: `p1` has an active
  -- nested mana checkpoint and empty hand while `p2` leaves; `.leavePlayersWhoLost` delegates
  -- via `.restorePending .none true` -> `.finishPostStep (.resumeProposalCostAfterLeave p1 (.discardForAdditionalCost p1))`,
  -- which sees the cost is unpayable, pops the nested mana checkpoint, reverses the outer proposal,
  -- and drops `"p62-drop-post-leave"`!
  let gNestedDiscard :=
    ((emptyHand gNestedCkpt p1).change (.pending .none)).record
      (GameEvent.playerLost gNestedCkpt.turnNumber p2)
  let leaveThenRestore : PendingReplacement :=
    .seq
      (.leavePlayersWhoLost (some (.discardForAdditionalCost p1)) false #[] none)
      (.logMessage "p62-drop-post-leave")
  let gPostLeaveRev := gNestedDiscard.resumePendingReplacement leaveThenRestore
  let nestedOrphAndLeaveOk :=
    mustHold62i1 "1d_orphFc" (gOrphFc.proposedSpell.isNone && !gOrphFc.log.contains "p62-drop-orph-tail") &&
    mustHold62i1 "1d_orphPrio" (gOrphPrio.proposedSpell.isNone && !gOrphPrio.log.contains "p62-drop-orph-tail") &&
    mustHold62i1 "1d_orphWard" (gOrphWard.proposedSpell.isNone && !gOrphWard.log.contains "p62-drop-orph-tail") &&
    mustHold62i1 "1d_orphFcDrainPause"
      (gOrphFcPausedRun.proposedSpell.isSome &&
        (match gOrphFcPausedRun.pending with | .chooseReplacement .. => true | _ => false) &&
        gOrphFcAfterAns.proposedSpell.isNone && gOrphFcAfterAns.priority == p2 &&
        gOrphReplPaused.continuationGrantsPriority false orphFcSeqTail &&
        gOrphReplPaused.priorityRecipientOfContinuation? false orphFcSeqTail == some p2) &&
    mustHold62i1 "1d_orphWardQueuedTail"
      (gOrphWardQueuedRun.proposedSpell.isSome &&
        (match gOrphWardQueuedRun.pending with | .chooseReplacement .. => true | _ => false) &&
        gOrphWardAfterAns.proposedSpell.isNone && gOrphWardAfterAns.priority == p1 &&
        gOrphWardQueued.continuationGrantsPriority false orphWardSeqTail &&
        gOrphWardQueued.priorityRecipientOfContinuation? false orphWardSeqTail == some p1) &&
    mustHold62i1 "1d_orphWardRechainParity"
      (gOrphWardNestedAns.proposedSpell.isNone && gOrphWardNestedAns.priority == p1 &&
        gOrphWardQueued.continuationGrantsPriority false orphWardNestedTail &&
        gOrphWardQueued.priorityRecipientOfContinuation? false orphWardNestedTail == some p1 &&
        gOrphWardPendingAns.proposedSpell.isNone && gOrphWardPendingAns.priority == p1 &&
        gOrphWardPending.continuationGrantsPriority false orphWardNestedTail &&
        gOrphWardPending.priorityRecipientOfContinuation? false orphWardNestedTail == some p1 &&
        gOrphWardOpenAns.proposedSpell.isNone && gOrphWardOpenAns.priority == p1 &&
        gOrphWardOpenRepl.continuationGrantsPriority false orphWardNestedTail &&
        gOrphWardOpenRepl.priorityRecipientOfContinuation? false orphWardNestedTail == some p1 &&
        gOrphWardIwOpenAns.proposedSpell.isNone && gOrphWardIwOpenAns.priority == p1 &&
        gOrphWardIwOpen.continuationGrantsPriority false orphWardNestedTail &&
        gOrphWardIwOpen.priorityRecipientOfContinuation? false orphWardNestedTail == some p1 &&
        gOrphWardIwScryRun.currentInterpWait?.isSome &&
        gOrphWardIwScryRun.outerPendingReplacements.size == 1 &&
        gOrphWardIwScryDone.proposedSpell.isNone && gOrphWardIwScryDone.priority == p1 &&
        gOrphWardIwScryDone.log.contains "stashed-ward-p" &&
        gOrphWardIwScry.continuationSettlesControlFlow false orphWardNestedTail) &&
    mustHold62i1 "1d_postLeave" (gNestedDiscard.hasActiveManaProposalCheckpoint &&
      gPostLeaveRev.proposedSpell.isNone && !gPostLeaveRev.log.contains "p62-drop-post-leave")

  -- 1e. `Leaving.ensureDeferredExileReopen` semantic settling & `.returnStackSpell` / `.counterStackSpell`
  --     `isPurePostLog` / `isDrainableProbeLeaf`!
  let semSettlingOuter : PendingReplacement :=
    .seq (.receivePriority p2) (.logMessage "p62-after-p2")
  let gDefExBase :=
    ((g3.record (GameEvent.playerLost g3.turnNumber p1)).change
      (.pendingReplacement (some semSettlingOuter))).change (.pending (.mayResolve p1))
  let gDefExRes := gDefExBase.leavePlayersWhoLost
  let retLogOnly : PendingReplacement := .returnStackSpell ⟨99930⟩ p0 "Bolt" true
  let retReal : PendingReplacement := .returnStackSpell ⟨99930⟩ p0 "Bolt" false
  let cntLogOnly : PendingReplacement := .counterStackSpell ⟨99930⟩ false false (some p0) none true ""
  let cntReal : PendingReplacement := .counterStackSpell ⟨99930⟩ false false (some p0) none false ""
  let leaveAndPostLogOk :=
    !(gDefExRes.pendingReplacement.any fun pr => pr == .seq semSettlingOuter .finishResolutionChoice) &&
    retLogOnly.isPurePostLog && !retReal.isPurePostLog &&
    cntLogOnly.isPurePostLog && !cntReal.isPurePostLog &&
    (PendingReplacement.seq (.receivePriority p2) retLogOnly).endsWithPriorityGrant &&
    (PendingReplacement.seq .finishResolutionChoice cntLogOnly).endsWithFinishResolutionChoice &&
    g3.continuationGrantsPriority false (.seq retLogOnly (.receivePriority p2)) &&
    g3.priorityRecipientOfContinuation? false (.seq retLogOnly (.receivePriority p2)) == some p2

  -- 1f. CR 601.2h `teamworkNeed` persistence, signed-`Int` Crew rejection, and `payBeamMeUp` pause deferral!
  --     (i) Layer-6 Teamwork grant turns off during CR 601.2g: `prop.teamworkNeed == some 4` still enforced!
  let plainSorcDef : CardDef := {
    name := "P62i1 PlainSorc", manaCost := ManaCost.ofGeneric 2, types := #[.sorcery]
    spellAbility := some { effect := Effect.gainLife 3 }
  }
  let twGrantorDef : CardDef := {
    name := "P62i1 TwGrantor", types := #[.enchantment]
    staticAbilities := #[
      .continuous none { zones := .stack, pred := .hasType .sorcery }
        (.grantKeywords #[.teamwork 4])
    ]
  }
  let bigHelperDef : CardDef := creature "P62i1 BigHelper" ManaCost.empty #["Giant"] 4 4
  let gTw0 :=
    (insertObject (addPermanent (addPermanent g3 twGrantorDef p0 p0) bigHelperDef p0 p0)
      plainSorcDef p0 (.hand p0)).record
      (GameEvent.manaAdded g3.turnNumber p0 #[{ mana := .colorless }, { mana := .colorless }])
  let twGrantorId := (gTw0.permanentsOf p0).find? (·.name == twGrantorDef.name) |>.get!.id
  let helperId := (gTw0.permanentsOf p0).find? (·.name == bigHelperDef.name) |>.get!.id
  let gTwCast := mustApply gTw0 p0 (.cast (gTw0.player p0).hand.back!)
  let gTwAnn :=
    mustApply (mustApply gTwCast p0 (.announceTeamwork true)) p0 (.choosePermanents #[helperId])
  -- Remove the Layer-6 grantor AND shrink helper to 1/4 during CR 601.2g!
  let gTwLostGrant :=
    ((gTwAnn.move twGrantorId (.graveyard p0) none (cause := some testCause)).1).createEffect
      (.layered (.objects #[helperId]) (.ptModify (-3) 0) .untilEndOfTurn) (cause := some testCause)
  let twTapErr :=
    match gTwLostGrant.tapTeamworkCreaturesForProposed gTwLostGrant.proposedSpell.get! with
    | .error _ => true
    | .ok _ => false
  let gTwFinishRev :=
    match gTwLostGrant.apply p0 .pay with
    | .ok g => g
    | .error _ => gTwLostGrant
  --     (ii) Negative-power Crew signed-`Int` rejection (`3/3 + -2/2 = 1 < 3`, while `3/3` alone = `3 >= 3`)!
  let crewVehDef : CardDef := {
    name := "P62i1 Skiff", types := #[.artifact], subtypes := #["Vehicle"]
    power := some (.fixed 4), toughness := some (.fixed 4)
    keywords := #[.crew 3]
  }
  let crewManaVehDef : CardDef := {
    name := "P62i1 ManaSkiff", types := #[.artifact], subtypes := #["Vehicle"]
    power := some (.fixed 4), toughness := some (.fixed 4)
    activatedAbilities := #[{
      cost := CostSpec.ofItems #[.tapObjects (.totalPowerAtLeast (.const 3))
        (.all #[.otherThan .this, .hasType .creature, .tapped false, .controlledBy .you])]
      effect := Effect.addMana #[.colored .green]
    }]
  }
  let cre33Def : CardDef := creature "P62i1 ThreeThree" ManaCost.empty #["Bear"] 3 3
  let creNegDef : CardDef := creature "P62i1 ShrunkTwo" ManaCost.empty #["Bear"] 2 2
  let gCrew0 :=
    addPermanent (addPermanent (addPermanent (addPermanent g3 crewVehDef p0 p0) crewManaVehDef p0 p0)
      cre33Def p0 p0) creNegDef p0 p0
  let vehId := (gCrew0.permanentsOf p0).find? (·.name == crewVehDef.name) |>.get!.id
  let manaVehId := (gCrew0.permanentsOf p0).find? (·.name == crewManaVehDef.name) |>.get!.id
  let c33Id := (gCrew0.permanentsOf p0).find? (·.name == cre33Def.name) |>.get!.id
  let cNegId := (gCrew0.permanentsOf p0).find? (·.name == creNegDef.name) |>.get!.id
  let gCrewShrunk :=
    gCrew0.createEffect (.layered (.objects #[cNegId]) (.ptModify (-4) 0) .untilEndOfTurn)
      (cause := some testCause)
  let gCrewPrompt := mustApply gCrewShrunk p0 (.activate vehId 0)
  let crewNegBothErr :=
    match gCrewPrompt.apply p0 (.choosePermanents #[c33Id, cNegId]) with
    | .error _ => true
    | .ok _ => false
  let gCrewPosOnly := mustApply gCrewPrompt p0 (.choosePermanents #[c33Id])
  let manaCrewNegBothErr :=
    match gCrewShrunk.activateManaAbility p0 manaVehId 0 #[.colored .green] #[c33Id, cNegId] with
    | .error _ => true
    | .ok _ => false
  let manaCrewPosOk :=
    match gCrewShrunk.activateManaAbility p0 manaVehId 0 #[.colored .green] #[c33Id] with
    | .ok _ => true
    | .error _ => false
  --     (iii) `Costs.payBeamMeUp` pause deferral (`.finishPayBeamMeUp`):
  let bmuSpellDef : CardDef := {
    name := "P62i1 BeamSpell", manaCost := ManaCost.ofGeneric 3, types := #[.instant]
    keywords := #[.beamMeUp (CostSpec.ofGeneric 1)]
    spellAbility := some { effect := Effect.gainLife 2 }
  }
  let gBmu0 :=
    addPermanent (insertObject gRep bmuSpellDef p0 (.graveyard p0)) bear p0 p0
  let bmuGyId := (gBmu0.player p0).graveyard.back!
  let bmuBearId := (gBmu0.permanentsOf p0).find? (·.name == bear.name) |>.get!.id
  let (gBmuStack, bmuStackId) := gBmu0.move bmuGyId .stack (some p0) (cause := some testCause)
  let gBmuPaused0 := gBmuStack.change (.pending (.chooseReplacement p0 #[dRidA, dRidB]))
  let gBmuPaused :=
    match gBmuPaused0.payBeamMeUp p0 bmuStackId bmuBearId with
    | .ok g => g
    | .error e => panic! s!"payBeamMeUp failed: {e}"
  let gBmuResumed := mustApply gBmuPaused p0 (.chooseReplacement dRidA)
  let costFixesOk :=
    gTwAnn.proposedSpell.any (fun pr => pr.teamworkNeed == some 4) &&
    twTapErr &&
    gTwFinishRev.proposedSpell.isNone && gTwFinishRev.stack.isEmpty &&
    gCrewShrunk.power (gCrewShrunk.object! cNegId) == -2 &&
    crewNegBothErr &&
    gCrewPosOnly.pending == .none &&
    manaCrewNegBothErr && manaCrewPosOk &&
    !GameEvent.beamMeUpPaid gBmuPaused.events bmuStackId &&
    !gBmuPaused.log.any (fun s => (s.splitOn "beam me up").length > 1) &&
    GameEvent.beamMeUpPaid gBmuResumed.events bmuStackId &&
    gBmuResumed.log.any (fun s => (s.splitOn "beam me up").length > 1)

  mustHold62i1 "1a_chainLiveProp" chainLivePropOk &&
  mustHold62i1 "1b_probeRestoreFix" probeRestoreFixOk &&
  mustHold62i1 "1c_pausedReplProbes" pausedReplProbesOk &&
  mustHold62i1 "1d_nestedOrphAndLeave" nestedOrphAndLeaveOk &&
  mustHold62i1 "1e_leaveAndPostLog" leaveAndPostLogOk &&
  mustHold62i1 "1f_costFixes" costFixesOk &&
  mustHold62i1 "1.replay"
    (replayOk62i1 #[gChainedLiveProp, gChainedLiveFc, gPoppedIdleDone, gPoppedWrongPrio,
      gPoppedIdleSettlingRun, gOrphFc, gOrphPrio, gOrphWard, gOrphFcPausedRun,
      gOrphWardQueuedRun, gOrphWardAfterAns, gOrphWardNestedAns, gOrphWardPendingAns,
      gOrphWardOpenAns, gOrphWardIwOpenAns, gOrphWardIwScryDone, gPostLeaveRev,
      gDefExRes, gTwFinishRev, gCrewPosOnly, gBmuResumed])

end Phase62Item1EventAlignment

/-! ### Phase 62 Item 2: `withBatchCoreReturn` nested `innerOpenedPause`, `.chooseLegend`
`g.sbaPaused` across `pauseIfNeeded`/`resumeInterpreter`/`Movement.move`/`withProposalAction`/
`finishLibraryLookCore`/`Tokens`/`Pumps`, `execDamage` `trackExcess` under `g.sbaPaused`,
single-pause `.bind` synthetic `stepEnv` frame cleanup, `.distribute` pause share preservation,
Gríma & `execRevealUntilExileLoop` top-of-library redirect & `pushAboveBind` non-empty `queue`,
immediate-flicker two-batch / `MoveMods` / `tapped` / `deferPlayFromExileLogs`,
`AdditionalCostChoice.beamMeUp` `AnyObjId`/remapping, new `isPlayFromExileDeferBoundaryLeaf`
leaves, and `Phasing.lean` zero-replay pre-state reuse -/
section Phase62Item2EventAlignment

private def mustHold62i2 (label : String) (ok : Bool) : Bool :=
  if ok then true else panic! s!"Phase62Item2EventAlignment failed: {label}"

private def replayOk62i2 (gs : Array Game) : Bool :=
  gs.all (fun g => Game.replayEvents g.events == g && allRulesEventsClassified g)

#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let g0 := emptyHand afterDraw p0
  let leyADef : CardDef := { name := "P62i2 LeyA", types := #[.enchantment] }
  let leyBDef : CardDef := { name := "P62i2 LeyB", types := #[.enchantment] }
  let gRep0 := addPermanent (addPermanent g0 leyADef p0 p0) leyBDef p0 p0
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

  -- 2a. `withBatchCoreReturn` nested `| some =>` `innerOpenedPause`:
  --     (i) Opening a non-SBA prompt while `g.pendingReplacement` was already `some` keeps `innerEndCause?`
  --         when `g1.pending != .none && g1.pendingReplacement != g.pendingReplacement`;
  --     (ii) Queuing a deferred PFE log with `g1.pending == .none` does NOT leak `innerEndCause?` onto an
  --          enclosing `prevCause? = none` batch!
  let (gNestedNoLeak, nestedBatchCauseAfterNoLeak) :=
    g0.withBatchCoreReturn none fun gOuter =>
      let (gInner, _) :=
        gOuter.withBatchCoreReturn (some testCause) fun gIn =>
          (gIn.chainPendingReplacement (.finishPostStep (.emitExpiredPlayFromExileFrom 0)), ())
      (gInner, gInner.currentBatch.bind (·.2))
  let nestedBatchCauseAfterPrompt :=
    (g0.withBatchCoreReturn none fun gOuter =>
      let gPre := gOuter.change (.pendingReplacement (some (.logMessage "pre")))
      let (gInner, _) :=
        gPre.withBatchCoreReturn (some testCause) fun gIn =>
          ((gIn.change (.pending (.mayResolve p0))).chainPendingReplacement (.logMessage "inner"), ())
      (gInner, gInner.currentBatch.bind (·.2))).2
  let nestedBatchPauseOk :=
    nestedBatchCauseAfterNoLeak.isNone &&
    nestedBatchCauseAfterPrompt == some testCause &&
    gNestedNoLeak.currentBatch.isNone

  -- 2b. `.chooseLegend` (`g.sbaPaused`) across `Movement.move`, `withProposalAction`,
  --     `finishLibraryLookCore`, `Tokens`, `Pumps`, and `Interpreter` (`pauseIfNeeded`/`resumeInterpreter`)!
  let legDef : CardDef := {
    creature "P62i2 Legend" ManaCost.empty #["Legend"] 2 2 with supertypes := #[.legendary]
  }
  let gLeg0 :=
    insertObject (addPermanent (addPermanent (addPermanent g0 legDef p0 p0) legDef p0 p0) bear p0 p0)
      forest p0 (.library p0)
  let legIds := ((gLeg0.permanentsOf p0).filter (·.name == legDef.name)).map (·.id)
  let legBearId := (gLeg0.permanentsOf p0).find? (·.name == bear.name) |>.get!.id
  let legPending : Pending := .chooseLegend p0 legDef.name legIds
  let gLegPaused := gLeg0.change (.pending legPending)
  let (gLegMove, _) := gLegPaused.move legBearId (.graveyard p0) none (cause := some testCause)
  let gLegPropAct :=
    (gLegPaused.change .saveProposalCheckpoint).withProposalAction .manaAbility id
  let gLegLook := gLegPaused.finishLibraryLookCore
  let (gLegTok, _) := gLegPaused.createOneToken p0 bear (cause := some testCause)
  let gLegPump := gLegPaused.amass p0 .orc 2
  let gLegInterp :=
    gLegPaused.applyUnified p0
      { body := .seq #[
          .moveZone (.inZones .battlefield (.named (.literal bear.name))) .exile .exile {},
          .life (.gain .you (.const 4))] } #[]
  let legendSbaPausedOk :=
    (gLegMove.findObject? legBearId).any (·.isOnBattlefield) &&
    gLegMove.pending == legPending && gLegMove.pendingReplacement.isSome &&
    gLegPropAct.pendingReplacement == some .endProposalAction &&
    gLegLook.pending == legPending &&
    (gLegTok.permanentsOf p0).size == (gLegPaused.permanentsOf p0).size && gLegTok.pendingReplacement.isSome &&
    (gLegPump.permanentsOf p0).size == (gLegPaused.permanentsOf p0).size && gLegPump.pendingReplacement.isSome &&
    (gLegInterp.findObject? legBearId).any (·.isOnBattlefield) &&
    (gLegInterp.player p0).life == (gLegPaused.player p0).life &&
    gLegInterp.pending == legPending && gLegInterp.pendingReplacement.isSome

  -- 2c. `execDamage` `trackExcess` under `g.sbaPaused` preserves `excessDamage` (> 0, not 0) into `.bindClose`!
  let tough4Def : CardDef := creature "P62i2 ToughFour" ManaCost.empty #["Beast"] 4 4
  let gEx0 := addPermanent (addPermanent gRep bear p0 p0) tough4Def p1 p1
  let exSrcId := (gEx0.permanentsOf p0).find? (·.name == bear.name) |>.get!.id
  let gExPaused :=
    (gEx0.change (.pending (.chooseReplacement p0 #[dRidA, dRidB]))).applyUnified p0
      { body := .bind ⟨0⟩
          (.damage (.deal .this
            (.objects (.inZones .battlefield (.named (.literal tough4Def.name))))
            (.const 6) { trackExcess := true }))
          (.life (.gain .you (.stepMetric .excessDamage ⟨0⟩))) }
      #[] (sourceId := some exSrcId)
  let gExRes1 := mustApply gExPaused p0 (.chooseReplacement dRidA)
  let gExDone :=
    match gExRes1.pending with
    | .chooseReplacement q cs => mustApply gExRes1 q (.chooseReplacement cs[0]!)
    | _ => gExRes1
  let execDmgSbaPausedOk :=
    gExDone.pending == .none &&
    (gExDone.player p0).life > (gEx0.player p0).life &&
    gExDone.continuations.isEmpty

  -- 2d. Single-pause `.bind` cleans up synthetic `stepEnv` `ContinuationFrame` (`continuations.isEmpty`)!
  let gRevSingle0 := insertObject (insertObject gRep bear p0 (.library p0)) forest p0 (.library p0)
  let gRevSinglePaused :=
    (gRevSingle0.change (.pending (.chooseReplacement p0 #[dRidA, dRidB]))).applyUnified p0
      { body := .bind ⟨0⟩
          (.player (.inspectLibrary {
            source := .revealUntil .you (.hasType .creature) (.const 1) true
            action := .none
            rest := .leaveInPlace
          }))
          (.ifCond (.stepSucceeded ⟨0⟩) (.life (.gain .you (.const 5))) .noop) } #[]
  let gRevSingleDone := mustApply gRevSinglePaused p0 (.chooseReplacement dRidA)
  let singlePauseCleanupOk :=
    gRevSingleDone.pending == .none &&
    (gRevSingleDone.player p0).life == (gRevSingle0.player p0).life + 5 &&
    gRevSingleDone.continuations.isEmpty

  -- 2e. `.distribute` pause share preservation: 5 counters distributed across 2 creatures with counter-put
  --     replacement choice pause on creature 0 -> creature 0 gets share 3, creature 1 gets share 2!
  let cRidA : ReplacementId := { kind := .extraCounterOnPermanents, object := some qLeyA }
  let cRidB : ReplacementId := { kind := .extraCounterOnPermanents, object := some qLeyB }
  let bearBDef : CardDef := creature "P62i2 BearB" ManaCost.empty #["Bear"] 2 2
  let gDist0 :=
    ((addPermanent (addPermanent gRep0 bear p0 p0) bearBDef p0 p0).createEffect
      (.replacement {
        id := cRidA, source := some qLeyA, controller := some p0, affectedPlayer := p0,
        kind := .modifyCountersPut none (some .plusOnePlusOne) 1 1 }) (cause := some testCause)).createEffect
      (.replacement {
        id := cRidB, source := some qLeyB, controller := some p0, affectedPlayer := p0,
        kind := .modifyCountersPut none (some .plusOnePlusOne) 0 2 }) (cause := some testCause)
  let distAId := (gDist0.permanentsOf p0).find? (·.name == bear.name) |>.get!.id
  let distBId := (gDist0.permanentsOf p0).find? (·.name == bearBDef.name) |>.get!.id
  let gDistPaused :=
    gDist0.applyUnified p0
      { body := .permanent (.modifyCounters (.distribute .plusOnePlusOne (.const 5))
          (.inZones .battlefield (.hasType .creature))) } #[]
  -- Share 3 -> (3+1)*2 = 8; share 2 -> (2+1)*2 = 6 (if share reset to 3 or 5, creature B would get 8 or 12!).
  let gDistStep1 := mustApply gDistPaused p0 (.chooseReplacement cRidA)
  let gDistDone :=
    match gDistStep1.pending with
    | .chooseReplacement q cs => mustApply gDistStep1 q (.chooseReplacement cs[0]!)
    | _ => gDistStep1
  let distributePauseOk :=
    (match gDistPaused.pending with | .chooseReplacement .. => true | _ => false) &&
    gDistDone.pending == .none &&
    (gDistDone.object! distAId).status.counterCount .plusOnePlusOne == 8 &&
    (gDistDone.object! distBId).status.counterCount .plusOnePlusOne == 6

  -- 2f. Gríma & `execRevealUntilExileLoop` pause & `pushAboveBind` non-empty `queue`!
  let instCardDef : CardDef := {
    name := "P62i2 GrimaBolt", manaCost := ManaCost.ofGeneric 1, types := #[.instant]
    spellAbility := some { effect := Effect.gainLife 1 }
  }
  let grimaInstr : Instruction :=
    .bind ⟨0⟩
      (.player (.inspectLibrary {
        source := .revealUntil (.triggerPlayer .damagedPlayer)
          (.any #[.hasType .instant, .hasType .sorcery]) (.const 1) true
        action := .none
        rest := .leaveInPlace
      }))
      (.seq #[
        .stack (.mayCastOrPlay (.stepObjects ⟨0⟩) { freeCast := true, castNow := true }),
        .moveZone (.stepObjects ⟨0⟩) (.library .owner .bottomRandom) .put {}])
  let gGrima0 :=
    insertObject (insertObject gRep instCardDef p1 (.library p1)) forest p1 (.library p1)
  let gGrimaPaused :=
    (gGrima0.change (.pending (.chooseReplacement p0 #[dRidA, dRidB]))).applyUnified p0
      { body := grimaInstr } #[]
  let gGrimaResumed := mustApply gGrimaPaused p0 (.chooseReplacement dRidA)
  -- `pushAboveBind` non-empty `queue`: `.seq #[.revealUntil ..., .life (.gain .you (.const 7))]`
  -- paused on replacement: `.life (.gain 7)` must NOT run until `.afterRevealUntilExileLoop` finishes!
  let gPushQ0 := insertObject (insertObject gRep bear p0 (.library p0)) forest p0 (.library p0)
  let gPushQPaused :=
    (gPushQ0.change (.pending (.chooseReplacement p0 #[dRidA, dRidB]))).applyUnified p0
      { body := .seq #[
          .player (.inspectLibrary {
            source := .revealUntil .you (.hasType .creature) (.const 1) true
            action := .none
            rest := .leaveInPlace
          }),
          .life (.gain .you (.const 7))] } #[]
  let gPushQDone := mustApply gPushQPaused p0 (.chooseReplacement dRidA)
  let revealQueueOk :=
    (match gGrimaResumed.pending with | .resolutionChoice q (.mayCastGrima ..) => q == p0 | _ => false) &&
    (gPushQPaused.player p0).life == (gPushQ0.player p0).life &&
    (gPushQDone.player p0).life == (gPushQ0.player p0).life + 7 &&
    gPushQDone.objects.any (fun o => o.zone == .exile && o.name == bear.name)

  -- 2g. Immediate-flicker two-batch separation, `MoveMods` (`enterCounters`), and `.returnIfThenExileAtEndStep`
  --     (`tapped := false`)!
  let gFlkOpp0 := addPermanent g0 bear p1 p1
  let gFlkOppDone :=
    gFlkOpp0.applyUnified p0
      { body := .moveZone (.inZones .battlefield (.hasType .creature)) .exile .exile
          { delayedReturn? := some (.immediately false .controller) } } #[]
  let flkOppExBatches :=
    gFlkOppDone.events.filterMap fun
      | .rules _ (.zone (.moved _ _ .battlefield .exile _ _ _ _)) _ b => b
      | _ => none
  let flkOppRetBatches :=
    gFlkOppDone.events.filterMap fun
      | .rules _ (.zone (.moved _ _ .exile .battlefield _ _ _ _)) _ b => b
      | _ => none
  let gFlkMod0 := addPermanent g0 bear p0 p0
  let gFlkModDone :=
    gFlkMod0.applyUnified p0
      { body := .moveZone (.inZones .battlefield (.hasType .creature)) .exile .exile
          { delayedReturn? := some (.immediately false .owner)
            enterCounters := #[(.plusOnePlusOne, .const 2)] } } #[]
  let flkModPerm? := (gFlkModDone.permanentsOf p0).find? (·.name == bear.name)
  let gFlkCond0 := addPermanent g0 bear p0 p0
  let gFlkCondDone :=
    gFlkCond0.applyUnified p0
      { body := .moveZone (.inZones .battlefield (.hasType .creature)) .exile .exile
          { delayedReturn? := some (.returnIfThenExileAtEndStep (.hasType .creature) false .controller) } } #[]
  let flkCondPerm? := (gFlkCondDone.permanentsOf p0).find? (·.name == bear.name)
  let immediateFlickerOk :=
    flkOppExBatches.size == 1 && flkOppRetBatches.size == 1 &&
    flkOppExBatches[0]! != flkOppRetBatches[0]! &&
    (gFlkOppDone.permanentsOf p0).any (·.name == bear.name) &&
    flkModPerm?.any (fun o => o.status.counterCount .plusOnePlusOne == 2) &&
    flkCondPerm?.any (fun o => !o.status.tapped) &&
    gFlkCondDone.delayedTriggers.any (fun dt => match dt.kind with | .endStepExile _ => true | _ => false)

  -- 2h. `AdditionalCostChoice.beamMeUp` CR 734.1 reversal scanning/remapping, all 10 new
  --     `isPlayFromExileDeferBoundaryLeaf` leaves, and `Phasing.lean` zero-replay pre-state reuse!
  --     Verify that an unreversed `GameEvent.announced` carrying `.beamMeUp` targeting a pre-checkpoint
  --     creature stays consistent across CR 734.1 reversal!
  let gBmuRev0 := addPermanent (insertObject g0 bear p0 (.hand p0)) bear p0 p0
  let bmuRevPermId := (gBmuRev0.permanentsOf p0).find? (·.name == bear.name) |>.get!.id
  let gBmuRevCkpt := gBmuRev0.change .saveProposalCheckpoint
  let gBmuRevAnn :=
    gBmuRevCkpt.record (GameEvent.announced g0.turnNumber bmuRevPermId (costs := #[.beamMeUp bmuRevPermId]))
  let gBmuRevDone :=
    match gBmuRevAnn.reverseToProposalCheckpoint? with
    | .ok g => g
    | .error _ => gBmuRevAnn
  let newPfeLeaves : Array PendingReplacement := #[
    .finishFreshAmass p0 .orc 1 none none,
    .finishPostStep (.hawkeyeArrows p0 #[] #[] 0 none),
    .finishSbaSweep #[] #[] .dyingCreatures #[] #[] #[] #[] #[] #[] #[] #[] false,
    .afterLastPermanentEnters (some ⟨1⟩) false none,
    .finishPutLandFromHand ⟨1⟩,
    .finishPostStep (.putArtifactOntoBattlefield p0 ⟨1⟩ none),
    .finishPostStep (.enteredBattlefieldSilent ⟨1⟩ false),
    .finishPostStep (.returnedBattlefieldEndStep ⟨1⟩ false),
    .finishPostStep (.returnedToBattlefield ⟨1⟩ false),
    .finishPostStep (.putOntoBattlefieldHasteAtFour p0 ⟨1⟩ 4 false)
  ]
  let gPhase0 := addPermanent g0 bear p0 p0
  let phaseBearId := (gPhase0.permanentsOf p0).find? (·.name == bear.name) |>.get!.id
  let gPhasedOut := gPhase0.phaseOut (gPhase0.object! phaseBearId)
  let gPhasedIn := gPhasedOut.phaseInControlled p0
  let pfeAndPhaseOk :=
    gBmuRevDone.proposalCheckpoint.isNone &&
    newPfeLeaves.all PendingReplacement.isPlayFromExileDeferBoundaryLeaf &&
    (gPhasedOut.object! phaseBearId).status.phasedOut &&
    !(gPhasedIn.object! phaseBearId).status.phasedOut

  mustHold62i2 "2a_nestedBatchPause" nestedBatchPauseOk &&
  mustHold62i2 "2b_legendSbaPaused" legendSbaPausedOk &&
  mustHold62i2 "2c_execDmgSbaPaused" execDmgSbaPausedOk &&
  mustHold62i2 "2d_singlePauseCleanup" singlePauseCleanupOk &&
  mustHold62i2 "2e_distributePause" distributePauseOk &&
  mustHold62i2 "2f_revealQueue" revealQueueOk &&
  mustHold62i2 "2g_immediateFlicker" immediateFlickerOk &&
  mustHold62i2 "2h_pfeAndPhase" pfeAndPhaseOk &&
  mustHold62i2 "2.replay"
    (replayOk62i2 #[gNestedNoLeak, gExDone, gRevSingleDone, gDistDone, gGrimaResumed,
      gPushQDone, gFlkOppDone, gFlkModDone, gFlkCondDone, gBmuRevDone, gPhasedIn])

end Phase62Item2EventAlignment

/-! ### Phase 62 Item 3: 4-player Myriad `execCreate` replacement-choice pause preserving
`.afterTokensEnter`/`.endOfCombatExile` + tied `.copyOf` + multi-player `pids`, face-down Morph
spell redirected to `.exile` across `.chooseReplacement` entering face-up, `HasTextChange EnterMods`
& `printEnterMods`, `cantSacrificeObject` on delayed sacrifices & `.sacrificeAtEndStepUnless`,
Impending/Adventure/MDFC/Morph origin-zone Layer-6 Flash, `lockInTargetCostReduction` non-permanent
& `.increaseGeneric`, Layer 4 & 7b peer/emblem/conditional-Aura statics, Aura Layer-6
`enchantRestriction`, emblem/static-granted `landHasLanternGrant` & command-zone emblems, and
`mkHistoricalGameAt` prefix-bounded `chosenX` -/
section Phase62Item3EventAlignment

private def mustHold62i3 (label : String) (ok : Bool) : Bool :=
  if ok then true else panic! s!"Phase62Item3EventAlignment failed: {label}"

private def replayOk62i3 (gs : Array Game) : Bool :=
  gs.all (fun g => Game.replayEvents g.events == g && allRulesEventsClassified g)

#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let p2 : PlayerId := ⟨2⟩
  let p3 : PlayerId := ⟨3⟩
  let g0 := emptyHand afterDraw p0
  let g4 := (g0.change (.addPlayer { id := p2, name := "Liliana" })).change
    (.addPlayer { id := p3, name := "Jace" })

  -- 3a. 4-player Myriad `execCreate` replacement-choice pause preserving `.afterTokensEnter` /
  --     `.endOfCombatExile` + tied `.copyOf` prompting `.chooseTokenCopyObject` + multi-player `pids`!
  let myriadDef : CardDef := {
    creature "P62i3 MyriadScout" ManaCost.empty #["Scout"] 2 2 with
    keywords := #[Keyword.myriad]
  }
  let pwDef : CardDef := { name := "P62i3 P2Walker", types := #[.planeswalker], loyalty := some 4 }
  let myrReplSpecA : CustomTokenSpec := {
    name? := some "P62i3 BeastCopy", types := #[.creature]
    power? := some (.const 3), toughness? := some (.const 3), abilities := #[]
  }
  let myrReplSpecB : CustomTokenSpec := {
    name? := some "P62i3 AngelCopy", types := #[.creature]
    power? := some (.const 4), toughness? := some (.const 4), abilities := #[]
  }
  let tokReplADef : CardDef := {
    name := "P62i3 TokReplA", types := #[.enchantment]
    staticAbilities := #[.replacement none (.replaceTokens .you (.hasType .creature) (.custom myrReplSpecA))]
  }
  let tokReplBDef : CardDef := {
    name := "P62i3 TokReplB", types := #[.enchantment]
    staticAbilities := #[.replacement none (.replaceTokens .you (.hasType .creature) (.custom myrReplSpecB))]
  }
  let gMyr0Raw :=
    addPermanent (addPermanent (addPermanent (addPermanent g4 myriadDef p0 p0) pwDef p2 p2)
      tokReplADef p0 p0) tokReplBDef p0 p0
  let pwId := (gMyr0Raw.permanentsOf p2).find? (·.name == pwDef.name) |>.get!.id
  let gMyr0 := gMyr0Raw.recordPutCounters pwId .loyalty 4 (some p2) (cause := some testCause)
  let myrId := (gMyr0.permanentsOf p0).find? (·.name == myriadDef.name) |>.get!.id
  let gMyrAtk := mustApply (gMyr0.beginStep .declareAttackers) p0 (.declareAttackers #[myrId] (some p1))
  let gMyrMayP2 := mustApply (mustApply (mustApply (mustApply gMyrAtk p0 .pass) p1 .pass) p2 .pass) p3 .pass
  -- Accept Myriad for `p2` (who has a planeswalker -> `oppTargets.size == 2`) -> hits 2 non-commuting token replacements!
  let gMyrReplP2 := mustApply gMyrMayP2 p0 .accept
  let gMyrStep := Id.run do
    let mut g := gMyrReplP2
    for _ in [0:16] do
      if g.pending == .none then break
      match g.pending with
      | .chooseReplacement q cs => g := mustApply g q (.chooseReplacement cs[0]!)
      | .mayResolve q => g := mustApply g q .accept
      | .resolutionChoice q (.chooseEnteringAttackTarget ..) =>
        match Agent.choose g q with
        | some act => g := mustApply g q act
        | none => break
      | _ => break
    return g
  let myrToks := (gMyrStep.permanentsOf p0).filter (·.printed.isToken)
  let myrEocExileIds := gMyrStep.delayedTriggers.filterMap fun dt =>
    match dt.kind with | .endOfCombatExile oid => some oid | _ => none
  -- Tied `.copyOf` in `execCreate`: two 2/2 creatures with greatest power -> prompts `.chooseTokenCopyObject`!
  let bear2Def : CardDef := creature "P62i3 BearTwo" ManaCost.empty #["Bear"] 2 2
  let gTiedCopy0 := addPermanent (addPermanent g0 bear p0 p0) bear2Def p0 p0
  let gTiedCopyPrompt :=
    gTiedCopy0.applyUnified p0
      { body := .create (.tokens .you (.const 1)
          (.copyOf (.extremum .max .power (.inZones .battlefield (.hasType .creature))) #[]) {}) } #[]
  let tiedChoiceId? :=
    match gTiedCopyPrompt.pending with
    | .resolutionChoice _ (.chooseTokenCopyObject ids ..) => ids[0]?
    | _ => none
  let gTiedCopyDone :=
    match tiedChoiceId? with
    | some cid => mustApply gTiedCopyPrompt p0 (.choosePermanents #[cid])
    | none => gTiedCopyPrompt
  -- Multi-player `pids` `execCreate` with replacement pause on `p0`: must NOT overwrite `p0`'s prompt or create `p1`'s early!
  let gMultiP0 := addPermanent (addPermanent g0 tokReplADef p0 p0) tokReplBDef p0 p0
  let gMultiPPaused :=
    gMultiP0.applyUnified p0
      { body := .create (.tokens (.matching .anyPlayer .any) (.const 1) (.custom myrReplSpecA) {}) } #[]
  let gMultiPDone :=
    match gMultiPPaused.pending with
    | .chooseReplacement q cs => mustApply gMultiPPaused q (.chooseReplacement cs[0]!)
    | _ => gMultiPPaused
  let myriadAndCreateOk :=
    mustHold62i3 "3a_myrRepl" (match gMyrReplP2.pending with | .chooseReplacement .. => true | _ => false) &&
    mustHold62i3 "3a_myrNone" (gMyrStep.pending == .none) &&
    mustHold62i3 "3a_myrToks" (myrToks.size >= 2) &&
    mustHold62i3 "3a_myrEoc" (myrToks.all (fun t => myrEocExileIds.contains t.id)) &&
    mustHold62i3 "3a_tiedPrompt" tiedChoiceId?.isSome &&
    mustHold62i3 "3a_tiedDone" ((gTiedCopyDone.permanentsOf p0).any (·.printed.isToken)) &&
    mustHold62i3 "3a_multiPaused" (match gMultiPPaused.pending with | .chooseReplacement .. => true | _ => false) &&
    mustHold62i3 "3a_multiP1Wait" (gMultiPPaused.permanentsOf p1).isEmpty &&
    mustHold62i3 "3a_multiDone" (gMultiPDone.pending == .none) &&
    mustHold62i3 "3a_multiP0Tok" ((gMultiPDone.permanentsOf p0).any (·.printed.isToken)) &&
    mustHold62i3 "3a_multiP1Tok" ((gMultiPDone.permanentsOf p1).any (·.printed.isToken))

  -- 3b. Face-down Morph spell redirected to `.exile` across `.chooseReplacement` enters face-up (CR 406.3),
  --     while explicit `faceDown? := some true` still enters `.exile` face-down!
  let leyADef : CardDef := { name := "P62i3 LeyA", types := #[.enchantment] }
  let leyBDef : CardDef := { name := "P62i3 LeyB", types := #[.enchantment] }
  let gMoveRepl0 := addPermanent (addPermanent g0 leyADef p0 p0) leyBDef p0 p0
  let rA := (gMoveRepl0.permanentsOf p0).find? (·.name == leyADef.name) |>.get!.id
  let rB := (gMoveRepl0.permanentsOf p0).find? (·.name == leyBDef.name) |>.get!.id
  let ridTap : ReplacementId := { kind := .addNoncombatDamage, object := some rA }
  let ridEx : ReplacementId := { kind := .multiplyDamage, object := some rB }
  let morphDef : CardDef := {
    creature "P62i3 MorphSpell" (ManaCost.ofGeneric 5) #["Beast"] 4 4 with
    keywords := #[.morph (CostSpec.ofGeneric 2)]
  }
  let gMorphEx0 :=
    ((insertObject gMoveRepl0 morphDef p0 (.hand p0)).record
      (GameEvent.manaAdded g0.turnNumber p0 #[{ mana := .colorless }, { mana := .colorless }, { mana := .colorless }]))
  let gMorphStack :=
    mustApply (mustApply (mustApply gMorphEx0 p0 (.cast (gMorphEx0.player p0).hand.back!)) p0 (.announceKicker true)) p0 .pay
  let morphStackId := gMorphStack.stack.back!.objectId
  -- Pause `gMorphStack.move morphStackId .exile` with `faceDown? = none`: `PendingReplacement.move` preserves
  -- `faceDown? := none`, so on resume it enters `.exile` face-up (`!o.status.faceDown`), whereas an explicit
  -- `faceDown? := some true` move across `.chooseReplacement` still enters `.exile` face-down!
  let gMorphPausedMove :=
    (gMorphStack.change (.pending (.chooseReplacement p0 #[ridTap, ridEx]))).move
      morphStackId .exile none (cause := some testCause) |>.1
  let gMorphResumedEx := mustApply gMorphPausedMove p0 (.chooseReplacement ridTap)
  let gExplicitFd0 := insertObject gMoveRepl0 bear p0 (.hand p0)
  let expFdHandId := (gExplicitFd0.player p0).hand.back!
  let gExplicitFdPaused :=
    (gExplicitFd0.change (.pending (.chooseReplacement p0 #[ridTap, ridEx]))).move
      expFdHandId .exile none (faceDown? := some true) (cause := some testCause) |>.1
  let gExplicitFdResumed := mustApply gExplicitFdPaused p0 (.chooseReplacement ridTap)
  let faceDownMoveOk :=
    (gMorphStack.object! morphStackId).status.faceDown &&
    (gMorphResumedEx.objects.find? (fun o => o.zone == .exile && o.name == morphDef.name)).any
      (fun o => !o.status.faceDown) &&
    (gExplicitFdResumed.objects.find? (fun o => o.zone == .exile && o.name == bear.name)).any
      (fun o => o.status.faceDown)

  -- 3c. `HasTextChange EnterMods.attackingPlayer?` & `printEnterMods`, `cantSacrificeObject` on delayed
  --     sacrifices, and `.sacrificeAtEndStepUnless` preserving & evaluating its `Condition`!
  let emAttackGob : EnterMods := {
    tapped := true, attacking := true
    attackingPlayer? := some (.matching .opponent
      (.controls { zones := .battlefield, pred := .hasSubtype (.literal .goblin) } (.const 1)))
  }
  let emAttackBear := HasTextChange.applyTextChanges #[.replaceCreatureType .goblin .bear] emAttackGob
  let emPrinted :=
    Effect.toOracle {} {
      body := .create (.tokens .you (.const 1) (.predefined .treasure) emAttackGob)
    }
  let cantSacDef : CardDef := {
    name := "P62i3 CantSac", types := #[.enchantment]
    staticAbilities := #[.ruleModifying none (.player (.cantSacrifice .you (.hasType .creature)))]
  }
  let gCantSac0 := addPermanent (addPermanent g0 cantSacDef p0 p0) bear p0 p0
  let csBearId := (gCantSac0.permanentsOf p0).find? (·.name == bear.name) |>.get!.id
  let gCantSacEnd := gCantSac0.resolveDelayedTrigger p0 (.endStepSacrifice csBearId) testCause
  let gCantSacEoc := gCantSacEnd.resolveDelayedTrigger p0 (.endOfCombatSacrifice csBearId) testCause
  -- `.sacrificeAtEndStepUnless`: create token with condition "you control an artifact"
  let sacUnlessCond : Condition := .exists (.inZones .battlefield (.all #[.hasType .artifact, .controlledBy .you]))
  let fragileSpec : CustomTokenSpec := {
    name? := some "P62i3 Fragile", types := #[.creature]
    power? := some (.const 1), toughness? := some (.const 1), abilities := #[]
  }
  let gSacUnlessNoArt :=
    g0.applyUnified p0
      { body := .create (.tokens .you (.const 1) (.custom fragileSpec)
          { delayedAction? := some (.sacrificeAtEndStepUnless sacUnlessCond) }) } #[]
  let fragileId := (gSacUnlessNoArt.permanentsOf p0).find? (·.printed.isToken) |>.get!.id
  let gSacUnlessFired :=
    gSacUnlessNoArt.resolveDelayedTrigger p0 (.endStepSacrificeUnless fragileId sacUnlessCond) testCause
  let artDef : CardDef := { name := "P62i3 Relic", types := #[.artifact] }
  let gSacUnlessWithArt :=
    (addPermanent gSacUnlessNoArt artDef p0 p0).resolveDelayedTrigger p0
      (.endStepSacrificeUnless fragileId sacUnlessCond) testCause
  let enterModsAndDelayedSacOk :=
    emAttackBear.attackingPlayer? == some (.matching .opponent
      (.controls { zones := .battlefield, pred := .hasSubtype (.literal .bear) } (.const 1))) &&
    (emPrinted.splitOn "attacking").length > 1 &&
    (gCantSacEoc.findObject? csBearId).any (·.isOnBattlefield) &&
    gSacUnlessNoArt.delayedTriggers.any (fun dt => match dt.kind with | .endStepSacrificeUnless id _ => id == fragileId | _ => false) &&
    !(gSacUnlessFired.findObject? fragileId).any (·.isOnBattlefield) &&
    (gSacUnlessWithArt.findObject? fragileId).any (·.isOnBattlefield)

  -- 3d. Origin-zone Layer-6 Flash for Impending / Adventure / MDFC / Morph AND `lockInTargetCostReduction`
  --     for non-permanent slot-0 targets & `.increaseGeneric`!
  let allHandFlashDef : CardDef := {
    name := "P62i3 AllHandFlash", types := #[.enchantment]
    staticAbilities := #[
      .continuous none { zones := { zones := #[.hand], owner := .ofPlayer .you }, pred := .anyObject }
        (.grantKeywords #[Keyword.flash])
    ]
  }
  let impDef : CardDef := {
    creature "P62i3 ImpFlash" (ManaCost.ofGeneric 5) #["Avatar"] 5 5 with
    types := #[.enchantment, .creature]
    keywords := #[.impending 4 (CostSpec.ofGeneric 2)]
  }
  let advDef : CardDef := {
    creature "P62i3 AdvFront" (ManaCost.ofGeneric 4) #["Knight"] 3 3 with
    subFaces := #[{
      kind := .adventure, name := "P62i3 AdvSorc", manaCost := ManaCost.zero
      types := #[.sorcery], spellAbility := some { effect := Effect.gainLife 1 }
    }]
  }
  let mdfcBackDef : CardDef := {
    name := "P62i3 MdfcBack", manaCost := ManaCost.zero, types := #[.sorcery]
    spellAbility := some { effect := Effect.gainLife 1 }
  }
  let mdfcFrontDef : CardDef := {
    creature "P62i3 MdfcFront" (ManaCost.ofGeneric 4) #["Wizard"] 2 2 with
    otherFace := some mdfcBackDef
  }
  let gFlashUpkeep := (addPermanent g0 allHandFlashDef p0 p0).record (GameEvent.stepBegan g0.turnNumber .upkeep)
  let gImpUp0 :=
    (insertObject gFlashUpkeep impDef p0 (.hand p0)).record
      (GameEvent.manaAdded g0.turnNumber p0 #[{ mana := .colorless }, { mana := .colorless }])
  let gImpUpCast := mustApply gImpUp0 p0 (.cast (gImpUp0.player p0).hand.back!)
  let gAdvUp0 := insertObject gFlashUpkeep advDef p0 (.hand p0)
  let advUpObj := gAdvUp0.object! (gAdvUp0.player p0).hand.back!
  let gMdfcUp0 := insertObject gFlashUpkeep mdfcFrontDef p0 (.hand p0)
  let mdfcUpObj := gMdfcUp0.object! (gMdfcUp0.player p0).hand.back!
  let gMorphUp0 :=
    (insertObject gFlashUpkeep morphDef p0 (.hand p0)).record
      (GameEvent.manaAdded g0.turnNumber p0 #[{ mana := .colorless }, { mana := .colorless }, { mana := .colorless }])
  let morphUpObj := gMorphUp0.object! (gMorphUp0.player p0).hand.back!
  let gMorphUpCast := mustApply gMorphUp0 p0 (.cast morphUpObj.id)
  -- `lockInTargetCostReduction`: player slot-0 target reduction AND target-dependent `.increaseGeneric`!
  let playerDiscSpell : CardDef := {
    name := "P62i3 PlayerDisc", manaCost := ManaCost.ofGeneric 3, types := #[.instant]
    staticAbilities := #[
      .costModifier (some (.playerPred (.target 0) (.matchesExpr (.matching .opponent .any))))
        .thisSpell (.reduceGeneric (.const 2))
    ]
    spellAbility := some {
      effect := { targets := { slots := #[{ domain := .player .any }] }, body := .life (.lose (.target 0) (.const 1)) }
    }
  }
  let targetTaxSpell : CardDef := {
    name := "P62i3 TargetTax", manaCost := ManaCost.ofGeneric 1, types := #[.instant]
    staticAbilities := #[
      .costModifier (some (.exists (.filter (.target 0) (.hasType .creature)))) .thisSpell (.increaseGeneric (.const 2))
    ]
    spellAbility := some {
      effect := { targets := { slots := #[{ domain := .anyTarget }] }, body := .damage (.deal .this (.targetSlot 0) (.const 1) {}) }
    }
  }
  let gPDisc0 := insertObject g0 playerDiscSpell p0 (.hand p0)
  let gPDiscT := mustApply (mustApply gPDisc0 p0 (.cast (gPDisc0.player p0).hand.back!)) p0 (.target (.player p1))
  let gTTax0 := addPermanent (insertObject g0 targetTaxSpell p0 (.hand p0)) bear p1 p1
  let tTaxBearId := (gTTax0.permanentsOf p1).find? (·.name == bear.name) |>.get!.id
  let gTTaxT := mustApply (mustApply gTTax0 p0 (.cast (gTTax0.player p0).hand.back!)) p0 (.target (.permanent tTaxBearId))
  let flashAndTargetCostOk :=
    mustHold62i3 "3d_impUp" (gImpUpCast.pending == .chooseKicker p0) &&
    mustHold62i3 "3d_advTiming" (gAdvUp0.timingAllowsCast p0 advDef.adventure.get!.toCardDef (card? := some advUpObj)) &&
    mustHold62i3 "3d_advCanCast" (gAdvUp0.canCastAdventure p0 advUpObj) &&
    mustHold62i3 "3d_mdfcTiming" (gMdfcUp0.timingAllowsCast p0 mdfcBackDef (card? := some mdfcUpObj)) &&
    mustHold62i3 "3d_morphCanCast" (gMorphUp0.canCastMorphFaceDown p0 morphUpObj) &&
    mustHold62i3 "3d_morphCast" (gMorphUpCast.pending == .chooseKicker p0) &&
    mustHold62i3 "3d_pDisc" (gPDiscT.proposedSpell.any (fun pr => pr.cost == ManaCost.ofGeneric 1)) &&
    mustHold62i3 "3d_tTax" (gTTaxT.proposedSpell.any (fun pr => pr.cost.manaValue == 3))

  -- 3e. Layer 7b/4 peer & emblem statics, Aura Layer-6 `enchantRestriction`, emblem/static-granted
  --     `landHasLanternGrant`, and command-zone emblems in timing/casting/cost/mana helpers!
  let l7bPeerDef : CardDef := {
    name := "P62i3 BasePTPeer", types := #[.enchantment]
    staticAbilities := #[
      .continuous none { zones := .battlefield, pred := .hasType .creature }
        (.setBasePT (some (.const 5)) (some (.const 6)))
    ]
  }
  let l4EmblemDef : CardDef := {
    name := "P62i3 L4Emblem", types := #[]
    staticAbilities := #[
      .continuous none { zones := .battlefield, pred := .hasType .creature }
        (.modifyTypes { mode := .add, types := #[.artifact], subtypes := #[.robot] })
    ]
  }
  let gL47 :=
    (addPermanent (addPermanent g0 l7bPeerDef p0 p0) bear p0 p0).createCommandObject p0 l4EmblemDef
  let l47Bear := (gL47.permanentsOf p0).find? (·.name == bear.name) |>.get!
  -- Aura with Layer-6 granted `enchantRestriction` (enchant artifact instead of default creature):
  let plainAuraDef : CardDef := {
    name := "P62i3 Layer6Aura", manaCost := ManaCost.zero, types := #[.enchantment], subtypes := #["Aura"]
  }
  let auraRestrGrantDef : CardDef := {
    name := "P62i3 AuraRestrLord", types := #[.enchantment]
    staticAbilities := #[
      .continuous none { zones := { zones := #[.hand, .stack], owner := .ofPlayer .you }, pred := .hasSubtype (.literal .aura) }
        (.grantStatic #[.enchantRestriction { domain := .object .battlefield (.hasType .artifact) }])
    ]
  }
  let gL6Aura0 :=
    addPermanent (addPermanent (insertObject (addPermanent g0 auraRestrGrantDef p0 p0) plainAuraDef p0 (.hand p0))
      artDef p0 p0) bear p0 p0
  let l6AuraId := (gL6Aura0.player p0).hand.back!
  let l6ArtId := (gL6Aura0.permanentsOf p0).find? (·.name == artDef.name) |>.get!.id
  -- Emblem-borne Lantern grant + Flash emblem:
  let lanternEmblemDef : CardDef := {
    name := "P62i3 LanternEmb", types := #[]
    staticAbilities := #[
      .continuous none { zones := .battlefield, pred := .all #[.hasType .land, .controlledBy .you] }
        (.grantActivated #[ActivatedAbility.manaAbility (.oneOf .anyColor (.const 1))])
    ]
  }
  let flashEmblemDef : CardDef := {
    name := "P62i3 FlashEmb", types := #[]
    staticAbilities := #[
      .continuous none { zones := { zones := #[.hand], owner := .ofPlayer .you }, pred := .hasType .creature }
        (.grantKeywords #[Keyword.flash])
    ]
  }
  let gEmb0 :=
    (((addPermanent g0 forest p0 p0).createCommandObject p0 lanternEmblemDef).createCommandObject
      p0 flashEmblemDef).record (GameEvent.stepBegan g0.turnNumber .upkeep)
  let embForest := (gEmb0.permanentsOf p0).find? (·.name == forest.name) |>.get!
  let gEmbHand := insertObject gEmb0 bear p0 (.hand p0)
  let embHandBear := gEmbHand.object! (gEmbHand.player p0).hand.back!
  let layersAndEmblemsOk :=
    gL47.power l47Bear == 5 && gL47.toughness l47Bear == 6 &&
    gL47.isArtifact l47Bear && gL47.hasSubtype l47Bear .robot &&
    gL6Aura0.legalAuraTargetsOf p0 (gL6Aura0.object! l6AuraId) == #[.permanent l6ArtId] &&
    gEmb0.landHasLanternGrant embForest &&
    gEmbHand.timingAllowsCast p0 bear (card? := some embHandBear)

  -- 3f. `mkHistoricalGameAt` prefix-bounded `chosenX`: spell on `.stack` BEFORE `.cast .announced`
  --     must have `chosenX == none` (MV 1), and AFTER `.cast .announced (chosenX := some 4)` has `chosenX == some 4` (MV 5)!
  let xSpellDef : CardDef := {
    name := "P62i3 XSpell", manaCost := { symbols := #[.x, .colored .green] }, types := #[.sorcery]
    spellAbility := some { effect := Effect.gainLife 1 }
  }
  let gX0 := insertObject g0 xSpellDef p0 (.hand p0)
  let gXProposed := mustApply gX0 p0 (.cast (gX0.player p0).hand.back!)
  let xSpellId := gXProposed.proposedSpell.get!.spellId
  let idxBeforeX := gXProposed.events.size
  let gXAnnounced := mustApply gXProposed p0 (.chooseX 4)
  let idxAfterX := gXAnnounced.events.size
  let gXAfterTail := gXAnnounced.logMsg "p62-hist-x-tail"
  let gHistBeforeX := gXAfterTail.mkHistoricalGameAt idxBeforeX
  let gHistAfterX := gXAfterTail.mkHistoricalGameAt idxAfterX
  let histChosenXOk :=
    idxBeforeX < gXAfterTail.events.size &&
    idxAfterX < gXAfterTail.events.size &&
    (gHistBeforeX.findObject? xSpellId).any (fun o => o.chosenX == none && gHistBeforeX.objectManaValue o == 1) &&
    (gHistAfterX.findObject? xSpellId).any (fun o => o.chosenX == some 4 && gHistAfterX.objectManaValue o == 5)

  mustHold62i3 "3a_myriadAndCreate" myriadAndCreateOk &&
  mustHold62i3 "3b_faceDownMove" faceDownMoveOk &&
  mustHold62i3 "3c_enterModsAndDelayedSac" enterModsAndDelayedSacOk &&
  mustHold62i3 "3d_flashAndTargetCost" flashAndTargetCostOk &&
  mustHold62i3 "3e_layersAndEmblems" layersAndEmblemsOk &&
  mustHold62i3 "3f_histChosenX" histChosenXOk &&
  mustHold62i3 "3.replay"
    (replayOk62i3 #[gMyrStep, gTiedCopyDone, gMultiPDone, gMorphResumedEx, gExplicitFdResumed,
      gCantSacEoc, gSacUnlessFired, gSacUnlessWithArt, gImpUpCast, gMorphUpCast,
      gPDiscT, gTTaxT, gL47, gEmbHand, gXAfterTail])

end Phase62Item3EventAlignment

/-! ### Phase 62 Item 4: no-mana-cost `flashbackUntilEot` without `freeSelf`/`freeRG` stacking,
kicking Sneak/Beam-Me-Up & `announceAdditionalCost` Beam Me Up, `castSpell` stack-granted
Kicker/Gift/Teamwork/Impending, `proposedSpellKeywords` face-down Morph masking, `announceKicker`
precedence, `prop.origPerm` update on Morph/Impending, `isForcedWithoutManaCostProposal` on
`.alternative "pay life"`, Layer-6 `effectiveBeamMeUpCost?` & `canCastFrontFace`, `castFreeCopy`/
`castAsPartOfResolution` unpayable `payLifeEqualManaValue` & `extraGenericCost`/`anyMana`/`budget`,
tightened Widow/Moonstone/`mayCastExiledElseDamage`/`execStack .mayCastOrPlay`/`grantPlayPermToMoved`,
`maxCastManaValue?` across `applyKickerToProposed false`/`finishProposedSpellCosts`/`discardForDraw`
(`findObject?` safety)/`.mayCastCards` `impendingOk`/`Agent.choose` `.chooseX`, and
`.moonstoneMayExile`/`discardToMaxHandSize`/`.endStepGraveReturn` `isDiscardableCard` -/
section Phase62Item4EventAlignment

private def mustHold62i4 (label : String) (ok : Bool) : Bool :=
  if ok then true else panic! s!"Phase62Item4EventAlignment failed: {label}"

private def replayOk62i4 (gs : Array Game) : Bool :=
  gs.all (fun g => Game.replayEvents g.events == g && allRulesEventsClassified g)

#guard
  let p0 : PlayerId := ⟨0⟩
  let g0 := emptyHand afterDraw p0

  -- 4a. No-mana-cost `flashbackUntilEot` without `freeSelf` stacking, kicking Beam Me Up,
  --     and `announceAdditionalCost` Beam Me Up!
  let noMcFreeDef : CardDef := {
    name := "P62i4 NoMcFree", manaCost := ManaCost.empty, types := #[.sorcery]
    staticAbilities := #[.costModifier none .thisSpell .alternativeFree]
    spellAbility := some { effect := Effect.gainLife 2 }
  }
  let gNoMc0 := insertObject g0 noMcFreeDef p0 (.graveyard p0)
  let noMcId := (gNoMc0.player p0).graveyard.back!
  let gNoMcFb := gNoMc0.createEffect (ContinuousEffectSpec.flashbackUntilEot noMcId) (cause := some testCause)
  let thaliaTaxDef : CardDef := {
    name := "P62i4 ThaliaTax", types := #[.enchantment]
    staticAbilities := #[
      .costModifier none (.spells .any .anyObject) (.increaseGeneric (.const 1))
    ]
  }
  let gyStaticPlayDef : CardDef := {
    name := "P62i4 GyPlayLord", types := #[.enchantment]
    staticAbilities := #[
      .ruleModifying none (.play (.mayPlayFrom .you .graveyard (.hasType .sorcery) false))
    ]
  }
  let gNoMcFbTax := addPermanent gNoMcFb thaliaTaxDef p0 p0
  let noMcCastErr :=
    match gNoMcFb.apply p0 (.cast noMcId) with
    | .error _ => true
    | .ok _ => false
  let noMcTaxCastErr :=
    match gNoMcFbTax.apply p0 (.cast noMcId) with
    | .error _ => true
    | .ok _ => false
  let gNoMcStaticGyTax := addPermanent gNoMcFbTax gyStaticPlayDef p0 p0
  let gNoMcStaticGyProp := mustApply gNoMcStaticGyTax p0 (.cast noMcId)
  -- Kicking a Beam Me Up spell preserves Beam Me Up mana cost `{1}` + kicker `{2}` = `{3}` (NOT raw face `{5}` + `{2}`)!
  let kickBmuDef : CardDef := {
    name := "P62i4 KickBmu", manaCost := ManaCost.ofGeneric 5, types := #[.sorcery]
    keywords := #[.beamMeUp (CostSpec.ofGeneric 1), .kicker (CostSpec.ofGeneric 2)]
    spellAbility := some { effect := Effect.gainLife 2 }
  }
  let addCostBmuDef : CardDef := {
    name := "P62i4 AddCostBmu", manaCost := ManaCost.ofGeneric 5, types := #[.sorcery]
    keywords := #[.beamMeUp (CostSpec.ofGeneric 1)]
    spellAbility := some {
      effect := Effect.gainLife 2
      additionalCosts := #[AdditionalCostSpec.mandatory (CostSpec.discardCardOrPayGeneric 2)]
    }
  }
  let gKBmu0 := addPermanent (insertObject g0 kickBmuDef p0 (.graveyard p0)) bear p0 p0
  let kbBearId := (gKBmu0.permanentsOf p0).find? (·.name == bear.name) |>.get!.id
  let gKBmuProp := mustApply gKBmu0 p0 (.castWithBeamMeUp (gKBmu0.player p0).graveyard.back! kbBearId)
  let gKBmuKicked := mustApply gKBmuProp p0 (.announceKicker true)
  let gABmu0 :=
    insertObject (addPermanent (insertObject g0 addCostBmuDef p0 (.graveyard p0)) bear p0 p0)
      forest p0 (.hand p0)
  let abBearId := (gABmu0.permanentsOf p0).find? (·.name == bear.name) |>.get!.id
  let gABmuProp := mustApply gABmu0 p0 (.castWithBeamMeUp (gABmu0.player p0).graveyard.back! abBearId)
  let gABmuGen := mustApply gABmuProp p0 (.chooseAdditionalCost true)
  let fbAndBmuCostOk :=
    mustHold62i4 "4a_noMcEmpty" (gNoMcFb.playManaCost (gNoMcFb.object! noMcId) noMcFreeDef == ManaCost.empty) &&
    mustHold62i4 "4a_noMcFbBlocked"
      (!gNoMcFb.mayPlayFromGraveyard p0 (gNoMcFb.object! noMcId) &&
        !gNoMcFb.canCastFrontFace p0 (gNoMcFb.object! noMcId) &&
        noMcCastErr && noMcTaxCastErr) &&
    mustHold62i4 "4a_noMcStaticGyTax"
      (gNoMcStaticGyProp.proposedSpell.any (fun pr => pr.cost == ManaCost.ofGeneric 1)) &&
    mustHold62i4 "4a_kickBmu" (gKBmuKicked.proposedSpell.any (fun pr => pr.cost.manaValue == 3)) &&
    mustHold62i4 "4a_addCostBmu" (gABmuGen.proposedSpell.any (fun pr => pr.cost.manaValue == 3))

  -- 4b. `castSpell` stack-granted Kicker, `proposedSpellKeywords` face-down Morph masking,
  --     `announceKicker` Kicker+Morph log precedence, `prop.origPerm` update on Morph/Impending,
  --     and `isForcedWithoutManaCostProposal` on `.alternative "pay life"`!
  let plainSorcDef : CardDef := {
    name := "P62i4 PlainSorc", manaCost := ManaCost.ofGeneric 1, types := #[.sorcery]
    spellAbility := some { effect := Effect.gainLife 1 }
  }
  let stackKickLord : CardDef := {
    name := "P62i4 StackKickLord", types := #[.enchantment]
    staticAbilities := #[
      .continuous none { zones := .stack, pred := .hasType .sorcery }
        (.grantKeywords #[.kicker (CostSpec.ofGeneric 1)])
    ]
  }
  let gStKick0 := insertObject (addPermanent g0 stackKickLord p0 p0) plainSorcDef p0 (.hand p0)
  let gStKickProp := mustApply gStKick0 p0 (.cast (gStKick0.player p0).hand.back!)
  -- Face-down Morph spell whose front face has `.teamwork 2`: `proposedSpellKeywords` masks it!
  let morphTwDef : CardDef := {
    creature "P62i4 MorphTw" (ManaCost.ofGeneric 5) #["Bear"] 4 4 with
    keywords := #[.morph (CostSpec.ofGeneric 2), .teamwork 2]
  }
  let gMTw0 := addPermanent (insertObject g0 morphTwDef p0 (.hand p0)) bear p0 p0
  let gMTwProp := mustApply gMTw0 p0 (.cast (gMTw0.player p0).hand.back!)
  let gMTwFaceDown := mustApply gMTwProp p0 (.announceKicker true)
  -- Spell with BOTH `.kicker` and `.morph`: `announceKicker true` logs `"kicks the spell"`!
  let kickMorphDef : CardDef := {
    creature "P62i4 KickMorph" (ManaCost.ofGeneric 2) #["Bear"] 2 2 with
    keywords := #[.kicker (CostSpec.ofGeneric 1), .morph (CostSpec.ofGeneric 2)]
  }
  let gKM0 := insertObject g0 kickMorphDef p0 (.hand p0)
  let gKMProp := mustApply gKM0 p0 (.cast (gKM0.player p0).hand.back!)
  let gKMAccept := mustApply gKMProp p0 (.announceKicker true)
  -- Choosing Morph from exile updates `prop.origPerm` to `morphPerm` (preserving `anyMana`)!
  let morphOnlyDef : CardDef := {
    creature "P62i4 MorphOnly" (ManaCost.ofGeneric 5) #["Bear"] 4 4 with
    keywords := #[.morph (CostSpec.ofGeneric 2)]
  }
  let gExM0 := insertObject g0 morphOnlyDef p0 .exile
  let exMId := (gExM0.objects.filter (·.zone == .exile)).back!.id
  let gExMPerm :=
    gExM0.createEffect (.permission (some p0) (.playFromExile exMId { player := p0, anyMana := true }) .untilEndOfTurn)
      (cause := some testCause)
  let gExMProp := mustApply gExMPerm p0 (.cast exMId)
  let gExMMorph := mustApply gExMProp p0 (.announceKicker true)
  -- `.alternative "pay life"` (`castFreeCopy`) and forced resolution `.alternative "permission"`
  -- both set `isForcedWithoutManaCostProposal == true`:
  let gPayLifeM :=
    gExM0.createEffect
      (.permission (some p0) (.playFromExile exMId { player := p0, payLifeEqualManaValue := true, ignoreTiming := true }) .untilEndOfTurn)
      (cause := some testCause)
  let gPayLifeMProp :=
    mustApply (gPayLifeM.change (.pending (.resolutionChoice p0 (.castCopiesFree #[exMId] 10 1)))) p0 (.cast exMId)
  let gPayLifeResProp := gPayLifeM.castAsPartOfResolution p0 exMId (withoutManaCost := false)
  let stackKwAndPermOk :=
    mustHold62i4 "4b_stKick" (gStKickProp.pending == .chooseKicker p0) &&
    mustHold62i4 "4b_mTwPending" (gMTwFaceDown.pending == .activateManaAbilities p0) &&
    mustHold62i4 "4b_mTwMasked" (!(gMTwFaceDown.proposedSpellKeywords gMTwFaceDown.proposedSpell.get!
        (gMTwFaceDown.object! gMTwFaceDown.proposedSpell.get!.spellId)).any (fun | .teamwork _ => true | _ => false)) &&
    mustHold62i4 "4b_kmLogKick" (gKMAccept.log.any (fun s => (s.splitOn "kicks the spell").length > 1)) &&
    mustHold62i4 "4b_kmNoFd" (!gKMAccept.log.any (fun s => (s.splitOn "face down").length > 1)) &&
    mustHold62i4 "4b_exMMorphPerm" (gExMMorph.proposedSpell.any (fun pr => pr.origPerm.any (·.anyMana))) &&
    mustHold62i4 "4b_payLifeForced" (gPayLifeMProp.proposedSpell.any (gPayLifeMProp.isForcedWithoutManaCostProposal)) &&
    mustHold62i4 "4b_resPermForced" (gPayLifeResProp.proposedSpell.any (gPayLifeResProp.isForcedWithoutManaCostProposal))

  -- 4c. Layer-6 `effectiveBeamMeUpCost?` & `canCastFrontFace` Beam-Me-Up-only graveyard rejection!
  let bmuGrantorDef : CardDef := {
    name := "P62i4 BmuLord", types := #[.enchantment]
    staticAbilities := #[
      .continuous none { zones := { zones := #[.graveyard], owner := .ofPlayer .you }, pred := .hasType .sorcery }
        (.grantKeywords #[.beamMeUp (CostSpec.ofGeneric 2)])
    ]
  }
  let gBmuL6 := insertObject (addPermanent g0 bmuGrantorDef p0 p0) plainSorcDef p0 (.graveyard p0)
  let bmuL6Id := (gBmuL6.player p0).graveyard.back!
  let bmuL6Obj := gBmuL6.object! bmuL6Id
  -- PR #726 review (Comment 4): an active `.playFromExile` permission must NOT make
  -- `canCastFrontFace` authorize a printed front-face cast from the graveyard!
  let gBmuL6ExPerm :=
    gBmuL6.createEffect
      (.permission (some p0) (.playFromExile bmuL6Id { player := p0 }) .untilEndOfTurn)
      (cause := some testCause)
  let bmuL6ExPermCastErr :=
    match gBmuL6ExPerm.apply p0 (.cast bmuL6Id) with
    | .error _ => true
    | .ok _ => false
  let beamMeUpL6Ok :=
    (gBmuL6.effectiveBeamMeUpCost? p0 bmuL6Obj).any (fun c => c.mana == ManaCost.ofGeneric 2) &&
    gBmuL6.mayPlayFromGraveyard p0 bmuL6Obj &&
    !gBmuL6.canCastFrontFace p0 bmuL6Obj &&
    gBmuL6ExPerm.mayPlayFromGraveyard p0 (gBmuL6ExPerm.object! bmuL6Id) &&
    !gBmuL6ExPerm.canCastFrontFace p0 (gBmuL6ExPerm.object! bmuL6Id) &&
    bmuL6ExPermCastErr

  -- 4d. `castFreeCopy` / `castAsPartOfResolution` / `.mayCastCards` unpayable `payLifeEqualManaValue`
  --     rejection + `extraGenericCost`/`anyMana`/`budget`, plus tightened Widow / Moonstone /
  --     `mayCastExiledElseDamage` / `grantPlayPermToMoved` / `execStack .mayCastOrPlay`!
  let mv5SorcDef : CardDef := {
    name := "P62i4 MvFive", manaCost := ManaCost.ofGeneric 5, types := #[.sorcery]
    spellAbility := some { effect := Effect.gainLife 1 }
  }
  let gLowLifePre := (insertObject g0 mv5SorcDef p0 (.hand p0)).loseLife p0 18
  let (gLowLife0, lowExId) :=
    gLowLifePre.move (gLowLifePre.player p0).hand.back! .exile none (isCopy := some true) (cause := some testCause)
  let gLowLifePerm :=
    gLowLife0.createEffect
      (.permission (some p0) (.playFromExile lowExId { player := p0, payLifeEqualManaValue := true, ignoreTiming := true })
        .untilEndOfTurn) (cause := some testCause)
  let gLowResCast := gLowLifePerm.castAsPartOfResolution p0 lowExId (withoutManaCost := false)
  let gLowCopyPrompt := gLowLifePerm.change (.pending (.resolutionChoice p0 (.castCopiesFree #[lowExId] 10 1)))
  let lowCopyErr :=
    match gLowCopyPrompt.apply p0 (.cast lowExId) with | .error _ => true | .ok _ => false
  let gLowMayCards := gLowLifePerm.change (.pending (.resolutionChoice p0 (.mayCastCards #[lowExId] false false none)))
  let lowMayCardsErr :=
    match gLowMayCards.apply p0 (.cast lowExId) with | .error _ => true | .ok _ => false
  -- Free copy with `anyMana := true, extraGenericCost := 2` and `budget := 3` on `{X}{G}` spell:
  let xGreenDef : CardDef := {
    name := "P62i4 XGreen", manaCost := { symbols := #[.x, .colored .green] }, types := #[.sorcery]
    spellAbility := some { effect := Effect.gainLife 1 }
  }
  let gFreeTax0 := insertObject g0 xGreenDef p0 .exile
  let ftExId := (gFreeTax0.objects.filter (·.zone == .exile)).back!.id
  let gFreeTaxPerm :=
    gFreeTax0.createEffect
      (.permission (some p0) (.playFromExile ftExId
        { player := p0, withoutManaCost := true, anyMana := true, extraGenericCost := 2, ignoreTiming := true })
        .untilEndOfTurn) (cause := some testCause)
  let gFreeTaxCast :=
    mustApply (gFreeTaxPerm.change (.pending (.resolutionChoice p0 (.castCopiesFree #[ftExId] 3 1)))) p0 (.cast ftExId)
  -- `grantPlayPermToMoved` with `maxCasts? == some 0` skips grant; Morph-land gets cast perm!
  let morphLandDef : CardDef := {
    name := "P62i4 MorphLand", manaCost := ManaCost.empty, types := #[.land]
    keywords := #[.morph (CostSpec.ofGeneric 2)]
  }
  let gZeroGrant :=
    (insertObject g0 plainSorcDef p0 (.hand p0)).applyUnified p0
      { body := .moveZone (.inZones { zones := #[.hand], owner := .ofPlayer .you } .anyObject) .exile .exile
          { grantPlayPerm? := some { duration := .untilEndOfTurn, maxCasts? := some 0 } } } #[]
  let gMorphLandGrant :=
    (insertObject g0 morphLandDef p0 (.hand p0)).applyUnified p0
      { body := .moveZone (.inZones { zones := #[.hand], owner := .ofPlayer .you } .anyObject) .exile .exile
          { grantPlayPerm? := some { duration := .untilEndOfTurn, landsAllowed := false } } } #[]
  -- `mayCastExiledElseDamage` threads `maxMv?`:
  let gElseMaxMv :=
    (insertObject g0 xGreenDef p0 .exile).applyUnified p0
      { body := .bind ⟨3⟩
          (.stack (.mayCastOrPlay (.inZones { zones := #[.exile], owner := .any } .anyObject)
            { duration := .untilEndOfTurn, landsAllowed := false, freeCast := false,
              maxTotalManaValue? := some (.const 3) }))
          (.ifCond (.not (.stepSucceeded ⟨3⟩))
            (.damage (.deal .this (.players (.matching .opponent .any)) (.const 2) {}))
            .noop) } #[]
  let copyAndGrantSpecsOk :=
    gLowResCast.pending == .none && gLowResCast.stack.isEmpty &&
    lowCopyErr && lowMayCardsErr &&
    gFreeTaxCast.proposedSpell.any (fun pr =>
      pr.cost == ManaCost.ofGeneric 2 &&
      pr.origPerm.any (fun pm => pm.anyMana && pm.extraGenericCost == 2) &&
      pr.maxCastManaValue? == some 3) &&
    !(gZeroGrant.activeEffects.any fun (_, s) => match s with | .permission _ (.playFromExile _ _) _ => true | _ => false) &&
    (gMorphLandGrant.activeEffects.any fun (_, s) => match s with | .permission _ (.playFromExile _ _) _ => true | _ => false) &&
    (match gElseMaxMv.pending with | .mayCastExiledElseDamage _ _ _ _ (some 3) => true | _ => false)

  -- 4e. `maxCastManaValue?` across `applyKickerToProposed false`, `finishProposedSpellCosts`,
  --     `discardForDraw` (`findObject?` safety), `.mayCastCards` `impendingOk`, and `Agent.choose` `.chooseX`!
  let gMorphMax3 :=
    (insertObject g0 morphOnlyDef p0 .exile).record
      (GameEvent.manaAdded g0.turnNumber p0 #[{ mana := .colorless }, { mana := .colorless }, { mana := .colorless }])
  let mm3Id := (gMorphMax3.objects.filter (·.zone == .exile)).back!.id
  let gMorphMax3Prompt :=
    gMorphMax3.change (.pending (.mayCastExiledElseDamage p0 mm3Id 2 none (some 3)))
  let gMorphMax3Prop :=
    match gMorphMax3Prompt.castExiledAsAbilityResolves p0 mm3Id with
    | .ok g => g
    | .error e => panic! s!"gMorphMax3Prop failed: {e}"
  let declineFrontOverMaxErr :=
    match gMorphMax3Prop.apply p0 (.announceKicker false) with | .error _ => true | .ok _ => false
  -- `discardForDraw` missing `prop.spellId` reverses cleanly without panicking on `g.object!`!
  let discSpellDef : CardDef := {
    name := "P62i4 DiscSpell", manaCost := ManaCost.zero, types := #[.sorcery]
    spellAbility := some {
      effect := Effect.gainLife 1
      additionalCosts := #[AdditionalCostSpec.mandatory (CostSpec.discardCardOrPayGeneric 2)]
    }
  }
  let gDiscSafe0 := insertObject (insertObject g0 forest p0 (.hand p0)) discSpellDef p0 (.hand p0)
  let discForestId := (gDiscSafe0.player p0).hand[0]!
  let gDiscProp := mustApply (mustApply gDiscSafe0 p0 (.cast (gDiscSafe0.player p0).hand.back!)) p0 (.chooseAdditionalCost false)
  let gDiscPay := mustApply gDiscProp p0 .pay
  let discSpellId := gDiscPay.proposedSpell.get!.spellId
  let discSpellSnap := gDiscPay.snapshot (gDiscPay.object! discSpellId)
  let gDiscMissingSpell := gDiscPay.record (GameEvent.ceasedToExist gDiscPay.turnNumber discSpellSnap (cause := testCause))
  let gDiscReversed := mustApply gDiscMissingSpell p0 (.discard discForestId)
  -- `.mayCastCards` `defaultChoiceAction` rejects Impending whose front-face MV exceeds `maxMv?`:
  let impMv5Def : CardDef := {
    creature "P62i4 ImpMv5" (ManaCost.ofGeneric 5) #["Avatar"] 5 5 with
    types := #[.enchantment, .creature]
    keywords := #[.impending 4 (CostSpec.ofGeneric 1)]
  }
  let gImpMax3 :=
    (insertObject g0 impMv5Def p0 .exile).record
      (GameEvent.manaAdded g0.turnNumber p0 #[{ mana := .colorless }, { mana := .colorless }])
  let impMax3Id := (gImpMax3.objects.filter (·.zone == .exile)).back!.id
  let impMax3Default :=
    defaultChoiceAction gImpMax3 p0 (.mayCastCards #[impMax3Id] false false (some 3))
  -- `Agent.choose` `.chooseX` clamps `X` to `maxCastManaValue?`!
  let gAgentX0 :=
    (insertObject g0 xGreenDef p0 .exile).record
      (GameEvent.manaAdded g0.turnNumber p0
        #[{ mana := .colored .green }, { mana := .colorless }, { mana := .colorless },
          { mana := .colorless }, { mana := .colorless }, { mana := .colorless }])
  let axId := (gAgentX0.objects.filter (·.zone == .exile)).back!.id
  let gAgentXProp :=
    match (gAgentX0.change (.pending (.mayCastExiledElseDamage p0 axId 2 none (some 3)))).castExiledAsAbilityResolves p0 axId with
    | .ok g => g
    | .error e => panic! s!"gAgentXProp failed: {e}"
  let agentXPick? := Agent.choose gAgentXProp p0
  let maxMvSafetyOk :=
    declineFrontOverMaxErr &&
    gDiscReversed.proposedSpell.isNone && gDiscReversed.pending == .none &&
    (match impMax3Default with | .decline => true | _ => false) &&
    (match agentXPick? with
     | some (.chooseX x) => x ≤ 2 && (gAgentXProp.apply p0 (.chooseX x)).isOk
     | _ => false)

  -- 4f. `.moonstoneMayExile`, `discardToMaxHandSize`/`discardCleanupIds`, and `.endStepGraveReturn`
  --     all enforce `isDiscardableCard`!
  let (gTokGy0, gyTokObj) := g0.createOneToken p0 bear (cause := some testCause)
  let (gTokGy, gyTokId) := gTokGy0.move gyTokObj.id (.graveyard p0) none (cause := some testCause)
  let moonstoneTokErr :=
    match (gTokGy.change (.pending (.resolutionChoice p0 (.moonstoneMayExile gyTokId)))).apply p0 .accept with
    | .error _ => true
    | .ok _ => false
  let gEndStepTokRet := gTokGy.resolveDelayedTrigger p0 (.endStepGraveReturn gyTokId p0) testCause
  -- 7 real cards + 1 token in hand (hand size limit 7): `discardToMaxHandSize` discards 0 cards!
  let gHand7Real := Id.run do
    let mut g := g0
    for _ in [0:7] do
      g := insertObject g forest p0 (.hand p0)
    return g
  let (gHand7PlusTok0, hTokObj) := gHand7Real.createOneToken p0 bear (cause := some testCause)
  let (gHand7PlusTok, _) := gHand7PlusTok0.move hTokObj.id (.hand p0) none (cause := some testCause)
  let gAfterCleanup := gHand7PlusTok.discardToMaxHandSize
  let discardableCardOk :=
    moonstoneTokErr &&
    !(gEndStepTokRet.permanentsOf p0).any (·.printed.isToken) &&
    (gHand7PlusTok.player p0).hand.size == 8 &&
    (gAfterCleanup.player p0).hand.size == 8 &&
    (gAfterCleanup.player p0).graveyard.isEmpty

  mustHold62i4 "4a_fbAndBmuCost" fbAndBmuCostOk &&
  mustHold62i4 "4b_stackKwAndPerm" stackKwAndPermOk &&
  mustHold62i4 "4c_beamMeUpL6" beamMeUpL6Ok &&
  mustHold62i4 "4d_copyAndGrantSpecs" copyAndGrantSpecsOk &&
  mustHold62i4 "4e_maxMvSafety" maxMvSafetyOk &&
  mustHold62i4 "4f_discardableCard" discardableCardOk &&
  mustHold62i4 "4.replay"
    (replayOk62i4 #[gNoMcFb, gNoMcStaticGyProp, gKBmuKicked, gABmuGen, gStKickProp, gMTwFaceDown,
      gKMAccept, gExMMorph, gPayLifeMProp, gBmuL6, gBmuL6ExPerm, gFreeTaxCast, gZeroGrant,
      gMorphLandGrant, gDiscReversed, gEndStepTokRet, gAfterCleanup])

end Phase62Item4EventAlignment

end Mtg.Engine.EventTests
