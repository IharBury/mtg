import Mtg.Engine.Agent
import Mtg.Engine.Catalog.Hobbit
import Mtg.Engine.Catalog.HobbitEternal
import Mtg.Engine.Catalog.MarvelSuperHeroes
import Mtg.Engine.Catalog.RealityFracture
import Mtg.Engine.Catalog.RealityFractureCommander
import Mtg.Engine.Catalog.StarTrek
import Mtg.Engine.Catalog.StarTrekCommander
import Mtg.Engine.Tests.Builders
import Mtg.Engine.Tests.Events.Common

-- Merged from Part28a.lean
namespace Mtg.Engine.EventTests.Shard1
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

namespace Part28aG1

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def g3 := (emptyHand miniAfterDraw p0).change (.addPlayer { id := p2, name := "Liliana" })

private def leyADef : CardDef := { name := "P62i1 LeyA", types := #[.enchantment] }

private def leyBDef : CardDef := { name := "P62i1 LeyB", types := #[.enchantment] }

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

-- 1a. `ensureControlOwner` while `g.proposedSpell.isSome`: preserves an existing
--     `.driver (.receivePriority p2)` beneath `.proposalScope` without clobbering it,
--     while inserting `.driver (.receivePriority p1)` beneath `.driver .finishResolution`!
private def nonActSpell : CardDef := {
  name := "P62i1 NonActInstant", manaCost := ManaCost.ofColor .blue, types := #[.instant]
  spellAbility := some { effect := Effect.gainLife 2 }
}

private def gNonAct0 := (insertObject g3 nonActSpell p1 (.hand p1)).change (.priority p1)

private def naHandId := (gNonAct0.player p1).hand.back!

private def gOuterProp := mustApply gNonAct0 p1 (.cast naHandId)

-- 1b. Proposal reversal over outer tasks beneath `.proposalScope`:
--     preserves outer `.driver (.receivePriority p2)`, drops speculative tasks above `.proposalScope`,
--     restores non-active caster `p1` priority across idle/wrong-priority reversals ONCE,
--     and preserves `p1` priority when an outer `.closeBatch` opens `.chooseTargets p0`!
private def outerSpellId := gOuterProp.proposedSpell.get!.spellId

private def gOuterPropP2 :=
  mustApply (gNonAct0.pushTask (.driver (.receivePriority p2))) p1 (.cast naHandId)

private def outerSpellIdP2 := gOuterPropP2.proposedSpell.get!.spellId

-- 1d. Orphaned-proposal reversals under nested mana `.proposalScope` and post-`.sbaFixpoint`
--     checkpoint clearing!
private def gNestedCkpt :=
  (gOuterProp.pushProposalScope p1 (.manaAbility (.activateManaAbilities p1))).change
    (.beginProposalAction .manaAbility)

-- Orphan the proposal by ceasing `outerSpellId` so `(g.findObject? prop.spellId).isNone`:
private def outerSpellSnap := gNestedCkpt.snapshot (gNestedCkpt.object! outerSpellId)

private def gNestedOrphaned :=
  (gNestedCkpt.change (.pending .none)).record
    (GameEvent.ceasedToExist gNestedCkpt.turnNumber outerSpellSnap (cause := testCause))

-- PR #726 review (Comment 2): when an orphaned proposal still has queued tasks/prompts
-- above `.proposalScope` (replacement choice, suspended `.interp`), the trampoline pauses on
-- those prompts BEFORE reversing the orphaned proposal at the `.proposalScope` boundary!
private def mkOrphReplSetup (gOrphBase : Game) : Game × ReplacementId × ReplacementId :=
  let g0 := addPermanent (addPermanent gOrphBase leyADef p0 p0) leyBDef p0 p0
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

private def _sharedTuple59 := mkOrphReplSetup gNestedOrphaned
private def gOrphReplSetup := _sharedTuple59.1
private def orphRidA := _sharedTuple59.2.1
private def orphRidB := _sharedTuple59.2.2

private def orphOpenRepl : WorkStep := .restorePending (.chooseReplacement p0 #[orphRidA, orphRidB])

#guard
  let gChainedLiveProp :=
    (gOuterProp.change (.insertTask 0 (.driver (.receivePriority p2)))).ensureControlOwner p1
  let gChainedLiveFc :=
    (gOuterProp.change (.insertTask 0 (.driver .finishResolution))).ensureControlOwner p1
  let chainLivePropOk :=
    gOuterProp.proposedSpell.isSome &&
    gOuterProp.hasProposalScope &&
    gChainedLiveProp.hasControlOwner &&
    gChainedLiveProp.queuedPriorityRecipient? == some p2 &&
    gChainedLiveFc.hasControlOwner &&
    gChainedLiveFc.queuedPriorityRecipient? == some p1 &&
    gChainedLiveFc.hasDriver
  mustHold "1a_chainLiveProp" chainLivePropOk &&
  mustHold "1.replay"
    (replayOk #[gChainedLiveProp]) &&
  mustHold "1.replay"
    (replayOk #[gChainedLiveFc])

#guard
  let gUnrevPropP2 :=
    (insertObject gOuterPropP2 forest p1 (.library p1)).withProposalAction .manaAbility (fun g => g.draw p1 1)
  let gUnrevGoneP2 :=
    ((gUnrevPropP2.change (.pending .none)).move outerSpellIdP2 (.graveyard p1) none (cause := some testCause)).1
  let gOuterSettlesNoneRun :=
    (gUnrevGoneP2.pushTasks #[
      .work (.restorePending (.activateManaAbilities p1) none #[p1]),
      .work (.logMessage "non-settling-comb")
    ]).runUntilIdleOrPrompt 0
  let gOuterSettlesPopped0 :=
    gNonAct0.pushTasks #[.work (.logMessage "popped-non-settling"), .driver (.receivePriority p2)]
  let gOuterSettlesPoppedProp := mustApply gOuterSettlesPopped0 p1 (.cast naHandId)
  let poppedSpellId := gOuterSettlesPoppedProp.proposedSpell.get!.spellId
  let gOuterSettlesPoppedRun :=
    ((((gOuterSettlesPoppedProp.gainLife p0 1 (cause := some testCause)).change (.pending .none)).move
      poppedSpellId (.graveyard p1) none (cause := some testCause)).1.pushTask
        (.work (.restorePending (.activateManaAbilities p1) none #[p1]))).runUntilIdleOrPrompt 0
  -- Idle-priority restoration with non-settling outer work beneath `.proposalScope`:
  let gIdleBase := gNonAct0.pushTask (.work (.logMessage "popped-tail-idle"))
  let gOuterPropIdle := mustApply gIdleBase p1 (.cast naHandId)
  let idleSpellId := gOuterPropIdle.proposedSpell.get!.spellId
  let gUnrevIdle :=
    (insertObject gOuterPropIdle forest p1 (.library p1)).withProposalAction .manaAbility (fun g => g.draw p1 1)
  let gUnrevIdleGone :=
    ((gUnrevIdle.change (.pending .none)).move idleSpellId (.graveyard p1) none (cause := some testCause)).1
  let preIdleEv := gIdleBase.events.size
  let gPoppedIdleDone :=
    (gUnrevIdleGone.pushTask
      (.work (.restorePending (.activateManaAbilities p1) none #[p1]))).runUntilIdleOrPrompt 0
  let idlePrioEvs :=
    (gPoppedIdleDone.events.extract preIdleEv gPoppedIdleDone.events.size).filter fun
      | .engine _ (.priority _) _ => true
      | _ => false
  -- Also test `g.priority != casterTarget` without unreversed actions (`g.priority == p0`, `caster == p1`):
  let gWrongBase := gNonAct0.pushTask (.work (.logMessage "popped-tail-restore-prio"))
  let gOuterPropWrong := mustApply gWrongBase p1 (.cast naHandId)
  let wrongSpellId := gOuterPropWrong.proposedSpell.get!.spellId
  let gPoppedWrongPrio :=
    ((((gOuterPropWrong.change (.priority p0)).change (.pending .none)).move wrongSpellId (.graveyard p1) none
      (cause := some testCause)).1.pushTask
        (.work (.restorePending (.activateManaAbilities p1) none #[p1]))).runUntilIdleOrPrompt 0
  -- PR #726 review (Comment 1): outer `.closeBatch` opening a trigger-target prompt beneath
  -- `.proposalScope` preserves non-active caster `p1` as the queued priority recipient!
  let etbTrigDef : CardDef := {
    name := "P62i1 EtbTargeter", types := #[.enchantment]
    triggeredAbilities := #[{
      pattern := TriggerPattern.permanentEnters .anyObject
      effect := Effect.dealDamage 1
    }]
  }
  let gPoppedIdleSettlingOuter : Game :=
    let g0 := addPermanent gNonAct0 etbTrigDef p0 p0
    let bStart := g0.events.size
    let bId : BatchId := ⟨g0.nextBatchId⟩
    let g1 := g0.change (.pauseBatch bId (some testCause) (some bStart) none)
    let g2 := (g1.createOneToken p0 bear (cause := some testCause)).1
    let g3 := g2.pushTasks #[.work (.closeBatch bId bStart), .work (.logMessage "popped-tail-settling-outer")]
    let gProp := mustApply g3 p1 (.cast (g3.player p1).hand.back!)
    let spId := gProp.proposedSpell.get!.spellId
    let gMid := gProp.change (.priority p0)
    ((gMid.change (.pending .none)).move spId (.graveyard p1) none (cause := some testCause)).1
  let gPoppedIdleSettlingRun :=
    (gPoppedIdleSettlingOuter.pushTask
      (.work (.restorePending (.activateManaAbilities p1) none #[p1]))).runUntilIdleOrPrompt 0
  let gPoppedIdleSettlingDone :=
    mustApply gPoppedIdleSettlingRun p0 (.target (.player p1))
  let gPoppedSurvivingOuterRun :=
    let g0 := gNonAct0.pushTasks #[.work (.logMessage "popped-tail-survive-outer"), .driver (.receivePriority p2)]
    let gProp := mustApply g0 p1 (.cast (g0.player p1).hand.back!)
    let spId := gProp.proposedSpell.get!.spellId
    let gGone :=
      (((gProp.change (.priority p0)).change (.pending .none)).move spId (.graveyard p1) none
        (cause := some testCause)).1
    (gGone.pushTask (.work (.restorePending (.activateManaAbilities p1) none #[p1]))).runUntilIdleOrPrompt 0
  let probeRestoreFixOk :=
    mustHold "1b_noneRun"
      (gOuterSettlesNoneRun.proposedSpell.isNone &&
        !gOuterSettlesNoneRun.log.contains "non-settling-comb" &&
        gOuterSettlesNoneRun.priority == p2) &&
    mustHold "1b_popRun"
      (gOuterSettlesPoppedRun.proposedSpell.isNone &&
        gOuterSettlesPoppedRun.log.contains "popped-non-settling" &&
        gOuterSettlesPoppedRun.priority == p2) &&
    mustHold "1b_idleDone" (gPoppedIdleDone.proposedSpell.isNone && gPoppedIdleDone.priority == p1 &&
      gPoppedIdleDone.log.contains "popped-tail-idle" && idlePrioEvs.size == 1) &&
    mustHold "1b_wrongPrio" (gPoppedWrongPrio.proposedSpell.isNone && gPoppedWrongPrio.priority == p1 &&
      gPoppedWrongPrio.log.contains "popped-tail-restore-prio") &&
    mustHold "1b_idleSettlingOuterRun" (gPoppedIdleSettlingRun.proposedSpell.isNone &&
      gPoppedIdleSettlingRun.pending == .chooseTargets p0 &&
      gPoppedIdleSettlingRun.queuedPriorityRecipient? == some p1 &&
      gPoppedIdleSettlingRun.log.contains "popped-tail-settling-outer" &&
      gPoppedIdleSettlingDone.pending == .none &&
      gPoppedIdleSettlingDone.priority == p1) &&
    mustHold "1b_survivingOuterGrant"
      (gPoppedSurvivingOuterRun.proposedSpell.isNone &&
        gPoppedSurvivingOuterRun.log.contains "popped-tail-survive-outer" &&
        gPoppedSurvivingOuterRun.priority == p2)
  mustHold "1b_probeRestoreFix" probeRestoreFixOk &&
  mustHold "1.replay"
    (replayOk #[gOuterSettlesNoneRun]) &&
  mustHold "1.replay"
    (replayOk #[gOuterSettlesPoppedRun]) &&
  mustHold "1.replay"
    (replayOk #[gPoppedIdleDone]) &&
  mustHold "1.replay"
    (replayOk #[gPoppedWrongPrio]) &&
  mustHold "1.replay"
    (replayOk #[gPoppedIdleSettlingDone]) &&
  mustHold "1.replay"
    (replayOk #[gPoppedSurvivingOuterRun])

#guard
  -- 1c. `.restorePending` & `.sbaFixpoint` opening `.chooseReplacement` preserve
  --     an enclosing `.driver (.receivePriority p2)` until the choice is answered!
  let gPausedRestoreRun :=
    (gRep.pushTasks #[
      .work (.restorePending (.chooseReplacement p0 #[dRidA, dRidB])),
      .driver (.receivePriority p2)
    ]).runUntilIdleOrPrompt 0
  let gPausedRestoreDone := mustApply gPausedRestoreRun p0 (.chooseReplacement dRidA)
  let gPausedLeaveRun :=
    (gRep.pushTasks #[
      .sbaFixpoint { savedPending := some (.chooseReplacement p0 #[dRidA, dRidB]) },
      .driver (.receivePriority p2)
    ]).runUntilIdleOrPrompt 0
  let gPausedLeaveDone := mustApply gPausedLeaveRun p0 (.chooseReplacement dRidA)
  let pausedReplProbesOk :=
    gPausedRestoreRun.pending == .chooseReplacement p0 #[dRidA, dRidB] &&
    gPausedRestoreRun.queuedPriorityRecipient? == some p2 &&
    gPausedRestoreDone.pending == .none &&
    gPausedRestoreDone.priority == p2 &&
    gPausedLeaveRun.pending == .chooseReplacement p0 #[dRidA, dRidB] &&
    gPausedLeaveRun.queuedPriorityRecipient? == some p2 &&
    gPausedLeaveDone.pending == .none &&
    gPausedLeaveDone.priority == p2
  let gOrphFc :=
    (gNestedOrphaned.pushTask (.driver .finishResolution)).runUntilIdleOrPrompt 0
  let gOrphPrio :=
    (gNestedOrphaned.pushTask (.driver (.receivePriority p2))).runUntilIdleOrPrompt 0
  mustHold "1c_pausedReplProbes" pausedReplProbesOk &&
  mustHold "1.replay"
    (replayOk #[gPausedRestoreDone]) &&
  mustHold "1.replay"
    (replayOk #[gPausedLeaveDone]) &&
  mustHold "1d_nestedOrphAndLeave" (mustHold "1d_orphFc" (gOrphFc.proposedSpell.isNone && !gOrphFc.hasProposalScope)) &&
  mustHold "1.replay"
    (replayOk #[gOrphFc]) &&
  mustHold "1d_nestedOrphAndLeave" (mustHold "1d_orphPrio" (gOrphPrio.proposedSpell.isNone && !gOrphPrio.hasProposalScope)) &&
  mustHold "1.replay"
    (replayOk #[gOrphPrio])

#guard
  let gOrphWard :=
    (gNestedOrphaned.pushTasks #[.driver .afterWard, .work (.logMessage "p62-drop-orph-tail")]).runUntilIdleOrPrompt 0
  let gNestedOrphP2 :=
    let gN :=
      (gOuterPropP2.pushProposalScope p1 (.manaAbility (.activateManaAbilities p1))).change
        (.beginProposalAction .manaAbility)
    let snap := gN.snapshot (gN.object! outerSpellIdP2)
    (gN.change (.pending .none)).record (GameEvent.ceasedToExist gN.turnNumber snap (cause := testCause))
  let (gOrphReplSetupP2, orphRidAP2, orphRidBP2) := mkOrphReplSetup gNestedOrphP2
  let gOrphFcPausedRun :=
    (gOrphReplSetupP2.pushTasks #[
      .work (.restorePending (.chooseReplacement p0 #[orphRidAP2, orphRidBP2])),
      .driver .finishResolution
    ]).runUntilIdleOrPrompt 0
  let gOrphFcAfterAns := mustApply gOrphFcPausedRun p0 (.chooseReplacement orphRidAP2)
  let gOrphWardQueuedRun :=
    (gOrphReplSetup.pushTasks #[.work orphOpenRepl, .driver .afterWard]).runUntilIdleOrPrompt 0
  let gOrphWardAfterAns := mustApply gOrphWardQueuedRun p0 (.chooseReplacement orphRidA)
  mustHold "1d_nestedOrphAndLeave" (mustHold "1d_orphWard" (gOrphWard.proposedSpell.isNone && !gOrphWard.hasProposalScope &&
      !gOrphWard.log.contains "p62-drop-orph-tail")) &&
  mustHold "1.replay"
    (replayOk #[gOrphWard]) &&
  mustHold "1d_nestedOrphAndLeave" (mustHold "1d_orphFcDrainPause"
      (gOrphFcPausedRun.proposedSpell.isSome &&
        (match gOrphFcPausedRun.pending with | .chooseReplacement .. => true | _ => false) &&
        gOrphFcPausedRun.queuedPriorityRecipient? == some p2 &&
        gOrphFcAfterAns.proposedSpell.isNone && gOrphFcAfterAns.priority == p2)) &&
  mustHold "1.replay"
    (replayOk #[gOrphFcAfterAns]) &&
  mustHold "1d_nestedOrphAndLeave" (mustHold "1d_orphWardQueuedTail"
      (gOrphWardQueuedRun.proposedSpell.isSome &&
        (match gOrphWardQueuedRun.pending with | .chooseReplacement .. => true | _ => false) &&
        gOrphWardAfterAns.proposedSpell.isNone && gOrphWardAfterAns.priority == p1)) &&
  mustHold "1.replay"
    (replayOk #[gOrphWardAfterAns])

#guard
  let gOrphWardNestedRun :=
    (gOrphReplSetup.pushTasks #[.work orphOpenRepl, .driver .afterWard, .driver .finishResolution]).runUntilIdleOrPrompt 0
  let gOrphWardNestedAns := mustApply gOrphWardNestedRun p0 (.chooseReplacement orphRidA)
  let gOrphWardOpenRepl :=
    gOrphReplSetup.change (.pending (.chooseReplacement p0 #[orphRidA, orphRidB]))
  let gOrphWardOpenRun := gOrphWardOpenRepl.afterWardResolved
  let gOrphWardOpenAns := mustApply gOrphWardOpenRun p0 (.chooseReplacement orphRidA)
  let orphWardSrcId := (gOrphReplSetup.permanentsOf p0).find? (·.name == leyADef.name) |>.get!.id
  let gOrphWardIwOpen :=
    (gOrphReplSetup.pushTasks #[
      .interp {
        ctx := { controller := p0, sourceId := some orphWardSrcId }
        queue := #[Instruction.gainLifeFixed 1]
        stack := #[]
      },
      .work (.logMessage "existing-outer"),
      .driver .afterWard
    ]).change (.pending (.chooseReplacement p0 #[orphRidA, orphRidB]))
  let gOrphWardIwOpenRun := gOrphWardIwOpen.runUntilIdleOrPrompt 0
  let gOrphWardIwOpenAns := mustApply gOrphWardIwOpenRun p0 (.chooseReplacement orphRidA)
  let gOrphWardIwScry :=
    let gStashedBase :=
      mustApply (gNonAct0.pushTask (.work (.logMessage "stashed-ward-p"))) p1 (.cast naHandId)
    let stSpellId := gStashedBase.proposedSpell.get!.spellId
    let gStNested :=
      (gStashedBase.pushProposalScope p1 (.manaAbility (.activateManaAbilities p1))).change
        (.beginProposalAction .manaAbility)
    let stSnap := gStNested.snapshot (gStNested.object! stSpellId)
    let gStOrph :=
      (gStNested.change (.pending .none)).record (GameEvent.ceasedToExist gStNested.turnNumber stSnap (cause := testCause))
    gStOrph.pushTasks #[
      .interp {
        ctx := { controller := p0, sourceId := some orphWardSrcId }
        queue := #[Instruction.scry (.const 1) .you, Instruction.gainLifeFixed 1]
        stack := #[]
      },
      .driver .afterWard
    ]
  let gOrphWardIwScryRun := gOrphWardIwScry.runUntilIdleOrPrompt 0
  let gOrphWardIwScryDone :=
    mustApply gOrphWardIwScryRun p0 (.scry #[(gOrphWardIwScryRun.player p0).library.back!] #[])
  mustHold "1d_nestedOrphAndLeave" (mustHold "1d_orphWardRechainParity"
      (gOrphWardNestedAns.proposedSpell.isNone && gOrphWardNestedAns.priority == p1 &&
        gOrphWardOpenRun.proposedSpell.isSome &&
        gOrphWardOpenAns.proposedSpell.isNone && gOrphWardOpenAns.priority == p1 &&
        gOrphWardIwOpenRun.proposedSpell.isSome &&
        gOrphWardIwOpenAns.proposedSpell.isNone && gOrphWardIwOpenAns.priority == p1 &&
        gOrphWardIwScryRun.topInterp?.isSome &&
        gOrphWardIwScryRun.pending == .scry p0 1 &&
        gOrphWardIwScryDone.proposedSpell.isNone && gOrphWardIwScryDone.priority == p1 &&
        gOrphWardIwScryDone.log.contains "stashed-ward-p")) &&
  mustHold "1.replay"
    (replayOk #[gOrphWardNestedAns]) &&
  mustHold "1.replay"
    (replayOk #[gOrphWardOpenAns]) &&
  mustHold "1.replay"
    (replayOk #[gOrphWardIwOpenAns]) &&
  mustHold "1.replay"
    (replayOk #[gOrphWardIwScryDone])

#guard
  -- Post-`.sbaFixpoint` reversal under nested mana `.proposalScope`: `p1` has an active
  -- nested mana `.proposalScope` and empty hand while `p2` leaves; `.sbaFixpoint` delegates
  -- to `.restorePending (.discardForAdditionalCost p1)`, which sees the cost is unpayable,
  -- pops the nested mana `.proposalScope`, reverses the outer proposal, and drops `"p62-drop-post-leave"`!
  let gNestedDiscard :=
    ((emptyHand gNestedCkpt p1).change (.pending .none)).record
      (GameEvent.playerLost gNestedCkpt.turnNumber p2)
  let gPostLeaveRev :=
    (gNestedDiscard.pushTasks #[
      .sbaFixpoint { savedPending := some (.resolutionChoice p1 (.payProposalCost ⟨0⟩ .discardCard)) },
      .work (.logMessage "p62-drop-post-leave")
    ]).runUntilIdleOrPrompt 0
  mustHold "1d_nestedOrphAndLeave" (mustHold "1d_postLeave" (gNestedDiscard.hasActiveManaProposalScope &&
      gPostLeaveRev.proposedSpell.isNone && !gPostLeaveRev.hasProposalScope &&
      !gPostLeaveRev.log.contains "p62-drop-post-leave")) &&
  mustHold "1.replay"
    (replayOk #[gPostLeaveRev])

#guard
  -- 1e. `leavePlayersWhoLost` preserves an existing `.driver (.receivePriority p2)` without
  --     duplicating `.driver .finishResolution`, and `.returnStackSpell` / `.counterStackSpell`
  --     work steps drain cleanly into enclosing drivers!
  let gDefExBase :=
    ((g3.record (GameEvent.playerLost g3.turnNumber p1)).pushTasks #[
      .driver (.receivePriority p2),
      .work (.logMessage "p62-after-p2")
    ]).change (.pending (.resolutionChoice p1 (.chooseBool "may resolve")))
  let gDefExRes := gDefExBase.leavePlayersWhoLost
  let gDefExDone := gDefExRes.runUntilIdleOrPrompt 0
  let retLogOnly : WorkStep := .returnStackSpell ⟨99930⟩ p0 "Bolt" true
  let retReal : WorkStep := .returnStackSpell ⟨99930⟩ p0 "Bolt" false
  let cntLogOnly : WorkStep := .counterStackSpell ⟨99930⟩ false false (some p0) none true ""
  let cntReal : WorkStep := .counterStackSpell ⟨99930⟩ false false (some p0) none false ""
  let gRetLogRun := (g3.pushTasks #[.work retLogOnly, .driver (.receivePriority p2)]).runUntilIdleOrPrompt 0
  let gRetRealRun := (g3.pushTasks #[.work retReal, .driver (.receivePriority p2)]).runUntilIdleOrPrompt 0
  let gCntLogRun := (g3.pushTasks #[.work cntLogOnly, .driver .finishResolution]).runUntilIdleOrPrompt 0
  let gCntRealRun := (g3.pushTasks #[.work cntReal, .driver (.receivePriority p2)]).runUntilIdleOrPrompt 0
  let leaveAndPostLogOk :=
    !gDefExRes.tasks.contains (.driver .finishResolution) &&
    gDefExRes.queuedPriorityRecipient? == some p2 &&
    gDefExDone.pending == .none &&
    gDefExDone.priority == p2 &&
    gDefExDone.log.contains "p62-after-p2" &&
    gRetLogRun.pending == .none && gRetLogRun.priority == p2 && gRetLogRun.tasks.isEmpty &&
    gRetRealRun.pending == .none && gRetRealRun.priority == p2 && gRetRealRun.tasks.isEmpty &&
    gCntLogRun.pending == .none && gCntLogRun.tasks.isEmpty && !gCntLogRun.hasControlOwner &&
    gCntRealRun.pending == .none && gCntRealRun.priority == p2 && gCntRealRun.tasks.isEmpty
  mustHold "1e_leaveAndPostLog" leaveAndPostLogOk &&
  mustHold "1.replay"
    (replayOk #[gDefExDone])

#guard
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
  let bigHelperDef : CardDef := creature "P62i1 BigHelper" ManaCost.empty #[.giant] 4 4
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
    name := "P62i1 Skiff", types := #[.artifact], subtypes := #[.vehicle]
    power := some (.fixed 4), toughness := some (.fixed 4)
    keywords := #[.crew 3]
  }
  let crewManaVehDef : CardDef := {
    name := "P62i1 ManaSkiff", types := #[.artifact], subtypes := #[.vehicle]
    power := some (.fixed 4), toughness := some (.fixed 4)
    activatedAbilities := #[{
      cost := CostSpec.ofItems #[.tapObjects (.totalPowerAtLeast (.const 3))
        (.all #[.otherThan .this, .hasType .creature, .tapped false, .controlledBy .you])]
      effect := Effect.addMana #[.colored .green]
    }]
  }
  let cre33Def : CardDef := creature "P62i1 ThreeThree" ManaCost.empty #[.bear] 3 3
  let creNegDef : CardDef := creature "P62i1 ShrunkTwo" ManaCost.empty #[.bear] 2 2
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
  mustHold "1f_costFixes" costFixesOk &&
  mustHold "1.replay"
    (replayOk #[gTwFinishRev]) &&
  mustHold "1.replay"
    (replayOk #[gCrewPosOnly]) &&
  mustHold "1.replay"
    (replayOk #[gBmuResumed])

end Part28aG1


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

namespace Part28aG2

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def g0 := emptyHand miniAfterDraw p0

private def leyADef : CardDef := { name := "P62i2 LeyA", types := #[.enchantment] }

private def leyBDef : CardDef := { name := "P62i2 LeyB", types := #[.enchantment] }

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

#guard
  -- 2a. `withBatchCoreReturn` nested `| some =>` `innerOpenedPause`:
  --     (i) Opening a non-SBA prompt while `g.tasks` was already non-empty keeps `innerEndCause?`
  --         when `g1.pending != .none && g1.tasks != g.tasks`;
  --     (ii) Queuing a non-prompt task with `g1.pending == .none` does NOT leak `innerEndCause?` onto an
  --          enclosing `prevCause? = none` batch!
  let (gNestedNoLeak, nestedBatchCauseAfterNoLeak) :=
    g0.withBatchCoreReturn none fun gOuter =>
      let (gInner, _) :=
        gOuter.withBatchCoreReturn (some testCause) fun gIn =>
          (gIn.chainWork (.logMessage "post-log"), ())
      (gInner, gInner.currentBatch.bind (·.2))
  let nestedBatchCauseAfterPrompt :=
    (g0.withBatchCoreReturn none fun gOuter =>
      let gPre := gOuter.pushTask (.work (.logMessage "pre"))
      let (gInner, _) :=
        gPre.withBatchCoreReturn (some testCause) fun gIn =>
          ((gIn.change (.pending (.resolutionChoice p0 (.chooseBool "may resolve")))).chainWork (.logMessage "inner"), ())
      (gInner, gInner.currentBatch.bind (·.2))).2
  let nestedBatchPauseOk :=
    nestedBatchCauseAfterNoLeak.isNone &&
    nestedBatchCauseAfterPrompt == some testCause &&
    gNestedNoLeak.currentBatch.isNone
  -- 2b. `.chooseLegend` (`g.sbaPaused`) across `Movement.move`, `withProposalAction`,
  --     `finishLibraryLookCore`, `Tokens`, `Pumps`, and `Interpreter` (`pauseIfNeeded`/`resumeInterpreter`)!
  let legDef : CardDef := {
    creature "P62i2 Legend" ManaCost.empty #[] 2 2 with supertypes := #[.legendary]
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
    (gLegPaused.pushProposalScope p0 (.manaAbility .none)).withProposalAction .manaAbility id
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
    gLegMove.pending == legPending && !gLegMove.tasks.isEmpty &&
    gLegPropAct.tasks.back? == some (.work (.endProposalAction false)) &&
    gLegLook.pending == legPending &&
    (gLegTok.permanentsOf p0).size == (gLegPaused.permanentsOf p0).size && !gLegTok.tasks.isEmpty &&
    (gLegPump.permanentsOf p0).size == (gLegPaused.permanentsOf p0).size && !gLegPump.tasks.isEmpty &&
    (gLegInterp.findObject? legBearId).any (·.isOnBattlefield) &&
    (gLegInterp.player p0).life == (gLegPaused.player p0).life &&
    gLegInterp.pending == legPending && !gLegInterp.tasks.isEmpty
  mustHold "2a_nestedBatchPause" nestedBatchPauseOk &&
  mustHold "2.replay"
    (replayOk #[gNestedNoLeak]) &&
  mustHold "2b_legendSbaPaused" legendSbaPausedOk

#guard
  -- 2c. `execDamage` `trackExcess` under `g.sbaPaused` preserves `excessDamage` (> 0, not 0) into `.bindClose`!
  let tough4Def : CardDef := creature "P62i2 ToughFour" ManaCost.empty #[.beast] 4 4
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
  let bearBDef : CardDef := creature "P62i2 BearB" ManaCost.empty #[.bear] 2 2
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
  mustHold "2c_execDmgSbaPaused" execDmgSbaPausedOk &&
  mustHold "2.replay"
    (replayOk #[gExDone]) &&
  mustHold "2d_singlePauseCleanup" singlePauseCleanupOk &&
  mustHold "2.replay"
    (replayOk #[gRevSingleDone]) &&
  mustHold "2e_distributePause" distributePauseOk &&
  mustHold "2.replay"
    (replayOk #[gDistDone])

#guard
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
    (match gGrimaResumed.pending with
     | .resolutionChoice q (.castDuringResolution { cleanup := .bottomExiledRandom .., .. }) => q == p0
     | _ => false) &&
    (gPushQPaused.player p0).life == (gPushQ0.player p0).life &&
    (gPushQDone.player p0).life == (gPushQ0.player p0).life + 7 &&
    gPushQDone.objects.any (fun o => o.zone == .exile && o.name == bear.name)
  mustHold "2f_revealQueue" revealQueueOk &&
  mustHold "2.replay"
    (replayOk #[gGrimaResumed]) &&
  mustHold "2.replay"
    (replayOk #[gPushQDone])

#guard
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
  let gBmuRevCkpt := gBmuRev0.pushProposalScope p0 (.spell true)
  let gBmuRevAnn :=
    gBmuRevCkpt.record (GameEvent.announced g0.turnNumber bmuRevPermId (costs := #[.beamMeUp bmuRevPermId]))
  let gBmuRevDone :=
    match gBmuRevAnn.reverseToProposalCheckpoint? with
    | .ok g => g
    | .error _ => gBmuRevAnn
  let gPhase0 := addPermanent g0 bear p0 p0
  let phaseBearId := (gPhase0.permanentsOf p0).find? (·.name == bear.name) |>.get!.id
  let gPhasedOut := gPhase0.phaseOut (gPhase0.object! phaseBearId)
  let gPhasedIn := gPhasedOut.phaseInControlled p0
  let pfeAndPhaseOk :=
    !gBmuRevDone.hasProposalScope &&
    gBmuRevDone.proposalCheckpoints.isEmpty &&
    (gPhasedOut.object! phaseBearId).status.phasedOut &&
    !(gPhasedIn.object! phaseBearId).status.phasedOut
  mustHold "2g_immediateFlicker" immediateFlickerOk &&
  mustHold "2.replay"
    (replayOk #[gFlkOppDone]) &&
  mustHold "2.replay"
    (replayOk #[gFlkModDone]) &&
  mustHold "2.replay"
    (replayOk #[gFlkCondDone]) &&
  mustHold "2h_pfeAndPhase" pfeAndPhaseOk &&
  mustHold "2.replay"
    (replayOk #[gBmuRevDone]) &&
  mustHold "2.replay"
    (replayOk #[gPhasedIn])

end Part28aG2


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

namespace Part28aG3

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def g0 := emptyHand miniAfterDraw p0

private def morphDef : CardDef := {
  creature "P62i3 MorphSpell" (ManaCost.ofGeneric 5) #[.beast] 4 4 with
  keywords := #[.morph (CostSpec.ofGeneric 2)]
}

private def artDef : CardDef := { name := "P62i3 Relic", types := #[.artifact] }

#guard
  let p2 : PlayerId := ⟨2⟩
  let p3 : PlayerId := ⟨3⟩
  let g4 := (g0.change (.addPlayer { id := p2, name := "Liliana" })).change
    (.addPlayer { id := p3, name := "Jace" })
  -- 3a. 4-player Myriad `execCreate` replacement-choice pause preserving `.afterTokensEnter` /
  --     `.endOfCombatExile` + tied `.copyOf` prompting `.chooseTokenCopyObject` + multi-player `pids`!
  let myriadDef : CardDef := {
    creature "P62i3 MyriadScout" ManaCost.empty #[.scout] 2 2 with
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
      | .resolutionChoice q (.chooseBool ..) => g := mustApply g q .accept
      | .resolutionChoice q (.chooseEnteringAttackTarget ..) =>
        match Agent.choose g q with
        | some act => g := mustApply g q act
        | none => break
      | _ => break
    return g
  let myrToks := (gMyrStep.permanentsOf p0).filter (·.printed.isToken)
  let myrEocExileIds := gMyrStep.delayedTriggers.filterMap fun dt =>
    match dt.kind with | .endOfCombatExile oid => some oid | _ => none
  -- Tied `.copyOf` in `execCreate`: two 2/2 creatures with greatest power -> prompts `.chooseObjects` (`.createTokenCopy`)!
  let bear2Def : CardDef := creature "P62i3 BearTwo" ManaCost.empty #[.bear] 2 2
  let gTiedCopy0 := addPermanent (addPermanent g0 bear p0 p0) bear2Def p0 p0
  let gTiedCopyPrompt :=
    gTiedCopy0.applyUnified p0
      { body := .create (.tokens .you (.const 1)
          (.copyOf (.extremum .max .power (.inZones .battlefield (.hasType .creature))) #[]) {}) } #[]
  let tiedChoiceId? :=
    match gTiedCopyPrompt.pending with
    | .resolutionChoice _ (.chooseObjects { candidates := ids, action := .createTokenCopy .., .. }) => ids[0]?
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
    mustHold "3a_myrRepl" (match gMyrReplP2.pending with | .chooseReplacement .. => true | _ => false) &&
    mustHold "3a_myrNone" (gMyrStep.pending == .none) &&
    mustHold "3a_myrToks" (myrToks.size >= 2) &&
    mustHold "3a_myrEoc" (myrToks.all (fun t => myrEocExileIds.contains t.id)) &&
    mustHold "3a_tiedPrompt" tiedChoiceId?.isSome &&
    mustHold "3a_tiedDone" ((gTiedCopyDone.permanentsOf p0).any (·.printed.isToken)) &&
    mustHold "3a_multiPaused" (match gMultiPPaused.pending with | .chooseReplacement .. => true | _ => false) &&
    mustHold "3a_multiP1Wait" (gMultiPPaused.permanentsOf p1).isEmpty &&
    mustHold "3a_multiDone" (gMultiPDone.pending == .none) &&
    mustHold "3a_multiP0Tok" ((gMultiPDone.permanentsOf p0).any (·.printed.isToken)) &&
    mustHold "3a_multiP1Tok" ((gMultiPDone.permanentsOf p1).any (·.printed.isToken))
  mustHold "3a_myriadAndCreate" myriadAndCreateOk &&
  mustHold "3.replay"
    (replayOk #[gMyrStep]) &&
  mustHold "3.replay"
    (replayOk #[gTiedCopyDone]) &&
  mustHold "3.replay"
    (replayOk #[gMultiPDone])

#guard
  -- 3b. Face-down Morph spell redirected to `.exile` across `.chooseReplacement` enters face-up (CR 406.3),
  --     while explicit `faceDown? := some true` still enters `.exile` face-down!
  let leyADef : CardDef := { name := "P62i3 LeyA", types := #[.enchantment] }
  let leyBDef : CardDef := { name := "P62i3 LeyB", types := #[.enchantment] }
  let gMoveRepl0 := addPermanent (addPermanent g0 leyADef p0 p0) leyBDef p0 p0
  let rA := (gMoveRepl0.permanentsOf p0).find? (·.name == leyADef.name) |>.get!.id
  let rB := (gMoveRepl0.permanentsOf p0).find? (·.name == leyBDef.name) |>.get!.id
  let ridTap : ReplacementId := { kind := .addNoncombatDamage, object := some rA }
  let ridEx : ReplacementId := { kind := .multiplyDamage, object := some rB }
  let gMorphEx0 :=
    ((insertObject gMoveRepl0 morphDef p0 (.hand p0)).record
      (GameEvent.manaAdded g0.turnNumber p0 #[{ mana := .colorless }, { mana := .colorless }, { mana := .colorless }]))
  let gMorphStack :=
    mustApply (mustApply (mustApply gMorphEx0 p0 (.cast (gMorphEx0.player p0).hand.back!)) p0 (.announceAlternativeCast true)) p0 .pay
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
      body := .create (.tokens .you (.const 1) (.predefined .treasure #[]) emAttackGob)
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
  mustHold "3b_faceDownMove" faceDownMoveOk &&
  mustHold "3.replay"
    (replayOk #[gMorphResumedEx]) &&
  mustHold "3.replay"
    (replayOk #[gExplicitFdResumed]) &&
  mustHold "3c_enterModsAndDelayedSac" enterModsAndDelayedSacOk &&
  mustHold "3.replay"
    (replayOk #[gCantSacEoc]) &&
  mustHold "3.replay"
    (replayOk #[gSacUnlessFired]) &&
  mustHold "3.replay"
    (replayOk #[gSacUnlessWithArt])

#guard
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
    creature "P62i3 ImpFlash" (ManaCost.ofGeneric 5) #[.avatar] 5 5 with
    types := #[.enchantment, .creature]
    keywords := #[.impending 4 (CostSpec.ofGeneric 2)]
  }
  let advDef : CardDef := {
    creature "P62i3 AdvFront" (ManaCost.ofGeneric 4) #[.knight] 3 3 with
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
    creature "P62i3 MdfcFront" (ManaCost.ofGeneric 4) #[.wizard] 2 2 with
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
    mustHold "3d_impUp" (gImpUpCast.pending == .chooseAlternativeCast p0 .impending) &&
    mustHold "3d_advTiming" (gAdvUp0.timingAllowsCast p0 advDef.adventure.get!.toCardDef (card? := some advUpObj)) &&
    mustHold "3d_advCanCast" (gAdvUp0.canCastAdventure p0 advUpObj) &&
    mustHold "3d_mdfcTiming" (gMdfcUp0.timingAllowsCast p0 mdfcBackDef (card? := some mdfcUpObj)) &&
    mustHold "3d_morphCanCast" (gMorphUp0.canCastMorphFaceDown p0 morphUpObj) &&
    mustHold "3d_morphCast" (gMorphUpCast.pending == .chooseAlternativeCast p0 .morph) &&
    mustHold "3d_pDisc" (gPDiscT.proposedSpell.any (fun pr => pr.cost == ManaCost.ofGeneric 1)) &&
    mustHold "3d_tTax" (gTTaxT.proposedSpell.any (fun pr => pr.cost.manaValue == 3))
  mustHold "3d_flashAndTargetCost" flashAndTargetCostOk &&
  mustHold "3.replay"
    (replayOk #[gImpUpCast]) &&
  mustHold "3.replay"
    (replayOk #[gMorphUpCast]) &&
  mustHold "3.replay"
    (replayOk #[gPDiscT]) &&
  mustHold "3.replay"
    (replayOk #[gTTaxT])

#guard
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
    name := "P62i3 Layer6Aura", manaCost := ManaCost.zero, types := #[.enchantment], subtypes := #[.aura]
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
  -- 3f. Authoritative `chosenX`: spell on `.stack` BEFORE `.cast .announced`
  --     has `chosenX == none` (MV 1), and AFTER `.cast .announced (chosenX := some 4)` has `chosenX == some 4` (MV 5)!
  let xSpellDef : CardDef := {
    name := "P62i3 XSpell", manaCost := { symbols := #[.x, .colored .green] }, types := #[.sorcery]
    spellAbility := some { effect := Effect.gainLife 1 }
  }
  let gX0 := insertObject g0 xSpellDef p0 (.hand p0)
  let gXProposed := mustApply gX0 p0 (.cast (gX0.player p0).hand.back!)
  let xSpellId := gXProposed.proposedSpell.get!.spellId
  let gXAnnounced := mustApply gXProposed p0 (.chooseX 4)
  let gXAfterTail := gXAnnounced.logMsg "p62-hist-x-tail"
  let histChosenXOk :=
    (gXProposed.findObject? xSpellId).any (fun o => o.chosenX == none && gXProposed.objectManaValue o == 1) &&
    (gXAnnounced.findObject? xSpellId).any (fun o => o.chosenX == some 4 && gXAnnounced.objectManaValue o == 5) &&
    (gXAfterTail.findObject? xSpellId).any (fun o => o.chosenX == some 4 && gXAfterTail.objectManaValue o == 5)
  mustHold "3e_layersAndEmblems" layersAndEmblemsOk &&
  mustHold "3.replay"
    (replayOk #[gL47]) &&
  mustHold "3.replay"
    (replayOk #[gEmbHand]) &&
  mustHold "3f_histChosenX" histChosenXOk &&
  mustHold "3.replay"
    (replayOk #[gXAfterTail])

end Part28aG3


end Phase62Item3EventAlignment

end Mtg.Engine.EventTests.Shard1

-- Merged from Part28b.lean
namespace Mtg.Engine.EventTests.Shard2
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Game
open Mtg.Engine.Tests

/- ### Phase 12 Regressions: Defect #7 Interactive `chooseObjects` Prompts,
Collision-Free Nested `VarId` Execution, and Declarative Kicker / Event-Amount /
Zero-Min Modal Target Validation -/
section Phase12Regressions

namespace Part28bG1

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def mustHold (label : String) (ok : Bool) : Bool :=
  if ok then true else panic! s!"Phase 12 guard failed: {label}"

private def g0 := emptyHand miniAfterDraw p0

private def crA : CardDef := { bear with name := "P12 Bear A" }

private def crB : CardDef := { bear with name := "P12 Bear B" }

private def crC : CardDef := { bear with name := "P12 Bear C" }

private def artA : CardDef := { name := "P12 Relic A", types := #[.artifact] }

private def artB : CardDef := { name := "P12 Relic B", types := #[.artifact] }

-- 1b. `execMoveZone` filtered single sacrifice, multi-permanent sacrifice, and optional sacrifice.
private def gSac0 :=
  addPermanent (addPermanent (addPermanent (addPermanent (addPermanent g0 crA p0 p0) crB p0 p0) crC p0 p0) artA p0 p0) artB p0 p0

private def bfCrA := (gSac0.permanentsOf p0).find? (·.name == crA.name) |>.get!.id

private def bfCrB := (gSac0.permanentsOf p0).find? (·.name == crB.name) |>.get!.id

private def bfCrC := (gSac0.permanentsOf p0).find? (·.name == crC.name) |>.get!.id

private def bfArtA := (gSac0.permanentsOf p0).find? (·.name == artA.name) |>.get!.id

private def bfArtB := (gSac0.permanentsOf p0).find? (·.name == artB.name) |>.get!.id

-- Filtered single sacrifice (1 artifact): uses interactive `chooseObjects` with `acceptSacrificeAlias`.
private def sacArtEff : Effect := {
  body := .moveZone (.inZones .battlefield (.all #[.controlledBy .you, .hasType .artifact])) .graveyard .sacrifice
    { choice? := some { chooser := .controller, count := .exact (.const 1) } }
}

private def gSacArtP := gSac0.applyEffect p0 sacArtEff #[]

-- 1e. `execPermanent` `assimilate` choice (`assimilateObjects`).
private def gAssim0 := insertObject (insertObject g0 crA p1 (.graveyard p1)) crB p1 (.graveyard p1)

private def gyOppA := (gAssim0.player p1).graveyard[0]!

private def gyOppB := (gAssim0.player p1).graveyard[1]!

private def assimEff : Effect := {
  body := .permanent (.assimilate (.inZones (.graveyardOf .opponents) (.hasType .creature))
    (some { chooser := .controller, count := .exact (.const 1) }) false)
}

private def gAssimP := gAssim0.applyEffect p0 assimEff #[]

#guard
  -- 1a. `execMoveZone` reveal-then-move fallback: prompts interactively via
  --     `ResolutionChoice.chooseObjects`, enforces bounds, and moves non-first pick.
  let revPutEff : Effect := {
    body := .moveZone (.inZones (.handOf .you) (.hasType .creature)) (.library .owner .top false) .put
      { choice? := some { chooser := .controller, count := .exact (.const 1), revealFirst := true } }
  }
  let gRev0 := insertObject (insertObject (insertObject g0 crA p0 (.hand p0)) crB p0 (.hand p0)) crC p0 (.hand p0)
  let hA := (gRev0.player p0).hand[0]!
  let hB := (gRev0.player p0).hand[1]!
  let hC := (gRev0.player p0).hand[2]!
  let gRevPrompt := gRev0.applyEffect p0 revPutEff #[]
  let revPromptSpecOk :=
    match gRevPrompt.pending with
    | .resolutionChoice who (.chooseObjects spec) =>
      who == p0 && spec.candidates == #[hA, hB, hC] &&
      spec.policy == .range 1 1 false && spec.liveZone? == some .hand
    | _ => false
  let revRevealedOk :=
    gRevPrompt.events.any fun ev =>
      match ev.change with
      | .rules (.player (.revealed who ids)) => who == p0 && ids == #[hA, hB, hC]
      | _ => false
  let revRejectDecline := !(gRevPrompt.apply p0 .decline).isOk
  let revRejectTooMany := !(gRevPrompt.apply p0 (.choosePermanents #[hA, hB])).isOk
  let gRevDone := mustApply gRevPrompt p0 (.choosePermanents #[hB])
  let revMovedNonFirstOk :=
    gRevDone.pending == .none &&
    (gRevDone.player p0).library.back?.any (fun id => (gRevDone.object! id).name == crB.name) &&
    (gRevDone.findObject? hA).any (·.zone == .hand p0) &&
    (gRevDone.findObject? hC).any (·.zone == .hand p0)
  let sacArtSpecOk :=
    match gSacArtP.pending with
    | .resolutionChoice who (.chooseObjects spec) =>
      who == p0 && spec.candidates == #[bfArtA, bfArtB] &&
      spec.policy == .range 1 1 false && spec.acceptSacrificeAlias && spec.liveZone? == some .battlefield
    | _ => false
  let sacArtRejectCr := !(gSacArtP.apply p0 (.sacrifice bfCrA)).isOk
  mustHold "p12_revealMove" revPromptSpecOk &&
  mustHold "p12_revealMove" revRevealedOk &&
  mustHold "p12_revealMove" revRejectDecline &&
  mustHold "p12_revealMove" revRejectTooMany &&
  mustHold "p12_revealMove" revMovedNonFirstOk &&
  mustHold "p12.replay" (replayOk #[gRevDone]) &&
  mustHold "p12_sacFallback" sacArtSpecOk &&
  mustHold "p12_sacFallback" sacArtRejectCr

#guard
  let sacArtRejectDecl := !(gSacArtP.apply p0 .decline).isOk
  let gSacArtDone := mustApply gSacArtP p0 (.sacrifice bfArtB)
  let sacArtMovedOk :=
    gSacArtDone.pending == .none &&
    (gSacArtDone.followMovedToZone? bfArtB (· == .graveyard p0)).isSome &&
    (gSacArtDone.findObject? bfArtA).any (·.isOnBattlefield)
  -- Multi-permanent sacrifice (2 creatures among 3): enforces exact 2 and accepts non-first pair.
  let sacTwoCrEff : Effect := {
    body := .moveZone (.inZones .battlefield (.all #[.controlledBy .you, .hasType .creature])) .graveyard .sacrifice
      { choice? := some { chooser := .controller, count := .exact (.const 2) } }
  }
  let gSacTwoP := gSac0.applyEffect p0 sacTwoCrEff #[]
  let sacTwoSpecOk :=
    match gSacTwoP.pending with
    | .resolutionChoice who (.chooseObjects spec) =>
      who == p0 && spec.candidates == #[bfCrA, bfCrB, bfCrC] &&
      spec.policy == .range 2 2 false && spec.liveZone? == some .battlefield
    | _ => false
  let sacTwoRejectOne := !(gSacTwoP.apply p0 (.choosePermanents #[bfCrB])).isOk
  let sacTwoRejectThree := !(gSacTwoP.apply p0 (.choosePermanents #[bfCrA, bfCrB, bfCrC])).isOk
  let gSacTwoDone := mustApply gSacTwoP p0 (.choosePermanents #[bfCrB, bfCrC])
  let sacTwoMovedOk :=
    gSacTwoDone.pending == .none &&
    (gSacTwoDone.findObject? bfCrA).any (·.isOnBattlefield) &&
    (gSacTwoDone.followMovedToZone? bfCrB (· == .graveyard p0)).isSome &&
    (gSacTwoDone.followMovedToZone? bfCrC (· == .graveyard p0)).isSome
  mustHold "p12_sacFallback" sacArtRejectDecl &&
  mustHold "p12_sacFallback" sacArtMovedOk &&
  mustHold "p12.replay" (replayOk #[gSacArtDone]) &&
  mustHold "p12_sacFallback" sacTwoSpecOk &&
  mustHold "p12_sacFallback" sacTwoRejectOne &&
  mustHold "p12_sacFallback" sacTwoRejectThree &&
  mustHold "p12_sacFallback" sacTwoMovedOk &&
  mustHold "p12.replay" (replayOk #[gSacTwoDone])

#guard
  -- Optional sacrifice (`up to 2`): declining sacrifices nothing.
  let sacOptEff : Effect := {
    body := .moveZone (.inZones .battlefield (.all #[.controlledBy .you, .hasType .creature])) .graveyard .sacrifice
      { choice? := some { chooser := .controller, count := .upTo (.const 2) } }
  }
  let gSacOptP := gSac0.applyEffect p0 sacOptEff #[]
  let gSacOptDecl := mustApply gSacOptP p0 .decline
  let sacOptDeclOk :=
    gSacOptDecl.pending == .none &&
    (gSacOptDecl.findObject? bfCrA).any (·.isOnBattlefield) &&
    (gSacOptDecl.findObject? bfCrB).any (·.isOnBattlefield) &&
    (gSacOptDecl.findObject? bfCrC).any (·.isOnBattlefield)
  -- 1c. `execMoveZone` general object-choice fallback + `linkedExile` unlink & `liveZone?` guard.
  let gLink0 :=
    insertObject (insertObject (insertObject (addPermanent g0 artA p0 p0) crA p0 .exile) crB p0 .exile) crC p0 .exile
  let linkSrcId := (gLink0.permanentsOf p0).find? (·.name == artA.name) |>.get!.id
  let exA := (gLink0.zoneObjects .exile).find? (·.name == crA.name) |>.get!.id
  let exB := (gLink0.zoneObjects .exile).find? (·.name == crB.name) |>.get!.id
  let exC := (gLink0.zoneObjects .exile).find? (·.name == crC.name) |>.get!.id
  let gLink1 := gLink0.changeObject linkSrcId (.linkedExile #[exA, exB, exC])
  let moveLinkedEff : Effect := {
    body := .moveZone (.linkedExile .this) (.hand .owner) .put
      { choice? := some { chooser := .controller, count := .upTo (.const 2) } }
  }
  let gLinkP := gLink1.applyAbilityEffect p0 moveLinkedEff #[] (some linkSrcId)
  let linkSpecOk :=
    match gLinkP.pending with
    | .resolutionChoice who (.chooseObjects spec) =>
      who == p0 && spec.candidates == #[exA, exB, exC] &&
      spec.policy == .range 0 2 true && spec.liveZone? == some .exile
    | _ => false
  let gLinkDone := mustApply gLinkP p0 (.choosePermanents #[exB, exC])
  let linkMovedAndUnlinkedOk :=
    gLinkDone.pending == .none &&
    (gLinkDone.findObject? exA).any (·.zone == .exile) &&
    (gLinkDone.followMovedToZone? exB (· == .hand p0)).isSome &&
    (gLinkDone.followMovedToZone? exC (· == .hand p0)).isSome &&
    (gLinkDone.findObject? linkSrcId).any (·.linkedExile == #[exA])
  let gLinkDecl := mustApply gLinkP p0 .decline
  let linkDeclOk :=
    gLinkDecl.pending == .none &&
    (gLinkDecl.findObject? linkSrcId).any (·.linkedExile == #[exA, exB, exC])
  -- Live-zone guard rejects an object that left exile before answering.
  let gLinkStale := gLinkP.moveToOwnerGraveyard (gLinkP.object! exB) "stale-test"
  let linkLiveZoneGuardOk := !(gLinkStale.apply p0 (.choosePermanents #[exB])).isOk
  mustHold "p12_sacFallback" sacOptDeclOk &&
  mustHold "p12.replay" (replayOk #[gSacOptDecl]) &&
  mustHold "p12_generalMove" linkSpecOk &&
  mustHold "p12_generalMove" linkMovedAndUnlinkedOk &&
  mustHold "p12.replay" (replayOk #[gLinkDone]) &&
  mustHold "p12_generalMove" linkDeclOk &&
  mustHold "p12.replay" (replayOk #[gLinkDecl]) &&
  mustHold "p12_generalMove" linkLiveZoneGuardOk

#guard
  -- 1d. `execPermanent` general tap/untap choice (`setTappedObjects`).
  let tapRangeEff : Effect := {
    body := .permanent (.setTapped (.inZones .battlefield (.all #[.controlledBy .you, .hasType .creature])) true
      (some { chooser := .controller, count := .between (.const 1) (.const 2) }))
  }
  let gTapP := gSac0.applyEffect p0 tapRangeEff #[]
  let tapSpecOk :=
    match gTapP.pending with
    | .resolutionChoice who (.chooseObjects spec) =>
      who == p0 && spec.candidates == #[bfCrA, bfCrB, bfCrC] &&
      spec.policy == .range 1 2 false && spec.liveZone? == some .battlefield
    | _ => false
  let tapRejectDecl := !(gTapP.apply p0 .decline).isOk
  let tapRejectThree := !(gTapP.apply p0 (.choosePermanents #[bfCrA, bfCrB, bfCrC])).isOk
  let gTapDone := mustApply gTapP p0 (.choosePermanents #[bfCrB, bfCrC])
  let tapDoneOk :=
    gTapDone.pending == .none &&
    (gTapDone.findObject? bfCrA).any (!·.status.tapped) &&
    (gTapDone.findObject? bfCrB).any (·.status.tapped) &&
    (gTapDone.findObject? bfCrC).any (·.status.tapped)
  let untapOptEff : Effect := {
    body := .permanent (.setTapped (.inZones .battlefield (.all #[.controlledBy .you, .hasType .creature, .tapped true])) false
      (some { chooser := .controller, count := .upTo (.const 2) }))
  }
  let gUntapP := gTapDone.applyEffect p0 untapOptEff #[]
  let gUntapDone := mustApply gUntapP p0 (.choosePermanents #[bfCrC])
  let untapDoneOk :=
    gUntapDone.pending == .none &&
    (gUntapDone.findObject? bfCrB).any (·.status.tapped) &&
    (gUntapDone.findObject? bfCrC).any (!·.status.tapped)
  let assimSpecOk :=
    match gAssimP.pending with
    | .resolutionChoice who (.chooseObjects spec) =>
      who == p0 && spec.candidates == #[gyOppA, gyOppB] &&
      spec.policy == .range 1 1 false && spec.liveZone? == some .graveyard
    | _ => false
  mustHold "p12_tapUntapChoice" tapSpecOk &&
  mustHold "p12_tapUntapChoice" tapRejectDecl &&
  mustHold "p12_tapUntapChoice" tapRejectThree &&
  mustHold "p12_tapUntapChoice" tapDoneOk &&
  mustHold "p12.replay" (replayOk #[gTapDone]) &&
  mustHold "p12_tapUntapChoice" untapDoneOk &&
  mustHold "p12.replay" (replayOk #[gUntapDone]) &&
  mustHold "p12_assimilateChoice" assimSpecOk

#guard
  let assimRejectDecl := !(gAssimP.apply p0 .decline).isOk
  let gAssimDone := mustApply gAssimP p0 (.choosePermanents #[gyOppB])
  let assimDoneOk :=
    gAssimDone.pending == .none &&
    (gAssimDone.findObject? gyOppA).any (·.zone == .graveyard p1) &&
    (gAssimDone.permanentsOf p0).any fun o =>
      o.name == crB.name && o.status.plusOnePlusOne == 1 &&
      gAssimDone.isArtifact o && gAssimDone.hasSubtype o .borg
  -- 2a. Collision-free outer `.bind ⟨998⟩` around put-from-hand optional with `onNo` (`ifStepSucceeded`).
  let gVar998 := insertObject g0 artA p0 (.hand p0)
  let handArtId := (gVar998.player p0).hand[0]!
  let life998Before := (gVar998.player p0).life
  let hand998Before := (gVar998.player p0).hand.size
  let outer998Eff : Effect := {
    body := .bind ⟨998⟩ (.life (.gain .you (.const 3)))
      (.seq #[
        .optional .you none
          (.moveZone (.inZones .yourHand (.hasType .artifact)) (.battlefield .controller) .put {})
          (.player (.drawCards .you (.const 2))),
        .life (.gain .you (.stepMetric .lifeChanged ⟨998⟩))
      ])
  }
  let g998P := gVar998.applyEffect p0 outer998Eff #[]
  let g998Put := mustApply g998P p0 (.choosePermanents #[handArtId])
  let g998Decl := mustApply g998P p0 .decline
  let var998Ok :=
    g998Put.pending == .none &&
    (g998Put.followMovedToZone? handArtId (· == .battlefield)).isSome &&
    (g998Put.player p0).hand.size == hand998Before - 1 &&
    (g998Put.player p0).life == life998Before + 6 &&
    g998Decl.pending == .none &&
    (g998Decl.findObject? handArtId).any (·.zone == .hand p0) &&
    (g998Decl.player p0).hand.size == hand998Before + 2 &&
    (g998Decl.player p0).life == life998Before + 6
  mustHold "p12_assimilateChoice" assimRejectDecl &&
  mustHold "p12_assimilateChoice" assimDoneOk &&
  mustHold "p12.replay" (replayOk #[gAssimDone]) &&
  mustHold "p12_var998" var998Ok &&
  mustHold "p12.replay" (replayOk #[g998Put]) &&
  mustHold "p12.replay" (replayOk #[g998Decl])

#guard
  -- 2b. Collision-free outer `.bind ⟨950⟩` around optional draw-then-opponents-draw (`onBoolChoice.thenIfSucceeded?`).
  let life950Before := (g0.player p0).life
  let p0Hand950 := (g0.player p0).hand.size
  let p1Hand950 := (g0.player p1).hand.size
  let outer950Eff : Effect := {
    body := .bind ⟨950⟩ (.life (.gain .you (.const 4)))
      (.seq #[
        .optional .you none
          (.seq #[.player (.drawCards .you (.const 2)), .player (.drawCards .opponents (.const 1))])
          .noop,
        .life (.gain .you (.stepMetric .lifeChanged ⟨950⟩))
      ])
  }
  let g950P := g0.applyEffect p0 outer950Eff #[]
  let g950Acc := mustApply g950P p0 .accept
  let g950Decl := mustApply g950P p0 .decline
  let var950Ok :=
    g950Acc.pending == .none &&
    (g950Acc.player p0).hand.size == p0Hand950 + 2 &&
    (g950Acc.player p1).hand.size == p1Hand950 + 1 &&
    (g950Acc.player p0).life == life950Before + 8 &&
    g950Decl.pending == .none &&
    (g950Decl.player p0).hand.size == p0Hand950 &&
    (g950Decl.player p1).hand.size == p1Hand950 &&
    (g950Decl.player p0).life == life950Before + 8
  mustHold "p12_var950" var950Ok &&
  mustHold "p12.replay" (replayOk #[g950Acc]) &&
  mustHold "p12.replay" (replayOk #[g950Decl])

#guard
  -- 3a. Declarative kicker `altDomainIf?` across multi-slot synthetic kicked spells
  --     and same-domain `.anyNumber` promotion (The Eagles Are Coming! pattern).
  let synthKickSlot : TargetSlot := {
    domain := .object .battlefield (.all #[.hasType .creature, .controlledBy .you])
    count := .exact 1
    altDomainIf? := some (.castPred (.wasKicked .this), .object .battlefield (.hasType .creature))
  }
  let synthKickSpell : CardDef := {
    name := "P12 Twin Kicker"
    manaCost := ManaCost.zero
    types := #[.instant]
    keywords := #[.kicker (CostSpec.ofMana (ManaCost.ofGeneric 1))]
    spellAbility := some {
      effect := {
        targets := { slots := #[synthKickSlot, synthKickSlot] }
        body := .seq #[.permanent (.setTapped (.target 0) true none), .permanent (.setTapped (.target 1) true none)]
      }
    }
  }
  let gKick0 :=
    addPermanent (addPermanent (addPermanent (insertObject g0 synthKickSpell p0 (.hand p0)) crA p0 p0) crB p1 p1) crC p1 p1
  let kickSpellId := (gKick0.player p0).hand[0]!
  let ownCr := (gKick0.permanentsOf p0).find? (·.name == crA.name) |>.get!.id
  let oppCr1 := (gKick0.permanentsOf p1).find? (·.name == crB.name) |>.get!.id
  let oppCr2 := (gKick0.permanentsOf p1).find? (·.name == crC.name) |>.get!.id
  let unkickedSpec := synthKickSpell.spellEffect.get!.targets
  let kickedSpec := (kickedSpellEffect synthKickSpell.spellEffect.get!).targets
  let gKickBase := addPermanent gKick0 forest p0 p0
  let kickForestId := (gKickBase.permanentsOf p0).find? (·.name == "Forest") |>.get!.id
  let gKickCast := mustApply gKickBase p0 (.cast kickSpellId)
  let gKickYes := mustApply gKickCast p0 (.announceKicker true)
  let gKickT1 := mustApply gKickYes p0 (.target (.permanent oppCr1))
  let gKickT2 := mustApply gKickT1 p0 (.target (.permanent oppCr2))
  let gKickPaid := mustApply (mustApply gKickT2 p0 (.tapForMana kickForestId (.colored .green))) p0 .pay
  let gKickRes := mustApply (mustApply gKickPaid p0 .pass) p1 .pass
  let eaglesCard := parseOracleCard! (String.intercalate "\n" [
    "The Eagles Are Coming!", "{1}{W}", "Instant",
    "Kicker {2}{W}{W} (You may pay an additional {2}{W}{W} as you cast this spell.)",
    "Choose target creature you own. If this spell was kicked, instead choose any number of target creatures you own. Return each chosen creature to your hand. At the beginning of the next upkeep, create a 4/4 white Bird Soldier creature token with flying for each creature returned to your hand this way."
  ])
  let eaglesUnkicked := eaglesCard.spellEffect.get!.targets.slots[0]!.count
  let eaglesKicked := (kickedSpellEffect eaglesCard.spellEffect.get!).targets.slots[0]!.count
  let kickerDeclOk :=
    unkickedSpec.slots.size == 2 &&
    kickedSpec.slots.size == 2 &&
    !(gKick0.legalTargetsForSlot p0 unkickedSpec.slots[0]! none).contains (.permanent oppCr1) &&
    !(gKick0.legalTargetsForSlot p0 unkickedSpec.slots[1]! none).contains (.permanent oppCr2) &&
    (gKick0.legalTargetsForSlot p0 unkickedSpec.slots[0]! none).contains (.permanent ownCr) &&
    (gKick0.legalTargetsForSlot p0 kickedSpec.slots[0]! none).contains (.permanent oppCr1) &&
    (gKick0.legalTargetsForSlot p0 kickedSpec.slots[1]! none).contains (.permanent oppCr2) &&
    (gKickRes.findObject? oppCr1).any (·.status.tapped) &&
    (gKickRes.findObject? oppCr2).any (·.status.tapped) &&
    (gKickRes.findObject? ownCr).any (!·.status.tapped) &&
    eaglesUnkicked == .exact 1 && eaglesKicked == .anyNumber
  mustHold "p12_kickerDecl" kickerDeclOk &&
  mustHold "p12.replay" (replayOk #[gKickRes])

#guard
  -- 3b. Declarative `xBound? := some .eventAmount` target capping on a synthetic trigger
  --     (distinct from `Heroic Feast`) plus parsed `Heroic Feast` itself.
  let synthEventAmtDef : CardDef := {
    name := "P12 Lifetap Watcher"
    types := #[.enchantment]
    triggeredAbilities := #[
      TriggeredAbility.ofPattern (.gainLife .you)
        (.permanent (.setTapped (.target 0) true none))
        (spec := TargetSpec.creature.asUpToEventAmount)
    ]
  }
  let gEvt0 :=
    addPermanent (addPermanent (addPermanent (addPermanent g0 synthEventAmtDef p0 p0) crA p0 p0) crB p0 p0) crC p0 p0
  let eCrA := (gEvt0.permanentsOf p0).find? (·.name == crA.name) |>.get!.id
  let eCrB := (gEvt0.permanentsOf p0).find? (·.name == crB.name) |>.get!.id
  let gEvtGain1 := (gEvt0.withBatch (some testCause) fun g => g.gainLife p0 1 (cause := some testCause)).receivePriority p0
  let evt1RejectTwo := !(gEvtGain1.apply p0 (.targets #[.permanent eCrA, .permanent eCrB])).isOk
  let gEvt1PickOne := mustApply gEvtGain1 p0 (.targets #[.permanent eCrB])
  let gEvt1Res := mustApply (mustApply gEvt1PickOne p0 .pass) p1 .pass
  let gEvtGain2 := (gEvt0.withBatch (some testCause) fun g => g.gainLife p0 2 (cause := some testCause)).receivePriority p0
  let gEvt2PickTwo := mustApply gEvtGain2 p0 (.targets #[.permanent eCrA, .permanent eCrB])
  let gEvt2Res := mustApply (mustApply gEvt2PickTwo p0 .pass) p1 .pass
  let heroicFeastCard := parseOracleCard! (String.intercalate "\n" [
    "Heroic Feast", "{2}{G}", "Enchantment",
    "When this enchantment enters, create a Food token. (It's an artifact with \"{2}, {T}, Sacrifice this token: You gain 3 life.\")",
    "Whenever you gain life, choose up to that many target creatures you control. Put a +1/+1 counter on each of them."
  ])
  let gFeast0 :=
    addPermanent (addPermanent (addPermanent g0 heroicFeastCard p0 p0) crA p0 p0) crB p0 p0
  let fCrA := (gFeast0.permanentsOf p0).find? (·.name == crA.name) |>.get!.id
  let fCrB := (gFeast0.permanentsOf p0).find? (·.name == crB.name) |>.get!.id
  let gFeastGain1 := (gFeast0.withBatch (some testCause) fun g => g.gainLife p0 1 (cause := some testCause)).receivePriority p0
  let feastRejectTwo := !(gFeastGain1.apply p0 (.targets #[.permanent fCrA, .permanent fCrB])).isOk
  let gFeastPickOne := mustApply gFeastGain1 p0 (.targets #[.permanent fCrB])
  let gFeastRes := mustApply (mustApply gFeastPickOne p0 .pass) p1 .pass
  let eventAmtDeclOk :=
    evt1RejectTwo &&
    (gEvt1Res.findObject? eCrA).any (!·.status.tapped) &&
    (gEvt1Res.findObject? eCrB).any (·.status.tapped) &&
    (gEvt2Res.findObject? eCrA).any (·.status.tapped) &&
    (gEvt2Res.findObject? eCrB).any (·.status.tapped) &&
    feastRejectTwo &&
    (gFeastRes.findObject? fCrA).any (·.status.plusOnePlusOne == 0) &&
    (gFeastRes.findObject? fCrB).any (·.status.plusOnePlusOne == 1)
  mustHold "p12_eventAmtDecl" eventAmtDeclOk &&
  mustHold "p12.replay" (replayOk #[gEvt1Res]) &&
  mustHold "p12.replay" (replayOk #[gEvt2Res]) &&
  mustHold "p12.replay" (replayOk #[gFeastRes])

#guard
  let enchA : CardDef := { name := "P12 Ench A", types := #[.enchantment] }
  -- 3c. Declarative 0-min `ModalSpec` (parsed `Call Damage Control` + synthetic `"Choose up to two —"` spell).
  let cdcCard := parseOracleCard! (String.intercalate "\n" [
    "Call Damage Control", "{1}{G}", "Sorcery",
    "Choose up to two. Return those cards from your graveyard to your hand.",
    "• Target artifact card.",
    "• Target creature card.",
    "• Target enchantment card.",
    "• Target land card."
  ])
  let cdcModalOk :=
    cdcCard.isModal && cdcCard.allowsZeroTargets &&
    match cdcCard.modalSpec? with
    | some ms => ms.minModes == .const 0 && ms.maxModes == .const 2 && ms.modes.size == 4
    | none => false
  let synthModalSpell : CardDef := {
    name := "P12 Flexible Decree"
    manaCost := ManaCost.zero
    types := #[.sorcery]
    spellAbility := some {
      effect := {
        body := .chooseModes {
          minModes := .const 0
          maxModes := .const 2
          modes := #[
            { targets := { slots := #[{ domain := .object (.graveyardOf .you) (.hasType .artifact), count := .exact 1 }] }
              body := .moveZone (.target 0) (.hand .owner) .put {} },
            { targets := { slots := #[{ domain := .object (.graveyardOf .you) (.hasType .enchantment), count := .exact 1 }] }
              body := .moveZone (.target 0) (.hand .owner) .put {} },
            { body := .life (.gain .you (.const 2)) }
          ]
        }
      }
    }
  }
  let gMod0 :=
    insertObject (insertObject (insertObject g0 synthModalSpell p0 (.hand p0)) artA p0 (.graveyard p0)) enchA p0 (.graveyard p0)
  let modSpellId := (gMod0.player p0).hand[0]!
  let gyArtId := (gMod0.player p0).graveyard[0]!
  let gyEnchId := (gMod0.player p0).graveyard[1]!
  let modLife0 := (gMod0.player p0).life
  -- Cast with 0 modes via `.decline`: succeeds cleanly and resolves with no effect.
  let gModCast := mustApply gMod0 p0 (.cast modSpellId)
  let gModZero := mustApply gModCast p0 .decline
  let gModZeroRes := mustApply (mustApply gModZero p0 .pass) p1 .pass
  -- Cast with 2 modes (mode 1 = enchantment + mode 2 = gain 2 life): rejects artifact for mode 1, accepts enchantment!
  let gModM1 := mustApply gModCast p0 (.chooseMode 1)
  let gModTwo := mustApply gModM1 p0 (.chooseMode 2)
  let modRejectWrongType := !(gModTwo.apply p0 (.target (.card gyArtId))).isOk
  let gModTwoTgt := mustApply gModTwo p0 (.target (.card gyEnchId))
  let gModTwoRes := mustApply (mustApply gModTwoTgt p0 .pass) p1 .pass
  let modalDeclOk :=
    cdcModalOk &&
    synthModalSpell.isModal && synthModalSpell.allowsZeroTargets &&
    gModZero.stack.size == 1 &&
    (gModZeroRes.player p0).life == modLife0 &&
    (gModZeroRes.findObject? gyArtId).any (·.zone == .graveyard p0) &&
    modRejectWrongType &&
    (gModTwoRes.followMovedToZone? gyEnchId (· == .hand p0)).isSome &&
    (gModTwoRes.findObject? gyArtId).any (·.zone == .graveyard p0) &&
    (gModTwoRes.player p0).life == modLife0 + 2
  mustHold "p12_modalDecl" modalDeclOk &&
  mustHold "p12.replay" (replayOk #[gModZeroRes]) &&
  mustHold "p12.replay" (replayOk #[gModTwoRes])

end Part28bG1


end Phase12Regressions

/-! ### Phase 13 Regressions: Filtered & Reveal-First Hand/Tap Choices and Unified Modal Dispatch -/
section Phase13Regressions

namespace Part28bG2

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def mustHold (label : String) (ok : Bool) : Bool :=
  if ok then true else panic! s!"Phase 13 guard failed: {label}"

private def g0 := emptyHand (emptyHand miniAfterDraw p0) p1

private def crA : CardDef := { bear with name := "P13 Bear A" }

private def crB : CardDef := { bear with name := "P13 Bear B" }

private def artA : CardDef := { name := "P13 Relic A", types := #[.artifact], manaCost := ManaCost.ofGeneric 2 }

private def sorcA : CardDef := { name := "P13 Sorc A", types := #[.sorcery], manaCost := ManaCost.ofGeneric 1 }

private def landA : CardDef := { forest with name := "P13 Forest A" }

-- 2. `revealFirst` `.exile` & `.discard`: narrow predicates, counts != 1, and standard 1..1 parity.
private def gOppHand0 :=
  insertObject (insertObject (insertObject (insertObject (insertObject g0 landA p1 (.hand p1)) sorcA p1 (.hand p1)) crA p1 (.hand p1)) crB p1 (.hand p1)) artA p1 (.hand p1)

private def ohSorc := (gOppHand0.player p1).hand[1]!

private def ohCrA := (gOppHand0.player p1).hand[2]!

private def ohCrB := (gOppHand0.player p1).hand[3]!

-- 4. Arbitrary-arity `unusedThisTurn` (2 modes) and `unusedEver` (4 modes).
private def gModSrc0 := addPermanent g0 crA p0 p0

private def modSrcId := (gModSrc0.permanentsOf p0).find? (·.name == crA.name) |>.get!.id

private def gEa0 := addPermanent (addPermanent g0 crA p0 p0) crB p1 p1

private def eaSrcId := (gEa0.permanentsOf p0).find? (·.name == crA.name) |>.get!.id

private def eaOppCrId := (gEa0.permanentsOf p1).find? (·.name == crB.name) |>.get!.id

private def p13ArtB : CardDef := { name := "P13 Relic B", types := #[.artifact], manaCost := ManaCost.ofGeneric 5 }
private def gP13Hand0 :=
  insertObject (insertObject (insertObject (insertObject g0 landA p0 (.hand p0)) crA p0 (.hand p0)) crB p0 (.hand p0)) p13ArtB p0 (.hand p0)

#guard
  -- 1a. Filtered discard (`ch.filter?`, non-trivial `objs` pred, and `ch.extremeMetric?`)
  --     when `cands.size > lo`: prompts via `chooseObjects` over matching candidates only,
  --     rejects non-matching hand cards, and accepts `.discard` alias.
  let hLand := (gP13Hand0.player p0).hand[0]!
  let hCrA := (gP13Hand0.player p0).hand[1]!
  let hCrB := (gP13Hand0.player p0).hand[2]!
  let hArtB := (gP13Hand0.player p0).hand[3]!
  let filtDiscEff : Effect := {
    body := .moveZone (.inZones .yourHand .anyObject) .graveyard .discard
      { choice? := some { chooser := .controller, count := .exact (.const 1), filter? := some (.hasType .creature) } }
  }
  let gFiltP := gP13Hand0.applyEffect p0 filtDiscEff #[]
  let filtSpecOk :=
    match gFiltP.pending with
    | .resolutionChoice who (.chooseObjects spec) =>
      who == p0 && spec.candidates == #[hCrA, hCrB] &&
      spec.policy == .range 1 1 false && spec.acceptDiscardAlias && spec.liveZone? == some .hand
    | _ => false
  let filtRejectLand := !(gFiltP.apply p0 (.discard hLand)).isOk
  let filtRejectArt := !(gFiltP.apply p0 (.choosePermanents #[hArtB])).isOk
  let gFiltDone := mustApply gFiltP p0 (.discard hCrB)
  let filtDoneOk :=
    gFiltDone.pending == .none &&
    (gFiltDone.followMovedToZone? hCrB (· == .graveyard p0)).isSome &&
    (gFiltDone.findObject? hCrA).any (·.zone == .hand p0) &&
    (gFiltDone.findObject? hLand).any (·.zone == .hand p0)
  let objPredDiscEff : Effect := {
    body := .moveZone (.inZones .yourHand (.hasType .creature)) .graveyard .discard
      { choice? := some { chooser := .controller, count := .exact (.const 1) } }
  }
  let gObjPredP := gP13Hand0.applyEffect p0 objPredDiscEff #[]
  let objPredRejectLand := !(gObjPredP.apply p0 (.discard hLand)).isOk
  let gObjPredDone := mustApply gObjPredP p0 (.discard hCrA)
  let objPredOk :=
    (match gObjPredP.pending with
     | .resolutionChoice who (.chooseObjects spec) => who == p0 && spec.candidates == #[hCrA, hCrB]
     | _ => false) &&
    objPredRejectLand &&
    (gObjPredDone.followMovedToZone? hCrA (· == .graveyard p0)).isSome
  let artB2 : CardDef := { p13ArtB with name := "P13 Relic B2" }
  let gExt0 := insertObject gP13Hand0 artB2 p0 (.hand p0)
  let hArtB2 := (gExt0.player p0).hand[4]!
  let extDiscEff : Effect := {
    body := .moveZone (.inZones .yourHand .anyObject) .graveyard .discard
      { choice? := some { chooser := .controller, count := .exact (.const 1), extremeMetric? := some (true, .stat .manaValue) } }
  }
  let gExtP := gExt0.applyEffect p0 extDiscEff #[]
  let extRejectLow := !(gExtP.apply p0 (.discard hCrA)).isOk
  let gExtDone := mustApply gExtP p0 (.discard hArtB2)
  let extOk :=
    (match gExtP.pending with
     | .resolutionChoice who (.chooseObjects spec) => who == p0 && spec.candidates == #[hArtB, hArtB2]
     | _ => false) &&
    extRejectLow &&
    (gExtDone.followMovedToZone? hArtB2 (· == .graveyard p0)).isSome
  mustHold "p13_filteredDiscard" (filtSpecOk && filtRejectLand && filtRejectArt && filtDoneOk && objPredOk && extOk) &&
  mustHold "p13.replay" (replayOk #[gFiltDone, gObjPredDone, gExtDone])

#guard
  -- 1b. Single-player range discard (`upTo` and `between`): honors `lo`/`hi` bounds and decline.
  let hLand := (gP13Hand0.player p0).hand[0]!
  let hCrA := (gP13Hand0.player p0).hand[1]!
  let hCrB := (gP13Hand0.player p0).hand[2]!
  let upToDiscEff : Effect := {
    body := .moveZone (.inZones .yourHand .anyObject) .graveyard .discard
      { choice? := some { chooser := .controller, count := .upTo (.const 2) } }
  }
  let gUpToDiscP := gP13Hand0.applyEffect p0 upToDiscEff #[]
  let upToRejectThree := !(gUpToDiscP.apply p0 (.choosePermanents #[hLand, hCrA, hCrB])).isOk
  let gUpToDiscDecl := mustApply gUpToDiscP p0 .decline
  let gUpToDiscTwo := mustApply gUpToDiscP p0 (.choosePermanents #[hLand, hCrB])
  let betweenDiscEff : Effect := {
    body := .moveZone (.inZones .yourHand .anyObject) .graveyard .discard
      { choice? := some { chooser := .controller, count := .between (.const 1) (.const 2) } }
  }
  let gBetDiscP := gP13Hand0.applyEffect p0 betweenDiscEff #[]
  let betRejectDecl := !(gBetDiscP.apply p0 .decline).isOk
  let betRejectThree := !(gBetDiscP.apply p0 (.choosePermanents #[hLand, hCrA, hCrB])).isOk
  let gBetDiscOne := mustApply gBetDiscP p0 (.discard hCrA)
  let ok :=
    upToRejectThree &&
    gUpToDiscDecl.pending == .none && (gUpToDiscDecl.player p0).hand.size == 4 &&
    gUpToDiscTwo.pending == .none && (gUpToDiscTwo.player p0).hand.size == 2 &&
    betRejectDecl && betRejectThree &&
    gBetDiscOne.pending == .none && (gBetDiscOne.followMovedToZone? hCrA (· == .graveyard p0)).isSome
  mustHold "p13_rangeDiscard" ok &&
  mustHold "p13.replay" (replayOk #[gUpToDiscDecl, gUpToDiscTwo, gBetDiscOne])

#guard
  let ohLand := (gOppHand0.player p1).hand[0]!
  let ohArtA := (gOppHand0.player p1).hand[4]!
  -- 2a. Narrow `revealFirst` `.exile` (creature card only): rejects nonland sorcery!
  let revExileCrEff : Effect := {
    targets := .opponent
    body := .moveZone (.inZones (.handOf (.target 0)) (.hasType .creature)) .exile .exile
      { choice? := some { chooser := .controller, count := .exact (.const 1), revealFirst := true } }
  }
  let gRevExCrP := gOppHand0.applyEffect p0 revExileCrEff #[.player p1]
  let revExCrRejectSorc := !(gRevExCrP.apply p0 (.choosePermanents #[ohSorc])).isOk
  let gRevExCrDone := mustApply gRevExCrP p0 (.choosePermanents #[ohCrB])
  let revExCrOk :=
    (match gRevExCrP.pending with
     | .resolutionChoice who (.chooseObjects spec) => who == p0 && spec.candidates == #[ohCrA, ohCrB]
     | _ => false) &&
    revExCrRejectSorc &&
    (gRevExCrDone.followMovedToZone? ohCrB (· == .exile)).isSome &&
    (gRevExCrDone.findObject? ohSorc).any (·.zone == .hand p1)
  -- 2b. `revealFirst` `.exile` with count 2 (`lo = 2, hi = 2`, nonland): rejects 1, exiles 2!
  let revExileTwoEff : Effect := {
    targets := .opponent
    body := .moveZone (.inZones (.handOf (.target 0)) (.not (.hasType .land))) .exile .exile
      { choice? := some { chooser := .controller, count := .exact (.const 2), revealFirst := true } }
  }
  let gRevEx2P := gOppHand0.applyEffect p0 revExileTwoEff #[.player p1]
  let revEx2RejectOne := !(gRevEx2P.apply p0 (.choosePermanents #[ohSorc])).isOk
  let revEx2RejectLand := !(gRevEx2P.apply p0 (.choosePermanents #[ohLand, ohSorc])).isOk
  let gRevEx2Done := mustApply gRevEx2P p0 (.choosePermanents #[ohSorc, ohArtA])
  let revEx2Ok :=
    (match gRevEx2P.pending with
     | .resolutionChoice who (.chooseObjects spec) =>
       who == p0 && spec.policy == .range 2 2 false && spec.candidates == #[ohSorc, ohCrA, ohCrB, ohArtA]
     | _ => false) &&
    revEx2RejectOne && revEx2RejectLand &&
    (gRevEx2Done.followMovedToZone? ohSorc (· == .exile)).isSome &&
    (gRevEx2Done.followMovedToZone? ohArtA (· == .exile)).isSome
  mustHold "p13_revealFirst" revExCrOk &&
  mustHold "p13.replay" (replayOk #[gRevExCrDone]) &&
  mustHold "p13_revealFirst" revEx2Ok &&
  mustHold "p13.replay" (replayOk #[gRevEx2Done])

#guard
  -- 2c. Narrow `revealFirst` `.discard` (creature card, up to 2): honors predicate, decline, and chooser attribution.
  let revDiscCrUpTo2Eff : Effect := {
    targets := .opponent
    body := .moveZone (.inZones (.handOf (.target 0)) (.hasType .creature)) .graveyard .discard
      { choice? := some { chooser := .controller, count := .upTo (.const 2), revealFirst := true } }
  }
  let gRevDiscP := gOppHand0.applyEffect p0 revDiscCrUpTo2Eff #[.player p1]
  let revDiscRejectSorc := !(gRevDiscP.apply p0 (.discard ohSorc)).isOk
  let gRevDiscDecl := mustApply gRevDiscP p0 .decline
  let gRevDiscDone := mustApply gRevDiscP p0 (.choosePermanents #[ohCrA, ohCrB])
  let revDiscChooserAttrOk :=
    gRevDiscDone.log.any fun s =>
      mentions s s!"{(gRevDiscDone.player p0).name} chooses {crA.name}. {(gRevDiscDone.player p1).name} discards it"
  let revDiscOk :=
    (match gRevDiscP.pending with
     | .resolutionChoice who (.chooseObjects spec) =>
       who == p0 && spec.policy == .range 0 2 true && spec.candidates == #[ohCrA, ohCrB]
     | _ => false) &&
    revDiscRejectSorc &&
    gRevDiscDecl.pending == .none && (gRevDiscDecl.player p1).hand.size == 5 &&
    (gRevDiscDone.followMovedToZone? ohCrA (· == .graveyard p1)).isSome &&
    (gRevDiscDone.followMovedToZone? ohCrB (· == .graveyard p1)).isSome &&
    revDiscChooserAttrOk
  -- 2d. Standard 1..1 nonland `revealFirst` `.exile` preserves `.exiledBy` link on source.
  let gStdRev0 := addPermanent gOppHand0 crA p0 p0
  let stdSrcId := (gStdRev0.permanentsOf p0).find? (·.name == crA.name) |>.get!.id
  let stdRevExileEff : Effect := {
    targets := .opponent
    body := .moveZone (.inZones (.handOf (.target 0)) (.all #[.not (.hasType .land), .isKind .card])) .exile .exile
      { choice? := some { chooser := .controller, count := .exact (.const 1), revealFirst := true } }
  }
  let gStdRevP := gStdRev0.applyUnifiedAbility p0 stdRevExileEff #[.player p1] (some stdSrcId)
  let gStdRevDone := mustApply gStdRevP p0 (.choosePermanents #[ohSorc])
  let stdRevLinkedOk :=
    (gStdRevDone.followMovedToZone? ohSorc (· == .exile)).any fun o => o.exiledBy == some stdSrcId
  mustHold "p13_revealFirst" revDiscOk &&
  mustHold "p13.replay" (replayOk #[gRevDiscDecl]) &&
  mustHold "p13.replay" (replayOk #[gRevDiscDone]) &&
  mustHold "p13_revealFirst" stdRevLinkedOk &&
  mustHold "p13.replay" (replayOk #[gStdRevDone])

#guard
  let humanA : CardDef := creature "P13 Citizen A" (ManaCost.ofGeneric 1) #[.human] 1 1
  let humanB : CardDef := creature "P13 Citizen B" (ManaCost.ofGeneric 1) #[.human] 1 1
  -- 3. Empty and non-Human `.anyNumber` tap choices (no spurious prompt, no Human hijacking).
  let tapAnyArtEff : Effect := {
    body := .permanent (.setTapped (.inZones .battlefield (.all #[.hasType .artifact, .controlledBy .you, .tapped false])) true
      (some { chooser := .controller, count := .anyNumber }))
  }
  let gEmptyTapArt := g0.applyEffect p0 tapAnyArtEff #[]
  let tapAnyCrEff : Effect := {
    body := .permanent (.setTapped (.inZones .battlefield (.all #[.hasType .creature, .controlledBy .you, .tapped false])) true
      (some { chooser := .controller, count := .anyNumber }))
  }
  let gOnlyHumans := addPermanent (addPermanent g0 humanA p0 p0) humanB p0 p0
  let humAId := (gOnlyHumans.permanentsOf p0).find? (·.name == humanA.name) |>.get!.id
  let humBId := (gOnlyHumans.permanentsOf p0).find? (·.name == humanB.name) |>.get!.id
  let gNonHumanTapP := gOnlyHumans.applyEffect p0 tapAnyCrEff #[]
  let gNonHumanTapDecl := mustApply gNonHumanTapP p0 .decline
  let gNonHumanTapTappedA := gNonHumanTapP.becomeTapped (gNonHumanTapP.object! humAId)
  let nonHumanRejectAlreadyTapped := !(gNonHumanTapTappedA.apply p0 (.choosePermanents #[humAId])).isOk
  let gNonHumanTapB := mustApply gNonHumanTapP p0 (.choosePermanents #[humBId])
  let tapAnyHumanEff : Effect := {
    body := .permanent (.setTapped (.inZones .battlefield (.all #[.hasSubtype (.literal .human), .controlledBy .you, .tapped false])) true
      (some { chooser := .controller, count := .anyNumber }))
  }
  let gEmptyTapHuman := g0.applyEffect p0 tapAnyHumanEff #[]
  let gHumanTapDecl := mustApply (gOnlyHumans.applyEffect p0 tapAnyHumanEff #[]) p0 .decline
  let tapChoicesOk :=
    gEmptyTapArt.pending == .none &&
    gEmptyTapHuman.pending == .none &&
    (match gNonHumanTapP.pending with | .resolutionChoice who (.chooseObjects spec) => who == p0 && spec.requireUntapped && spec.declineLog?.isNone | _ => false) &&
    gNonHumanTapDecl.pending == .none &&
    !gNonHumanTapDecl.log.any (fun s => mentions s "taps no Humans") &&
    nonHumanRejectAlreadyTapped &&
    (gNonHumanTapB.object! humBId).status.tapped && !(gNonHumanTapB.object! humAId).status.tapped &&
    gHumanTapDecl.log.any (fun s => mentions s "taps no Humans")
  mustHold "p13_tapChoices" tapChoicesOk &&
  mustHold "p13.replay" (replayOk #[gEmptyTapArt]) &&
  mustHold "p13.replay" (replayOk #[gEmptyTapHuman]) &&
  mustHold "p13.replay" (replayOk #[gNonHumanTapDecl]) &&
  mustHold "p13.replay" (replayOk #[gNonHumanTapB]) &&
  mustHold "p13.replay" (replayOk #[gHumanTapDecl])

#guard
  let unused2TurnEff : Effect := {
    body := .chooseModes {
      unusedThisTurn := true
      modes := #[
        { body := Instruction.gainLifeFixed 1 },
        { body := Instruction.gainLifeFixed 3 }
      ]
    }
  }
  let gU2_0 := gModSrc0.applyTriggeredAbility p0 (.onStep unused2TurnEff) (some modSrcId)
  let gU2_1 := mustApply gU2_0 p0 (.chooseMode 1)
  let gU2_2 := gU2_1.applyTriggeredAbility p0 (.onStep unused2TurnEff) (some modSrcId)
  let u2RejectUsed := !(gU2_2.apply p0 (.chooseMode 1)).isOk
  let gU2_3 := mustApply gU2_2 p0 (.chooseMode 0)
  let gU2_4 := gU2_3.applyTriggeredAbility p0 (.onStep unused2TurnEff) (some modSrcId)
  let unused2Ok :=
    (match gU2_0.pending with | .resolutionChoice _ (.chooseOption (.mode _ avail _)) => avail == #[0, 1] | _ => false) &&
    (match gU2_2.pending with | .resolutionChoice _ (.chooseOption (.mode _ avail _)) => avail == #[0] | _ => false) &&
    u2RejectUsed &&
    (gU2_3.player p0).life == (gModSrc0.player p0).life + 4 &&
    gU2_4.pending == .none &&
    gU2_4.log.any (fun s => mentions s "all modes have been chosen this turn")
  let unused4EverEff : Effect := {
    body := .chooseModes {
      unusedEver := true
      modes := #[
        { body := Instruction.gainLifeFixed 1 },
        { body := Instruction.gainLifeFixed 2 },
        { body := Instruction.gainLifeFixed 4 },
        { body := Instruction.gainLifeFixed 8 }
      ]
    }
  }
  let gU4_0 := gModSrc0.applyTriggeredAbility p0 (.onStep unused4EverEff) (some modSrcId)
  let gU4_1 := mustApply gU4_0 p0 (.chooseMode 3)
  let gU4_2 := mustApply (gU4_1.applyTriggeredAbility p0 (.onStep unused4EverEff) (some modSrcId)) p0 (.chooseMode 0)
  let gU4_3 := mustApply (gU4_2.applyTriggeredAbility p0 (.onStep unused4EverEff) (some modSrcId)) p0 (.chooseMode 2)
  let gU4_4 := mustApply (gU4_3.applyTriggeredAbility p0 (.onStep unused4EverEff) (some modSrcId)) p0 (.chooseMode 1)
  let gU4_5 := gU4_4.applyTriggeredAbility p0 (.onStep unused4EverEff) (some modSrcId)
  let unused4Ok :=
    (match gU4_0.pending with | .resolutionChoice _ (.chooseOption (.mode _ avail _)) => avail == #[0, 1, 2, 3] | _ => false) &&
    (gU4_1.player p0).life == (gModSrc0.player p0).life + 8 &&
    (gU4_4.player p0).life == (gModSrc0.player p0).life + 15 &&
    gU4_5.pending == .none &&
    gU4_5.log.any (fun s => mentions s "all modes have been chosen")
  mustHold "p13_unused2" unused2Ok &&
  mustHold "p13.replay" (replayOk #[gU2_3]) &&
  mustHold "p13.replay" (replayOk #[gU2_4]) &&
  mustHold "p13_unused4" unused4Ok &&
  mustHold "p13.replay" (replayOk #[gU4_4]) &&
  mustHold "p13.replay" (replayOk #[gU4_5])

#guard
  -- 5. Pause-safe multi-mode `chosenX` execution across an interactive discard mode + target slot alignment.
  let chosenXEff : Effect := {
    body := .chooseModes {
      minModes := .const 0
      maxModes := .chosenX
      modes := #[
        { body := .seq #[Instruction.drawFixed 1, Instruction.discardFixed 1] },
        { targets := .opponent
          body := Instruction.loseLifeFixed 2 (.target 0) },
        { targets := .ofDomain (.object .battlefield (.isToken true))
          body := Instruction.destroy (.target 0) },
        { body := Instruction.gainLifeFixed 3 }
      ]
    }
  }
  let (gCx0, cxTok) := (insertObject gModSrc0 landA p0 (.hand p0)).createToken p1 Game.soldier11whiteToken
  -- Record modes out of order (`#[3, 1, 2, 0]`) to verify printed-order sorting and slot shifting.
  let gCx1 := #[3, 1, 2, 0].foldl (fun acc m => acc.record (GameEvent.triggerModeChosen acc.turnNumber modSrcId m (lifetime := true))) gCx0
  let p0LifeCx0 := (gCx1.player p0).life
  let p1LifeCx0 := (gCx1.player p1).life
  let gCxPaused := gCx1.applyTriggeredAbility p0 (.onEnter chosenXEff) (some modSrcId)
    #[Target.player p1, Target.permanent cxTok.id]
  let cxPausedMidMode0Ok :=
    (match gCxPaused.pending with
     | .resolutionChoice who (.chooseObjects { action := .discardChain .., .. }) => who == p0
     | _ => false) &&
    (gCxPaused.player p0).life == p0LifeCx0 &&
    (gCxPaused.player p1).life == p1LifeCx0 &&
    gCxPaused.battlefield.any (·.id == cxTok.id)
  let cxDiscId := (gCxPaused.player p0).hand[0]!
  let gCxDone := mustApply gCxPaused p0 (.discard cxDiscId)
  let chosenXPauseSafeOk :=
    cxPausedMidMode0Ok &&
    gCxDone.pending == .none &&
    (gCxDone.player p1).life == p1LifeCx0 - 2 &&
    !gCxDone.battlefield.any (·.id == cxTok.id) &&
    (gCxDone.player p0).life == p0LifeCx0 + 3
  -- 6. Generic multi-mode `.eventAmount` trigger execution + *Hawkeye's Trick Arrows* parity + CR 700.17 `facedDilemma`.
  let synthEvtAmtEff : Effect := {
    body := .chooseModes {
      minModes := .const 0
      maxModes := .eventAmount
      modes := #[
        { targets := .creature, body := Instruction.tap (.target 0) },
        { targets := .player, body := Instruction.loseLifeFixed 3 (.target 0) },
        { body := Instruction.gainLifeFixed 4 }
      ]
    }
  }
  let gEaStack := gEa0.putReflexiveTrigger p0 (some eaSrcId) synthEvtAmtEff (lastKnownPower := some 2)
  let gEaModes := mustApply (mustApply gEaStack p0 (.chooseMode 1)) p0 (.chooseMode 0)
  let gEaTgts := mustApply (mustApply gEaModes p0 (.target (.permanent eaOppCrId))) p0 (.target (.player p1))
  let gEaRes := gEaTgts.resolveTop
  let synthEvtAmtOk :=
    (match gEaStack.pending with | .resolutionChoice who (.chooseOption (.mode (.stackTrigger _ 0 2 #[]) ..)) => who == p0 | _ => false) &&
    (gEaRes.object! eaOppCrId).status.tapped &&
    (gEaRes.player p1).life == (gEa0.player p1).life - 3 &&
    GameEvent.dilemmasFaced gEaRes.events gEaRes.turnNumber p0 == 1
  mustHold "p13_chosenXPauseSafe" chosenXPauseSafeOk &&
  mustHold "p13.replay" (replayOk #[gCxPaused]) &&
  mustHold "p13.replay" (replayOk #[gCxDone]) &&
  mustHold "p13_synthEvtAmt" synthEvtAmtOk &&
  mustHold "p13.replay" (replayOk #[gEaRes])

#guard
  -- Hawkeye's Trick Arrows 3-mode parity (Net + Explosive + Boomerang, chosen out of order `[2, 0, 1]`).
  let gHk0 := insertObject gEa0 landA p0 (.hand p0)
  let hkHandCard := (gHk0.player p0).hand[0]!
  let gHkStack :=
    gHk0.putReflexiveTrigger p0 (some eaSrcId)
      { body := .chooseModes { minModes := .const 0, maxModes := .eventAmount, modes := Effect.hawkeyeModeEffects } }
      (lastKnownPower := some 3)
  let gHkDecl := mustApply gHkStack p0 .decline
  let gHkAllModes :=
    mustApply (mustApply (mustApply gHkStack p0 (.chooseMode 2)) p0 (.chooseMode 0)) p0 (.chooseMode 1)
  let gHkTgts := mustApply (mustApply gHkAllModes p0 (.target (.permanent eaOppCrId))) p0 (.target (.player p1))
  let gHkPaused := gHkTgts.resolveTop
  let gHkDone := mustApply gHkPaused p0 (.discard hkHandCard)
  let hawkeyeParityOk :=
    GameEvent.dilemmasFaced gHkDecl.events gHkDecl.turnNumber p0 == 0 &&
    GameEvent.dilemmasFaced gHkAllModes.events gHkAllModes.turnNumber p0 == 1 &&
    (match gHkPaused.pending with
     | .resolutionChoice who (.chooseObjects { action := .discardChain .., .. }) => who == p0
     | _ => false) &&
    gHkDone.pending == .none &&
    gHkDone.cantBlockUntilEot (gHkDone.object! eaOppCrId) &&
    (gHkDone.player p1).life == (gHk0.player p1).life - 2 &&
    (gHkDone.followMovedToZone? hkHandCard (· == .graveyard p0)).isSome &&
    (gHkDone.player p0).hand.size == 1
  mustHold "p13_hawkeyeParity" hawkeyeParityOk &&
  mustHold "p13.replay" (replayOk #[gHkDecl]) &&
  mustHold "p13.replay" (replayOk #[gHkPaused]) &&
  mustHold "p13.replay" (replayOk #[gHkDone])

end Part28bG2


end Phase13Regressions

end Mtg.Engine.EventTests.Shard2

-- Merged from Part28c.lean
namespace Mtg.Engine.EventTests.Shard3
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Game
open Mtg.Engine.Tests

/-
## Phase 16 — Live-Catalog Library-Exile, Hand-Put, Stack/Cast, Delayed-Trigger & Pause-Safety Regressions

Verifies Defect #19 (live *The Borg Queen* + multi-player APNAP `exileWhileRevealing`,
paused-ETB *Jhoira, Weatherlight Corsair* & *Will Riker, First in the Field*,
*Lt. Arex, Ever-Adapting*, *Starfleet Communicator*, *Chief Montgomery Scott*,
*Infinite Diversity*, *Q, Stacking the Deck*, *Mosswort Bridge* exiled land/nonland +
general `permSpec.condition?` + resolution-cast payment modifiers, and *Captain Benjamin Sisko*)
and Defect #20 (*The Wrath of Khan* Ch. I, *Dr. Leonard "Bones" McCoy* Mode 2,
*U.S.S. Farragut, Bold Explorer*, paused-exile `linkToSource`/`grantPlayPerm?`,
multi-object `execMoveLoopStep` non-SBA `ownerChoosesTopBottom`, `mayTransformOnEnter` parity,
and pause-safe `execAssimilateObjects` with ETB triggers), plus `replayOk` determinism.
-/
section Phase16Regressions

-- Block 1: Defect #19 — library-exile, paused-ETB bind outcomes, hand-put, stack/cast & payment modifiers.
namespace Part28cG1

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def g0 := emptyHand miniAfterDraw p0

private def g3 := emptyHand (emptyHand (emptyHand miniThreePlayer p0) p1) p2

private def landA : CardDef := { name := "P16 Land A", types := #[.land], subtypes := #[.forest] }

private def landB : CardDef := { name := "P16 Land B", types := #[.land], subtypes := #[.island] }

private def landC : CardDef := { name := "P16 Land C", types := #[.land], subtypes := #[.mountain] }

private def shockLand : CardDef := {
  name := "P16 Shock Land", types := #[.land], subtypes := #[.plains]
  staticAbilities := #[StaticAbility.entersTappedUnlessPayLife 2]
}

private def shockRelic3 : CardDef := {
  name := "P16 Shock Relic", manaCost := ManaCost.ofGeneric 3, types := #[.artifact]
  staticAbilities := #[StaticAbility.entersTappedUnlessPayLife 2]
}

private def crBear : CardDef := creature "P16 Green Bear" (ManaCost.ofColor .green) #[.bear] 2 2

private def crElf : CardDef := creature "P16 Elf" (ManaCost.ofColor .green) #[.elf] 2 2

private def crBorg : CardDef := {
  creature "P16 Borg Drone" (ManaCost.ofGeneric 2) #[.borg] 2 2 with
  types := #[.artifact, .creature]
}

private def crBig10 : CardDef := creature "P16 Titan" (ManaCost.ofGeneric 6) #[.giant] 10 10

private def crOgre : CardDef := creature "P16 Ogre" (ManaCost.ofColor .red) #[.ogre] 3 3

private def instMv1 : CardDef := {
  name := "P16 Gain One", manaCost := ManaCost.ofColor .white, types := #[.instant]
  spellAbility := some { effect := Effect.gainLife 1 }
}

private def sorcMv2 : CardDef := {
  name := "P16 Gain Two", manaCost := ManaCost.ofGeneric 2, types := #[.sorcery]
  spellAbility := some { effect := Effect.gainLife 2 }
}

private def sorcMv4 : CardDef := {
  name := "P16 Gain Four", manaCost := ManaCost.ofGeneric 4, types := #[.sorcery]
  spellAbility := some { effect := Effect.gainLife 4 }
}

private def greenSorc1 : CardDef := {
  name := "P16 Green Boon", manaCost := ManaCost.ofColor .green, types := #[.sorcery]
  spellAbility := some { effect := Effect.gainLife 2 }
}

-- 1. Live *The Borg Queen* (`exileWhileRevealing` + assimilate + missed cards on bottom random)
--    plus general multi-player APNAP `exileWhileRevealing`.
private def gBq0 :=
  insertObject (insertObject (insertObject
    (addPermanent g0 theBorgQueen p0 p0)
    crOgre p1 (.library p1)) instMv1 p1 (.library p1)) sorcMv2 p1 (.library p1)

private def bqId := (gBq0.permanentsOf p0).find? (·.name == theBorgQueen.name) |>.get!.id

private def gBqMid := gBq0.applyTriggeredAbility p0 theBorgQueen.triggeredAbilities[0]! (some bqId) #[.player p1]

private def gBqDone := (gBqMid.resolvePendingRandom (Rng.ofSeed 16) (Rng.ofSeed_ne_zero 16)).2

private def mpExileEff : Effect := {
  body := .player (.inspectLibrary {
    source := .revealUntil (.matching .opponent .any) (.hasType .creature) (.const 1) true
    action := .moveAll (.battlefield .controller) {} (.all #[])
    rest := .bottomRandom
    chooser := .you
  })
}

private def gMpEx0 :=
  insertObject (insertObject (insertObject (insertObject g3
    crBear p1 (.library p1)) instMv1 p1 (.library p1))
    crOgre p2 (.library p2)) sorcMv2 p2 (.library p2)

private def gMpExDone := gMpEx0.applyEffect p0 mpExileEff #[]

-- 2. Paused-ETB *Jhoira, Weatherlight Corsair* & *Will Riker, First in the Field*:
--    CR 616.1 ETB replacement pause must preserve bound `StepOutcome` for `.bindClose`.
private def gJhPause0 :=
  insertObject (insertObject (insertObject
    (addPermanent g0 jhoiraWeatherlightCorsair p0 p0)
    shockRelic3 p1 (.library p1)) instMv1 p1 (.library p1)) sorcMv2 p1 (.library p1)

private def jhPId := (gJhPause0.permanentsOf p0).find? (·.name == jhoiraWeatherlightCorsair.name) |>.get!.id

private def gJhPaused := gJhPause0.applyTriggeredAbility p0 jhoiraWeatherlightCorsair.triggeredAbilities[0]! (some jhPId) #[.player p1]

private def gJhAfterRepl := mustApply gJhPaused p0 .decline -- enter tapped

private def gJhResumed := (gJhAfterRepl.resolvePendingRandom (Rng.ofSeed 16) (Rng.ofSeed_ne_zero 16)).2

-- *Will Riker* paused on `shockLand` (plus second land `landB`): both lands enter,
-- `.bindClose` captures both, and the `.stepBegins .end (.player .you)` delayed trigger
-- ignores opponent's end step and sacrifices both at `p0`'s next end step!
private def gWrOppTurn0 :=
  insertObject (insertObject (insertObject (insertObject
    (addPermanent g0.startNextTurnAndBegin willRikerFirstInTheField p0 p0)
    landB p0 (.library p0)) instMv1 p0 (.library p0))
    shockLand p0 (.library p0)) sorcMv2 p0 (.library p0)

private def wrId := (gWrOppTurn0.permanentsOf p0).find? (·.name == willRikerFirstInTheField.name) |>.get!.id

private def gWrPaused := gWrOppTurn0.applyTriggeredAbility p0 willRikerFirstInTheField.triggeredAbilities[0]! (some wrId)

private def gWrAfterRepl := mustApply gWrPaused p0 .decline

private def gWrDone := (gWrAfterRepl.resolvePendingRandom (Rng.ofSeed 16) (Rng.ofSeed_ne_zero 16)).2

private def gWrOppEnd := gWrDone.beginStep .end

private def gWrMyTurn := gWrOppEnd.startNextTurnAndBegin

private def gWrMyEnd := gWrMyTurn.beginStep .end

private def gWrSacDone := gWrMyEnd.resolveTop

-- 3. Optional hand-put multi-count & enter modifiers:
--    *Lt. Arex, Ever-Adapting*, *Starfleet Communicator*, and *Chief Montgomery Scott*.
private def gArex0 :=
  insertObject (insertObject (insertObject (insertObject
    (addPermanent g0 ltArexEverAdapting p0 p0)
    landA p0 (.hand p0)) landB p0 (.hand p0)) landC p0 (.hand p0)) crBear p0 (.hand p0)

private def arexId := (gArex0.permanentsOf p0).find? (·.name == ltArexEverAdapting.name) |>.get!.id

private def arexHandLands := ((gArex0.player p0).hand).filter fun id => (gArex0.object! id).name.startsWith "P16 Land"

private def gArexP := gArex0.applyTriggeredAbility p0 ltArexEverAdapting.triggeredAbilities[0]! (some arexId)

private def gArexPut2 := mustApply gArexP p0 (.choosePermanents #[arexHandLands[0]!, arexHandLands[1]!])

private def gArexDecl := mustApply gArexP p0 .decline

-- *Starfleet Communicator*: 3 creatures equipped with Communicators → 2 OTHER equipped creatures →
-- draws 2, prompts `up to 2` lands from hand tapped!
private def gComm0 :=
  insertObject (insertObject (insertObject
    (addPermanent (addPermanent (addPermanent
      (addPermanent (addPermanent (addPermanent g0
        crBear p0 p0) crElf p0 p0) crOgre p0 p0)
        starfleetCommunicator p0 p0) starfleetCommunicator p0 p0) starfleetCommunicator p0 p0)
    landA p0 (.hand p0)) landB p0 (.hand p0)) landC p0 (.hand p0)

private def commHosts := #[
  (gComm0.permanentsOf p0).find? (·.name == crBear.name) |>.get!,
  (gComm0.permanentsOf p0).find? (·.name == crElf.name) |>.get!,
  (gComm0.permanentsOf p0).find? (·.name == crOgre.name) |>.get!
]

private def commEquips := (gComm0.permanentsOf p0).filter (·.name == starfleetCommunicator.name)

private def gCommEq :=
  ((gComm0.attachSourceTo commEquips[0]! commHosts[0]! (cause := some testCause)).attachSourceTo
    commEquips[1]! commHosts[1]! (cause := some testCause)).attachSourceTo
    commEquips[2]! commHosts[2]! (cause := some testCause)

private def commTrig := (gCommEq.triggeredAbilities (gCommEq.object! commHosts[0]!.id))[0]!

private def commLandIds := ((gCommEq.player p0).hand).filter fun id => (gCommEq.object! id).name.startsWith "P16 Land"

private def gCommP := gCommEq.applyTriggeredAbility p0 commTrig (some commHosts[0]!.id)

private def gCommDone := mustApply gCommP p0 (.choosePermanents #[commLandIds[0]!, commLandIds[1]!])

-- *Chief Montgomery Scott*: 2 `landA` + 1 `landB` + 1 `landC` = 3 differently named lands.
-- Creature gets 3 +1/+1 counters (0 charge); Spacecraft gets 3 charge counters (0 +1/+1).
private def gScottBase :=
  insertObject (insertObject
    (addPermanent (addPermanent (addPermanent (addPermanent
      (addPermanent g0 chiefMontgomeryScott p0 p0)
      landA p0 p0) landA p0 p0) landB p0 p0) landC p0 p0)
    crBear p0 (.hand p0)) uSSFarragutBoldExplorer p0 (.hand p0)

private def scottId := (gScottBase.permanentsOf p0).find? (·.name == chiefMontgomeryScott.name) |>.get!.id

private def scottBearHandId := ((gScottBase.player p0).hand).find? (fun id => (gScottBase.object! id).name == crBear.name) |>.get!

private def scottShipHandId := ((gScottBase.player p0).hand).find? (fun id => (gScottBase.object! id).name == uSSFarragutBoldExplorer.name) |>.get!

private def gScottP := gScottBase.applyUnifiedAbility p0 chiefMontgomeryScott.activatedAbilities[0]!.effect #[] (some scottId)

private def gScottCr := mustApply gScottP p0 (.choosePermanents #[scottBearHandId])

private def gScottShip := mustApply gScottP p0 (.choosePermanents #[scottShipHandId])

-- 4. Live *Infinite Diversity* (CR 707.12 exiled copies + multi-cast + cease on finish)
--    and *Q, Stacking the Deck* (CR 707.12 paid exiled copy + cease on decline).
private def gId0 :=
  insertObject (addPermanent (addPermanent (addPermanent g0 crBear p0 p0) crElf p0 p0) crBorg p0 p0)
    instMv1 p0 (.graveyard p0)

private def idGyCard := (gId0.player p0).graveyard.back!

private def gIdP1 := gId0.applyEffect p0 infiniteDiversity.spellEffect.get! #[.card idGyCard]

private def idCopies :=
  match gIdP1.pending with
  | .resolutionChoice _ (.castDuringResolution spec) => spec.eligible
  | _ => #[]

private def gIdCast1 := mustApply gIdP1 p0 (.cast idCopies[0]!)

private def gIdCast2 := mustApply gIdCast1 p0 (.cast idCopies[1]!)

private def gIdDecl2 := mustApply gIdCast1 p0 .decline

-- *Q, Stacking the Deck*: copy exiled nonland card, cast for mana or decline to cease copy.
private def qGrantedEff : Effect := {
  body := .bind ⟨0⟩
    (.stack (.copyStackObject .this (.const 1) false))
    (.stack (.mayCastOrPlay (.stepObjects ⟨0⟩)
      { duration := .untilEndOfTurn, landsAllowed := false, freeCast := false, castNow := true }))
}

private def gQ0 :=
  (insertObject g0 greenSorc1 p0 .exile).addMana p0 (.colored .green) 1 (cause := some testCause)

private def qExId := (gQ0.objects.filter (·.zone == .exile)).back!.id

private def gQP := gQ0.applyUnifiedAbility p0 qGrantedEff #[] (some qExId)

private def qCopyId :=
  match gQP.pending with
  | .resolutionChoice _ (.castDuringResolution spec) => spec.eligible[0]!
  | _ => ⟨0⟩

private def gQDecl := mustApply gQP p0 .decline

private def gQCast0 := mustApply gQP p0 (.cast qCopyId)

private def gQCast := mustApply gQCast0 p0 .pay

-- 5. Live *Mosswort Bridge* (face-down exiled land + nonland at power ≥ 10, land-play limits),
--    general `permSpec.condition?` (`castNow` + non-`castNow`), and resolution-cast payment modifiers.
private def gMbLandLow0 := insertObject (addPermanent g0 mosswortBridge p0 p0) landA p0 .exile none { faceDown := true }

private def mbId := (gMbLandLow0.permanentsOf p0).find? (·.name == mosswortBridge.name) |>.get!.id

private def mbExLandId := (gMbLandLow0.objects.filter (·.zone == .exile)).back!.id

private def gMbLandLow := gMbLandLow0.changeObject mbId (.pushLinkedExile mbExLandId)

private def gMbLowAct := gMbLandLow.applyUnifiedAbility p0 mosswortBridge.activatedAbilities[1]!.effect #[] (some mbId)

private def gMbLandHigh := addPermanent gMbLandLow crBig10 p0 p0

private def gMbLandP := gMbLandHigh.applyUnifiedAbility p0 mosswortBridge.activatedAbilities[1]!.effect #[] (some mbId)

private def gMbLandPlay := mustApply gMbLandP p0 (.playLand mbExLandId)

private def gMbLandChoose := mustApply gMbLandP p0 (.choosePermanents #[mbExLandId])

private def gMbSpell0 :=
  insertObject (addPermanent (addPermanent g0 mosswortBridge p0 p0) crBig10 p0 p0)
    sorcMv4 p0 .exile none { faceDown := true }

private def mbSpellBridgeId := (gMbSpell0.permanentsOf p0).find? (·.name == mosswortBridge.name) |>.get!.id

private def mbExSpellId := (gMbSpell0.objects.filter (·.zone == .exile)).back!.id

private def gMbSpellP :=
  (gMbSpell0.changeObject mbSpellBridgeId (.pushLinkedExile mbExSpellId)).applyUnifiedAbility p0
    mosswortBridge.activatedAbilities[1]!.effect #[] (some mbSpellBridgeId)

private def gMbSpellCast := mustApply gMbSpellP p0 (.cast mbExSpellId)

-- General `permSpec.condition?` (artifact controlled) for both `castNow = true` and `castNow = false`:
private def artCond : Condition := .exists (.inZones .battlefield (.all #[.hasType .artifact, .controlledBy .you]))

private def artDef : CardDef := { name := "P16 Key Artifact", types := #[.artifact] }

private def condCastNowEff : Effect := {
  body := .stack (.mayCastOrPlay (.inZones { zones := #[.exile], owner := .any } .anyObject)
    { duration := .untilEndOfTurn, freeCast := true, castNow := true, condition? := some artCond })
}

private def gCondNowNoArt := (insertObject g0 instMv1 p0 .exile).applyEffect p0 condCastNowEff #[]

private def gCondNowWithArt := (addPermanent (insertObject g0 instMv1 p0 .exile) artDef p0 p0).applyEffect p0 condCastNowEff #[]

private def condPermEff : Effect := {
  body := .moveZone (.inZones .yourHand .anyObject) .exile .exile
    { grantPlayPerm? := some { duration := .untilEndOfTurn, landsAllowed := false, condition? := some artCond } }
}

private def gCondPermNoArt := (insertObject g0 instMv1 p0 (.hand p0)).applyEffect p0 condPermEff #[]

private def gCondPermWithArt := addPermanent gCondPermNoArt artDef p0 p0

-- Resolution-cast payment modifiers: `payLifeInsteadOfMana` (pays 2 life; rejected at 1 life)
-- and `anyManaColor := true, extraGenericCost := 1` (pays `{1}{G}` with `{R}{R}`).
private def payLifeCastEff : Effect := {
  body := .stack (.mayCastOrPlay (.inZones { zones := #[.exile], owner := .any } .anyObject)
    { duration := .untilEndOfTurn, freeCast := false, payLifeInsteadOfMana := true, castNow := true })
}

private def gPlCast0 := insertObject g0 sorcMv2 p0 .exile

private def plExId := (gPlCast0.objects.filter (·.zone == .exile)).back!.id

private def gPlCastP := gPlCast0.applyEffect p0 payLifeCastEff #[]

private def gPlCastProp := mustApply gPlCastP p0 (.cast plExId)

private def gPlCastDone := mustApply gPlCastProp p0 .pay

private def anyTaxCastEff : Effect := {
  body := .stack (.mayCastOrPlay (.inZones { zones := #[.exile], owner := .any } .anyObject)
    { duration := .untilEndOfTurn, freeCast := false, anyManaColor := true, extraGenericCost := 1, castNow := true })
}

private def gAtCast0 :=
  (insertObject g0 greenSorc1 p0 .exile).addMana p0 (.colored .red) 2 (cause := some testCause)

private def atExId := (gAtCast0.objects.filter (·.zone == .exile)).back!.id

private def gAtCastP := gAtCast0.applyEffect p0 anyTaxCastEff #[]

private def gAtCastProp := mustApply gAtCastP p0 (.cast atExId)

private def gAtCastPaid := mustApply gAtCastProp p0 .pay

#guard
  let bqLib := (gBq0.player p1).library
  let bqOgreId := bqLib[bqLib.size - 3]!
  let bqLib0 := bqLib.size
  let bqAssimilated? := (gBqDone.permanentsOf p0).find? (·.name == crOgre.name)
  let bqExileEmpty := !(gBqDone.objects.any (·.zone == .exile))
  let borgQueenOk :=
    (match gBqMid.pending with
     | .resolveRandom (.orderInto ids (.library q) _) => q == p1 && ids.size == 2
     | _ => false) &&
    gBqDone.pending == .none &&
    bqAssimilated?.any (fun o =>
      o.id != bqOgreId &&
      gBqDone.controlledBy o p0 &&
      o.status.plusOnePlusOne == 1 &&
      gBqDone.isArtifact o && gBqDone.isCreature o &&
      gBqDone.hasSubtype o .borg && !gBqDone.hasSubtype o .ogre) &&
    bqExileEmpty &&
    (gBqDone.player p1).library.size == bqLib0 - 1
  let mpP1Lib0 := (gMpEx0.player p1).library.size
  let mpP2Lib0 := (gMpEx0.player p2).library.size
  let mpExileOk :=
    gMpExDone.pending == .none &&
    (gMpExDone.permanentsOf p0).any (·.name == crBear.name) &&
    (gMpExDone.permanentsOf p0).any (·.name == crOgre.name) &&
    !(gMpExDone.objects.any (·.zone == .exile)) &&
    (gMpExDone.player p1).library.size == mpP1Lib0 - 1 &&
    (gMpExDone.player p2).library.size == mpP2Lib0 - 1
  mustHold "p16_borgQueen" borgQueenOk &&
  mustHold "p16_mpExile" mpExileOk

#guard
  let jhoiraPausedOk :=
    (match gJhPaused.pending with | .chooseReplacement q _ => q == p0 | _ => false) &&
    gJhResumed.pending == .none &&
    (gJhResumed.permanentsOf p0).any (fun o => o.name == shockRelic3.name && o.status.tapped) &&
    (gJhResumed.player p0).life == (gJhPause0.player p0).life - 3
  let willRikerPausedOk :=
    (match gWrPaused.pending with | .chooseReplacement q _ => q == p0 | _ => false) &&
    gWrDone.pending == .none &&
    (gWrDone.permanentsOf p0).any (fun o => o.name == shockLand.name && o.status.tapped) &&
    (gWrDone.permanentsOf p0).any (·.name == landB.name) &&
    gWrOppEnd.stack.isEmpty && -- opponent's end step does NOT trigger "your next end step"
    (gWrOppEnd.permanentsOf p0).any (·.name == shockLand.name) &&
    gWrMyEnd.stack.size == 1 &&
    !(gWrSacDone.permanentsOf p0).any (·.name == shockLand.name) &&
    !(gWrSacDone.permanentsOf p0).any (·.name == landB.name)
  mustHold "p16_jhoiraPaused" jhoiraPausedOk &&
  mustHold "p16_willRikerPaused" willRikerPausedOk

#guard
  let ltArexOk :=
    (match gArexP.pending with
     | .resolutionChoice who (.chooseObjects spec) =>
       who == p0 && spec.policy == .range 0 3 true && spec.candidates.size ≥ 3
     | _ => false) &&
    gArexPut2.pending == .none &&
    (gArexPut2.permanentsOf p0).any (fun o => o.name == landA.name && o.status.tapped) &&
    (gArexPut2.permanentsOf p0).any (fun o => o.name == landB.name && o.status.tapped) &&
    gArexDecl.pending == .none &&
    !(gArexDecl.permanentsOf p0).any (·.name == landA.name)
  let commHandBefore := (gCommEq.player p0).hand.size
  let starfleetCommOk :=
    (gCommP.player p0).hand.size == commHandBefore + 2 &&
    (match gCommP.pending with
     | .resolutionChoice who (.chooseObjects spec) =>
       who == p0 && spec.policy == .range 0 2 true
     | _ => false) &&
    gCommDone.pending == .none &&
    (gCommDone.permanentsOf p0).any (fun o => o.name == landA.name && o.status.tapped) &&
    (gCommDone.permanentsOf p0).any (fun o => o.name == landB.name && o.status.tapped)
  mustHold "p16_ltArex" ltArexOk &&
  mustHold "p16_starfleetComm" starfleetCommOk

#guard
  let scottCrObj? := (gScottCr.permanentsOf p0).find? (·.name == crBear.name)
  let scottShipObj? := (gScottShip.permanentsOf p0).find? (·.name == uSSFarragutBoldExplorer.name)
  let montgomeryScottOk :=
    (match gScottP.pending with
     | .resolutionChoice who (.chooseObjects spec) =>
       who == p0 && spec.policy == .range 0 1 true && spec.candidates.size == 2
     | _ => false) &&
    gScottCr.pending == .none &&
    scottCrObj?.any (fun o => o.status.plusOnePlusOne == 3 && o.status.counterCount .charge == 0) &&
    gScottShip.pending == .none &&
    scottShipObj?.any (fun o => o.status.counterCount .charge == 3 && o.status.plusOnePlusOne == 0)
  mustHold "p16_montgomeryScott" montgomeryScottOk

#guard
  let infiniteDiversityOk :=
    (match gIdP1.pending with
     | .resolutionChoice who (.castDuringResolution spec) =>
       who == p0 && spec.eligible.size == 2 && spec.withoutPaying &&
         spec.cleanup == .multiExile 2 && spec.ceaseCopiesOnFinish
     | _ => false) &&
    (match gIdCast1.pending with
     | .resolutionChoice who (.castDuringResolution spec) =>
       who == p0 && spec.eligible == #[idCopies[1]!] && spec.cleanup == .multiExile 1 &&
         spec.ceaseCopiesOnFinish
     | _ => false) &&
    gIdCast2.pending == .none &&
    gIdCast2.stack.size == 2 &&
    !(gIdCast2.objects.any fun o => o.zone == .exile && o.isCopy) &&
    gIdDecl2.pending == .none &&
    gIdDecl2.stack.size == 1 &&
    !(gIdDecl2.objects.any fun o => o.zone == .exile && o.isCopy)
  mustHold "p16_infiniteDiversity" infiniteDiversityOk

#guard
  let qCopyOk :=
    (match gQP.pending with
     | .resolutionChoice who (.castDuringResolution spec) =>
       who == p0 && spec.eligible.size == 1 && !spec.withoutPaying && spec.cleanup == .ceaseCopy
     | _ => false) &&
    gQDecl.pending == .none &&
    (gQDecl.findObject? qCopyId).isNone &&
    gQCast.pending == .none &&
    gQCast.stack.size == 1 &&
    (gQCast.findObject? qCopyId).isNone
  mustHold "p16_qCopy" qCopyOk

#guard
  let gMbLandOppP :=
    (addPermanent (gMbLandLow.startNextTurnAndBegin) crBig10 p0 p0).applyUnifiedAbility p0
      mosswortBridge.activatedAbilities[1]!.effect #[] (some mbId)
  let mbOppTurnLandErr := !(gMbLandOppP.apply p0 (.playLand mbExLandId)).isOk
  let mosswortBridgeOk :=
    gMbLowAct.pending == .none &&
    (match gMbLandP.pending with
     | .resolutionChoice who (.castDuringResolution spec) =>
       who == p0 && spec.landsAllowed && spec.withoutPaying && spec.eligible == #[mbExLandId]
     | _ => false) &&
    gMbLandPlay.pending == .none &&
    (gMbLandPlay.permanentsOf p0).any (fun o => o.name == landA.name && !o.status.faceDown) &&
    gMbLandPlay.loggedLandsPlayed p0 == 1 &&
    gMbLandChoose.pending == .none &&
    (gMbLandChoose.permanentsOf p0).any (fun o => o.name == landA.name && !o.status.faceDown) &&
    mbOppTurnLandErr &&
    gMbSpellCast.pending == .none &&
    gMbSpellCast.stack.size == 1
  mustHold "p16_mosswortBridge" mosswortBridgeOk

#guard
  let condPermExObj := (gCondPermNoArt.objects.filter (·.zone == .exile)).back!
  let gPlCastLowP := (gPlCast0.loseLife p0 19 (cause := some testCause)).applyEffect p0 payLifeCastEff #[]
  let plCastLowErr := !(gPlCastLowP.apply p0 (.cast plExId)).isOk
  let condAndPayModsOk :=
    gCondNowNoArt.pending == .none &&
    (match gCondNowWithArt.pending with | .resolutionChoice _ (.castDuringResolution _) => true | _ => false) &&
    !gCondPermNoArt.mayPlayFromExile p0 condPermExObj &&
    gCondPermWithArt.mayPlayFromExile p0 (gCondPermWithArt.object! condPermExObj.id) &&
    gPlCastProp.proposedSpell.any (fun pr => pr.payLife == 2 && !pr.cost.includesManaPayment) &&
    gPlCastDone.pending == .none &&
    gPlCastDone.stack.size == 1 &&
    (gPlCastDone.player p0).life == (gPlCast0.player p0).life - 2 &&
    plCastLowErr &&
    gAtCastProp.proposedSpell.any (fun pr =>
      pr.cost.manaValue == 2 && pr.origPerm.any (fun pm => pm.anyMana && pm.extraGenericCost == 1)) &&
    gAtCastPaid.pending == .none && gAtCastPaid.stack.size == 1
  mustHold "p16_condAndPayMods" condAndPayModsOk

#guard
  let crOfficer : CardDef := creature "P16 Officer" (ManaCost.ofGeneric 1) #[.human, .officer] 2 2
  let sorcMv3 : CardDef := {
    name := "P16 Gain Three", manaCost := ManaCost.ofGeneric 3, types := #[.sorcery]
    spellAbility := some { effect := Effect.gainLife 3 }
  }
  -- 6. Live *Captain Benjamin Sisko*: exiles top 5, evaluates `.isKind .spell` on exiled cards
  --    against Officer count (2), offers only MV ≤ 2 nonlands, loops interactively for multiple casts,
  --    and leaves uncast cards in exile without lingering `playFromExile` permissions.
  let gSisko0 :=
    insertObject (insertObject (insertObject (insertObject (insertObject
      (addPermanent (addPermanent g0 captainBenjaminSisko p0 p0) crOfficer p0 p0)
      landA p0 (.library p0)) sorcMv4 p0 (.library p0))
      sorcMv2 p0 (.library p0)) instMv1 p0 (.library p0)) sorcMv3 p0 (.library p0)
  let siskoId := (gSisko0.permanentsOf p0).find? (·.name == captainBenjaminSisko.name) |>.get!.id
  let gSiskoP1 := gSisko0.applyUnifiedAbility p0 captainBenjaminSisko.activatedAbilities[0]!.effect #[] (some siskoId)
  let siskoElig :=
    match gSiskoP1.pending with
    | .resolutionChoice _ (.castDuringResolution spec) => spec.eligible
    | _ => #[]
  let gSiskoCast1 := mustApply gSiskoP1 p0 (.cast siskoElig[0]!)
  let gSiskoCast2 := mustApply gSiskoCast1 p0 (.cast siskoElig[1]!)
  let gSiskoDecl2 := mustApply gSiskoCast1 p0 .decline
  let siskoNoLingeringPerm :=
    !(gSiskoDecl2.activeEffects.any fun (_, s) => match s with | .permission _ (.playFromExile ..) _ => true | _ => false)
  let siskoOk :=
    (match gSiskoP1.pending with
     | .resolutionChoice who (.castDuringResolution spec) =>
       who == p0 && spec.eligible.size == 2 && spec.withoutPaying && spec.cleanup == .multiExile 2
     | _ => false) &&
    siskoElig.all (fun id =>
      (gSiskoP1.findObject? id).any fun o => o.name == instMv1.name || o.name == sorcMv2.name) &&
    (match gSiskoCast1.pending with
     | .resolutionChoice who (.castDuringResolution spec) =>
       who == p0 && spec.eligible == #[siskoElig[1]!] && spec.cleanup == .multiExile 1
     | _ => false) &&
    gSiskoCast2.pending == .none && gSiskoCast2.stack.size == 2 &&
    gSiskoDecl2.pending == .none && gSiskoDecl2.stack.size == 1 &&
    siskoNoLingeringPerm
  mustHold "p16_sisko" siskoOk &&
  mustHold "p16.block1.replay" (replayOk #[
    gBqMid, gBqDone, gMpExDone,
    gJhPaused, gJhResumed, gWrPaused, gWrDone, gWrSacDone,
    gArexPut2, gArexDecl, gCommDone, gScottCr, gScottShip,
    gIdCast2, gIdDecl2, gQDecl, gQCast,
    gMbLowAct, gMbLandPlay, gMbLandChoose, gMbSpellCast,
    gCondNowNoArt, gCondNowWithArt, gCondPermWithArt, gPlCastDone, gAtCastPaid,
    gSiskoCast2, gSiskoDecl2
  ])

-- Block 2: Defect #20 — generic delayed triggers & multi-object pause-safety regressions.

end Part28cG1

namespace Part28cG2

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def g0 := emptyHand miniAfterDraw p0

private def crBear : CardDef := creature "P16B Bear" (ManaCost.ofColor .green) #[.bear] 2 2

private def crOgre : CardDef := creature "P16B Ogre" (ManaCost.ofColor .red) #[.ogre] 3 3

private def leyADef : CardDef := { name := "P16B LeyA", types := #[.enchantment] }

private def leyBDef : CardDef := { name := "P16B LeyB", types := #[.enchantment] }

private def mentions (s sub : String) : Bool := (s.splitOn sub).length > 1

-- 10. Pause-safety regressions:
-- (a) Paused-exile `linkToSource` & `grantPlayPerm?` (`afterExileMove`):
private def gExPauseBase :=
  insertObject (addPermanent (addPermanent (addPermanent g0 leyADef p0 p0) leyBDef p0 p0) crBear p0 p0)
    crOgre p0 (.hand p0)

private def pLeyA := (gExPauseBase.permanentsOf p0).find? (·.name == leyADef.name) |>.get!.id

private def pLeyB := (gExPauseBase.permanentsOf p0).find? (·.name == leyBDef.name) |>.get!.id

private def exRidA : ReplacementId := { kind := .addNoncombatDamage, object := some pLeyA }

private def exRidB : ReplacementId := { kind := .multiplyDamage, object := some pLeyB }

private def gExPauseSetup :=
  (gExPauseBase.createEffect
    (.replacement {
      id := exRidA, source := some pLeyA, controller := some p0, affectedPlayer := p0,
      kind := .addNoncombatDamage none 1 }) (cause := some testCause)).createEffect
    (.replacement {
      id := exRidB, source := some pLeyB, controller := some p0, affectedPlayer := p0,
      kind := .multiplyDamage none 2 }) (cause := some testCause)

#guard
  let crBig5 : CardDef := creature "P16B Giant" (ManaCost.ofGeneric 4) #[.giant] 5 5
  -- 7. Live *The Wrath of Khan* Ch. I: deals 4 damage, fires once at beginning of combat this turn
  --    to gain control + untap + haste `.target 0`, and expires at cleanup if combat never occurs.
  let gWok0 :=
    insertObject (addPermanent g0 theWrathOfKhan p0 p0) crBig5 p1 .battlefield (some p1) { tapped := true }
  let wokId := (gWok0.permanentsOf p0).find? (·.name == theWrathOfKhan.name) |>.get!.id
  let wokTgtId := (gWok0.permanentsOf p1).find? (·.name == crBig5.name) |>.get!.id
  let gWokCh1 := gWok0.applyTriggeredAbility p0 theWrathOfKhan.triggeredAbilities[0]! (some wokId) #[.permanent wokTgtId]
  let gWokBoc := gWokCh1.beginStep .beginningOfCombat
  let gWokRes := gWokBoc.resolveTop
  let gWokBoc2 := gWokRes.beginStep .beginningOfCombat
  let gWokNextTurnBoc := (gWokCh1.startNextTurnAndBegin).beginStep .beginningOfCombat
  let wokObj := gWokRes.object! wokTgtId
  let wrathOfKhanOk :=
    (gWokCh1.object! wokTgtId).status.damage == 4 &&
    gWokBoc.stack.size == 1 &&
    gWokRes.controlledBy wokObj p0 &&
    !wokObj.status.tapped &&
    gWokRes.hasKeyword wokObj (· == Keyword.haste) &&
    gWokBoc2.stack.isEmpty && -- one-shot: second combat does not re-trigger
    gWokNextTurnBoc.stack.isEmpty -- expired at cleanup
  mustHold "p16_wrathOfKhan" wrathOfKhanOk &&
  mustHold "p16.block2.replay" (replayOk #[gWokRes]) &&
  mustHold "p16.block2.replay" (replayOk #[gWokBoc2]) &&
  mustHold "p16.block2.replay" (replayOk #[gWokNextTurnBoc])

#guard
  -- 8. Live *Dr. Leonard "Bones" McCoy* Mode 2:
  --    (a) target creature dies → returns at next end step under owner's control with +1/+1 counter
  --        (no Synthetic Destiny log);
  --    (b) exiled from graveyard before end step → inner trigger does nothing (CR 400.7);
  --    (c) never dies this turn → outer expires at cleanup and dying next turn does not trigger.
  let gMc0 := addPermanent (addPermanent g0 drLeonardBonesMcCoy p0 p0) crOgre p1 p1
  let mcObj := (gMc0.permanentsOf p0).find? (·.name == drLeonardBonesMcCoy.name) |>.get!
  let mcTgtId := (gMc0.permanentsOf p1).find? (·.name == crOgre.name) |>.get!.id
  let gMcTrigP := gMc0.putTriggeredAbilityOnStack p0 mcObj drLeonardBonesMcCoy.triggeredAbilities[0]! "enters"
  let gMcMode1 := mustApply gMcTrigP p0 (.chooseMode 1)
  let gMcTgted := mustApply gMcMode1 p0 (.target (.permanent mcTgtId))
  let gMcMode2 := gMcTgted.resolveTop
  let gMcDied := (gMcMode2.destroyPermanent (gMcMode2.object! mcTgtId) (cause := some testCause)).receivePriority p0
  let gMcOuterRes := gMcDied.resolveTop
  let gMcEnd := gMcOuterRes.beginStep .end
  let gMcRet := gMcEnd.resolveTop
  let mcRetObj? := (gMcRet.permanentsOf p1).find? (·.name == crOgre.name)
  -- (b) Exiled from graveyard before end step:
  let mcGyId := (gMcOuterRes.player p1).graveyard.back!
  let (gMcExiled, _) := gMcOuterRes.move mcGyId .exile none (cause := some testCause)
  let gMcExEnd := (gMcExiled.beginStep .end).resolveTop
  -- (c) Expires at cleanup if it never dies this turn:
  let gMcNextTurn := gMcMode2.startNextTurnAndBegin
  let gMcNextDied := (gMcNextTurn.destroyPermanent (gMcNextTurn.object! mcTgtId) (cause := some testCause)).receivePriority p0
  let mcCoyOk :=
    gMcDied.stack.size == 1 &&
    !gMcOuterRes.log.any (fun s => mentions s "Those creatures return as revealed cards") &&
    gMcEnd.stack.size == 1 &&
    mcRetObj?.any (fun o => gMcRet.controlledBy o p1 && o.status.plusOnePlusOne == 1) &&
    !(gMcExEnd.permanentsOf p1).any (·.name == crOgre.name) &&
    gMcNextDied.stack.isEmpty
  mustHold "p16_mcCoy" mcCoyOk &&
  mustHold "p16.block2.replay" (replayOk #[gMcRet]) &&
  mustHold "p16.block2.replay" (replayOk #[gMcExEnd]) &&
  mustHold "p16.block2.replay" (replayOk #[gMcNextDied])

#guard
  -- 9. Live *U.S.S. Farragut, Bold Explorer*: landfall puts creature from hand with haste,
  --    no Synthetic Destiny log, at next end step puts it on bottom of library and queues
  --    reflexive draw-1 trigger.
  let gFar0 := insertObject (addPermanent g0 uSSFarragutBoldExplorer p0 p0) crBear p0 (.hand p0)
  let farId := (gFar0.permanentsOf p0).find? (·.name == uSSFarragutBoldExplorer.name) |>.get!.id
  let farBearHandId := (gFar0.player p0).hand.back!
  let gFarP := gFar0.applyTriggeredAbility p0 uSSFarragutBoldExplorer.triggeredAbilities[0]! (some farId)
  let gFarPut := mustApply gFarP p0 (.choosePermanents #[farBearHandId])
  let farBfBear? := (gFarPut.permanentsOf p0).find? (·.name == crBear.name)
  let gFarEnd := gFarPut.beginStep .end
  let gFarEndRes := gFarEnd.resolveTop.receivePriority p0 -- puts creature on bottom & stacks reflexive draw trigger
  let gFarDrawRes := gFarEndRes.resolveTop
  let farragutOk :=
    farBfBear?.any (fun o => gFarPut.hasKeyword o (· == Keyword.haste)) &&
    !gFarPut.log.any (fun s => mentions s "Those creatures return as revealed cards") &&
    gFarEnd.stack.size == 1 &&
    !(gFarEndRes.permanentsOf p0).any (·.name == crBear.name) &&
    (gFarEndRes.player p0).library[0]?.any (fun id => (gFarEndRes.object! id).name == crBear.name) &&
    gFarEndRes.stack.size == 1 &&
    (gFarDrawRes.player p0).hand.size == (gFarPut.player p0).hand.size + 1
  let exSrcId := (gExPauseBase.permanentsOf p0).find? (·.name == crBear.name) |>.get!.id
  let exileMetaEff : Effect := {
    body := .moveZone (.inZones .yourHand .anyObject) .exile .exile
      { linkToSource := true
        grantPlayPerm? := some { duration := .untilEndOfTurn, landsAllowed := true } }
  }
  let gExPaused :=
    (gExPauseSetup.change (.pending (.chooseReplacement p0 #[exRidA, exRidB]))).applyUnifiedAbility p0
      exileMetaEff #[] (some exSrcId)
  let gExResumed := mustApply gExPaused p0 (.chooseReplacement exRidA)
  let exMovedObj? := gExResumed.objects.find? (fun o => o.zone == .exile && o.name == crOgre.name)
  let pausedExileMetaOk :=
    gExPaused.pending == .chooseReplacement p0 #[exRidA, exRidB] &&
    gExResumed.pending == .none &&
    exMovedObj?.any (fun o =>
      (gExResumed.object! exSrcId).leaveTriggerExile.contains o.id &&
      gExResumed.mayPlayFromExile p0 o)
  mustHold "p16_farragut" farragutOk &&
  mustHold "p16.block2.replay" (replayOk #[gFarPut]) &&
  mustHold "p16.block2.replay" (replayOk #[gFarEndRes]) &&
  mustHold "p16.block2.replay" (replayOk #[gFarDrawRes]) &&
  mustHold "p16_pausedExileMeta" pausedExileMetaOk &&
  mustHold "p16.block2.replay" (replayOk #[gExResumed])

#guard
  -- (b) Multi-object `execMoveLoopStep` non-SBA prompt preservation & `ownerChoosesTopBottom`
  --     on non-`.target 0` objects (`ctx.targets == #[]`):
  let gTb0 := addPermanent (addPermanent g0 crBear p1 p1) crOgre p1 p1
  let topBotMultiEff : Effect := {
    body := .moveZone (.inZones .battlefield (.all #[.hasType .creature, .controlledBy .opponent]))
      (.library .owner .top true) .put {}
  }
  let gTbP1 := gTb0.applyEffect p0 topBotMultiEff #[]
  let gTbP2 := mustApply gTbP1 p1 (.chooseMode 0) -- first creature (`crBear`) on top
  let gTbDone := mustApply gTbP2 p1 (.chooseMode 1) -- second creature (`crOgre`) on bottom
  let multiTopBotOk :=
    (match gTbP1.pending with | .resolutionChoice who (.chooseOption (.mode ..)) => who == p1 | _ => false) &&
    (match gTbP2.pending with | .resolutionChoice who (.chooseOption (.mode ..)) => who == p1 | _ => false) &&
    gTbDone.pending == .none &&
    (gTbDone.permanentsOf p1).isEmpty &&
    (gTbDone.player p1).library.back?.any (fun id => (gTbDone.object! id).name == crBear.name) &&
    (gTbDone.player p1).library[0]?.any (fun id => (gTbDone.object! id).name == crOgre.name)
  mustHold "p16_multiTopBot" multiTopBotOk &&
  mustHold "p16.block2.replay" (replayOk #[gTbDone])

#guard
  let dfcBack : CardDef := creature "P16B Back Wolf" ManaCost.empty #[.wolf] 4 4
  let dfcPlain : CardDef := {
    creature "P16B Front Human" (ManaCost.ofGeneric 2) #[.human] 2 2 with
    otherFace := some dfcBack
  }
  let dfcShock : CardDef := {
    dfcPlain with
    name := "P16B Shock Dfc"
    staticAbilities := #[StaticAbility.entersTappedUnlessPayLife 2]
  }
  -- (c) `mayTransformOnEnter` parity across unpaused and CR 616.1 paused entry (`afterMayTransform`):
  let mayTxEff : Effect := {
    body := .moveZone (.inZones .yourHand .anyObject) (.battlefield .controller) .put
      { mayTransformOnEnter := true }
  }
  let gTxUnp0 := insertObject g0 dfcPlain p0 (.hand p0)
  let gTxUnpP := gTxUnp0.applyEffect p0 mayTxEff #[]
  let gTxUnpAcc := mustApply gTxUnpP p0 .accept
  let gTxUnpDecl := mustApply gTxUnpP p0 .decline
  let gTxPau0 := insertObject g0 dfcShock p0 (.hand p0)
  let gTxPauRepl := gTxPau0.applyEffect p0 mayTxEff #[]
  let gTxPauP := mustApply gTxPauRepl p0 .decline -- enter tapped via CR 616.1 replacement
  let gTxPauAcc := mustApply gTxPauP p0 .accept
  let mayTransformParityOk :=
    (match gTxUnpP.pending with | .resolutionChoice who (.chooseBool ..) => who == p0 | _ => false) &&
    gTxUnpAcc.pending == .none &&
    (gTxUnpAcc.permanentsOf p0).any (fun o => o.status.transformed && o.name == dfcBack.name) &&
    gTxUnpDecl.pending == .none &&
    (gTxUnpDecl.permanentsOf p0).any (fun o => !o.status.transformed && o.name == dfcPlain.name) &&
    (match gTxPauRepl.pending with | .chooseReplacement q _ => q == p0 | _ => false) &&
    (match gTxPauP.pending with | .resolutionChoice who (.chooseBool ..) => who == p0 | _ => false) &&
    gTxPauAcc.pending == .none &&
    (gTxPauAcc.permanentsOf p0).any (fun o => o.status.transformed && o.status.tapped && o.name == dfcBack.name)
  mustHold "p16_mayTransformParity" mayTransformParityOk &&
  mustHold "p16.block2.replay" (replayOk #[gTxUnpAcc]) &&
  mustHold "p16.block2.replay" (replayOk #[gTxUnpDecl]) &&
  mustHold "p16.block2.replay" (replayOk #[gTxPauAcc])

#guard
  let crEtbLife : CardDef := {
    creature "P16B Medic" (ManaCost.ofGeneric 2) #[.cleric] 2 2 with
    triggeredAbilities := #[TriggeredAbility.mkTrigger .thisEnters (Effect.gainLife 3)]
  }
  -- (d) Pause-safe `execAssimilateObjects` with ETB triggers for non-battlefield cards:
  let assimEff : Effect := {
    body := .permanent (.assimilate (.inZones (.graveyardOf .opponents) (.hasType .creature)) none false)
  }
  let gAss0 := insertObject (insertObject gExPauseSetup crEtbLife p1 (.graveyard p1)) crOgre p1 (.graveyard p1)
  let gAssUnp := (gAss0.applyEffect p0 assimEff #[]).receivePriority p0
  let gAssUnpRes := gAssUnp.resolveTop
  let gAssPau :=
    (gAss0.change (.pending (.chooseReplacement p0 #[exRidA, exRidB]))).applyEffect p0 assimEff #[]
  let gAssPauDone := (mustApply gAssPau p0 (.chooseReplacement exRidA)).receivePriority p0
  let gAssPauRes := gAssPauDone.resolveTop
  let assimilatePauseEtbOk :=
    gAssUnp.pending == .none &&
    (gAssUnp.permanentsOf p0).any (fun o => o.name == crEtbLife.name && o.status.plusOnePlusOne == 1 && gAssUnp.hasSubtype o .borg) &&
    (gAssUnp.permanentsOf p0).any (fun o => o.name == crOgre.name && o.status.plusOnePlusOne == 1 && gAssUnp.hasSubtype o .borg) &&
    gAssUnp.stack.size == 1 &&
    (gAssUnpRes.player p0).life == (gAss0.player p0).life + 3 &&
    gAssPau.pending == .chooseReplacement p0 #[exRidA, exRidB] &&
    gAssPauDone.pending == .none &&
    (gAssPauDone.permanentsOf p0).any (fun o => o.name == crEtbLife.name && o.status.plusOnePlusOne == 1 && gAssPauDone.hasSubtype o .borg) &&
    (gAssPauDone.permanentsOf p0).any (fun o => o.name == crOgre.name && o.status.plusOnePlusOne == 1 && gAssPauDone.hasSubtype o .borg) &&
    gAssPauDone.stack.size == 1 &&
    (gAssPauRes.player p0).life == (gAss0.player p0).life + 3
  mustHold "p16_assimilatePauseEtb" assimilatePauseEtbOk &&
  mustHold "p16.block2.replay" (replayOk #[gAssUnpRes]) &&
  mustHold "p16.block2.replay" (replayOk #[gAssPauRes])

end Part28cG2


end Phase16Regressions

end Mtg.Engine.EventTests.Shard3

-- Merged from Part28d.lean
namespace Mtg.Engine.EventTests.Shard4
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Game
open Mtg.Engine.Tests

/- ### Phase 20: Static-Rule `.continuous` Scope Loss, Multiplayer `cantBeBlockedByPlayer`, Indefinite-Clone ETB, `.entersTappedAndAttacking`, & Multi-Slot Target Bucketing Regressions -/
section Phase20Regressions

-- Block 1: Koloth, Aura untap self-locking, multiplayer The Black Gate, and indefinite clone ETBs
namespace Part28dG1

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def g0__s3 := (emptyHand (emptyHand miniAfterDraw p0) p1).beginStep .precombatMain

private def g0 := g0__s3.change (.priority p0)

private def g3 := g0.change (.addPlayer { id := p2, name := "P20 Third" })

private def bear22 : CardDef := creature "P20 Bear" ManaCost.empty #[.bear] 2 2

-- 4. Live indefinite clone ETB cards:
--    (a) `Catalog.dominionSaboteur`: copies legendary permanent with counters -> non-legendary, keeps counters.
private def leg44Def : CardDef := {
  creature "P20 Legend" ManaCost.empty #[.warrior] 4 4 with supertypes := #[.legendary]
}

#guard
  let tribbleSub : CardSubtype := CardSubtype.ofOracleD "Tribble"
  let tribbleDef : CardDef := creature "P20 Tribble" ManaCost.empty #[tribbleSub] 1 1
  -- 1. Live `Catalog.kolothTribbleHunter`:
  --    Tribbles get +1/+0 and are goaded by Koloth's controller; Koloth and non-Tribbles are NOT goaded;
  --    in 3-player combat on p1's turn, p1's Tribble must attack p2 (not stay home, not attack p0).
  let gKol0 :=
    addPermanent (addPermanent (addPermanent (addPermanent g3 Catalog.kolothTribbleHunter p0 p0)
      tribbleDef p0 p0) tribbleDef p1 p1) bear22 p1 p1
  let kolId := (gKol0.permanentsOf p0).find? (·.name == Catalog.kolothTribbleHunter.name) |>.get!.id
  let p0TribId := (gKol0.permanentsOf p0).find? (·.name == "P20 Tribble") |>.get!.id
  let p1TribId := (gKol0.permanentsOf p1).find? (·.name == "P20 Tribble") |>.get!.id
  let p1BearId := (gKol0.permanentsOf p1).find? (·.name == "P20 Bear") |>.get!.id
  -- Make it p1's declare-attackers step (addPermanent already sets summoningSick := false).
  let gKolAtk0 := (readyControlledForTurn gKol0 p1).beginStep .declareAttackers
  let kolNoAtkErr :=
    match gKolAtk0.apply p1 (.declareAttackers #[]) with
    | .error _ => true
    | .ok _ => false
  let kolAtkGoaderErr :=
    match gKolAtk0.apply p1 (.declareAttackers #[p1TribId] (some p0)) with
    | .error _ => true
    | .ok _ => false
  let gKolAtkP2 := mustApply gKolAtk0 p1 (.declareAttackers #[p1TribId] (some p2))
  let kolothOk :=
    gKol0.power (gKol0.object! p0TribId) == 2 &&
    gKol0.toughness (gKol0.object! p0TribId) == 1 &&
    gKol0.power (gKol0.object! p1TribId) == 2 &&
    gKol0.toughness (gKol0.object! p1TribId) == 1 &&
    gKol0.power (gKol0.object! kolId) == 3 &&
    gKol0.effectiveGoadersOf (gKol0.object! kolId) == #[] &&
    gKol0.effectiveGoadersOf (gKol0.object! p1BearId) == #[] &&
    gKol0.effectiveGoadersOf (gKol0.object! p1TribId) == #[p0] &&
    kolNoAtkErr && kolAtkGoaderErr &&
    (gKolAtkP2.object! p1TribId).status.attackingTarget == some (.player p2)
  mustHold "p20_koloth" kolothOk &&
  mustHold "p20.block1.replay" (replayOk #[gKolAtkP2])

#guard
  -- 2. Aura untap self-locking (`Catalog.frozenInIce`, `Catalog.enchantedRiverSGrasp`, `Catalog.infiniteCoursework`):
  --    Enchanted creature is locked / skips untap step; the tapped Aura itself is NOT self-locked and untaps!
  let bearA : CardDef := creature "P20 BearA" ManaCost.empty #[.bear] 2 2
  let bearB : CardDef := creature "P20 BearB" ManaCost.empty #[.bear] 2 2
  let bearC : CardDef := creature "P20 BearC" ManaCost.empty #[.bear] 2 2
  let gAura0 :=
    addPermanent (addPermanent (addPermanent g0 bearA p0 p0) bearB p0 p0) bearC p0 p0
  let bearAId := (gAura0.permanentsOf p0).find? (·.name == "P20 BearA") |>.get!.id
  let bearBId := (gAura0.permanentsOf p0).find? (·.name == "P20 BearB") |>.get!.id
  let bearCId := (gAura0.permanentsOf p0).find? (·.name == "P20 BearC") |>.get!.id
  let gAura1 :=
    addPermanent (addPermanent (addPermanent gAura0 Catalog.frozenInIce p0 p0)
      Catalog.enchantedRiverSGrasp p0 p0) Catalog.infiniteCoursework p0 p0
  let frozenId := (gAura1.permanentsOf p0).find? (·.name == Catalog.frozenInIce.name) |>.get!.id
  let graspId := (gAura1.permanentsOf p0).find? (·.name == Catalog.enchantedRiverSGrasp.name) |>.get!.id
  let courseId := (gAura1.permanentsOf p0).find? (·.name == Catalog.infiniteCoursework.name) |>.get!.id
  let gAuraAtt :=
    ((gAura1.attachSourceTo (gAura1.object! frozenId) (gAura1.object! bearAId) (cause := some testCause)).attachSourceTo
      (gAura1.object! graspId) (gAura1.object! bearBId) (cause := some testCause)).attachSourceTo
      (gAura1.object! courseId) (gAura1.object! bearCId) (cause := some testCause)
  let gAura2 :=
    (((((gAuraAtt.becomeTapped (gAuraAtt.object! bearAId) (cause := some testCause)).becomeTapped
      (gAuraAtt.object! bearBId) (cause := some testCause)).becomeTapped
      (gAuraAtt.object! bearCId) (cause := some testCause)).becomeTapped
      (gAuraAtt.object! frozenId) (cause := some testCause)).becomeTapped
      (gAuraAtt.object! graspId) (cause := some testCause)).becomeTapped
      (gAuraAtt.object! courseId) (cause := some testCause)
  let gTryUntapBearA := gAura2.untapPermanent (gAura2.object! bearAId) (cause := some testCause)
  let gTryUntapFrozen := gAura2.untapPermanent (gAura2.object! frozenId) (cause := some testCause)
  let gUntapStep :=
    gAura2.untapStepPermanents #[bearAId, bearBId, bearCId, frozenId, graspId, courseId]
  let auraUntapOk :=
    gAura2.hostCantBecomeUntapped (gAura2.object! bearAId) &&
    !gAura2.hostCantBecomeUntapped (gAura2.object! frozenId) &&
    (gTryUntapBearA.object! bearAId).status.tapped &&
    !(gTryUntapFrozen.object! frozenId).status.tapped &&
    gAura2.hostSkipsUntapStep (gAura2.object! bearBId) &&
    !gAura2.hostSkipsUntapStep (gAura2.object! graspId) &&
    gAura2.hostSkipsUntapStep (gAura2.object! bearCId) &&
    !gAura2.hostSkipsUntapStep (gAura2.object! courseId) &&
    (gUntapStep.object! bearAId).status.tapped &&
    (gUntapStep.object! bearBId).status.tapped &&
    (gUntapStep.object! bearCId).status.tapped &&
    !(gUntapStep.object! frozenId).status.tapped &&
    !(gUntapStep.object! graspId).status.tapped &&
    !(gUntapStep.object! courseId).status.tapped
  mustHold "p20_auraUntap" auraUntapOk &&
  mustHold "p20.block1.replay" (replayOk #[gTryUntapBearA]) &&
  mustHold "p20.block1.replay" (replayOk #[gTryUntapFrozen]) &&
  mustHold "p20.block1.replay" (replayOk #[gUntapStep])

#guard
  -- 3. Multiplayer `Catalog.theBlackGate`:
  --    Two activations choosing tied players p1 and p2 keep BOTH restricted defenders on `cantBeBlockedByPlayer`,
  --    blocking creatures of both p1 and p2 in `canBlock`.
  let gBg0 :=
    ((addPermanent (addPermanent (addPermanent (addPermanent g3 Catalog.theBlackGate p0 p0)
      bear22 p0 p0) bear22 p1 p1) bear22 p2 p2).gainLife p1 5 (cause := some testCause)).gainLife p2 5 (cause := some testCause)
  let bgId := (gBg0.permanentsOf p0).find? (·.name == Catalog.theBlackGate.name) |>.get!.id
  let bgAtkId := (gBg0.permanentsOf p0).find? (·.name == "P20 Bear") |>.get!.id
  let bgP1BlkId := (gBg0.permanentsOf p1).find? (·.name == "P20 Bear") |>.get!.id
  let bgP2BlkId := (gBg0.permanentsOf p2).find? (·.name == "P20 Bear") |>.get!.id
  let bgAb := Catalog.theBlackGate.activatedAbilities[1]!
  let gBgPrompt1 := gBg0.applyAbilityEffect p0 bgAb.effect #[.permanent bgAtkId] (sourceId := some bgId)
  let gBgAfterP1 :=
    match gBgPrompt1.pending with
    | .resolutionChoice q (.chooseOption (.player players _ _)) =>
      match players.findIdx? (· == p1) with
      | some idx => mustApply gBgPrompt1 q (.chooseMode idx)
      | none => gBgPrompt1
    | _ => gBgPrompt1
  let gBgPrompt2 := gBgAfterP1.applyAbilityEffect p0 bgAb.effect #[.permanent bgAtkId] (sourceId := some bgId)
  let gBgBoth :=
    match gBgPrompt2.pending with
    | .resolutionChoice q (.chooseOption (.player players _ _)) =>
      match players.findIdx? (· == p2) with
      | some idx => mustApply gBgPrompt2 q (.chooseMode idx)
      | none => gBgPrompt2
    | _ => gBgPrompt2
  let bgRestricted := gBgBoth.cantBeBlockedByPlayer (gBgBoth.object! bgAtkId)
  let gBgAtkP1 := mustApply (gBgBoth.beginStep .declareAttackers) p0 (.declareAttackers #[bgAtkId] (some p1))
  let gBgAtkP2 := mustApply (gBgBoth.beginStep .declareAttackers) p0 (.declareAttackers #[bgAtkId] (some p2))
  let blackGateMultiOk :=
    bgRestricted.size == 2 &&
    bgRestricted.contains p1 &&
    bgRestricted.contains p2 &&
    !gBgAtkP1.canBlock (gBgAtkP1.object! bgP1BlkId) (gBgAtkP1.object! bgAtkId) &&
    !gBgAtkP2.canBlock (gBgAtkP2.object! bgP2BlkId) (gBgAtkP2.object! bgAtkId)
  let gSab0__s53 :=
    insertObject (addPermanent g0 leg44Def p0 p0) Catalog.dominionSaboteur p0 (.hand p0)
  let legId := (gSab0__s53.permanentsOf p0).find? (·.name == "P20 Legend") |>.get!.id
  let sabHandId := (gSab0__s53.player p0).hand.back!
  let gSab0 :=
    (gSab0__s53.putCountersCore legId .plusOnePlusOne 2 (cause := some testCause)).putCountersCore
      legId .charge 1 (cause := some testCause)
  let (gSabPrompt, _) := gSab0.move sabHandId .battlefield (some p0) (cause := some testCause)
  let gSabDone := (mustApply gSabPrompt p0 (.choosePermanents #[legId])).receivePriority p0
  let sabCopy? := (gSabDone.permanentsOf p0).find? (fun o => o.id != legId && gSabDone.name o == "P20 Legend")
  let dominionSaboteurOk :=
    (match gSabPrompt.pending with | .chooseReplacement q _ => q == p0 | _ => false) &&
    gSabDone.pending == .none &&
    (gSabDone.findObject? legId).any (·.isOnBattlefield) &&
    sabCopy?.any (fun c =>
      !gSabDone.hasSupertype c .legendary &&
      c.status.counterCount .plusOnePlusOne == 2 &&
      c.status.counterCount .charge == 1 &&
      gSabDone.power c == 6 && gSabDone.toughness c == 6)
  mustHold "p20_blackGateMulti" blackGateMultiOk &&
  mustHold "p20.block1.replay" (replayOk #[gBgAtkP1]) &&
  mustHold "p20.block1.replay" (replayOk #[gBgAtkP2]) &&
  mustHold "p20_dominionSaboteur" dominionSaboteurOk &&
  mustHold "p20.block1.replay" (replayOk #[gSabDone])

#guard
  let spySub : CardSubtype := CardSubtype.ofOracleD "Spy"
  --    (b) `Catalog.colossalCloneMaster`: copies legendary creature -> non-legendary + land-variety P/T CDA!
  let plainsDef : CardDef := { name := "P20 Plains", types := #[.land], subtypes := #[.plains] }
  let islandDef : CardDef := { name := "P20 Island", types := #[.land], subtypes := #[.island] }
  let swampDef : CardDef := { name := "P20 Swamp", types := #[.land], subtypes := #[.swamp] }
  let gCcm0 :=
    insertObject
      (addPermanent (addPermanent (addPermanent (addPermanent g0 leg44Def p0 p0)
        plainsDef p0 p0) plainsDef p0 p0) islandDef p0 p0)
      Catalog.colossalCloneMaster p0 (.hand p0)
  let ccmLegId := (gCcm0.permanentsOf p0).find? (·.name == "P20 Legend") |>.get!.id
  let ccmHandId := (gCcm0.player p0).hand.back!
  let (gCcmPrompt, _) := gCcm0.move ccmHandId .battlefield (some p0) (cause := some testCause)
  let gCcmDone := (mustApply gCcmPrompt p0 (.choosePermanents #[ccmLegId])).receivePriority p0
  let ccmCopy? := (gCcmDone.permanentsOf p0).find? (fun o => o.id != ccmLegId && gCcmDone.name o == "P20 Legend")
  let gCcm3Lands := addPermanent gCcmDone swampDef p0 p0
  let colossalCloneOk :=
    gCcmDone.pending == .none &&
    (gCcmDone.findObject? ccmLegId).any (·.isOnBattlefield) &&
    ccmCopy?.any (fun c =>
      !gCcmDone.hasSupertype c .legendary &&
      gCcmDone.power c == 2 && gCcmDone.toughness c == 2 &&
      gCcm3Lands.power (gCcm3Lands.object! c.id) == 3 &&
      gCcm3Lands.toughness (gCcm3Lands.object! c.id) == 3)
  --    (c) `Catalog.voqTorchbearer`: offers creature cards in ANY graveyard (not battlefield), adds Klingon Spy + menace.
  let gyBeastDef : CardDef := creature "P20 GyBeast" ManaCost.empty #[.beast] 5 5
  let gVoq0 :=
    insertObject
      (insertObject (addPermanent g0 bear22 p0 p0) gyBeastDef p1 (.graveyard p1))
      Catalog.voqTorchbearer p0 (.hand p0)
  let voqBfBearId := (gVoq0.permanentsOf p0).find? (·.name == "P20 Bear") |>.get!.id
  let voqGyBeastId := (gVoq0.player p1).graveyard.back!
  let voqHandId := (gVoq0.player p0).hand.back!
  let (gVoqPrompt, _) := gVoq0.move voqHandId .battlefield (some p0) (cause := some testCause)
  let voqChoices : Array ReplacementId :=
    match gVoqPrompt.pending with
    | .chooseReplacement _ cs => cs
    | _ => #[]
  let gVoqDone := mustApply gVoqPrompt p0 (.choosePermanents #[voqGyBeastId])
  let voqCopy? := (gVoqDone.permanentsOf p0).find? (fun o => gVoqDone.name o == "P20 GyBeast")
  let voqOk :=
    voqChoices.any (fun r => r.kind == ReplacementEffectKind.entersAsCopy && r.grantor == some voqGyBeastId) &&
    !voqChoices.any (fun r => r.grantor == some voqBfBearId) &&
    gVoqDone.pending == Pending.none &&
    voqCopy?.any (fun c =>
      gVoqDone.power c == 5 && gVoqDone.toughness c == 5 &&
      gVoqDone.hasSubtype c .beast &&
      gVoqDone.hasSubtype c .klingon &&
      gVoqDone.hasSubtype c spySub &&
      gVoqDone.hasMenace c)
  mustHold "p20_colossalClone" colossalCloneOk &&
  mustHold "p20.block1.replay" (replayOk #[gCcm3Lands]) &&
  mustHold "p20_voq" voqOk &&
  mustHold "p20.block1.replay" (replayOk #[gVoqDone])

#guard
  let trillSub : CardSubtype := CardSubtype.ofOracleD "Trill"
  --    (d) `Catalog.ezriDaxNewlyJoined`: offers ONLY creature cards in YOUR graveyard put there from battlefield this turn;
  --        renames to "Ezri Dax, Newly Joined", adds legendary + Trill in addition to other types.
  let myDiedDef : CardDef := creature "P20 MyDied" ManaCost.empty #[.scout] 3 4
  let myMilledDef : CardDef := creature "P20 MyMilled" ManaCost.empty #[.elf] 2 2
  let oppDiedDef : CardDef := creature "P20 OppDied" ManaCost.empty #[.orc] 4 4
  let gEz0 :=
    insertObject
      (addPermanent (addPermanent (addPermanent g0 bear22 p0 p0) myDiedDef p0 p0) oppDiedDef p1 p1)
      myMilledDef p0 (.graveyard p0)
  let ezBfBearId := (gEz0.permanentsOf p0).find? (·.name == "P20 Bear") |>.get!.id
  let ezMyMilledId := (gEz0.player p0).graveyard.back!
  let ezMyBfId := (gEz0.permanentsOf p0).find? (·.name == "P20 MyDied") |>.get!.id
  let ezOppBfId := (gEz0.permanentsOf p1).find? (·.name == "P20 OppDied") |>.get!.id
  let (gEz1, ezMyDiedId) := gEz0.move ezMyBfId (.graveyard p0) none (cause := some testCause)
  let (gEz2, ezOppDiedId) := gEz1.move ezOppBfId (.graveyard p1) none (cause := some testCause)
  let gEz3 := insertObject gEz2 Catalog.ezriDaxNewlyJoined p0 (.hand p0)
  let ezHandId := (gEz3.player p0).hand.back!
  let (gEzPrompt, _) := gEz3.move ezHandId .battlefield (some p0) (cause := some testCause)
  let ezChoices : Array ReplacementId :=
    match gEzPrompt.pending with
    | .chooseReplacement _ cs => cs
    | _ => #[]
  let gEzDone := mustApply gEzPrompt p0 (.choosePermanents #[ezMyDiedId])
  let ezCopy? := (gEzDone.permanentsOf p0).find? (fun o => gEzDone.name o == "Ezri Dax, Newly Joined")
  let ezriOk :=
    ezChoices.any (fun r => r.kind == ReplacementEffectKind.entersAsCopy && r.grantor == some ezMyDiedId) &&
    !ezChoices.any (fun r => r.grantor == some ezBfBearId) &&
    !ezChoices.any (fun r => r.grantor == some ezMyMilledId) &&
    !ezChoices.any (fun r => r.grantor == some ezOppDiedId) &&
    gEzDone.pending == Pending.none &&
    ezCopy?.any (fun c =>
      gEzDone.power c == 3 && gEzDone.toughness c == 4 &&
      gEzDone.hasSupertype c .legendary &&
      gEzDone.hasSubtype c trillSub &&
      gEzDone.hasSubtype c .scout)
  mustHold "p20_ezri" ezriOk &&
  mustHold "p20.block1.replay" (replayOk #[gEzDone])

end Part28dG1

-- Block 2: Kira Nerys ETB attacking, Common Goal, Thorin Mountain-king, Quarrel `sequenceAllTargetsIllegal` & cross-slot `legalTargetsForSpec`
namespace Part28dG2

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def g0__s3 := (emptyHand (emptyHand miniAfterDraw p0) p1).beginStep .precombatMain

private def g0 := g0__s3.change (.priority p0)

private def g3 := g0.change (.addPlayer { id := p2, name := "P20 Third" })

private def bear22 : CardDef := creature "P20 Bear" ManaCost.empty #[.bear] 2 2

#guard
  let atkDef : CardDef := creature "P20 Attacker" ManaCost.empty #[.soldier] 2 2
  let enterCreaDef : CardDef := creature "P20 FlashScout" ManaCost.empty #[.scout] 2 2
  -- 5. Live `Catalog.kiraNerysFirebrand`:
  --    (a) 2-player token ETB & creature move ETB during combat while controlling an attacker ->
  --        enters tapped and attacking p1 AND emits `CombatEvent.becameAttacking`.
  let gKira2_0 :=
    insertObject
      (addPermanent (addPermanent g0 Catalog.kiraNerysFirebrand p0 p0) atkDef p0 p0)
      enterCreaDef p0 (.hand p0)
  let k2AtkId := (gKira2_0.permanentsOf p0).find? (·.name == "P20 Attacker") |>.get!.id
  let k2HandId := (gKira2_0.player p0).hand.back!
  let gKira2Comb :=
    mustApply (gKira2_0.beginStep .declareAttackers) p0 (.declareAttackers #[k2AtkId] (some p1))
  let preTok2Ev := gKira2Comb.events.size
  let (gKira2Tok, tok2) := gKira2Comb.createOneToken p0 bear22 (cause := some testCause)
  let tok2BecameAtk :=
    (gKira2Tok.events.extract preTok2Ev gKira2Tok.events.size).any fun e =>
      match e.change with
      | .rules (.combat (.becameAttacking snap (.player q))) => snap.id == tok2.id && q == p1
      | _ => false
  let preMove2Ev := gKira2Comb.events.size
  let (gKira2Move, moved2Id) := gKira2Comb.move k2HandId .battlefield (some p0) (cause := some testCause)
  let move2BecameAtk :=
    (gKira2Move.events.extract preMove2Ev gKira2Move.events.size).any fun e =>
      match e.change with
      | .rules (.combat (.becameAttacking snap (.player q))) => snap.id == moved2Id && q == p1
      | _ => false
  --    (b) 3-player multiplayer choice: pauses on `Pending.chooseReplacement` offering p1 and p2;
  --        choosing p2 enters tapped and attacking p2 and emits `CombatEvent.becameAttacking` targeting p2!
  let gKira3_0 :=
    insertObject
      (addPermanent (addPermanent g3 Catalog.kiraNerysFirebrand p0 p0) atkDef p0 p0)
      enterCreaDef p0 (.hand p0)
  let k3AtkId := (gKira3_0.permanentsOf p0).find? (·.name == "P20 Attacker") |>.get!.id
  let k3HandId := (gKira3_0.player p0).hand.back!
  let gKira3Comb :=
    mustApply (gKira3_0.beginStep .declareAttackers) p0 (.declareAttackers #[k3AtkId] (some p1))
  let (gKira3TokPrompt, _) := gKira3Comb.createOneToken p0 bear22 (cause := some testCause)
  let k3TokChoices : Array ReplacementId :=
    match gKira3TokPrompt.pending with | .chooseReplacement _ cs => cs | _ => #[]
  let k3TokPickP2? := k3TokChoices.find? fun c => c.kind == .entersTappedAndAttacking (some (.player p2))
  let preTok3Ev := gKira3TokPrompt.events.size
  let gKira3TokDone := mustApply gKira3TokPrompt p0 (.chooseReplacement k3TokPickP2?.get!)
  let k3TokObj? := (gKira3TokDone.permanentsOf p0).find? (fun o => o.printed.isToken && o.name == "P20 Bear")
  let tok3BecameAtk :=
    (gKira3TokDone.events.extract preTok3Ev gKira3TokDone.events.size).any fun e =>
      match e.change with
      | .rules (.combat (.becameAttacking snap (.player q))) =>
        k3TokObj?.any (·.id == snap.id) && q == p2
      | _ => false
  let (gKira3MovePrompt, _) := gKira3Comb.move k3HandId .battlefield (some p0) (cause := some testCause)
  let k3MoveChoices : Array ReplacementId :=
    match gKira3MovePrompt.pending with | .chooseReplacement _ cs => cs | _ => #[]
  let k3MovePickP2? := k3MoveChoices.find? fun c => c.kind == .entersTappedAndAttacking (some (.player p2))
  let preMove3Ev := gKira3MovePrompt.events.size
  let gKira3MoveDone := mustApply gKira3MovePrompt p0 (.chooseReplacement k3MovePickP2?.get!)
  let k3MoveObj? := (gKira3MoveDone.permanentsOf p0).find? (fun o => o.name == "P20 FlashScout")
  let move3BecameAtk :=
    (gKira3MoveDone.events.extract preMove3Ev gKira3MoveDone.events.size).any fun e =>
      match e.change with
      | .rules (.combat (.becameAttacking snap (.player q))) =>
        k3MoveObj?.any (·.id == snap.id) && q == p2
      | _ => false
  let kiraOk :=
    (gKira2Tok.object! tok2.id).status.tapped &&
    (gKira2Tok.object! tok2.id).status.attackingTarget == some (.player p1) &&
    tok2BecameAtk &&
    (gKira2Move.object! moved2Id).status.tapped &&
    (gKira2Move.object! moved2Id).status.attackingTarget == some (.player p1) &&
    move2BecameAtk &&
    k3TokChoices.any (·.kind == .entersTappedAndAttacking (some (.player p1))) &&
    k3TokPickP2?.isSome &&
    gKira3TokDone.pending == .none &&
    k3TokObj?.any (fun o => o.status.tapped && o.status.attackingTarget == some (.player p2)) &&
    tok3BecameAtk &&
    k3MoveChoices.any (·.kind == .entersTappedAndAttacking (some (.player p1))) &&
    k3MovePickP2?.isSome &&
    gKira3MoveDone.pending == .none &&
    k3MoveObj?.any (fun o => o.status.tapped && o.status.attackingTarget == some (.player p2)) &&
    move3BecameAtk
  mustHold "p20_kiraNerys" kiraOk &&
  mustHold "p20.block2.replay" (replayOk #[gKira2Tok]) &&
  mustHold "p20.block2.replay" (replayOk #[gKira2Move]) &&
  mustHold "p20.block2.replay" (replayOk #[gKira3TokDone]) &&
  mustHold "p20.block2.replay" (replayOk #[gKira3MoveDone])

#guard
  -- 6. Live `Catalog.commonGoal`:
  --    (a) Partial variable-count live cast choosing 1 friendly creature + `.decline` (skipping flat pos 1) + 1 opponent creature -> 3 damage!
  --    (b) Full live cast choosing 2 friendly creatures + 1 opponent creature -> 7 damage!
  let c3Def : CardDef := creature "P20 Friendly3" ManaCost.empty #[.bear] 3 3
  let c4Def : CardDef := creature "P20 Friendly4" ManaCost.empty #[.bear] 4 4
  let oppBigDef : CardDef := creature "P20 OppTen" ManaCost.empty #[.giant] 10 10
  let gCg0 :=
    (insertObject (addPermanent (addPermanent (addPermanent g0 c3Def p0 p0) c4Def p0 p0) oppBigDef p1 p1)
      Catalog.commonGoal p0 (.hand p0)).record
      (GameEvent.manaAdded g0.turnNumber p0 #[{ mana := .colored .green }, { mana := .colorless }])
  let cg3Id := (gCg0.permanentsOf p0).find? (·.name == "P20 Friendly3") |>.get!.id
  let cg4Id := (gCg0.permanentsOf p0).find? (·.name == "P20 Friendly4") |>.get!.id
  let cgOppId := (gCg0.permanentsOf p1).find? (·.name == "P20 OppTen") |>.get!.id
  let cgCardId := (gCg0.player p0).hand.back!
  let gCgOneCast :=
    mustApply (mustApply (mustApply (mustApply gCg0 p0 (.cast cgCardId))
      p0 (.target (.permanent cg3Id))) p0 (.target (.permanent cgOppId))) p0 .pay
  let gCgOneDone := mustApply (mustApply gCgOneCast p0 .pass) p1 .pass
  let gCgTwoCast :=
    mustApply (mustApply (mustApply (mustApply gCg0 p0 (.cast cgCardId))
      p0 (.targets #[.permanent cg3Id, .permanent cg4Id])) p0 (.target (.permanent cgOppId))) p0 .pay
  let gCgTwoDone := mustApply (mustApply gCgTwoCast p0 .pass) p1 .pass
  let commonGoalOk :=
    gCgOneDone.pending == .none &&
    (gCgOneDone.object! cgOppId).status.damage == 3 &&
    gCgTwoDone.pending == .none &&
    (gCgTwoDone.object! cgOppId).status.damage == 7
  -- 7. Live `Catalog.thorinMountainKing`:
  --    (a) Live ETB choosing 1 Equipment (auto-skipping flat pos 1..99) + 1 creature (pos 100):
  --        attaches eq1 to ally and fires reflexive damage trigger dealing 4 damage to opp5!
  --    (b) Live ETB declining slot 0 (`.decline` skipping pos 0..99) + 1 creature (pos 100):
  --        resolves cleanly without fizzling, attaches nothing, and fires NO reflexive trigger!
  let eq1Def : CardDef := { name := "P20 SwordA", types := #[.artifact], subtypes := #[.equipment] }
  let eq2Def : CardDef := { name := "P20 SwordB", types := #[.artifact], subtypes := #[.equipment] }
  let ally4Def : CardDef := creature "P20 AllyFour" ManaCost.empty #[.dwarf] 4 4
  let opp5Def : CardDef := creature "P20 OppFive" ManaCost.empty #[.orc] 5 5
  let gTh0 :=
    (insertObject
      (addPermanent (addPermanent (addPermanent (addPermanent g0 eq1Def p0 p0)
        eq2Def p0 p0) ally4Def p0 p0) opp5Def p1 p1)
      Catalog.thorinMountainKing p0 (.hand p0)).record
      (GameEvent.manaAdded g0.turnNumber p0 #[
        { mana := .colored .red }, { mana := .colorless }, { mana := .colorless }, { mana := .colorless }])
  let thEq1Id := (gTh0.permanentsOf p0).find? (·.name == "P20 SwordA") |>.get!.id
  let thEq2Id := (gTh0.permanentsOf p0).find? (·.name == "P20 SwordB") |>.get!.id
  let thAllyId := (gTh0.permanentsOf p0).find? (·.name == "P20 AllyFour") |>.get!.id
  let thOppId := (gTh0.permanentsOf p1).find? (·.name == "P20 OppFive") |>.get!.id
  let thCardId := (gTh0.player p0).hand.back!
  let gThCast := mustApply (mustApply gTh0 p0 (.cast thCardId)) p0 .pay
  let gThEtbPrompt := mustApply (mustApply gThCast p0 .pass) p1 .pass
  -- (a) 1 Equipment (auto-skips 1..99) + ally (pos 100) -> attaches eq1 -> reflexive trigger deals 4 damage to opp5
  let gThOneAnn :=
    mustApply (mustApply gThEtbPrompt p0 (.target (.permanent thEq1Id)))
      p0 (.target (.permanent thAllyId))
  let gThOneRefl := mustApply (mustApply gThOneAnn p0 .pass) p1 .pass
  let gThOneDone :=
    mustApply (mustApply (mustApply gThOneRefl p0 (.target (.permanent thOppId))) p0 .pass) p1 .pass
  -- (b) 0 Equipment (decline slot 0 skipping 0..99) + ally (pos 100) -> resolves cleanly, no attach, no reflexive trigger
  let gThZeroAnn :=
    mustApply (mustApply gThEtbPrompt p0 .decline) p0 (.target (.permanent thAllyId))
  let gThZeroDone := mustApply (mustApply gThZeroAnn p0 .pass) p1 .pass
  let thorinOk :=
    gThEtbPrompt.pending == .chooseTargets p0 &&
    (gThOneRefl.object! thEq1Id).attachedTo == some thAllyId &&
    (gThOneRefl.object! thEq2Id).attachedTo.isNone &&
    gThOneRefl.pending == .chooseTargets p0 &&
    gThOneDone.pending == .none &&
    (gThOneDone.object! thOppId).status.damage == 4 &&
    gThZeroDone.pending == .none &&
    gThZeroDone.stack.isEmpty &&
    (gThZeroDone.object! thEq1Id).attachedTo.isNone &&
    (gThZeroDone.object! thEq2Id).attachedTo.isNone &&
    !(gThZeroDone.log.any (fun s => (s.splitOn "all its targets are illegal").length > 1))
  mustHold "p20_commonGoal" commonGoalOk &&
  mustHold "p20.block2.replay" (replayOk #[gCgOneDone]) &&
  mustHold "p20.block2.replay" (replayOk #[gCgTwoDone]) &&
  mustHold "p20_thorin" thorinOk &&
  mustHold "p20.block2.replay" (replayOk #[gThOneDone]) &&
  mustHold "p20.block2.replay" (replayOk #[gThZeroDone])

#guard
  -- 8. Live `Catalog.quarrel` `sequenceAllTargetsIllegal` & cross-slot dependent `legalTargetsForSpec`:
  let gQ0 := addPermanent (addPermanent g0 bear22 p0 p0) bear22 p1 p1
  let qP0BearId := (gQ0.permanentsOf p0).find? (·.name == "P20 Bear") |>.get!.id
  let qP1BearId := (gQ0.permanentsOf p1).find? (·.name == "P20 Bear") |>.get!.id
  let qEff := Catalog.quarrel.spellAbility.get!.effect
  let qTargets := #[Target.permanent qP0BearId, Target.permanent qP1BearId]
  let gQHalf := gQ0.createEffect (.layered (.objects #[qP0BearId]) (.control p1) .indefinite) (cause := some testCause)
  let gQSwap := gQHalf.createEffect (.layered (.objects #[qP1BearId]) (.control p0) .indefinite) (cause := some testCause)
  -- Cross-slot dependent `legalTargetsForSpec`: slot 0 = opponent (mandatory), slot 1 = creature they control (mandatory).
  let depSpec : TargetSpec := {
    slots := #[
      { domain := .player .opponent, count := .exact 1 },
      { domain := .object .battlefield (.all #[.hasType .creature, .controlledBy (.ofExpr (.target 0))]),
        count := .exact 1 }
    ]
  }
  let gDepEmpty := g3
  let gDepP2Only := addPermanent g3 bear22 p2 p2
  let depP2BearId := (gDepP2Only.permanentsOf p2).find? (·.name == "P20 Bear") |>.get!.id
  let depCandsEmpty := gDepEmpty.legalTargetsForSpec p0 depSpec
  let depCandsP2 := gDepP2Only.legalTargetsForSpec p0 depSpec
  let quarrelAndDepOk :=
    !gQ0.sequenceAllTargetsIllegal p0 qEff qTargets &&
    !gQHalf.sequenceAllTargetsIllegal p0 qEff qTargets &&
    gQSwap.sequenceAllTargetsIllegal p0 qEff qTargets &&
    depCandsEmpty.isEmpty &&
    depCandsP2.contains (.player p2) &&
    depCandsP2.contains (.permanent depP2BearId)
  mustHold "p20_quarrelAndDep" quarrelAndDepOk &&
  mustHold "p20.block2.replay" (replayOk #[gQSwap])

end Part28dG2

end Phase20Regressions

end Mtg.Engine.EventTests.Shard4
