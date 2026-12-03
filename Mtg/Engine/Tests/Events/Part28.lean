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

#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let p2 : PlayerId := ⟨2⟩
  let g3 := (emptyHand miniAfterDraw p0).change (.addPlayer { id := p2, name := "Liliana" })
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

  -- 1a. `ensureControlOwner` while `g.proposedSpell.isSome`: preserves an existing
  --     `.driver (.receivePriority p2)` beneath `.proposalScope` without clobbering it,
  --     while inserting `.driver (.receivePriority p1)` beneath `.driver .finishResolution`!
  let nonActSpell : CardDef := {
    name := "P62i1 NonActInstant", manaCost := ManaCost.ofColor .blue, types := #[.instant]
    spellAbility := some { effect := Effect.gainLife 2 }
  }
  let gNonAct0 := (insertObject g3 nonActSpell p1 (.hand p1)).change (.priority p1)
  let naHandId := (gNonAct0.player p1).hand.back!
  let gOuterProp := mustApply gNonAct0 p1 (.cast naHandId)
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

  -- 1b. Proposal reversal over outer tasks beneath `.proposalScope`:
  --     preserves outer `.driver (.receivePriority p2)`, drops speculative tasks above `.proposalScope`,
  --     restores non-active caster `p1` priority across idle/wrong-priority reversals ONCE,
  --     and preserves `p1` priority when an outer `.closeBatch` opens `.chooseTargets p0`!
  let outerSpellId := gOuterProp.proposedSpell.get!.spellId
  let gOuterPropP2 :=
    mustApply (gNonAct0.pushTask (.driver (.receivePriority p2))) p1 (.cast naHandId)
  let outerSpellIdP2 := gOuterPropP2.proposedSpell.get!.spellId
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

  -- 1d. Orphaned-proposal reversals under nested mana `.proposalScope` and post-`.sbaFixpoint`
  --     checkpoint clearing!
  let gNestedCkpt :=
    (gOuterProp.pushProposalScope p1 (.manaAbility (.activateManaAbilities p1))).change
      (.beginProposalAction .manaAbility)
  -- Orphan the proposal by ceasing `outerSpellId` so `(g.findObject? prop.spellId).isNone`:
  let outerSpellSnap := gNestedCkpt.snapshot (gNestedCkpt.object! outerSpellId)
  let gNestedOrphaned :=
    (gNestedCkpt.change (.pending .none)).record
      (GameEvent.ceasedToExist gNestedCkpt.turnNumber outerSpellSnap (cause := testCause))
  let gOrphFc :=
    (gNestedOrphaned.pushTask (.driver .finishResolution)).runUntilIdleOrPrompt 0
  let gOrphPrio :=
    (gNestedOrphaned.pushTask (.driver (.receivePriority p2))).runUntilIdleOrPrompt 0
  let gOrphWard :=
    (gNestedOrphaned.pushTasks #[.driver .afterWard, .work (.logMessage "p62-drop-orph-tail")]).runUntilIdleOrPrompt 0
  -- PR #726 review (Comment 2): when an orphaned proposal still has queued tasks/prompts
  -- above `.proposalScope` (replacement choice, suspended `.interp`), the trampoline pauses on
  -- those prompts BEFORE reversing the orphaned proposal at the `.proposalScope` boundary!
  let mkOrphReplSetup (gOrphBase : Game) : Game × ReplacementId × ReplacementId :=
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
  let (gOrphReplSetup, orphRidA, orphRidB) := mkOrphReplSetup gNestedOrphaned
  let gNestedOrphP2 :=
    let gN :=
      (gOuterPropP2.pushProposalScope p1 (.manaAbility (.activateManaAbilities p1))).change
        (.beginProposalAction .manaAbility)
    let snap := gN.snapshot (gN.object! outerSpellIdP2)
    (gN.change (.pending .none)).record (GameEvent.ceasedToExist gN.turnNumber snap (cause := testCause))
  let (gOrphReplSetupP2, orphRidAP2, orphRidBP2) := mkOrphReplSetup gNestedOrphP2
  let orphOpenRepl : WorkStep := .restorePending (.chooseReplacement p0 #[orphRidA, orphRidB])
  let gOrphFcPausedRun :=
    (gOrphReplSetupP2.pushTasks #[
      .work (.restorePending (.chooseReplacement p0 #[orphRidAP2, orphRidBP2])),
      .driver .finishResolution
    ]).runUntilIdleOrPrompt 0
  let gOrphFcAfterAns := mustApply gOrphFcPausedRun p0 (.chooseReplacement orphRidAP2)
  let gOrphWardQueuedRun :=
    (gOrphReplSetup.pushTasks #[.work orphOpenRepl, .driver .afterWard]).runUntilIdleOrPrompt 0
  let gOrphWardAfterAns := mustApply gOrphWardQueuedRun p0 (.chooseReplacement orphRidA)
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
  let nestedOrphAndLeaveOk :=
    mustHold "1d_orphFc" (gOrphFc.proposedSpell.isNone && !gOrphFc.hasProposalScope) &&
    mustHold "1d_orphPrio" (gOrphPrio.proposedSpell.isNone && !gOrphPrio.hasProposalScope) &&
    mustHold "1d_orphWard" (gOrphWard.proposedSpell.isNone && !gOrphWard.hasProposalScope &&
      !gOrphWard.log.contains "p62-drop-orph-tail") &&
    mustHold "1d_orphFcDrainPause"
      (gOrphFcPausedRun.proposedSpell.isSome &&
        (match gOrphFcPausedRun.pending with | .chooseReplacement .. => true | _ => false) &&
        gOrphFcPausedRun.queuedPriorityRecipient? == some p2 &&
        gOrphFcAfterAns.proposedSpell.isNone && gOrphFcAfterAns.priority == p2) &&
    mustHold "1d_orphWardQueuedTail"
      (gOrphWardQueuedRun.proposedSpell.isSome &&
        (match gOrphWardQueuedRun.pending with | .chooseReplacement .. => true | _ => false) &&
        gOrphWardAfterAns.proposedSpell.isNone && gOrphWardAfterAns.priority == p1) &&
    mustHold "1d_orphWardRechainParity"
      (gOrphWardNestedAns.proposedSpell.isNone && gOrphWardNestedAns.priority == p1 &&
        gOrphWardOpenRun.proposedSpell.isSome &&
        gOrphWardOpenAns.proposedSpell.isNone && gOrphWardOpenAns.priority == p1 &&
        gOrphWardIwOpenRun.proposedSpell.isSome &&
        gOrphWardIwOpenAns.proposedSpell.isNone && gOrphWardIwOpenAns.priority == p1 &&
        gOrphWardIwScryRun.topInterp?.isSome &&
        gOrphWardIwScryRun.pending == .scry p0 1 &&
        gOrphWardIwScryDone.proposedSpell.isNone && gOrphWardIwScryDone.priority == p1 &&
        gOrphWardIwScryDone.log.contains "stashed-ward-p") &&
    mustHold "1d_postLeave" (gNestedDiscard.hasActiveManaProposalScope &&
      gPostLeaveRev.proposedSpell.isNone && !gPostLeaveRev.hasProposalScope &&
      !gPostLeaveRev.log.contains "p62-drop-post-leave")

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

  mustHold "1a_chainLiveProp" chainLivePropOk &&
  mustHold "1b_probeRestoreFix" probeRestoreFixOk &&
  mustHold "1c_pausedReplProbes" pausedReplProbesOk &&
  mustHold "1d_nestedOrphAndLeave" nestedOrphAndLeaveOk &&
  mustHold "1e_leaveAndPostLog" leaveAndPostLogOk &&
  mustHold "1f_costFixes" costFixesOk &&
  mustHold "1.replay"
    (replayOk #[gChainedLiveProp, gChainedLiveFc, gOuterSettlesNoneRun, gOuterSettlesPoppedRun,
      gPoppedIdleDone, gPoppedWrongPrio, gPoppedIdleSettlingDone, gPoppedSurvivingOuterRun,
      gPausedRestoreDone, gPausedLeaveDone, gOrphFc, gOrphPrio, gOrphWard, gOrphFcAfterAns,
      gOrphWardAfterAns, gOrphWardNestedAns, gOrphWardOpenAns, gOrphWardIwOpenAns,
      gOrphWardIwScryDone, gPostLeaveRev, gDefExDone, gTwFinishRev, gCrewPosOnly, gBmuResumed])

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

#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let g0 := emptyHand miniAfterDraw p0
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

  mustHold "2a_nestedBatchPause" nestedBatchPauseOk &&
  mustHold "2b_legendSbaPaused" legendSbaPausedOk &&
  mustHold "2c_execDmgSbaPaused" execDmgSbaPausedOk &&
  mustHold "2d_singlePauseCleanup" singlePauseCleanupOk &&
  mustHold "2e_distributePause" distributePauseOk &&
  mustHold "2f_revealQueue" revealQueueOk &&
  mustHold "2g_immediateFlicker" immediateFlickerOk &&
  mustHold "2h_pfeAndPhase" pfeAndPhaseOk &&
  mustHold "2.replay"
    (replayOk #[gNestedNoLeak, gExDone, gRevSingleDone, gDistDone, gGrimaResumed,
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

#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let p2 : PlayerId := ⟨2⟩
  let p3 : PlayerId := ⟨3⟩
  let g0 := emptyHand miniAfterDraw p0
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
    creature "P62i3 MorphSpell" (ManaCost.ofGeneric 5) #[.beast] 4 4 with
    keywords := #[.morph (CostSpec.ofGeneric 2)]
  }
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

  mustHold "3a_myriadAndCreate" myriadAndCreateOk &&
  mustHold "3b_faceDownMove" faceDownMoveOk &&
  mustHold "3c_enterModsAndDelayedSac" enterModsAndDelayedSacOk &&
  mustHold "3d_flashAndTargetCost" flashAndTargetCostOk &&
  mustHold "3e_layersAndEmblems" layersAndEmblemsOk &&
  mustHold "3f_histChosenX" histChosenXOk &&
  mustHold "3.replay"
    (replayOk #[gMyrStep, gTiedCopyDone, gMultiPDone, gMorphResumedEx, gExplicitFdResumed,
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

#guard
  let p0 : PlayerId := ⟨0⟩
  let g0 := emptyHand miniAfterDraw p0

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
    mustHold "4a_noMcEmpty" (gNoMcFb.playManaCost (gNoMcFb.object! noMcId) noMcFreeDef == ManaCost.empty) &&
    mustHold "4a_noMcFbBlocked"
      (!gNoMcFb.mayPlayFromGraveyard p0 (gNoMcFb.object! noMcId) &&
        !gNoMcFb.canCastFrontFace p0 (gNoMcFb.object! noMcId) &&
        noMcCastErr && noMcTaxCastErr) &&
    mustHold "4a_noMcStaticGyTax"
      (gNoMcStaticGyProp.proposedSpell.any (fun pr => pr.cost == ManaCost.ofGeneric 1)) &&
    mustHold "4a_kickBmu" (gKBmuKicked.proposedSpell.any (fun pr => pr.cost.manaValue == 3)) &&
    mustHold "4a_addCostBmu" (gABmuGen.proposedSpell.any (fun pr => pr.cost.manaValue == 3))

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
    creature "P62i4 MorphTw" (ManaCost.ofGeneric 5) #[.bear] 4 4 with
    keywords := #[.morph (CostSpec.ofGeneric 2), .teamwork 2]
  }
  let gMTw0 := addPermanent (insertObject g0 morphTwDef p0 (.hand p0)) bear p0 p0
  let gMTwProp := mustApply gMTw0 p0 (.cast (gMTw0.player p0).hand.back!)
  let gMTwFaceDown := mustApply gMTwProp p0 (.announceAlternativeCast true)
  -- Spell with BOTH `.kicker` and `.morph`: Morph prompts first via `.chooseAlternativeCast`,
  -- declining Morph advances to `.chooseKicker`, and `announceKicker true` logs `"kicks the spell"`!
  let kickMorphDef : CardDef := {
    creature "P62i4 KickMorph" (ManaCost.ofGeneric 2) #[.bear] 2 2 with
    keywords := #[.kicker (CostSpec.ofGeneric 1), .morph (CostSpec.ofGeneric 2)]
  }
  let gKM0 := insertObject g0 kickMorphDef p0 (.hand p0)
  let gKMProp := mustApply gKM0 p0 (.cast (gKM0.player p0).hand.back!)
  let gKMDeclMorph := mustApply gKMProp p0 (.announceAlternativeCast false)
  let gKMAccept := mustApply gKMDeclMorph p0 (.announceKicker true)
  -- Choosing Morph from exile updates `prop.origPerm` to `morphPerm` (preserving `anyMana`)!
  let morphOnlyDef : CardDef := {
    creature "P62i4 MorphOnly" (ManaCost.ofGeneric 5) #[.bear] 4 4 with
    keywords := #[.morph (CostSpec.ofGeneric 2)]
  }
  let gExM0 := insertObject g0 morphOnlyDef p0 .exile
  let exMId := (gExM0.objects.filter (·.zone == .exile)).back!.id
  let gExMPerm :=
    gExM0.createEffect (.permission (some p0) (.playFromExile exMId { player := p0, anyMana := true }) .untilEndOfTurn)
      (cause := some testCause)
  let gExMProp := mustApply gExMPerm p0 (.cast exMId)
  let gExMMorph := mustApply gExMProp p0 (.announceAlternativeCast true)
  -- `.alternative "pay life"` (`castFreeCopy`) and forced resolution `.alternative "permission"`
  -- both set `isForcedWithoutManaCostProposal == true`:
  let gPayLifeM :=
    gExM0.createEffect
      (.permission (some p0) (.playFromExile exMId { player := p0, payLifeEqualManaValue := true, ignoreTiming := true }) .untilEndOfTurn)
      (cause := some testCause)
  let gPayLifeMProp :=
    mustApply (gPayLifeM.change (.pending (.resolutionChoice p0 (.castDuringResolution (.freeCopies #[exMId] 10 1))))) p0 (.cast exMId)
  let gPayLifeResProp := gPayLifeM.castAsPartOfResolution p0 exMId (withoutManaCost := false)
  let stackKwAndPermOk :=
    mustHold "4b_stKick" (gStKickProp.pending == .chooseKicker p0) &&
    mustHold "4b_mTwPending" (gMTwFaceDown.pending == .activateManaAbilities p0) &&
    mustHold "4b_mTwMasked" (!(gMTwFaceDown.proposedSpellKeywords gMTwFaceDown.proposedSpell.get!
        (gMTwFaceDown.object! gMTwFaceDown.proposedSpell.get!.spellId)).any (fun | .teamwork _ => true | _ => false)) &&
    mustHold "4b_kmMorphFirst" (gKMProp.pending == .chooseAlternativeCast p0 .morph && gKMDeclMorph.pending == .chooseKicker p0) &&
    mustHold "4b_kmLogKick" (gKMAccept.log.any (fun s => (s.splitOn "kicks the spell").length > 1)) &&
    mustHold "4b_kmNoFd" (!gKMAccept.log.any (fun s => (s.splitOn "casts the spell face down").length > 1) &&
      !(gKMAccept.object! gKMAccept.proposedSpell.get!.spellId).status.faceDown) &&
    mustHold "4b_exMMorphPerm" (gExMMorph.proposedSpell.any (fun pr => pr.origPerm.any (·.anyMana))) &&
    mustHold "4b_payLifeForced" (gPayLifeMProp.proposedSpell.any (gPayLifeMProp.isForcedWithoutManaCostProposal)) &&
    mustHold "4b_resPermForced" (gPayLifeResProp.proposedSpell.any (gPayLifeResProp.isForcedWithoutManaCostProposal))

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

  -- 4d. `castDuringResolution` / `castAsPartOfResolution` unpayable `payLifeEqualManaValue`
  --     rejection + `extraGenericCost`/`anyMana`/`budget`, plus tightened Widow / Moonstone /
  --     `mayCastOrPlay` (`castNow := true`) / `grantPlayPermToMoved`!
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
  let gLowCopyPrompt := gLowLifePerm.change (.pending (.resolutionChoice p0 (.castDuringResolution (.freeCopies #[lowExId] 10 1))))
  let lowCopyErr :=
    match gLowCopyPrompt.apply p0 (.cast lowExId) with | .error _ => true | .ok _ => false
  let gLowMayCards :=
    gLowLifePerm.change (.pending (.resolutionChoice p0 (.castDuringResolution {
      eligible := #[lowExId]
      withoutPaying := false
      exileInstantSorceryInstead := false
    })))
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
    mustApply (gFreeTaxPerm.change (.pending (.resolutionChoice p0 (.castDuringResolution (.freeCopies #[ftExId] 3 1))))) p0 (.cast ftExId)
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
  -- `mayCastOrPlay` (`castNow := true`) threads `maxMv?`:
  let gElseMaxMv :=
    (insertObject g0 xGreenDef p0 .exile).applyUnified p0
      { body := .bind ⟨3⟩
          (.stack (.mayCastOrPlay (.inZones { zones := #[.exile], owner := .any } .anyObject)
            { duration := .untilEndOfTurn, landsAllowed := false, freeCast := false,
              castNow := true,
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
    (match gElseMaxMv.pending with | .resolutionChoice _ (.castDuringResolution { maxManaValue? := some 3, .. }) => true | _ => false)

  -- 4e. `maxCastManaValue?` across `applyKickerToProposed false`, `finishProposedSpellCosts`,
  --     `discardForDraw` (`findObject?` safety), `castDuringResolution` `impendingOk`, and `Agent.choose` `.chooseX`!
  let gMorphMax3 :=
    (insertObject g0 morphOnlyDef p0 .exile).record
      (GameEvent.manaAdded g0.turnNumber p0 #[{ mana := .colorless }, { mana := .colorless }, { mana := .colorless }])
  let mm3Id := (gMorphMax3.objects.filter (·.zone == .exile)).back!.id
  let gMorphMax3Prompt :=
    gMorphMax3.change (.pending (.resolutionChoice p0 (.castDuringResolution {
      eligible := #[mm3Id]
      withoutPaying := false
      maxManaValue? := some 3
      acceptSingle := true
    })))
  let gMorphMax3Prop :=
    match gMorphMax3Prompt.apply p0 (.cast mm3Id) with
    | .ok g => g
    | .error e => panic! s!"gMorphMax3Prop failed: {e}"
  let declineFrontOverMaxErr :=
    match gMorphMax3Prop.apply p0 (.announceAlternativeCast false) with | .error _ => true | .ok _ => false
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
  -- `castDuringResolution` `defaultChoiceAction` rejects Impending whose front-face MV exceeds `maxMv?`:
  let impMv5Def : CardDef := {
    creature "P62i4 ImpMv5" (ManaCost.ofGeneric 5) #[.avatar] 5 5 with
    types := #[.enchantment, .creature]
    keywords := #[.impending 4 (CostSpec.ofGeneric 1)]
  }
  let gImpMax3 :=
    (insertObject g0 impMv5Def p0 .exile).record
      (GameEvent.manaAdded g0.turnNumber p0 #[{ mana := .colorless }, { mana := .colorless }])
  let impMax3Id := (gImpMax3.objects.filter (·.zone == .exile)).back!.id
  let impMax3Default :=
    defaultChoiceAction gImpMax3 p0 (.castDuringResolution {
      eligible := #[impMax3Id]
      withoutPaying := false
      exileInstantSorceryInstead := false
      maxManaValue? := some 3
      defaultTryCast := true
      agentTryCast := true
    })
  -- `Agent.choose` `.chooseX` clamps `X` to `maxCastManaValue?`!
  let gAgentX0 :=
    (insertObject g0 xGreenDef p0 .exile).record
      (GameEvent.manaAdded g0.turnNumber p0
        #[{ mana := .colored .green }, { mana := .colorless }, { mana := .colorless },
          { mana := .colorless }, { mana := .colorless }, { mana := .colorless }])
  let axId := (gAgentX0.objects.filter (·.zone == .exile)).back!.id
  let gAgentXProp :=
    match (gAgentX0.change (.pending (.resolutionChoice p0 (.castDuringResolution {
      eligible := #[axId]
      withoutPaying := false
      maxManaValue? := some 3
      acceptSingle := true
    })))).apply p0 (.cast axId) with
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

  -- 4f. Moonstone optional exile, `discardToMaxHandSize`/`discardCleanupIds`, and `.endStepGraveReturn`
  --     all enforce `isDiscardableCard`!
  let (gTokGy0, gyTokObj) := g0.createOneToken p0 bear (cause := some testCause)
  let (gTokGy, gyTokId) := gTokGy0.move gyTokObj.id (.graveyard p0) none (cause := some testCause)
  let gMoonstoneTok :=
    gTokGy.runInstruction { controller := p0, triggerSubjectId := some gyTokId }
      (.optional .you none
        (.moveZone .triggerSubject .exile .exile
          { grantPlayPerm? := some { duration := .untilEndOfNextTurnOf .you, landsAllowed := true } })
        .noop)
  let moonstoneTokErr :=
    gMoonstoneTok.pending == .none &&
    !gMoonstoneTok.objects.any (·.zone == .exile) &&
    gMoonstoneTok.log.any (·.contains "no longer in your graveyard")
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

  mustHold "4a_fbAndBmuCost" fbAndBmuCostOk &&
  mustHold "4b_stackKwAndPerm" stackKwAndPermOk &&
  mustHold "4c_beamMeUpL6" beamMeUpL6Ok &&
  mustHold "4d_copyAndGrantSpecs" copyAndGrantSpecsOk &&
  mustHold "4e_maxMvSafety" maxMvSafetyOk &&
  mustHold "4f_discardableCard" discardableCardOk &&
  mustHold "4.replay"
    (replayOk #[gNoMcFb, gNoMcStaticGyProp, gKBmuKicked, gABmuGen, gStKickProp, gMTwFaceDown,
      gKMAccept, gExMMorph, gPayLifeMProp, gBmuL6, gBmuL6ExPerm, gFreeTaxCast, gZeroGrant,
      gMorphLandGrant, gDiscReversed, gEndStepTokRet, gAfterCleanup])

end Phase62Item4EventAlignment

/-! ### Phase 5 Review Regression: `stopDepth` tracking across bottom-driver insertions & prefix edits -/
section Phase5StopDepthRegression

#guard
  let p0 : PlayerId := ⟨0⟩
  let g0 := miniAfterDraw
  let fA : TaskFrame := .work (.logMessage "outer-A")
  let fB : TaskFrame := .work (.logMessage "outer-B")
  let gAB := g0.changes #[.pushTask fA, .pushTask fB]

  -- 1. `finishPostCast`, `finishPostLoyaltyActivated`, and `completeTurnFaceUp` with
  --    pre-existing `[A, B]` (no control owner) insert `.driver (.receivePriority p0)`
  --    at index 0 without popping `B`!
  let gPostCast := gAB.finishPostCast p0 (grantPriority := true)
  let gPostLoy := gAB.finishPostLoyaltyActivated p0 "TestSrc"
  let gFaceDown0 := insertObject gAB bear p0 (.hand p0)
  let fdHandId := (gFaceDown0.player p0).hand.back!
  let (gFaceDown1, fdId) :=
    gFaceDown0.move fdHandId .battlefield (some p0) (faceDown? := some true) (cause := some testCause)
  let gFaceUp := gFaceDown1.completeTurnFaceUp p0 fdId
  let expectedAB := #[.driver (.receivePriority p0), fA, fB]
  let postCastNoPopOk :=
    gPostCast.tasks == expectedAB &&
    !gPostCast.log.contains "outer-B" &&
    !gPostCast.log.contains "outer-A" &&
    gPostLoy.tasks == expectedAB &&
    !gPostLoy.log.contains "outer-B" &&
    gFaceUp.tasks == expectedAB &&
    !gFaceUp.log.contains "outer-B"

  -- 2. Nested `runUntilIdleOrPrompt` (`stopDepth = 2`) where a popped frame above `stopDepth`
  --    calls `ensureControlOwner` (`.insertTask 0 (.driver (.receivePriority p0))`):
  --    `stop` must shift `2 -> 3` so `B` (now at index 2) is NOT popped!
  let gMidInsert0 := gAB.pushTask (.work (.finishBecomeCast p0 ⟨99999⟩ true))
  let gMidInsert := gMidInsert0.runUntilIdleOrPrompt 2
  let midInsertNoPopOk :=
    gMidInsert.tasks == expectedAB &&
    !gMidInsert.log.contains "outer-B" &&
    !gMidInsert.log.contains "outer-A"

  -- 3. `runTurnStep` on `[A, .proposalScope .., B]` where `.beginStep .upkeep` clears
  --    the proposal scope below `base` without popping `B` or `A`:
  let gTurn0 := ((g0.pushTask fA).pushProposalScope p0 (.spell false)).pushTask fB
  let gTurn1 := gTurn0.runTurnStep (.beginStep .upkeep)
  let turnStopOk :=
    gTurn1.tasks == #[fA, fB] &&
    !gTurn1.log.contains "outer-B" &&
    !gTurn1.log.contains "outer-A"

  -- 4. Direct live `Game.taskStopDepths` / `withProtectedTaskPrefix` / `pushStopDepth`
  --    semantics across `.insertTask`, `.clearProposalScope`, and nested clamping:
  let (gShiftIns, stopIns, _) := gAB.withProtectedTaskPrefix fun g =>
    (g.change (.insertTask 0 (.driver .finishResolution)), ())
  let (gShiftAt, stopAt, _) := gAB.withProtectedTaskPrefix fun g =>
    (g.change (.insertTask 2 (.work (.logMessage "above-stop"))), ())
  let gShiftScope0 := (gAB.pushProposalScope p0 (.spell false)).pushTask (.work (.logMessage "top"))
  let (gShiftScope1, stopScopeBelow, _) :=
    let g1 := (gShiftScope0.pushStopDepth 3).change .clearProposalScope
    (g1.popStopDepth, g1.activeStopDepth, ())
  let (gShiftScope2, stopScopeAt, _) :=
    let g1 := (gShiftScope0.pushStopDepth 2).change .clearProposalScope
    (g1.popStopDepth, g1.activeStopDepth, ())
  let clampStop := ((gAB.pushStopDepth 2).pushStopDepth 0).activeStopDepth
  let liveStopDepthOk :=
    stopIns == 3 && gShiftIns.taskStopDepths.isEmpty &&
    stopAt == 2 && gShiftAt.taskStopDepths.isEmpty &&
    stopScopeBelow == 2 && gShiftScope1.taskStopDepths.isEmpty &&
    stopScopeAt == 2 && gShiftScope2.taskStopDepths.isEmpty &&
    clampStop == 2

  -- 5. Proposal reversal inside nested `runUntilIdleOrPrompt 2` across checkpoint event
  --    truncation (`g.events.size < preStepEvIdx`):
  --    (a) `shouldDrain == true` via `.finishBecomeCast` whose spell left the stack:
  --        `reverseProposedSpell?` must drain only to `activeStopDepth` (shifted `2 -> 3`
  --        by `ensureControlOwner`) and leave `[receivePriority, A, B]` intact;
  --    (b) `shouldDrain == false` with a pre-proposal open prompt (`Pending.chooseX`):
  --        checkpoint truncation + `ensureControlOwner` still shifts `activeStopDepth`
  --        from `2` to `3` so clearing the prompt and resuming never pops `B`.
  let gPropBase := insertObject gAB bear p0 (.hand p0)
  let propBearObj := gPropBase.object! (gPropBase.player p0).hand.back!
  let missingProp : ProposedSpell := {
    caster := p0
    cost := ManaCost.ofGeneric 2
    spellId := ⟨99999⟩
    original := propBearObj
  }
  let gRevDrain0 :=
    ((((gPropBase.pushProposalScope p0 (.spell false)).change (.proposedSpell (some missingProp))).logMsg
      "speculative-1").logMsg "speculative-2").pushTask (.work (.finishBecomeCast p0 ⟨99999⟩ true))
  let gRevDrain := gRevDrain0.runUntilIdleOrPrompt 2
  let gRevOpenBase := gPropBase.change (.pending (.chooseX p0))
  let gRevOpen0 :=
    ((((gRevOpenBase.pushProposalScope p0 (.spell false)).changes
      #[.pending .none, .proposedSpell (some missingProp)]).logMsg
      "speculative-open-1").logMsg "speculative-open-2")
  let gRevOpenMid := (gRevOpen0.pushStopDepth 2).reverseProposedSpell (resumeContinuation := true)
  let revOpenMidStop := gRevOpenMid.activeStopDepth
  let gRevOpenResumed :=
    ((gRevOpenMid.change (.pending .none)).runUntilIdleOrPrompt gRevOpenMid.activeStopDepth).popStopDepth
  let gRevOpenViaLoop :=
    (gRevOpen0.pushTask (.work (.finishBecomeCast p0 ⟨99999⟩ true))).runUntilIdleOrPrompt 2
  let revTruncAndNestedDrainOk :=
    gRevDrain.events.size < gRevDrain0.events.size &&
    gRevDrain.proposedSpell.isNone &&
    gRevDrain.pending == .none &&
    gRevDrain.tasks == expectedAB &&
    gRevDrain.taskStopDepths.isEmpty &&
    !gRevDrain.log.contains "outer-B" &&
    !gRevDrain.log.contains "outer-A" &&
    gRevOpenMid.events.size < gRevOpen0.events.size &&
    gRevOpenMid.pending == .chooseX p0 &&
    revOpenMidStop == 3 &&
    gRevOpenResumed.tasks == expectedAB &&
    gRevOpenResumed.taskStopDepths.isEmpty &&
    !gRevOpenResumed.log.contains "outer-B" &&
    !gRevOpenResumed.log.contains "outer-A" &&
    gRevOpenViaLoop.pending == .chooseX p0 &&
    gRevOpenViaLoop.tasks == expectedAB &&
    gRevOpenViaLoop.taskStopDepths.isEmpty &&
    !gRevOpenViaLoop.log.contains "outer-B"

  mustHold "p5_postCastNoPop" postCastNoPopOk &&
  mustHold "p5_midInsertNoPop" midInsertNoPopOk &&
  mustHold "p5_turnStop" turnStopOk &&
  mustHold "p5_liveStopDepth" liveStopDepthOk &&
  mustHold "p5_revTruncAndNestedDrain" revTruncAndNestedDrainOk &&
  mustHold "p5.replay"
    (replayOk #[gPostCast, gPostLoy, gFaceUp, gMidInsert, gTurn1,
      gRevDrain, gRevOpenResumed, gRevOpenViaLoop])

end Phase5StopDepthRegression

/-!
## Phase 6 — CR 800.4 `collectPlayersChoice` leave-the-game regressions

Verify that `Core.deliverInterpDecline` preserves a lone `collectPlayersChoice`
frame when `ctx.controller` (who is currently being prompted) leaves the game:
later living players are still prompted and previously chosen creatures / wheel
accepts are still carried out (CR 800.4 only skips the player who left).
-/
section Phase6CollectPlayersLeaveRegression

#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let p2 : PlayerId := ⟨2⟩
  let g3 := miniThreePlayer

  -- 1. `Effect.triggerEachPlayerSacrificesCreature` across `#[p0, p1, p2]` where `p0` (`ctx.controller` & `cur`) concedes:
  --    `p0` is skipped, `p1` is prompted next, then `p2`, and both `p1`'s and `p2`'s creatures are sacrificed.
  let gSac0 :=
    addPermanent (addPermanent (addPermanent g3 bear p0 p0) bear p1 p1) bear p2 p2
  let b1 := (gSac0.permanentsOf p1).find? (·.name == bear.name) |>.get!.id
  let b2 := (gSac0.permanentsOf p2).find? (·.name == bear.name) |>.get!.id
  let gSacAsk := gSac0.applyEffect p0 Effect.triggerEachPlayerSacrificesCreature #[]
  let gSacP0Left := mustApply gSacAsk p0 .concede
  let gSacP1Chose := mustApply gSacP0Left p1 (.sacrifice b1)
  let gSacDone := mustApply gSacP1Chose p2 (.sacrifice b2)
  let beginSacAdvanceOk :=
    (match gSacP0Left.pending with | .resolutionChoice q (.chooseObjects ..) => q == p1 | _ => false) &&
    (match gSacP1Chose.pending with | .resolutionChoice q (.chooseObjects ..) => q == p2 | _ => false) &&
    gSacDone.pending == .none &&
    (gSacDone.findObject? b1).isNone &&
    (gSacDone.findObject? b2).isNone

  -- 2. Lone `collectPlayersChoice (.sacrificeCreatures ..)` where `p2` already chose `b2`
  --    and `p0` (`ctx.controller` & `cur`, `rest = #[]`) concedes: `b2` must still be sacrificed!
  let gSacPaid0 :=
    addPermanent (addPermanent g3 bear p0 p0) bear p2 p2
  let spB0 := (gSacPaid0.permanentsOf p0).find? (·.name == bear.name) |>.get!.id
  let spB2 := (gSacPaid0.permanentsOf p2).find? (·.name == bear.name) |>.get!.id
  let gSacPaidAsk :=
    (gSacPaid0.pushTask (.interp {
      ctx := { controller := p0 }
      queue := #[]
      stack := #[.collectPlayersChoice (.sacrificeCreatures (.hasType .creature)) (some p0) #[] #[(p2, #[spB2])]]
    })).beginResolutionChoice p0
      (.chooseObjects {
        candidates := #[spB0]
        prompt := "sacrifice a creature"
        policy := .range 1 1 false
        defaultPick := .first 1
        action := .resumeInterp
        acceptSacrificeAlias := true
        liveZone? := some .battlefield
      })
      "must sacrifice a creature"
  let gSacPaidDone := mustApply gSacPaidAsk p0 .concede
  let storedSacPaidOk :=
    gSacPaidDone.pending == .none &&
    (gSacPaidDone.findObject? spB2).isNone &&
    (gSacPaidDone.player p2).graveyard.any (fun id => (gSacPaidDone.object! id).name == bear.name)

  -- 3. Lone `collectPlayersChoice (.mayWheel 2)` where `p2` already accepted, `p0` (`ctx.controller` & `cur`)
  --    concedes, and `p1` is in `rest`: `p1` is prompted next, and after `p1` declines `p2` still wheels!
  let gWh0 := insertObject g3 bear p2 (.hand p2)
  let p2HandBefore := (gWh0.player p2).hand.size
  let p1HandBefore := (gWh0.player p1).hand.size
  let gWhAsk :=
    (gWh0.pushTask (.interp {
      ctx := { controller := p0 }
      queue := #[]
      stack := #[.collectPlayersChoice (.mayWheel 2) (some p0) #[p1] #[(p2, #[])]]
    })).beginResolutionChoice p0
      (.chooseBool "may discard your hand and draw 2 cards (accept), or decline" (defaultAns := .decline))
      "may wheel"
  let gWhP0Left := mustApply gWhAsk p0 .concede
  let gWhDone := mustApply gWhP0Left p1 .decline
  let wheelResumeOk :=
    (match gWhP0Left.pending with | .resolutionChoice q (.chooseBool ..) => q == p1 | _ => false) &&
    gWhDone.pending == .none &&
    (gWhDone.player p1).hand.size == p1HandBefore &&
    (gWhDone.player p2).hand.size == 2 &&
    (gWhDone.player p2).graveyard.size == p2HandBefore

  -- 4. `Effect.deathDeathtouchOppSac` across opponents `#[p0, p1]` where `p0` concedes:
  --    `p1` is prompted for their nontoken creature and sacrifices it.
  let gNt0 := addPermanent (addPermanent g3 bear p0 p0) bear p1 p1
  let ntB1 := (gNt0.permanentsOf p1).find? (·.name == bear.name) |>.get!.id
  let gNtAsk := gNt0.applyEffect p2 Effect.deathDeathtouchOppSac #[]
  let gNtP0Left := mustApply gNtAsk p0 .concede
  let gNtDone := mustApply gNtP0Left p1 (.sacrifice ntB1)
  let nontokenAdvanceOk :=
    (match gNtP0Left.pending with | .resolutionChoice q (.chooseObjects ..) => q == p1 | _ => false) &&
    gNtDone.pending == .none &&
    (gNtDone.findObject? ntB1).isNone

  mustHold "p6_beginSacAdvance" beginSacAdvanceOk &&
  mustHold "p6_storedSacPaid" storedSacPaidOk &&
  mustHold "p6_wheelResume" wheelResumeOk &&
  mustHold "p6_nontokenAdvance" nontokenAdvanceOk &&
  mustHold "p6.replay" (replayOk #[gSacP0Left, gSacDone, gSacPaidDone, gWhP0Left, gWhDone, gNtP0Left, gNtDone])

end Phase6CollectPlayersLeaveRegression

/-!
## Phase 6 — PR #742 review regressions

1. `afterDiscoverCast` lifted above `bindClose` in both `.player` dispatch
   (`pushAboveBind`) and `.afterDiscoverLoop` resume (`pushAbove`), so a `.bind`
   body always sees the declined discovered card in hand and missed cards on the
   library bottom (not still in exile).
2. `Core.deliverStepOutcomeToInterp?` merges overrides via
   `mergeStepOutcomeOverride` and walks past non-`bindClose` frames (e.g.
   `.seqRest`) to the enclosing `.bindClose`, preserving tracked `excessDamage`
   alongside a later color/subtype/parity/player choice in the same bound step.
3. `shiftInstrTargetSlots` shifts all remaining target-bearing subfields on later
   chosen modes (`TriggeredAbility.pattern`, `DelayedTriggerSpec.pattern`,
   `MoveChoiceSpec.groupConstraint?`, `SearchLibrarySpec.groupConstraint?`,
   `PlayerOp.addMana`, `MoveMods.enterKeywords`, `EnterMods.grantKeywordsUntilEot`,
   `ContinuousModification.grant*`, `CustomTokenSpec`, `EmblemSpec`,
   `ResolutionChoiceKind.keyword`) while keeping a granted/reflexive/delayed
   ability's own target slots unshifted.
-/
section Phase6ReviewRegressions

#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let gBase := emptyHand miniAfterDraw p0

  -- 1. `.afterDiscoverCast` runs BEFORE `.bindClose` on both direct hit and `.afterDiscoverLoop` resume.
  let highMvDef : CardDef := creature "P6Big" (ManaCost.ofGeneric 5) #[.beast] 5 5
  let lowHitDef : CardDef := creature "P6Small" (ManaCost.ofGeneric 2) #[.bear] 2 2
  let discoverBindBody : Instruction :=
    .seq #[
      .life (.gain .you (.playerMetric .handSize .you)),
      .ifCond (.not (.exists (.inZones .exile .anyObject)))
        (.life (.gain .you (.const 10)))
        .noop
    ]
  -- 1a. Direct `.player (.discover ..)` hit path (`pushAboveBind`):
  --     clear library, push hit then miss (so miss is on top, hit is second).
  let clearLib (g : Game) (p : PlayerId) : Game :=
    (g.player p).library.foldl (fun acc id => (acc.move id (.graveyard p) none (cause := some testCause)).1) g
  let gDisc0 :=
    insertObject (insertObject (clearLib gBase p0) lowHitDef p0 (.library p0)) highMvDef p0 (.library p0)
  let lifeBeforeDirect := (gDisc0.player p0).life
  let gDiscAsk :=
    gDisc0.runInstruction { controller := p0 }
      (.bind ⟨0⟩ (.player (.discover .you (.const 3))) discoverBindBody)
  let exiledObjs (g : Game) : Array GameObject := g.objects.filter (·.zone == .exile)
  let gDiscDone := mustApply gDiscAsk p0 .decline
  let discoverDirectOk :=
    (match gDiscAsk.pending with | .resolutionChoice q (.castDuringResolution ..) => q == p0 | _ => false) &&
    gDiscDone.pending == .none &&
    (gDiscDone.player p0).hand.size == 1 &&
    (exiledObjs gDiscDone).isEmpty &&
    (gDiscDone.player p0).library.size == 1 &&
    (gDiscDone.player p0).life == lifeBeforeDirect + 11
  -- 1b. Paused `.afterDiscoverLoop` resume path (`pushAbove`):
  --     miss already in exile, hit on top of library, `.afterDiscoverLoop` sitting directly above `.bindClose`.
  let gDiscLoop0 :=
    insertObject (insertObject (clearLib gBase p0) highMvDef p0 .exile) lowHitDef p0 (.library p0)
  let missExileId := (exiledObjs gDiscLoop0).back!.id
  let lifeBeforeLoop := (gDiscLoop0.player p0).life
  let gDiscLoopAsk :=
    (gDiscLoop0.pushTask (.interp {
      ctx := { controller := p0, oneShotEffectId := ⟨1⟩ }
      queue := #[]
      stack := #[
        .bindClose ⟨0⟩ gDiscLoop0.events.size ⟨1⟩ discoverBindBody none,
        .afterDiscoverLoop p0 3 #[missExileId] testCause none
      ]
    })).runUntilIdleOrPrompt 0
  let gDiscLoopDone := mustApply gDiscLoopAsk p0 .decline
  let discoverLoopResumeOk :=
    (match gDiscLoopAsk.pending with | .resolutionChoice q (.castDuringResolution ..) => q == p0 | _ => false) &&
    gDiscLoopDone.pending == .none &&
    (gDiscLoopDone.player p0).hand.size == 1 &&
    (exiledObjs gDiscLoopDone).isEmpty &&
    (gDiscLoopDone.player p0).library.size == 1 &&
    (gDiscLoopDone.player p0).life == lifeBeforeLoop + 11

  -- 2. `Core.deliverStepOutcomeToInterp?` walks past `.seqRest` to enclosing `.bindClose` and merges overrides.
  let blueWallDef : CardDef := creature "P6BlueWall" (ManaCost.ofColor .blue) #[.wall] 0 4
  let gOv0 := addPermanent (addPermanent gBase bear p1 p1) blueWallDef p0 p0
  let targetBearId := (gOv0.permanentsOf p1).find? (·.name == bear.name) |>.get!.id
  let srcWallId := (gOv0.permanentsOf p0).find? (·.name == blueWallDef.name) |>.get!.id
  let lifeBeforeOv := (gOv0.player p0).life
  let excessAndColorInstr : Instruction :=
    .bind ⟨0⟩
      (.seq #[
        .seq #[
          .damage (.deal .this (.objects (.target 0)) (.const 5) { trackExcess := true }),
          .player (.choose .you .color)
        ],
        .life (.gain .you (.const 1))
      ])
      (.seq #[
        .life (.gain .you (.stepMetric .excessDamage ⟨0⟩)),
        .ifCond (.exists (.inZones .battlefield (.hasColor (.fromStep ⟨0⟩))))
          (.life (.gain .you (.const 10)))
          .noop
      ])
  let gOvAsk :=
    gOv0.runInstruction
      { controller := p0, sourceId := some srcWallId, targets := #[.permanent targetBearId],
        targetSlots := #[#[.permanent targetBearId]] }
      excessAndColorInstr
  let topIsSeqRest :=
    match gOvAsk.topInterp? with
    | some st =>
      (match st.stack.back? with | some (.seqRest ..) => true | _ => false) &&
      st.stack.any fun | .bindClose _ _ _ _ (some ov) => ov.excessDamage == 3 | _ => false
    | none => false
  -- Choose blue (mode 1): must walk past `.seqRest`, merge `chosenColor? := some .blue` with `excessDamage := 3`,
  -- run `+1` from `.seqRest`, then `+3` (excess) and `+10` (blue permanent matches chosen color) = `+14` life!
  let gOvDone := mustApply gOvAsk p0 (.chooseMode 1)
  -- Also verify `.parity`, `.subtype`, and `.player` merge with a pre-existing `excessDamage` override under `.seqRest`.
  let gMergeDirect0 :=
    gOv0.pushTask (.interp {
      ctx := { controller := p0 }
      queue := #[]
      stack := #[
        .bindClose ⟨0⟩ gOv0.events.size ⟨1⟩ .noop (some { excessDamage := 4 }),
        .seqRest #[.noop] 0 false
      ]
    })
  let mergedParityOk :=
    match gMergeDirect0.deliverStepOutcomeToInterp? { chosenParity? := some true, succeeded := true } with
    | some g1 =>
      match g1.topInterp? with
      | some st =>
        st.stack.any fun
          | .bindClose _ _ _ _ (some ov) => ov.excessDamage == 4 && ov.chosenParity? == some true && ov.succeeded
          | _ => false
      | none => false
    | none => false
  let deliverMergeOk :=
    (match gOvAsk.pending with | .resolutionChoice q (.chooseOption (.color 0 none _ _)) => q == p0 | _ => false) &&
    topIsSeqRest &&
    gOvDone.pending == .none &&
    (gOvDone.player p0).life == lifeBeforeOv + 14 &&
    mergedParityOk

  -- 3. `shiftInstrTargetSlots` completeness + own-target preservation (direct AST + end-to-end 2-mode spell).
  let diePat0 : TriggerPattern := .zoneChange (.sameAs (.target 0)) .battlefield .graveyard none none
  let diePat1 : TriggerPattern := .zoneChange (.sameAs (.target 1)) .battlefield .graveyard none none
  let creTargetSlot : TargetSlot := { domain := .object .battlefield (.hasType .creature) }
  let targetedPingAb : ActivatedAbility := {
    cost := CostSpec.tapOnly
    effect := {
      targets := TargetSpec.single creTargetSlot
      body := .damage (.deal .this (.targetSlot 0) (.const 1))
    }
    costReductions := #[{ amount := .const 1, condition? := some (.forAll (.target 0) (.hasType .creature)) }]
  }
  let untargetedGainAb : ActivatedAbility := {
    cost := CostSpec.tapOnly
    effect := { body := .life (.gain .you (.objectStat .power (.target 0))) }
  }
  let targetedTrigAb : TriggeredAbility := {
    word := .when
    pattern := diePat0
    effect := {
      targets := TargetSpec.single creTargetSlot
      body := .damage (.deal .this (.targetSlot 0) (.const 2))
    }
  }
  let untargetedTrigAb : TriggeredAbility := {
    word := .when
    pattern := diePat0
    effect := { body := .life (.gain .you (.objectStat .power (.target 0))) }
  }
  let shiftAstOk :=
    -- (a) `TriggeredAbility.pattern` + targeted vs untargeted body + reflexive `xBound?`:
    (match shiftInstrTargetSlots 1 (.queueReflexiveTrigger {
        word := .when, pattern := diePat0
        effect := {
          targets := { slots := #[{
            domain := .object .battlefield (.hasType .creature)
            count := .upToX
            xBound? := some (.objectStat .power (.target 0))
          }] }
          body := .damage (.deal .this (.targetSlot 0) (.const 1))
        }
      }) with
      | .queueReflexiveTrigger ab =>
        ab.pattern == diePat1 &&
        ab.effect.targets.slots[0]?.bind (·.xBound?) == some (.objectStat .power (.target 1)) &&
        ab.effect.body == .damage (.deal .this (.targetSlot 0) (.const 1))
      | _ => false) &&
    -- (b) `DelayedTriggerSpec.pattern` + untargeted body shifted, targeted body preserved:
    (match shiftInstrTargetSlots 1 (.installEffect (.createDelayedTrigger {
        pattern := diePat0
        effect := { body := .moveZone (.target 0) .exile .exile {} }
      })) with
      | .installEffect (.createDelayedTrigger dt) =>
        dt.pattern == diePat1 && dt.effect.body == .moveZone (.target 1) .exile .exile {}
      | _ => false) &&
    -- (c) `MoveChoiceSpec.groupConstraint?` and `SearchLibrarySpec.groupConstraint?`:
    (match shiftInstrTargetSlots 1 (.moveZone (.inZones .yourGraveyard .anyObject) (.battlefield (.player .you)) .put
        { choice? := some { groupConstraint? := some (.totalManaValueAtMost (.objectStat .power (.target 0))) } }) with
      | .moveZone _ _ _ mods =>
        mods.choice?.bind (·.groupConstraint?) == some (.totalManaValueAtMost (.objectStat .power (.target 1)))
      | _ => false) &&
    (match shiftInstrTargetSlots 1 (.player (.searchLibrary {
        groupConstraint? := some (.totalManaValueAtMost (.objectStat .power (.target 0)))
      })) with
      | .player (.searchLibrary sp) =>
        sp.groupConstraint? == some (.totalManaValueAtMost (.objectStat .power (.target 1)))
      | _ => false) &&
    -- (d) `PlayerOp.addMana` `ManaProductionSpec`:
    (match shiftInstrTargetSlots 1 (.player (.addMana .you {
        spec := .sequence #[(.colored .green, .objectStat .power (.target 0))]
      })) with
      | .player (.addMana _ ms) =>
        ms.spec == .sequence #[(.colored .green, .objectStat .power (.target 1))]
      | _ => false) &&
    -- (e) `MoveMods.enterKeywords` & `EnterMods.grantKeywordsUntilEot`:
    (match shiftInstrTargetSlots 1 (.moveZone (.target 0) (.battlefield (.player .you)) .put
        { enterKeywords := #[.ward (CostSpec.ofItems #[.payLife (.objectStat .power (.target 0))])] }) with
      | .moveZone _ _ _ mods =>
        mods.enterKeywords == #[.ward (CostSpec.ofItems #[.payLife (.objectStat .power (.target 1))])]
      | _ => false) &&
    (match shiftInstrTargetSlots 1 (.create (.tokens .you (.const 1) (.predefined .treasure)
        { grantKeywordsUntilEot := #[.landwalk (.sameAs (.target 0))] })) with
      | .create (.tokens _ _ _ em) =>
        em.grantKeywordsUntilEot == #[.landwalk (.sameAs (.target 1))]
      | _ => false) &&
    -- (f) `ContinuousModification.grantActivated` / `grantTriggered` / `grantStatic` / `grantKeywords`,
    --     preserving own `.target 0` on targeted granted abilities while shifting outer references:
    (match shiftInstrTargetSlots 1 (.installEffect (.applyContinuous .untilEndOfTurn (.target 0)
        (.all #[
          .grantActivated #[targetedPingAb, untargetedGainAb],
          .grantTriggered #[targetedTrigAb, untargetedTrigAb],
          .grantStatic #[.continuous none { zones := .battlefield, pred := .sameAs (.target 0) }
            (.modifyPT (.const 1) (.const 1))],
          .grantKeywords #[.protection (.quality (.sameAs (.target 0)))]
        ]))) with
      | .installEffect (.applyContinuous _ (.target 1) (.all #[
          .grantActivated #[a1, a2],
          .grantTriggered #[t1, t2],
          .grantStatic #[.continuous none sc _],
          .grantKeywords #[.protection (.quality (.sameAs (.target 1)))]
        ])) =>
        a1 == targetedPingAb &&
        a2.effect.body == .life (.gain .you (.objectStat .power (.target 1))) &&
        t1.pattern == diePat1 && t1.effect.body == targetedTrigAb.effect.body &&
        t2.pattern == diePat1 && t2.effect.body == .life (.gain .you (.objectStat .power (.target 1))) &&
        sc.pred == .sameAs (.target 1)
      | _ => false) &&
    -- (g) `CustomTokenSpec` & `EmblemSpec`:
    (match shiftInstrTargetSlots 1 (.create (.emblem .you {
        triggeredAbilities := #[targetedTrigAb]
        activatedAbilities := #[targetedPingAb, untargetedGainAb]
      })) with
      | .create (.emblem _ emb) =>
        emb.triggeredAbilities[0]?.map (·.pattern) == some diePat1 &&
        emb.triggeredAbilities[0]?.map (·.effect.body) == some targetedTrigAb.effect.body &&
        emb.activatedAbilities[0]? == some targetedPingAb &&
        emb.activatedAbilities[1]?.map (·.effect.body) ==
          some (.life (.gain .you (.objectStat .power (.target 1))))
      | _ => false)

  -- End-to-end 2-mode spell resolution (`chosenModes := #[0, 1]`):
  -- Mode 1 targets `creA` (1/1, slot 0); Mode 2 targets `creB` (4/4, shifted to slot 1).
  let creADef : CardDef := creature "P6OneOne" ManaCost.empty #[.elf] 1 1
  let creBDef : CardDef := creature "P6FourFour" ManaCost.empty #[.beast] 4 4
  let gMod0 := addPermanent (addPermanent gBase creADef p0 p0) creBDef p0 p0
  let creAId := (gMod0.permanentsOf p0).find? (·.name == creADef.name) |>.get!.id
  let creBId := (gMod0.permanentsOf p0).find? (·.name == creBDef.name) |>.get!.id
  let modalInstr : Instruction :=
    .chooseModes {
      minModes := .const 2, maxModes := .const 2
      modes := #[
        { targets := TargetSpec.single creTargetSlot
          body := .permanent (.setTapped (.target 0) true) },
        { targets := TargetSpec.single creTargetSlot
          body := .seq #[
            .player (.addMana .you { spec := .sequence #[(.colored .green, .objectStat .power (.target 0))] }),
            .installEffect (.createDelayedTrigger {
              pattern := diePat0
              effect := Effect.gainLife 1
            }),
            .installEffect (.applyContinuous .untilEndOfTurn (.target 0) (.grantActivated #[targetedPingAb]))
          ] }
      ]
    }
  let gModRes :=
    ((gMod0.change (.pushContinuationFrame { resolvingModes := some #[0, 1] })).runInstruction
      { controller := p0, targets := #[.permanent creAId, .permanent creBId] }
      modalInstr).change .popContinuationFrame
  let greenPool := ((gModRes.player p0).manaPool.units.filter (·.mana == .colored .green)).size
  let delayedPatShifted :=
    gModRes.delayedTriggers.any fun dt =>
      match dt.kind with
      | .generic pat .. => pat == diePat1
      | _ => false
  let creBGainedPing :=
    (gModRes.activatedAbilitiesOf (gModRes.object! creBId)).any (·.effect.body == targetedPingAb.effect.body)
  let creADidNotGainPing :=
    !(gModRes.activatedAbilitiesOf (gModRes.object! creAId)).any (·.effect.body == targetedPingAb.effect.body)
  let modalEndToEndOk :=
    (gModRes.object! creAId).status.tapped &&
    !(gModRes.object! creBId).status.tapped &&
    greenPool == 4 &&
    delayedPatShifted &&
    creBGainedPing &&
    creADidNotGainPing

  mustHold "p6r_discoverDirect" discoverDirectOk &&
  mustHold "p6r_discoverLoopResume" discoverLoopResumeOk &&
  mustHold "p6r_deliverMerge" deliverMergeOk &&
  mustHold "p6r_shiftAst" shiftAstOk &&
  mustHold "p6r_modalEndToEnd" modalEndToEndOk &&
  mustHold "p6r.replay" (replayOk #[gDiscAsk, gDiscDone, gDiscLoopAsk, gDiscLoopDone, gOvAsk, gOvDone, gModRes])

end Phase6ReviewRegressions

/-! ### Phase 7 Regressions: single Layer-3 application invariant across non-idempotent
chained text changes, authoritative `evalLayer6Aux` CR 613.8 dependency + CR 613.7c
keyword-counter timestamp ordering, `replaceTokenBatchesChoice` `.replaceTokens`
`CustomTokenSpec.abilities` preservation and `.extraTokenWith` non-Treasure /
`extraCount > 1` / non-Food `triggerPred`, and error-returning `declareAttackers` /
`declareBlockers` without panics -/
section Phase7Regressions

#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let mustHold (label : String) (ok : Bool) : Bool :=
    if ok then true else panic! s!"Phase 7 regression guard failed: {label}"
  let replayOk (gs : Array Game) : Bool :=
    gs.all fun g => Game.replayEvents g.events == g

  -- 1. Non-idempotent chained Layer-3 text changes (`#[Goblin→Bear, Elf→Goblin]`):
  --    Under a single Layer-3 application, `Elf` becomes `Goblin` (NOT `Bear`!).
  --    Double-applying Layer 3 in `triggerModesOf`, `targetSpecOf`, or `resolveTop`
  --    would turn `Elf` → `Goblin` → `Bear`.
  let mode0ElfPump : Effect := {
    targets := .ofDomain (.object .battlefield (ObjectPred.andAll #[.hasSubtype (.literal .elf), .hasType .creature])) (.exact 1)
    body := .installEffect (.applyContinuous .untilEndOfTurn (.target 0) (.modifyPT (.const 2) (.const 2)))
  }
  let mode1ElfToken : Effect := {
    body := .create (.tokens .you (.const 1) (.custom {
      types := #[.creature], subtypes := #[.elf], colors := ColorSet.singleton .green,
      power? := some (.const 1), toughness? := some (.const 1), abilities := #[]
    }))
  }
  let l3ModalDef : CardDef := {
    bear with
    name := "P7 L3 Modal Source"
    subtypes := #[.wizard]
    triggeredAbilities := #[
      TriggeredAbility.mkModal .thisEnters #[mode0ElfPump, mode1ElfToken]
    ]
  }
  let goblinDef : CardDef := creature "P7 Goblin" ManaCost.empty #[.goblin] 1 1
  let gL3Base :=
    addPermanent (addPermanent (insertObject miniAfterDraw l3ModalDef p0 (.hand p0)) goblinDef p0 p0) bear p0 p0
  let srcHandId := (gL3Base.player p0).hand.back!
  let gobId := (gL3Base.permanentsOf p0).find? (·.name == goblinDef.name) |>.get!.id
  let bearId := (gL3Base.permanentsOf p0).find? (·.name == bear.name) |>.get!.id
  -- Install Goblin→Bear FIRST (earlier timestamp), then Elf→Goblin SECOND (later timestamp):
  let gL3Setup :=
    (gL3Base.createEffect
      (.layered (.permanentsOfSubtype p0 .wizard) (.text (.replaceCreatureType .goblin .bear)) .indefinite)
      (cause := some testCause)).createEffect
      (.layered (.permanentsOfSubtype p0 .wizard) (.text (.replaceCreatureType .elf .goblin)) .indefinite)
      (cause := some testCause)
  let (gL3Put, srcPermId) := gL3Setup.putOntoBattlefield srcHandId p0 (cause := some testCause)
  let srcPerm := gL3Put.object! srcPermId
  -- (a) `triggeredAbilities` applies the chain ONCE: Elf → Goblin (not Bear).
  let trigAbL3 := (gL3Put.triggeredAbilities srcPerm)[0]!
  let abModesOk :=
    match trigAbL3.effect.body with
    | .chooseModes ms =>
      ms.modes[0]!.targets ==
        .ofDomain (.object .battlefield (ObjectPred.andAll #[.hasSubtype (.literal .goblin), .hasType .creature])) (.exact 1) &&
      ms.modes[1]!.body == .create (.tokens .you (.const 1) (.custom {
        types := #[.creature], subtypes := #[.goblin], colors := ColorSet.singleton .green,
        power? := some (.const 1), toughness? := some (.const 1), abilities := #[]
      }))
    | _ => false
  -- (b) Put trigger on stack and verify `triggerModesOf` + `targetSpecOf` + legal targets:
  let gL3Trig := gL3Put.receivePriority p0
  let trigStackId := gL3Trig.stack[0]!.objectId
  let trigStackObj := gL3Trig.object! trigStackId
  let stackedModes := gL3Trig.triggerModesOf trigStackObj
  let triggerModesOnceOk :=
    stackedModes.size == 2 &&
    stackedModes[0]!.targetSpec ==
      .ofDomain (.object .battlefield (ObjectPred.andAll #[.hasSubtype (.literal .goblin), .hasType .creature])) (.exact 1)
  let gL3Mode0 := mustApply gL3Trig p0 (.chooseMode 0)
  let mode0Obj := gL3Mode0.object! trigStackId
  let mode0Spec := gL3Mode0.targetSpecOf mode0Obj
  let mode0Legal := gL3Mode0.legalTargetsForSpec p0 mode0Spec (some srcPermId) (stackSelfId := some trigStackId)
  let targetSpecOnceOk :=
    mode0Spec ==
      .ofDomain (.object .battlefield (ObjectPred.andAll #[.hasSubtype (.literal .goblin), .hasType .creature])) (.exact 1) &&
    mode0Legal.contains (.permanent gobId) &&
    !mode0Legal.contains (.permanent bearId)
  -- (c) Choose mode 1 and resolve via `resolveTop`: creates a Goblin token (NOT Bear)!
  let gL3Mode1 := mustApply gL3Trig p0 (.chooseMode 1)
  let gL3Res := gL3Mode1.resolveTop
  let createdGobTok := gL3Res.battlefield.any fun o =>
    o.printed.isToken && gL3Res.hasSubtype o .goblin && !gL3Res.hasSubtype o .bear
  let createdBearTok := gL3Res.battlefield.any fun o =>
    o.printed.isToken && gL3Res.hasSubtype o .bear
  let layer3OnceOk := abModesOk && triggerModesOnceOk && targetSpecOnceOk && createdGobTok && !createdBearTok

  -- 2. Authoritative `evalLayer6Aux`: CR 613.7c keyword-counter timestamp ordering + CR 613.8 dependency.
  let gL6a0 := addPermanent miniAfterDraw bear p0 p0
  let cId := (gL6a0.permanentsOf p0).find? (·.name == bear.name) |>.get!.id
  -- Flying counter (T1) -> lose all abilities (T2 > T1) -> trample counter (T3 > T2):
  let gL6a1 := gL6a0.recordPutCounters cId .flying 1 (some p0) (cause := some testCause)
  let gL6a2 := gL6a1.createEffect (.layered (.objects #[cId]) (.abilities {} .all) .indefinite) (cause := some testCause)
  let gL6a3 := gL6a2.recordPutCounters cId .trample 1 (some p0) (cause := some testCause)
  let cObjA := gL6a3.object! cId
  let snapA := gL6a3.snapshot cObjA
  let l6CounterTsOk :=
    !gL6a3.hasFlying cObjA &&
    gL6a3.hasTrample cObjA &&
    !snapA.keywords.contains Keyword.flying &&
    snapA.keywords.contains Keyword.trample
  -- CR 613.8 dependency: (T1) creatures without flying gain lifelink; (T2 > T1) gains flying.
  -- T1 depends on T2, so T2 applies first and T1 does NOT grant lifelink:
  let gL6b1 := gL6a0.createEffect
    (.layered (.creaturesWithout #[Keyword.flying]) (.abilities { keywords := #[Keyword.lifelink] } .none) .indefinite)
    (cause := some testCause)
  let gL6b2 := gL6b1.createEffect
    (.layered (.objects #[cId]) (.abilities { keywords := #[Keyword.flying] } .none) .indefinite)
    (cause := some testCause)
  let cObjB := gL6b2.object! cId
  let snapB := gL6b2.snapshot cObjB
  let l6DepOk :=
    gL6b2.hasFlying cObjB &&
    !gL6b2.hasLifelink cObjB &&
    snapB.keywords.contains Keyword.flying &&
    !snapB.keywords.contains Keyword.lifelink

  -- 3. `replaceTokenBatchesChoice` fixes:
  --    (a) `.replaceTokens` preserves `CustomTokenSpec.abilities`
  --    (b) `.extraTokenWith` honors non-Treasure token spec, `extraCount > 1`, and non-Food `triggerPred`
  let tapGainLifeAb : ActivatedAbility := {
    cost := CostSpec.ofItems #[.tapSelf]
    effect := Effect.gainLife 1
  }
  let repTokPermDef : CardDef := {
    name := "P7 Token Replacer"
    types := #[.enchantment]
    staticAbilities := #[
      .replacement none (.replaceTokens .you (.hasSubtype (.literal .goblin)) (.custom {
        types := #[.creature], subtypes := #[.dragon], colors := ColorSet.singleton .red,
        power? := some (.const 2), toughness? := some (.const 2),
        abilities := #[.activated tapGainLifeAb]
      })),
      .replacement none (.extraTokenWith .you (.hasSubtype (.literal .elf)) (.predefined .clue) 2)
    ]
  }
  let gTok0 := addPermanent miniAfterDraw repTokPermDef p0 p0
  let (gTok1, _) := gTok0.createToken p0
    { name := "Goblin", types := #[.creature], subtypes := #[.goblin], isToken := true,
      power := some (.fixed 1), toughness := some (.fixed 1) } (cause := some testCause)
  let dragonTok? := (gTok1.permanentsOf p0).find? fun o => o.printed.isToken && gTok1.hasSubtype o .dragon
  let replacePreservesAbOk :=
    match dragonTok? with
    | some dt => (gTok1.activatedAbilitiesOf dt).any (·.effect.body == tapGainLifeAb.effect.body)
    | none => false
  let (gTok2, _) := gTok0.createToken p0
    { name := "Elf", types := #[.creature], subtypes := #[.elf], isToken := true,
      power := some (.fixed 1), toughness := some (.fixed 1) } (cause := some testCause)
  let elfCnt := ((gTok2.permanentsOf p0).filter fun o => o.printed.isToken && gTok2.hasSubtype o .elf).size
  let clueCnt := ((gTok2.permanentsOf p0).filter fun o => o.printed.isToken && gTok2.hasSubtype o .clue).size
  let treasCnt := ((gTok2.permanentsOf p0).filter fun o => o.printed.isToken && gTok2.hasSubtype o .treasure).size
  let (gTok3, _) := gTok0.createToken p0
    { name := "Bear", types := #[.creature], subtypes := #[.bear], isToken := true,
      power := some (.fixed 2), toughness := some (.fixed 2) } (cause := some testCause)
  let nonMatchClueCnt := ((gTok3.permanentsOf p0).filter fun o => o.printed.isToken && gTok3.hasSubtype o .clue).size
  let extraTokOk := elfCnt == 1 && clueCnt == 2 && treasCnt == 0 && nonMatchClueCnt == 0

  -- 4. `declareAttackers` / `declareBlockers` return `.error` (no panic) on nonexistent or duplicate IDs.
  let hasteBearDef : CardDef := { bear with name := "P7 Haste Bear", keywords := #[Keyword.haste] }
  let gComb0 := addPermanent (addPermanent miniAfterDraw hasteBearDef p0 p0) hero p1 p1
  let atkId := ((gComb0.permanentsOf p0).find? (fun (o : GameObject) => o.name == hasteBearDef.name)).get!.id
  let blkId := ((gComb0.permanentsOf p1).find? (fun (o : GameObject) => o.name == hero.name)).get!.id
  let gCombReady := skipToPending gComb0 .declareAttackers 40
  let missingAtkErr :=
    match gCombReady.apply p0 (.declareAttackers #[⟨999999⟩]) with
    | .error _ => true
    | .ok _ => false
  let dupAtkErr :=
    match gCombReady.apply p0 (.declareAttackers #[atkId, atkId]) with
    | .error _ => true
    | .ok _ => false
  let gBlkPrompt := skipToPending (mustApply gCombReady p0 (.declareAttackers #[atkId])) .declareBlockers 20
  let missingBlkErr :=
    match gBlkPrompt.apply p1 (.declareBlockers #[(⟨999999⟩, atkId)]) with
    | .error _ => true
    | .ok _ => false
  let missingBlkTargetErr :=
    match gBlkPrompt.apply p1 (.declareBlockers #[(blkId, ⟨999999⟩)]) with
    | .error _ => true
    | .ok _ => false
  let combatValidationOk := missingAtkErr && dupAtkErr && missingBlkErr && missingBlkTargetErr

  mustHold "p7_layer3Once" layer3OnceOk &&
  mustHold "p7_l6CounterTs" l6CounterTsOk &&
  mustHold "p7_l6Dep" l6DepOk &&
  mustHold "p7_replacePreservesAb" replacePreservesAbOk &&
  mustHold "p7_extraTok" extraTokOk &&
  mustHold "p7_combatValidation" combatValidationOk &&
  mustHold "p7.replay" (replayOk #[gL3Mode0, gL3Res, gL6a3, gL6b2, gTok1, gTok2, gTok3, gBlkPrompt])

end Phase7Regressions

/-! ### Phase 8 Regressions: `ProposedSpell.effectiveFaceAndCost` & repeatable alt costs,
`AlternativeCastChoice` separation (Morph/Impending vs Kicker), `beamMeUpCreature` reservation,
`CostPick.isBfSacRemoval` on `.removeCounters` vs `.sacrifice`, Crew `effectiveCrewPower`
multiplier & negative-power clamping in `Agent` / `ManaSolver`, non-greedy `solveTwobridsPay`,
and `ManaSolver` flow planner / binary-searched `maxAffordableX` / exact `O(|P|)` forced-source
probing on >20 sources -/
section Phase8Regressions

#guard
  let p0 : PlayerId := ⟨0⟩
  let g0 := emptyHand miniAfterDraw p0

  -- 1. `applyRepeatableCostToProposed` preserves Sneak & Beam Me Up alt costs (`effectiveFaceAndCost`):
  let sneakSquadDef : CardDef := {
    creature "P8 SneakSquad" (ManaCost.ofGeneric 5) #[.ninja] 3 3 with
    keywords := #[.sneak (CostSpec.ofGeneric 1), .squad (CostSpec.ofGeneric 2)]
  }
  let hasteBearDef : CardDef := { bear with name := "P8 UnblockedAtk", keywords := #[Keyword.haste] }
  let gSn0 := insertObject (addPermanent g0 hasteBearDef p0 p0) sneakSquadDef p0 (.hand p0)
  let snAtkId := (gSn0.permanentsOf p0).find? (·.name == hasteBearDef.name) |>.get!.id
  let snCardId := (gSn0.player p0).hand.back!
  let gSnStep1 := skipToPending gSn0 .declareAttackers 40
  let gSnStep2 := skipToPending (mustApply gSnStep1 p0 (.declareAttackers #[snAtkId])) .declareBlockers 20
  let gSnNoBlk := mustApply gSnStep2 ⟨1⟩ (.declareBlockers #[])
  let gSnProp := mustApply gSnNoBlk p0 (.castWithSneak snCardId snAtkId)
  let gSnSquad1 := mustApply gSnProp p0 (.announceRepeatableCost 1)
  let bmuRepDef : CardDef := {
    name := "P8 BmuReplicate", manaCost := ManaCost.ofGeneric 5, types := #[.sorcery]
    keywords := #[.beamMeUp (CostSpec.ofGeneric 1), .replicate (CostSpec.ofGeneric 2)]
    spellAbility := some { effect := Effect.gainLife 1 }
  }
  let gBr0 := addPermanent (insertObject g0 bmuRepDef p0 (.graveyard p0)) bear p0 p0
  let brBearId := (gBr0.permanentsOf p0).find? (·.name == bear.name) |>.get!.id
  let brCardId := (gBr0.player p0).graveyard.back!
  let gBrProp := mustApply gBr0 p0 (.castWithBeamMeUp brCardId brBearId)
  let gBrRep1 := mustApply gBrProp p0 (.announceRepeatableCost 1)
  let altRepeatableOk :=
    gSnProp.pending == .chooseRepeatableCost p0 .squad &&
    gSnSquad1.proposedSpell.any (fun pr => pr.cost.manaValue == 3 && pr.timesSquad == 1) &&
    gBrProp.pending == .chooseRepeatableCost p0 .replicate &&
    gBrRep1.proposedSpell.any (fun pr => pr.cost.manaValue == 3 && pr.timesReplicate == 1)

  -- 2. `AlternativeCastChoice` separation (Impending + Kicker on the same card; `prop.kicked` stays false):
  let impKickDef : CardDef := {
    creature "P8 ImpKick" (ManaCost.ofGeneric 5) #[.avatar] 4 4 with
    types := #[.enchantment, .creature]
    keywords := #[.impending 3 (CostSpec.ofGeneric 1), .kicker (CostSpec.ofGeneric 2)]
  }
  let gIk0 := (insertObject g0 impKickDef p0 (.hand p0)).record
    (GameEvent.manaAdded g0.turnNumber p0 #[{ mana := .colorless }])
  let ikCardId := (gIk0.player p0).hand.back!
  let ikPriOk := gIk0.hasGameStatePriorityAction p0
  let gIkProp := mustApply gIk0 p0 (.cast ikCardId)
  let gIkImp := mustApply gIkProp p0 (.announceAlternativeCast true)
  let gIkDeclImp := mustApply gIkProp p0 (.announceAlternativeCast false)
  let gIkKicked := mustApply gIkDeclImp p0 (.announceKicker true)
  let altChoiceSepOk :=
    ikPriOk &&
    gIkProp.pending == .chooseAlternativeCast p0 .impending &&
    gIkImp.proposedSpell.any (fun pr =>
      pr.chosenAltCast == some .impending && !pr.kicked && pr.cost.manaValue == 1) &&
    gIkDeclImp.pending == .chooseKicker p0 &&
    gIkKicked.proposedSpell.any (fun pr =>
      pr.chosenAltCast == none && pr.kicked && pr.cost.manaValue == 7)

  -- 3. `beamMeUpCreature` battlefield-removal reservation & `CostPick.isBfSacRemoval`
  --    (`.removeCounters` allowed, self-sacrifice & altar-sacrifice blocked, plain `{T}` allowed):
  let elfDorkDef : CardDef := {
    creature "P8 ElfDork" (ManaCost.ofColor .green) #[.elf] 1 1 with
    keywords := #[Keyword.haste]
    activatedAbilities := #[
      ActivatedAbility.manaAbility (.sequence #[(.colored .green, .const 1)]),
      { cost := CostSpec.ofItems #[.tapSelf, .sacrifice (.exact 1) .self]
        effect := { body := Instruction.addMana { spec := .sequence #[(.colored .red, .const 1)] } } }
    ]
  }
  let bmuPlainDef : CardDef := {
    name := "P8 BmuPlain", manaCost := ManaCost.ofGeneric 5, types := #[.sorcery]
    keywords := #[.beamMeUp (CostSpec.ofMana (ManaCost.ofColor .green))]
    spellAbility := some { effect := Effect.gainLife 1 }
  }
  let sacManaArtDef : CardDef := {
    name := "P8 SacAltar", types := #[.artifact]
    activatedAbilities := #[{
      cost := CostSpec.ofItems #[.sacrifice (.exact 1) (.filter (.all #[.hasType .creature, .controlledBy .you]))]
      effect := { body := Instruction.addMana { spec := .sequence #[(.colored .green, .const 1)] } }
    }]
  }
  let remCtrManaArtDef : CardDef := {
    name := "P8 CtrExtractor", types := #[.artifact]
    activatedAbilities := #[{
      cost := CostSpec.ofItems #[.removeCounters (.exact 1) (some .plusOnePlusOne)
        (.filter (.all #[.hasType .creature, .controlledBy .you]))]
      effect := { body := Instruction.addMana { spec := .sequence #[(.colored .green, .const 1)] } }
    }]
  }
  let gBmuRes0 := addPermanent (insertObject g0 bmuPlainDef p0 (.graveyard p0)) elfDorkDef p0 p0
  let elfId := (gBmuRes0.permanentsOf p0).find? (·.name == elfDorkDef.name) |>.get!.id
  let gBmuRes1 := gBmuRes0.recordPutCounters elfId .plusOnePlusOne 1 (some p0) (cause := some testCause)
  let gBmuSac0 := addPermanent gBmuRes1 sacManaArtDef p0 p0
  let bmuCardId := (gBmuSac0.player p0).graveyard.back!
  let gBmuSacProp := mustApply gBmuSac0 p0 (.castWithBeamMeUp bmuCardId elfId)
  let plainTapAllowedOk := (gBmuSacProp.apply p0 (.tapForMana elfId (.colored .green))).isOk
  let selfSacReservedErr :=
    match gBmuSacProp.apply p0 (.tapForMana elfId (.colored .red)) with
    | .error _ => true | .ok _ => false
  let sacArtId := (gBmuSacProp.permanentsOf p0).find? (·.name == sacManaArtDef.name) |>.get!.id
  let sacReservedErr :=
    match gBmuSacProp.apply p0 (.activateManaAbility sacArtId 0 #[.colored .green] #[elfId]) with
    | .error _ => true | .ok _ => false
  let gBmuCtr0 := addPermanent gBmuRes1 remCtrManaArtDef p0 p0
  let gBmuCtrProp := mustApply gBmuCtr0 p0 (.castWithBeamMeUp (gBmuCtr0.player p0).graveyard.back! elfId)
  let ctrArtId := (gBmuCtrProp.permanentsOf p0).find? (·.name == remCtrManaArtDef.name) |>.get!.id
  let ctrAllowedOk :=
    gBmuCtrProp.hasUsableNonPlainManaAbility p0 gBmuCtrProp.proposedSpell &&
    (gBmuCtrProp.apply p0 (.activateManaAbility ctrArtId 0 #[.colored .green] #[elfId])).isOk
  let beamReserveAndPickOk :=
    mustHold "p8_bmu_src" ((gBmuSacProp.manaSourcesForProposed p0 gBmuSacProp.proposedSpell.get!).any (fun (o, _) => o.id == elfId)) &&
    mustHold "p8_bmu_plainTap" plainTapAllowedOk &&
    mustHold "p8_bmu_selfSacErr" selfSacReservedErr &&
    mustHold "p8_bmu_noNonPlainSac" (!gBmuSacProp.hasUsableNonPlainManaAbility p0 gBmuSacProp.proposedSpell) &&
    mustHold "p8_bmu_sacErr" sacReservedErr &&
    mustHold "p8_bmu_ctrHasNonPlain" (gBmuCtrProp.hasUsableNonPlainManaAbility p0 gBmuCtrProp.proposedSpell) &&
    mustHold "p8_bmu_ctrActOk" (gBmuCtrProp.apply p0 (.activateManaAbility ctrArtId 0 #[.colored .green] #[elfId])).isOk &&
    ctrAllowedOk

  -- 4. Crew power multiplier (`effectiveCrewPower`) & negative-power clamping in `Agent` & `ManaSolver`:
  let vehDef : CardDef := {
    name := "P8 Crew4Veh", types := #[.artifact], subtypes := #[.vehicle]
    power := some (.fixed 5), toughness := some (.fixed 5)
    keywords := #[.crew 4]
  }
  let pilotDef : CardDef := {
    creature "P8 DoublePilot" (ManaCost.ofGeneric 2) #[.pilot] 2 2 with
    staticAbilities := #[.ruleModifying none (.game (.crewStationPowerMultiplier .self 2))]
  }
  let negBearDef : CardDef := { bear with name := "P8 NegBear" }
  let gCrew0 :=
    addPermanent (addPermanent (addPermanent g0 vehDef p0 p0) pilotDef p0 p0) negBearDef p0 p0
  let vehId := (gCrew0.permanentsOf p0).find? (·.name == vehDef.name) |>.get!.id
  let pilotObj := (gCrew0.permanentsOf p0).find? (·.name == pilotDef.name) |>.get!
  let negBearId := (gCrew0.permanentsOf p0).find? (·.name == negBearDef.name) |>.get!.id
  let gCrew1 := gCrew0.createEffect (.pump negBearId (-4) 0) (cause := some testCause)
  let negBearObj := gCrew1.object! negBearId
  let agentActVeh :=
    match Agent.choose gCrew1 p0 with
    | some (.activate sid _) => sid == vehId
    | _ => false
  -- Paid crew-cost activated ability (`{G}, Tap creatures with total power >= 4`):
  -- with 1 Elf mana dork + 2/2 double-power Pilot (effective crew power 4), tapping the Elf for `{G}`
  -- still preserves the Crew 4 post-mana cost via `effectiveCrewPowerInt`!
  let paidVehDef : CardDef := {
    name := "P8 PaidCrew4Veh", types := #[.artifact], subtypes := #[.vehicle]
    activatedAbilities := #[{
      cost := CostSpec.ofItems #[
        .mana (ManaCost.ofColor .green),
        .tapObjects (.totalPowerAtLeast (.const 4))
          (.all #[.otherThan .this, .hasType .creature, .tapped false, .controlledBy .you])
      ]
      effect := Effect.gainLife 1
    }]
  }
  let gPaidCrew0 :=
    addPermanent (addPermanent (addPermanent g0 paidVehDef p0 p0) pilotDef p0 p0) elfDorkDef p0 p0
  let paidVehId := (gPaidCrew0.permanentsOf p0).find? (·.name == paidVehDef.name) |>.get!.id
  let gPaidCrewProp := mustApply gPaidCrew0 p0 (.activate paidVehId 0)
  let paidCrewProp := gPaidCrewProp.proposedSpell.get!
  let crewMultiplierOk :=
    gCrew1.effectiveCrewPower pilotObj vehId == 4 &&
    gCrew1.effectiveCrewPower negBearObj vehId == 0 &&
    agentActVeh &&
    gPaidCrewProp.hasCostPreservingPaymentSubset (gPaidCrewProp.player p0).manaPool paidCrewProp.cost
      (gPaidCrewProp.manaSourcesForProposed p0 paidCrewProp)
      (gPaidCrewProp.proposedManaSpend paidCrewProp) (some (p0, paidCrewProp))

  -- 5. Non-greedy `Mana.solveTwobridsPay`: spends restricted `{R}`+`{G}` over plain `{W}` for `{2/W}`:
  let creaRestr : ManaSpendRestriction := .onlyForSpells (.hasType .creature)
  let twobridPool : ManaPool := {
    units := #[
      { mana := .colored .white },
      { mana := .colored .red, restriction := some creaRestr },
      { mana := .colored .green, restriction := some creaRestr }
    ]
  }
  let twobridCost : ManaCost := { symbols := #[.twobrid .white] }
  let creaSpend := ManaSpend.forSpell (types := #[.creature])
  let twobridNonGreedyOk :=
    match twobridPool.payUnits? twobridCost creaSpend with
    | some (rem, spent) =>
      spent.size == 2 &&
      spent.all (fun u => u.restriction == some creaRestr) &&
      rem.units == #[{ mana := .colored .white }]
    | none => false

  -- 6. `ManaSolver` flow planner (noncreature preference + `.combination`), binary-searched
  --    `maxAffordableX` on 25 lands, and exact `O(|P|)` forced-source probing on >20 sources:
  let combLandDef : CardDef := {
    name := "P8 SimicComb", types := #[.land]
    activatedAbilities := #[
      ActivatedAbility.manaAbility (.combination (.explicit #[.colored .blue, .colored .green]) (.const 2))
    ]
  }
  let gPlan0 := addPermanent (addPermanent g0 combLandDef p0 p0) elfDorkDef p0 p0
  let combId := (gPlan0.permanentsOf p0).find? (·.name == combLandDef.name) |>.get!.id
  let ugCost : ManaCost := { symbols := #[.colored .blue, .colored .green] }
  let planCombOk :=
    match gPlan0.planStandaloneManaPayment p0 ugCost with
    | some plan =>
      plan.steps.size == 1 && plan.steps[0]!.1.id == combId
    | none => false
  -- 25 Forests paying `{X}{G}` -> `maxAffordableX == 24`:
  let g25 := Id.run do
    let mut g := g0
    for _ in [0 : 25] do
      g := addPermanent g forest p0 p0
    return g
  let xGreenCost : ManaCost := { symbols := #[.x, .colored .green] }
  let maxX25Ok := g25.maxAffordableX p0 xGreenCost == 24
  -- 22 Forests + 1 Island + 1 Mountain (`n = 24 > 20`) paying `{U}{R}`:
  -- `uniquePayingSourceSet` finds exact forced 2-source set `{Island, Mountain}`!
  let g24Ur :=
    let g22 := Id.run do
      let mut g := g0
      for _ in [0 : 22] do
        g := addPermanent g forest p0 p0
      return g
    addPermanent (addPermanent g22 island p0 p0) mountain p0 p0
  let urCost : ManaCost := { symbols := #[.colored .blue, .colored .red] }
  let urSources := g24Ur.manaSources p0
  let forced24Ok :=
    urSources.size == 24 &&
    match g24Ur.uniquePayingSourceSet (g24Ur.player p0).manaPool urCost urSources with
    | some sub =>
      sub.size == 2 &&
      sub.any (fun (o, _) => o.name == "Island") &&
      sub.any (fun (o, _) => o.name == "Mountain")
    | none => false
  -- 22 Forests + 2 Islands (`n = 24 > 20`) paying `{U}`: NOT unique -> `none`:
  let g24UU :=
    let g22 := Id.run do
      let mut g := g0
      for _ in [0 : 22] do
        g := addPermanent g forest p0 p0
      return g
    addPermanent (addPermanent g22 island p0 p0) island p0 p0
  let nonUnique24Ok :=
    (g24UU.uniquePayingSourceSet (g24UU.player p0).manaPool (ManaCost.ofColor .blue) (g24UU.manaSources p0)).isNone

  mustHold "p8_altRepeatable" altRepeatableOk &&
  mustHold "p8_altChoiceSep" altChoiceSepOk &&
  mustHold "p8_beamReserveAndPick" beamReserveAndPickOk &&
  mustHold "p8_crewMultiplier" crewMultiplierOk &&
  mustHold "p8_twobridNonGreedy" twobridNonGreedyOk &&
  mustHold "p8_planComb" planCombOk &&
  mustHold "p8_maxX25" maxX25Ok &&
  mustHold "p8_forced24" forced24Ok &&
  mustHold "p8_nonUnique24" nonUnique24Ok &&
  mustHold "p8.replay" (replayOk #[gSnSquad1, gBrRep1, gIkImp, gIkKicked, gBmuSacProp, gBmuCtrProp, gCrew1, gPaidCrewProp])

end Phase8Regressions

/-! ### Phase 12 Regressions: Defect #7 Interactive `chooseObjects` Prompts,
Collision-Free Nested `VarId` Execution, and Declarative Kicker / Event-Amount /
Zero-Min Modal Target Validation -/
section Phase12Regressions

#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let mustHold (label : String) (ok : Bool) : Bool :=
    if ok then true else panic! s!"Phase 12 guard failed: {label}"
  let g0 := emptyHand miniAfterDraw p0
  let crA : CardDef := { bear with name := "P12 Bear A" }
  let crB : CardDef := { bear with name := "P12 Bear B" }
  let crC : CardDef := { bear with name := "P12 Bear C" }
  let artA : CardDef := { name := "P12 Relic A", types := #[.artifact] }
  let artB : CardDef := { name := "P12 Relic B", types := #[.artifact] }
  let enchA : CardDef := { name := "P12 Ench A", types := #[.enchantment] }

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
  let revealMoveOk :=
    revPromptSpecOk && revRevealedOk && revRejectDecline && revRejectTooMany && revMovedNonFirstOk

  -- 1b. `execMoveZone` filtered single sacrifice, multi-permanent sacrifice, and optional sacrifice.
  let gSac0 :=
    addPermanent (addPermanent (addPermanent (addPermanent (addPermanent g0 crA p0 p0) crB p0 p0) crC p0 p0) artA p0 p0) artB p0 p0
  let bfCrA := (gSac0.permanentsOf p0).find? (·.name == crA.name) |>.get!.id
  let bfCrB := (gSac0.permanentsOf p0).find? (·.name == crB.name) |>.get!.id
  let bfCrC := (gSac0.permanentsOf p0).find? (·.name == crC.name) |>.get!.id
  let bfArtA := (gSac0.permanentsOf p0).find? (·.name == artA.name) |>.get!.id
  let bfArtB := (gSac0.permanentsOf p0).find? (·.name == artB.name) |>.get!.id
  -- Filtered single sacrifice (1 artifact): uses interactive `chooseObjects` with `acceptSacrificeAlias`.
  let sacArtEff : Effect := {
    body := .moveZone (.inZones .battlefield (.all #[.controlledBy .you, .hasType .artifact])) .graveyard .sacrifice
      { choice? := some { chooser := .controller, count := .exact (.const 1) } }
  }
  let gSacArtP := gSac0.applyEffect p0 sacArtEff #[]
  let sacArtSpecOk :=
    match gSacArtP.pending with
    | .resolutionChoice who (.chooseObjects spec) =>
      who == p0 && spec.candidates == #[bfArtA, bfArtB] &&
      spec.policy == .range 1 1 false && spec.acceptSacrificeAlias && spec.liveZone? == some .battlefield
    | _ => false
  let sacArtRejectCr := !(gSacArtP.apply p0 (.sacrifice bfCrA)).isOk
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
  let sacFallbackOk :=
    sacArtSpecOk && sacArtRejectCr && sacArtRejectDecl && sacArtMovedOk &&
    sacTwoSpecOk && sacTwoRejectOne && sacTwoRejectThree && sacTwoMovedOk && sacOptDeclOk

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
  let generalMoveOk := linkSpecOk && linkMovedAndUnlinkedOk && linkDeclOk && linkLiveZoneGuardOk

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
  let tapUntapChoiceOk := tapSpecOk && tapRejectDecl && tapRejectThree && tapDoneOk && untapDoneOk

  -- 1e. `execPermanent` `assimilate` choice (`assimilateObjects`).
  let gAssim0 := insertObject (insertObject g0 crA p1 (.graveyard p1)) crB p1 (.graveyard p1)
  let gyOppA := (gAssim0.player p1).graveyard[0]!
  let gyOppB := (gAssim0.player p1).graveyard[1]!
  let assimEff : Effect := {
    body := .permanent (.assimilate (.inZones (.graveyardOf .opponents) (.hasType .creature))
      (some { chooser := .controller, count := .exact (.const 1) }) false)
  }
  let gAssimP := gAssim0.applyEffect p0 assimEff #[]
  let assimSpecOk :=
    match gAssimP.pending with
    | .resolutionChoice who (.chooseObjects spec) =>
      who == p0 && spec.candidates == #[gyOppA, gyOppB] &&
      spec.policy == .range 1 1 false && spec.liveZone? == some .graveyard
    | _ => false
  let assimRejectDecl := !(gAssimP.apply p0 .decline).isOk
  let gAssimDone := mustApply gAssimP p0 (.choosePermanents #[gyOppB])
  let assimDoneOk :=
    gAssimDone.pending == .none &&
    (gAssimDone.findObject? gyOppA).any (·.zone == .graveyard p1) &&
    (gAssimDone.permanentsOf p0).any fun o =>
      o.name == crB.name && o.status.plusOnePlusOne == 1 &&
      gAssimDone.isArtifact o && gAssimDone.hasSubtype o .borg
  let assimilateChoiceOk := assimSpecOk && assimRejectDecl && assimDoneOk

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

  mustHold "p12_revealMove" revealMoveOk &&
  mustHold "p12_sacFallback" sacFallbackOk &&
  mustHold "p12_generalMove" generalMoveOk &&
  mustHold "p12_tapUntapChoice" tapUntapChoiceOk &&
  mustHold "p12_assimilateChoice" assimilateChoiceOk &&
  mustHold "p12_var998" var998Ok &&
  mustHold "p12_var950" var950Ok &&
  mustHold "p12_kickerDecl" kickerDeclOk &&
  mustHold "p12_eventAmtDecl" eventAmtDeclOk &&
  mustHold "p12_modalDecl" modalDeclOk &&
  mustHold "p12.replay" (replayOk #[
    gRevDone, gSacArtDone, gSacTwoDone, gSacOptDecl, gLinkDone, gLinkDecl,
    gTapDone, gUntapDone, gAssimDone, g998Put, g998Decl, g950Acc, g950Decl,
    gKickRes, gEvt1Res, gEvt2Res, gFeastRes, gModZeroRes, gModTwoRes
  ])

end Phase12Regressions

/-! ### Phase 13 Regressions: Filtered & Reveal-First Hand/Tap Choices and Unified Modal Dispatch -/
section Phase13Regressions

#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let mustHold (label : String) (ok : Bool) : Bool :=
    if ok then true else panic! s!"Phase 13 guard failed: {label}"
  let g0 := emptyHand (emptyHand miniAfterDraw p0) p1
  let crA : CardDef := { bear with name := "P13 Bear A" }
  let crB : CardDef := { bear with name := "P13 Bear B" }
  let artA : CardDef := { name := "P13 Relic A", types := #[.artifact], manaCost := ManaCost.ofGeneric 2 }
  let artB : CardDef := { name := "P13 Relic B", types := #[.artifact], manaCost := ManaCost.ofGeneric 5 }
  let sorcA : CardDef := { name := "P13 Sorc A", types := #[.sorcery], manaCost := ManaCost.ofGeneric 1 }
  let landA : CardDef := { forest with name := "P13 Forest A" }
  let humanA : CardDef := creature "P13 Citizen A" (ManaCost.ofGeneric 1) #[.human] 1 1
  let humanB : CardDef := creature "P13 Citizen B" (ManaCost.ofGeneric 1) #[.human] 1 1

  -- 1a. Filtered discard (`ch.filter?`, non-trivial `objs` pred, and `ch.extremeMetric?`)
  --     when `cands.size > lo`: prompts via `chooseObjects` over matching candidates only,
  --     rejects non-matching hand cards, and accepts `.discard` alias.
  let gHand0 :=
    insertObject (insertObject (insertObject (insertObject g0 landA p0 (.hand p0)) crA p0 (.hand p0)) crB p0 (.hand p0)) artB p0 (.hand p0)
  let hLand := (gHand0.player p0).hand[0]!
  let hCrA := (gHand0.player p0).hand[1]!
  let hCrB := (gHand0.player p0).hand[2]!
  let hArtB := (gHand0.player p0).hand[3]!

  -- Via `ch.filter?`: discard 1 creature card.
  let filtDiscEff : Effect := {
    body := .moveZone (.inZones .yourHand .anyObject) .graveyard .discard
      { choice? := some { chooser := .controller, count := .exact (.const 1), filter? := some (.hasType .creature) } }
  }
  let gFiltP := gHand0.applyEffect p0 filtDiscEff #[]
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

  -- Via non-trivial `objs` predicate: discard 1 creature card with `ch.filter? == none`.
  let objPredDiscEff : Effect := {
    body := .moveZone (.inZones .yourHand (.hasType .creature)) .graveyard .discard
      { choice? := some { chooser := .controller, count := .exact (.const 1) } }
  }
  let gObjPredP := gHand0.applyEffect p0 objPredDiscEff #[]
  let objPredRejectLand := !(gObjPredP.apply p0 (.discard hLand)).isOk
  let gObjPredDone := mustApply gObjPredP p0 (.discard hCrA)
  let objPredOk :=
    (match gObjPredP.pending with
     | .resolutionChoice who (.chooseObjects spec) => who == p0 && spec.candidates == #[hCrA, hCrB]
     | _ => false) &&
    objPredRejectLand &&
    (gObjPredDone.followMovedToZone? hCrA (· == .graveyard p0)).isSome

  -- Via `ch.extremeMetric?`: discard card with highest mana value (tie between two 5-MV cards).
  let artB2 : CardDef := { artB with name := "P13 Relic B2" }
  let gExt0 := insertObject gHand0 artB2 p0 (.hand p0)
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

  -- 1b. Single-player range discard (`upTo` and `between`): honors `lo`/`hi` bounds and decline.
  let upToDiscEff : Effect := {
    body := .moveZone (.inZones .yourHand .anyObject) .graveyard .discard
      { choice? := some { chooser := .controller, count := .upTo (.const 2) } }
  }
  let gUpToDiscP := gHand0.applyEffect p0 upToDiscEff #[]
  let upToRejectThree := !(gUpToDiscP.apply p0 (.choosePermanents #[hLand, hCrA, hCrB])).isOk
  let gUpToDiscDecl := mustApply gUpToDiscP p0 .decline
  let gUpToDiscTwo := mustApply gUpToDiscP p0 (.choosePermanents #[hLand, hCrB])
  let betweenDiscEff : Effect := {
    body := .moveZone (.inZones .yourHand .anyObject) .graveyard .discard
      { choice? := some { chooser := .controller, count := .between (.const 1) (.const 2) } }
  }
  let gBetDiscP := gHand0.applyEffect p0 betweenDiscEff #[]
  let betRejectDecl := !(gBetDiscP.apply p0 .decline).isOk
  let betRejectThree := !(gBetDiscP.apply p0 (.choosePermanents #[hLand, hCrA, hCrB])).isOk
  let gBetDiscOne := mustApply gBetDiscP p0 (.discard hCrA)
  let filteredAndRangeDiscardOk :=
    filtSpecOk && filtRejectLand && filtRejectArt && filtDoneOk &&
    objPredOk && extOk &&
    upToRejectThree &&
    gUpToDiscDecl.pending == .none && (gUpToDiscDecl.player p0).hand.size == 4 &&
    gUpToDiscTwo.pending == .none && (gUpToDiscTwo.player p0).hand.size == 2 &&
    betRejectDecl && betRejectThree &&
    gBetDiscOne.pending == .none && (gBetDiscOne.followMovedToZone? hCrA (· == .graveyard p0)).isSome

  -- 2. `revealFirst` `.exile` & `.discard`: narrow predicates, counts != 1, and standard 1..1 parity.
  let gOppHand0 :=
    insertObject (insertObject (insertObject (insertObject (insertObject g0 landA p1 (.hand p1)) sorcA p1 (.hand p1)) crA p1 (.hand p1)) crB p1 (.hand p1)) artA p1 (.hand p1)
  let ohLand := (gOppHand0.player p1).hand[0]!
  let ohSorc := (gOppHand0.player p1).hand[1]!
  let ohCrA := (gOppHand0.player p1).hand[2]!
  let ohCrB := (gOppHand0.player p1).hand[3]!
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
  let revealFirstOk := revExCrOk && revEx2Ok && revDiscOk && stdRevLinkedOk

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

  -- 4. Arbitrary-arity `unusedThisTurn` (2 modes) and `unusedEver` (4 modes).
  let gModSrc0 := addPermanent g0 crA p0 p0
  let modSrcId := (gModSrc0.permanentsOf p0).find? (·.name == crA.name) |>.get!.id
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
  let gEa0 := addPermanent (addPermanent g0 crA p0 p0) crB p1 p1
  let eaSrcId := (gEa0.permanentsOf p0).find? (·.name == crA.name) |>.get!.id
  let eaOppCrId := (gEa0.permanentsOf p1).find? (·.name == crB.name) |>.get!.id
  let gEaStack := gEa0.putReflexiveTrigger p0 (some eaSrcId) synthEvtAmtEff (lastKnownPower := some 2)
  let gEaModes := mustApply (mustApply gEaStack p0 (.chooseMode 1)) p0 (.chooseMode 0)
  let gEaTgts := mustApply (mustApply gEaModes p0 (.target (.permanent eaOppCrId))) p0 (.target (.player p1))
  let gEaRes := gEaTgts.resolveTop
  let synthEvtAmtOk :=
    (match gEaStack.pending with | .resolutionChoice who (.chooseOption (.mode (.stackTrigger _ 0 2 #[]) ..)) => who == p0 | _ => false) &&
    (gEaRes.object! eaOppCrId).status.tapped &&
    (gEaRes.player p1).life == (gEa0.player p1).life - 3 &&
    GameEvent.dilemmasFaced gEaRes.events gEaRes.turnNumber p0 == 1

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

  mustHold "p13_filteredAndRangeDiscard" filteredAndRangeDiscardOk &&
  mustHold "p13_revealFirst" revealFirstOk &&
  mustHold "p13_tapChoices" tapChoicesOk &&
  mustHold "p13_unused2" unused2Ok &&
  mustHold "p13_unused4" unused4Ok &&
  mustHold "p13_chosenXPauseSafe" chosenXPauseSafeOk &&
  mustHold "p13_synthEvtAmt" synthEvtAmtOk &&
  mustHold "p13_hawkeyeParity" hawkeyeParityOk &&
  mustHold "p13.replay" (replayOk #[
    gFiltDone, gObjPredDone, gExtDone, gUpToDiscDecl, gUpToDiscTwo, gBetDiscOne,
    gRevExCrDone, gRevEx2Done, gRevDiscDecl, gRevDiscDone, gStdRevDone,
    gEmptyTapArt, gEmptyTapHuman, gNonHumanTapDecl, gNonHumanTapB, gHumanTapDecl,
    gU2_3, gU2_4, gU4_4, gU4_5, gCxPaused, gCxDone, gEaRes, gHkDecl, gHkPaused, gHkDone
  ])

end Phase13Regressions

/-! ### Phase 14 Regressions (Defects #15 & #16): Guarded Hand-Move Fast Paths, APNAP Multi-Player Filtered/Range Discards, Unified `(minTotal, maxTotal)` Trigger Bounds (`altCountIf?` & Constant Ranges), Continuation-Preserving CR 119.4 `.optional` `[.payLife]` & Hero Top-Exile, Scoped `.unlessPays`, & Source-Attributed Intervening-If Logs -/
section Phase14Regressions

#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let p2 : PlayerId := ⟨2⟩
  let g0 := emptyHand (emptyHand miniAfterDraw p0) p1
  let crA : CardDef := { bear with name := "P14 Bear A" }
  let crB : CardDef := { bear with name := "P14 Bear B" }
  let crC : CardDef := { bear with name := "P14 Bear C" }
  let crD : CardDef := { bear with name := "P14 Bear D" }
  let landA : CardDef := { forest with name := "P14 Forest A" }
  let artA : CardDef := { name := "P14 Relic A", types := #[.artifact], manaCost := ManaCost.ofGeneric 2 }
  let heroCard : CardDef := creature "P14 Hero Card" (ManaCost.ofGeneric 2) #[.hero] 2 2
  let villainCard : CardDef := creature "P14 Villain Card" (ManaCost.ofGeneric 2) #[.villain] 2 2

  -- 1. Filtered, empty, range, and shuffle hand-to-bottom moves (no vacuous `Pending.putOnBottom`).
  let gEmptyBot0 := insertObject (insertObject g0 landA p0 (.hand p0)) artA p0 (.hand p0)
  let filtBotEff : Effect := {
    body := .moveZone (.inZones .yourHand (.hasType .creature)) (.library .owner .bottom) .put
      { choice? := some { chooser := .controller, count := .exact (.const 1) } }
  }
  let gEmptyBot := gEmptyBot0.applyEffect p0 filtBotEff #[]
  let emptyBotOk :=
    gEmptyBot.pending == .none && (gEmptyBot.player p0).hand.size == 2

  let gBot0 :=
    insertObject (insertObject (insertObject g0 landA p0 (.hand p0)) crA p0 (.hand p0)) crB p0 (.hand p0)
  let bLand := (gBot0.player p0).hand[0]!
  let bCrA := (gBot0.player p0).hand[1]!
  let bCrB := (gBot0.player p0).hand[2]!
  let gFiltBotP := gBot0.applyEffect p0 filtBotEff #[]
  let filtBotRejectLand := !(gFiltBotP.apply p0 (.choosePermanents #[bLand])).isOk
  let gFiltBotDone := mustApply gFiltBotP p0 (.choosePermanents #[bCrB])
  let filtBotOk :=
    (match gFiltBotP.pending with
     | .resolutionChoice who (.chooseObjects spec) =>
       who == p0 && spec.candidates == #[bCrA, bCrB] && spec.policy == .range 1 1 false
     | _ => false) &&
    filtBotRejectLand &&
    gFiltBotDone.pending == .none &&
    (gFiltBotDone.player p0).library[0]?.any (fun lid => (gFiltBotDone.object! lid).name == crB.name) &&
    (gFiltBotDone.findObject? bLand).any (·.zone == .hand p0)

  let rangeBotEff : Effect := {
    body := .moveZone (.inZones .yourHand .anyObject) (.library .owner .bottom) .put
      { choice? := some { chooser := .controller, count := .upTo (.const 2) } }
  }
  let gRangeBotP := gBot0.applyEffect p0 rangeBotEff #[]
  let gRangeBotDecl := mustApply gRangeBotP p0 .decline
  let gRangeBotTwo := mustApply gRangeBotP p0 (.choosePermanents #[bLand, bCrA])
  let rangeBotOk :=
    (match gRangeBotP.pending with
     | .resolutionChoice who (.chooseObjects spec) => who == p0 && spec.policy == .range 0 2 true
     | _ => false) &&
    gRangeBotDecl.pending == .none && (gRangeBotDecl.player p0).hand.size == 3 &&
    gRangeBotTwo.pending == .none && (gRangeBotTwo.player p0).hand.size == 1 &&
    (gRangeBotTwo.player p0).library.size == (gBot0.player p0).library.size + 2

  let shufBotEff : Effect := {
    body := .moveZone (.inZones .yourHand .anyObject) (.library .owner .bottom) .put
      { choice? := some { chooser := .controller, count := .exact (.const 1) }, shuffleAfter := true }
  }
  let gShufBotP := gBot0.applyEffect p0 shufBotEff #[]
  let gShufBotDone := mustApply gShufBotP p0 (.choosePermanents #[bCrA])
  let shufBotOk :=
    (match gShufBotP.pending with
     | .resolutionChoice who (.chooseObjects spec) => who == p0 && spec.policy == .range 1 1 false
     | _ => false) &&
    gShufBotDone.pending == .none && (gShufBotDone.player p0).hand.size == 2 &&
    (gShufBotDone.player p0).library.size == (gBot0.player p0).library.size + 1

  let stdBotEff : Effect := {
    body := .moveZone (.inZones .yourHand .anyObject) (.library .owner .bottom) .put
      { choice? := some { chooser := .controller, count := .exact (.const 1) } }
  }
  let gStdBotP := gBot0.applyEffect p0 stdBotEff #[]
  let stdBotOk := gStdBotP.pending == .putOnBottom p0 1
  let handToBottomOk := emptyBotOk && filtBotOk && rangeBotOk && shufBotOk && stdBotOk

  -- 2. Mandatory, non-controller, and tapped hand-creature-to-battlefield moves (plus standard optional parity).
  let mandHandCrEff : Effect := {
    body := .moveZone (.inZones .yourHand (.hasType .creature)) (.battlefield .controller) .put
      { choice? := some { chooser := .controller, count := .exact (.const 1) } }
  }
  let gMandCrP := gBot0.applyEffect p0 mandHandCrEff #[]
  let mandCrRejectDecl := !(gMandCrP.apply p0 .decline).isOk
  let gMandCrDone := mustApply gMandCrP p0 (.choosePermanents #[bCrA])
  let mandCrOk :=
    (match gMandCrP.pending with
     | .resolutionChoice who (.chooseObjects spec) =>
       who == p0 && spec.candidates == #[bCrA, bCrB] && spec.policy == .range 1 1 false
     | _ => false) &&
    mandCrRejectDecl &&
    gMandCrDone.pending == .none &&
    (gMandCrDone.permanentsOf p0).any (·.name == crA.name)

  let gOppCrHand0 :=
    insertObject (insertObject g0 crA p1 (.hand p1)) crB p1 (.hand p1)
  let ohCrA := (gOppCrHand0.player p1).hand[0]!
  let ohCrB := (gOppCrHand0.player p1).hand[1]!
  let nonCtrlCrEff : Effect := {
    targets := .opponent
    body := .moveZone (.inZones (.handOf (.target 0)) (.hasType .creature)) (.battlefield .controller) .put
      { choice? := some { chooser := .player (.target 0), count := .upTo (.const 1) } }
  }
  let gNonCtrlP := gOppCrHand0.applyEffect p0 nonCtrlCrEff #[.player p1]
  let gNonCtrlDone := mustApply gNonCtrlP p1 (.choosePermanents #[ohCrB])
  let nonCtrlCrOk :=
    (match gNonCtrlP.pending with
     | .resolutionChoice who (.chooseObjects spec) =>
       who == p1 && spec.candidates == #[ohCrA, ohCrB] && spec.policy == .range 0 1 true
     | _ => false) &&
    gNonCtrlDone.pending == .none &&
    (gNonCtrlDone.permanentsOf p0).any (·.name == crB.name) &&
    !(gNonCtrlDone.permanentsOf p1).any (·.name == crB.name)

  let tappedHandCrEff : Effect := {
    body := .moveZone (.inZones .yourHand (.hasType .creature)) (.battlefield .controller) .put
      { choice? := some { chooser := .controller, count := .upTo (.const 1) }, tapped := true }
  }
  let gTappedCrP := gBot0.applyEffect p0 tappedHandCrEff #[]
  let gTappedCrDone := mustApply gTappedCrP p0 (.choosePermanents #[bCrA])
  let tappedCrOk :=
    (match gTappedCrP.pending with
     | .resolutionChoice who (.chooseObjects spec) =>
       who == p0 && spec.candidates == #[bCrA, bCrB] && spec.policy == .range 0 1 true
     | _ => false) &&
    gTappedCrDone.pending == .none &&
    (gTappedCrDone.permanentsOf p0).any (fun o => o.name == crA.name && o.status.tapped)

  let optHandCrEff : Effect := {
    body := .moveZone (.inZones .yourHand (.hasType .creature)) (.battlefield .controller) .put
      { choice? := some { chooser := .controller, count := .upTo (.const 1) } }
  }
  let gOptCrP := gBot0.applyEffect p0 optHandCrEff #[]
  let gOptCrDecl := mustApply gOptCrP p0 .decline
  let gOptCrDone := mustApply gOptCrP p0 (.choosePermanents #[bCrB])
  let optCrOk :=
    gOptCrDecl.pending == .none && (gOptCrDecl.player p0).hand.size == 3 &&
    gOptCrDone.pending == .none &&
    (gOptCrDone.permanentsOf p0).any (fun o => o.name == crB.name && !o.status.tapped)
  let handCrToBfOk := mandCrOk && nonCtrlCrOk && tappedCrOk && optCrOk

  -- 3. Multi-player APNAP filtered and range discards (simultaneous batch discard).
  let g3Base := (emptyHand (emptyHand (emptyHand miniThreePlayer p0) p1) p2).startNextTurnAndBegin
  let g3Ap1 := emptyHand (emptyHand (emptyHand g3Base p0) p1) p2
  -- Verify active player is `p1`, so APNAP order is `[p1, p2, p0]`.
  let gMpFilt0 :=
    insertObject (insertObject (insertObject
      (insertObject
        (insertObject (insertObject (insertObject g3Ap1 landA p1 (.hand p1)) crA p1 (.hand p1)) crB p1 (.hand p1))
        landA p2 (.hand p2))
      landA p0 (.hand p0)) crC p0 (.hand p0)) crD p0 (.hand p0)
  let mpP1Land := (gMpFilt0.player p1).hand[0]!
  let mpP1CrA := (gMpFilt0.player p1).hand[1]!
  let mpP1CrB := (gMpFilt0.player p1).hand[2]!
  let mpP0Land := (gMpFilt0.player p0).hand[0]!
  let mpP0CrC := (gMpFilt0.player p0).hand[1]!
  let mpP0CrD := (gMpFilt0.player p0).hand[2]!
  let mpFiltDiscEff : Effect := {
    body := .moveZone (.inZones (.handOf .eachPlayer) (.hasType .creature)) .graveyard .discard
      { choice? := some { chooser := .player .eachPlayer, count := .exact (.const 1) } }
  }
  let gMpFiltP1 := gMpFilt0.applyEffect p0 mpFiltDiscEff #[]
  let mpFiltP1RejectLand := !(gMpFiltP1.apply p1 (.discard mpP1Land)).isOk
  let gMpFiltP0 := mustApply gMpFiltP1 p1 (.discard mpP1CrB)
  let mpFiltP0RejectLand := !(gMpFiltP0.apply p0 (.discard mpP0Land)).isOk
  let gMpFiltDone := mustApply gMpFiltP0 p0 (.discard mpP0CrD)
  let mpFiltDiscOk :=
    g3Ap1.activePlayer == p1 &&
    (match gMpFiltP1.pending with
     | .resolutionChoice who (.chooseObjects spec) =>
       who == p1 && spec.candidates == #[mpP1CrA, mpP1CrB] &&
       spec.policy == .range 1 1 false && spec.acceptDiscardAlias && spec.liveZone? == some .hand
     | _ => false) &&
    mpFiltP1RejectLand &&
    -- Simultaneous: `mpP1CrB` stays in `p1`'s hand while `p0` is prompted (`p2` skipped with 0 matching creatures).
    (match gMpFiltP0.pending with
     | .resolutionChoice who (.chooseObjects spec) =>
       who == p0 && spec.candidates == #[mpP0CrC, mpP0CrD] &&
       spec.policy == .range 1 1 false && spec.acceptDiscardAlias
     | _ => false) &&
    (gMpFiltP0.findObject? mpP1CrB).any (·.zone == .hand p1) &&
    mpFiltP0RejectLand &&
    gMpFiltDone.pending == .none &&
    (gMpFiltDone.followMovedToZone? mpP1CrB (· == .graveyard p1)).isSome &&
    (gMpFiltDone.followMovedToZone? mpP0CrD (· == .graveyard p0)).isSome &&
    (gMpFiltDone.player p2).hand.size == 1

  let gMpRng0 :=
    insertObject (insertObject
      (insertObject (insertObject
        (insertObject (insertObject g3Ap1 landA p1 (.hand p1)) crA p1 (.hand p1))
        landA p2 (.hand p2)) crB p2 (.hand p2))
      landA p0 (.hand p0)) crC p0 (.hand p0)
  let mrP2CrB := (gMpRng0.player p2).hand[1]!
  let mrP0Land := (gMpRng0.player p0).hand[0]!
  let mrP0CrC := (gMpRng0.player p0).hand[1]!
  let mpRngDiscEff : Effect := {
    body := .moveZone (.inZones (.handOf .eachPlayer) .anyObject) .graveyard .discard
      { choice? := some { chooser := .player .eachPlayer, count := .upTo (.const 2) } }
  }
  let gMpRngP1 := gMpRng0.applyEffect p0 mpRngDiscEff #[]
  let gMpRngP2 := mustApply gMpRngP1 p1 .decline
  let gMpRngP0 := mustApply gMpRngP2 p2 (.discard mrP2CrB)
  let gMpRngDone := mustApply gMpRngP0 p0 (.choosePermanents #[mrP0Land, mrP0CrC])
  let mpRngDiscOk :=
    (match gMpRngP1.pending with
     | .resolutionChoice who (.chooseObjects spec) => who == p1 && spec.policy == .range 0 2 true
     | _ => false) &&
    (match gMpRngP2.pending with
     | .resolutionChoice who (.chooseObjects spec) => who == p2 && spec.policy == .range 0 2 true
     | _ => false) &&
    (match gMpRngP0.pending with
     | .resolutionChoice who (.chooseObjects spec) => who == p0 && spec.policy == .range 0 2 true
     | _ => false) &&
    (gMpRngP0.findObject? mrP2CrB).any (·.zone == .hand p2) &&
    gMpRngDone.pending == .none &&
    (gMpRngDone.player p1).hand.size == 2 &&
    (gMpRngDone.player p2).hand.size == 1 &&
    (gMpRngDone.followMovedToZone? mrP2CrB (· == .graveyard p2)).isSome &&
    (gMpRngDone.player p0).hand.isEmpty &&
    (gMpRngDone.followMovedToZone? mrP0Land (· == .graveyard p0)).isSome &&
    (gMpRngDone.followMovedToZone? mrP0CrC (· == .graveyard p0)).isSome
  let multiPlayerDiscardOk := mpFiltDiscOk && mpRngDiscOk

  -- 4. Live `altCountIf?` trigger bounds (*Captain James T. Kirk*), parser-produced constant-range
  --    (`0..2` and `1..2`) modal triggers + leave-revalidation, and `.eventAmount`/`.chosenX` parity.
  let kirkAb := captainJamesTKirk.triggeredAbilities[0]!
  let gKirkFull0 := insertObject (addPermanent g0 captainJamesTKirk p0 p0) landA p0 (.hand p0)
  let kirkFullSrc := (gKirkFull0.permanentsOf p0).find? (·.name == captainJamesTKirk.name) |>.get!
  let gKirkFullP := gKirkFull0.putTriggeredAbilityOnStack p0 kirkFullSrc kirkAb "enters" (eventCause := some testCause)
  let gKirkFullM1 := mustApply gKirkFullP p0 (.chooseMode 1)
  let gKirkFullRes := gKirkFullM1.resolveTop
  let kirkFullOk :=
    (match gKirkFullP.pending with
     | .resolutionChoice who (.chooseOption (.mode (.stackTrigger _ 1 1 #[]) ..)) => who == p0
     | _ => false) &&
    gKirkFullM1.pending == .none &&
    (gKirkFullRes.permanentsOf p0).any (fun o => o.printed.isToken && o.name == "Officer")

  let gKirkEmpty0 := addPermanent g0 captainJamesTKirk p0 p0
  let kirkEmptySrc := (gKirkEmpty0.permanentsOf p0).find? (·.name == captainJamesTKirk.name) |>.get!
  let gKirkEmptyP := gKirkEmpty0.putTriggeredAbilityOnStack p0 kirkEmptySrc kirkAb "enters" (eventCause := some testCause)
  let kirkEmptyRejectDecl0 := !(gKirkEmptyP.apply p0 .decline).isOk
  let gKirkEmptyM2 := mustApply gKirkEmptyP p0 (.chooseMode 2)
  let gKirkEmptyDecl1 := mustApply gKirkEmptyM2 p0 .decline
  let gKirkEmptyAll3 := mustApply (mustApply gKirkEmptyM2 p0 (.chooseMode 1)) p0 (.chooseMode 0)
  let gKirkEmptyRes := gKirkEmptyAll3.resolveTop
  let kirkEmptyOk :=
    (match gKirkEmptyP.pending with
     | .resolutionChoice who (.chooseOption (.mode (.stackTrigger _ 1 3 #[]) ..)) => who == p0
     | _ => false) &&
    kirkEmptyRejectDecl0 &&
    (match gKirkEmptyM2.pending with
     | .resolutionChoice who (.chooseOption (.mode (.stackTrigger _ 1 3 #[2]) ..)) => who == p0
     | _ => false) &&
    gKirkEmptyDecl1.pending == .none &&
    gKirkEmptyAll3.pending == .none &&
    (gKirkEmptyRes.player p0).hand.size == 1 &&
    (gKirkEmptyRes.permanentsOf p0).any (fun o =>
      o.printed.isToken && o.name == "Officer" && gKirkEmptyRes.power o == 2 && gKirkEmptyRes.toughness o == 1) &&
    (gKirkEmptyRes.permanentsOf p0).any (fun o =>
      o.name == captainJamesTKirk.name && gKirkEmptyRes.power o == 3 && gKirkEmptyRes.toughness o == 2)

  -- Constant-range `0..2` trigger.
  let upTo2Ab : TriggeredAbility := TriggeredAbility.mkModal .thisEnters #[
    { body := Instruction.gainLifeFixed 2 },
    { body := Instruction.drawFixed 1 }
  ] (minModes := .const 0) (maxModes := .const 2)
  let gRng02Src0 := addPermanent g0 crA p0 p0
  let rng02Src := (gRng02Src0.permanentsOf p0).find? (·.name == crA.name) |>.get!
  let gRng02P := gRng02Src0.putTriggeredAbilityOnStack p0 rng02Src upTo2Ab "enters" (eventCause := some testCause)
  let gRng02Decl0 := mustApply gRng02P p0 .decline
  let gRng02M0 := mustApply gRng02P p0 (.chooseMode 0)
  let gRng02Decl1 := mustApply gRng02M0 p0 .decline
  let gRng02Both := mustApply gRng02M0 p0 (.chooseMode 1)
  let gRng02Res := gRng02Both.resolveTop
  let rng02Ok :=
    (match gRng02P.pending with
     | .resolutionChoice who (.chooseOption (.mode (.stackTrigger _ 0 2 #[]) ..)) => who == p0
     | _ => false) &&
    gRng02Decl0.pending == .none &&
    (gRng02Decl0.stack.back?.any fun se => se.targetsAnnounced && (gRng02Decl0.chosenModesOf (gRng02Decl0.object! se.objectId)).isEmpty) &&
    (match gRng02M0.pending with
     | .resolutionChoice who (.chooseOption (.mode (.stackTrigger _ 0 2 #[0]) ..)) => who == p0
     | _ => false) &&
    gRng02Decl1.pending == .none &&
    gRng02Both.pending == .none &&
    (gRng02Res.player p0).life == (gRng02Src0.player p0).life + 2 &&
    (gRng02Res.player p0).hand.size == 1

  -- Constant-range `1..2` trigger + leave-revalidation.
  let oneOrBothAb : TriggeredAbility := TriggeredAbility.mkModal .thisEnters #[
    { body := Instruction.gainLifeFixed 2 },
    { targets := .ofDomain (.object .battlefield (.isToken true))
      body := Instruction.destroy (.target 0) }
  ] (minModes := .const 1) (maxModes := .const 2)
  let oneOrBothDef : CardDef := { crA with name := "P14 OneOrBoth", triggeredAbilities := #[oneOrBothAb] }
  let (g12Base, _) := (addPermanent miniThreePlayer oneOrBothDef p0 p0).createOneToken p1
    { bear with name := "P14 P1 Token", isToken := true } (cause := some testCause)
  let src12 := (g12Base.permanentsOf p0).find? (·.name == "P14 OneOrBoth") |>.get!
  let g12P := g12Base.putTriggeredAbilityOnStack p0 src12 oneOrBothAb "enters" (eventCause := some testCause)
  let obj12Id := g12P.stack.back!.objectId
  let rng12RejectDecl0 := !(g12P.apply p0 .decline).isOk
  let g12Picked0 := mustApply g12P p0 (.chooseMode 0)
  let g12FinAfterLeave := g12Picked0.concede p1
  let g12Picked1 := mustApply g12P p0 (.chooseMode 1)
  let g12ReopenAfterLeave := g12Picked1.concede p1
  let rng12ReopenRejectDecl := !(g12ReopenAfterLeave.apply p0 .decline).isOk
  let g12ReopenDone := mustApply g12ReopenAfterLeave p0 (.chooseMode 0)
  let rng12LeaveOk :=
    (match g12P.pending with
     | .resolutionChoice who (.chooseOption (.mode (.stackTrigger oid 1 2 #[]) ..)) => who == p0 && oid == obj12Id
     | _ => false) &&
    rng12RejectDecl0 &&
    g12FinAfterLeave.pending == .none &&
    (g12FinAfterLeave.stack.find? (·.objectId == obj12Id)).any (·.targetsAnnounced) &&
    g12FinAfterLeave.chosenModesOf (g12FinAfterLeave.object! obj12Id) == #[0] &&
    (match g12ReopenAfterLeave.pending with
     | .resolutionChoice who (.chooseOption (.mode (.stackTrigger oid 1 2 #[]) ..)) => who == p0 && oid == obj12Id
     | _ => false) &&
    rng12ReopenRejectDecl &&
    g12ReopenDone.pending == .none &&
    g12ReopenDone.chosenModesOf (g12ReopenDone.object! obj12Id) == #[0]

  -- Up-to `.chosenX` & `.eventAmount` parity under unified `(0, cap)`.
  let upToXAb := TriggeredAbility.mkTrigger .thisEnters Effect.enterChooseUpToXModes
  let x2Src := { rng02Src with chosenX := some 2 }
  let gUpToXP := gRng02Src0.putTriggeredAbilityOnStack p0 x2Src upToXAb "enters" (eventCause := some testCause)
  let gUpToXDecl := mustApply gUpToXP p0 .decline
  let gEvtAmtP := gRng02Src0.putReflexiveTrigger p0 (some rng02Src.id)
    { body := .chooseModes { minModes := .const 0, maxModes := .eventAmount, modes := Effect.hawkeyeModeEffects } }
    (lastKnownPower := some 2)
  let gEvtAmtDecl := mustApply gEvtAmtP p0 .decline
  let modalTriggersOk :=
    kirkFullOk && kirkEmptyOk && rng02Ok && rng12LeaveOk &&
    (match gUpToXP.pending with
     | .resolutionChoice who (.chooseOption (.mode (.stackTrigger _ 0 2 #[]) ..)) => who == p0
     | _ => false) &&
    gUpToXDecl.pending == .none &&
    (match gEvtAmtP.pending with
     | .resolutionChoice who (.chooseOption (.mode (.stackTrigger _ 0 2 #[]) ..)) => who == p0
     | _ => false) &&
    gEvtAmtDecl.pending == .none

  -- 5. Interactive CR 119.4 exact-life `.optional` `[.payLife]` (Niv-Mizzet, `onNo` + trailing `.seq`,
  --    Kingpin with trailing `.seq`) & continuation-preserving Daredevil / custom Hero / Villain top-exile.
  let gExactLife2 := g0.loseLife p0 18 (cause := some testCause)
  let gNiv0 := addPermanent gExactLife2 nivMizzetGhostCounsel p0 p0
  let nivId := (gNiv0.permanentsOf p0).find? (·.name == nivMizzetGhostCounsel.name) |>.get!.id
  let nivAb := nivMizzetGhostCounsel.triggeredAbilities[0]!
  let gNivP := gNiv0.applyTriggeredAbility p0 nivAb (some nivId) #[] #[] (some 2)
  let gNivDecl := mustApply gNivP p0 .decline
  let gNivAcc := mustApply gNivP p0 .accept
  let gNivCantChange := (gNiv0.createEffect (.lifeCantChange p0) (cause := some testCause)).applyTriggeredAbility
    p0 nivAb (some nivId) #[] #[] (some 2)
  let nivExactLifeOk :=
    (match gNivP.pending with
     | .resolutionChoice who (.chooseBool _ (some { items := #[.payLife (.const 2)], .. }) ..) => who == p0
     | _ => false) &&
    gNivDecl.pending == .none && (gNivDecl.player p0).life == 2 && (gNivDecl.player p0).hand.isEmpty &&
    gNivAcc.pending == .none && (gNivAcc.player p0).life == 0 && (gNivAcc.player p0).hand.size == 2 &&
    gNivCantChange.pending == .none && (gNivCantChange.player p0).life == 2 && (gNivCantChange.player p0).hand.isEmpty

  let payLifeSeqEff : Effect := {
    body := .seq #[
      .optional .you (some { items := #[.payLife (.const 2)] }) (Instruction.drawFixed 1) (Instruction.gainLifeFixed 4),
      Instruction.gainLifeFixed 1
    ]
  }
  let gPlSeqP := gExactLife2.applyEffect p0 payLifeSeqEff #[]
  let gPlSeqAcc := mustApply gPlSeqP p0 .accept
  let gPlSeqDecl := mustApply gPlSeqP p0 .decline
  let gPlSeqUnpay := (g0.loseLife p0 19 (cause := some testCause)).applyEffect p0 payLifeSeqEff #[]
  let payLifeOnNoSeqOk :=
    gPlSeqAcc.pending == .none && (gPlSeqAcc.player p0).life == 1 && (gPlSeqAcc.player p0).hand.size == 1 &&
    gPlSeqDecl.pending == .none && (gPlSeqDecl.player p0).life == 7 && (gPlSeqDecl.player p0).hand.isEmpty &&
    gPlSeqUnpay.pending == .none && (gPlSeqUnpay.player p0).life == 6 && (gPlSeqUnpay.player p0).hand.isEmpty

  -- Continuation-preserving *The Kingpin of Crime* at exact 2 life with trailing `.seq` `gainLifeFixed 3`.
  let gKp0 := addPermanent gExactLife2 theKingpinOfCrime p0 p0
  let kpId := (gKp0.permanentsOf p0).find? (·.name == theKingpinOfCrime.name) |>.get!.id
  let kpSeqEff : Effect := {
    body := .seq #[theKingpinOfCrime.triggeredAbilities[0]!.effect.body, Instruction.gainLifeFixed 3]
  }
  let gKpP := gKp0.applyUnifiedAbility p0 kpSeqEff #[] (some kpId)
  let gKpAcc := mustApply gKpP p0 .accept
  let gKpDecl := mustApply gKpP p0 .decline
  let kingpinSeqOk :=
    (match gKpP.pending with | .resolutionChoice who (.chooseBool ..) => who == p0 | _ => false) &&
    gKpAcc.pending == .none && (gKpAcc.player p0).life == 3 &&
    gKpAcc.assignCombatDamageEqualToughness == some p0 &&
    gKpDecl.pending == .none && (gKpDecl.player p0).life == 5 &&
    gKpDecl.assignCombatDamageEqualToughness == none &&
    gKpDecl.log.any (fun s => mentions s "wasn't paid")

  -- Continuation-preserving *Daredevil* (both live parsed trigger and builder `youAttackingExileTopHeroPump`),
  -- custom non-Daredevil Hero top-exile, and non-Hero Villain top-exile.
  let gDd0 := insertObject (addPermanent g0 daredevilManWithoutFear p0 p0) heroCard p0 (.library p0)
  let ddId := (gDd0.permanentsOf p0).find? (·.name == daredevilManWithoutFear.name) |>.get!.id
  let ddParsedSeqEff : Effect := {
    body := .seq #[daredevilManWithoutFear.triggeredAbilities[0]!.effect.body, Instruction.gainLifeFixed 3]
  }
  let gDdParsedP := gDd0.applyUnifiedAbility p0 ddParsedSeqEff #[] (some ddId)
  let gDdParsedAcc := mustApply gDdParsedP p0 .accept
  let gDdParsedDecl := mustApply gDdParsedP p0 .decline
  let ddSeqEff : Effect := {
    body := .seq #[Effect.youAttackingExileTopHeroPump.body, Instruction.gainLifeFixed 3]
  }
  let gDdP := gDd0.applyUnifiedAbility p0 ddSeqEff #[] (some ddId)
  let gDdAcc := mustApply gDdP p0 .accept
  let gDdDecl := mustApply gDdP p0 .decline
  let daredevilSeqOk :=
    (match gDdParsedP.pending with | .resolutionChoice who (.chooseBool _ none 1 ..) => who == p0 | _ => false) &&
    gDdParsedAcc.pending == .none &&
    (gDdParsedAcc.player p0).life == (gDd0.player p0).life + 3 &&
    gDdParsedAcc.pumpOf (gDdParsedAcc.object! ddId) == (2, 1) &&
    (gDdParsedAcc.objects.find? (fun o => o.zone == .exile && o.name == heroCard.name)).any (gDdParsedAcc.mayPlayFromExile p0) &&
    gDdParsedDecl.pending == .none &&
    (gDdParsedDecl.player p0).life == (gDd0.player p0).life + 3 &&
    gDdParsedDecl.pumpOf (gDdParsedDecl.object! ddId) == (0, 0) &&
    (match gDdP.pending with | .resolutionChoice who (.chooseBool _ none 1 .accept ..) => who == p0 | _ => false) &&
    gDdAcc.pending == .none &&
    (gDdAcc.player p0).life == (gDd0.player p0).life + 3 &&
    gDdAcc.pumpOf (gDdAcc.object! ddId) == (2, 1) &&
    (gDdAcc.objects.find? (fun o => o.zone == .exile && o.name == heroCard.name)).any (gDdAcc.mayPlayFromExile p0) &&
    gDdDecl.pending == .none &&
    (gDdDecl.player p0).life == (gDd0.player p0).life + 3 &&
    gDdDecl.pumpOf (gDdDecl.object! ddId) == (0, 0) &&
    gDdDecl.log.any (fun s => mentions s "doesn't exile the top card")

  let customHeroExileEff : Effect := {
    body := .seq #[
      .optional .you none
        (.bind ⟨0⟩
          (.moveZone (.topOfLibrary .you (.const 1)) .exile .exile
            { grantPlayPerm? := some { duration := .untilEndOfTurn, landsAllowed := true } })
          (.ifCond (.exists (.filter (.stepObjects ⟨0⟩) (.hasSubtype (.literal .hero))))
            (Instruction.pumpFixed .this 3 3)
            .noop))
        (Instruction.gainLifeFixed 2),
      Instruction.gainLifeFixed 1
    ]
  }
  let gCustHero0 := insertObject (addPermanent g0 crA p0 p0) heroCard p0 (.library p0)
  let custHeroSrc := (gCustHero0.permanentsOf p0).find? (·.name == crA.name) |>.get!.id
  let gCustHeroP := gCustHero0.applyUnifiedAbility p0 customHeroExileEff #[] (some custHeroSrc)
  let gCustHeroAcc := mustApply gCustHeroP p0 .accept
  let gCustHeroDecl := mustApply gCustHeroP p0 .decline
  let customHeroOk :=
    gCustHeroAcc.pending == .none &&
    gCustHeroAcc.pumpOf (gCustHeroAcc.object! custHeroSrc) == (3, 3) &&
    (gCustHeroAcc.player p0).life == (gCustHero0.player p0).life + 1 &&
    gCustHeroDecl.pending == .none &&
    (gCustHeroDecl.player p0).life == (gCustHero0.player p0).life + 3

  let villainExileEff : Effect := {
    body := .seq #[
      .optional .you none
        (.bind ⟨0⟩
          (.moveZone (.topOfLibrary .you (.const 1)) .exile .exile
            { grantPlayPerm? := some { duration := .untilEndOfTurn, landsAllowed := true } })
          (.ifCond (.exists (.filter (.stepObjects ⟨0⟩) (.hasSubtype (.literal .villain))))
            (Instruction.pumpFixed .this 3 3)
            .noop))
        .noop,
      Instruction.gainLifeFixed 1
    ]
  }
  let gVil0 := insertObject (addPermanent g0 crA p0 p0) villainCard p0 (.library p0)
  let vilSrc := (gVil0.permanentsOf p0).find? (·.name == crA.name) |>.get!.id
  let gVilP := gVil0.applyUnifiedAbility p0 villainExileEff #[] (some vilSrc)
  let gVilAcc := mustApply gVilP p0 .accept
  let villainExileOk :=
    (match gVilP.pending with
     | .resolutionChoice who (.chooseBool _ none 1 _ _ _ guard) => who == p0 && guard.declineLog?.isNone
     | _ => false) &&
    gVilAcc.pending == .none &&
    gVilAcc.pumpOf (gVilAcc.object! vilSrc) == (3, 3) &&
    (gVilAcc.player p0).life == (gVil0.player p0).life + 1

  -- 6. Non-Jace `.unlessPays .activePlayer` (runs on active team, preserves `ctx.targets`, formats `{R}`),
  --    colored-cost `.unlessPays` (`{1}{U}`), and Jace parity without clobbering `ctx.targets`.
  let redCost : CostSpec := { items := #[.mana (ManaCost.ofColor .red)] }
  let nonJaceUnlessEff : Effect := {
    targets := .opponent
    body := .seq #[
      .unlessPays .activePlayer redCost (Instruction.drawFixed 1),
      Instruction.loseLifeFixed 2 (.target 0)
    ]
  }
  let gNj0 := g0.addMana p0 (.colored .red) 1 (cause := some testCause)
  let gNjP := gNj0.applyEffect p0 nonJaceUnlessEff #[.player p1]
  let gNjDecl := mustApply gNjP p0 .decline
  let gNjPay := mustApply gNjP p0 .accept
  let nonJaceUnlessOk :=
    gNj0.activePlayer == p0 &&
    (match gNjP.pending with
     | .resolutionChoice who (.chooseBool prompt ..) =>
       who == p0 && mentions prompt "{R}" && !mentions prompt "Jace" && !mentions prompt "{0}"
     | _ => false) &&
    gNjDecl.pending == .none && (gNjDecl.player p0).hand.size == 1 &&
    (gNjDecl.player p1).life == (gNj0.player p1).life - 2 &&
    gNjPay.pending == .none && (gNjPay.player p0).hand.isEmpty &&
    (gNjPay.player p1).life == (gNj0.player p1).life - 2

  let oneBlueCost : CostSpec := { items := #[.mana { symbols := #[.generic 1, .colored .blue] }] }
  let coloredUnlessEff : Effect := {
    targets := .opponent
    body := .unlessPays (.target 0) oneBlueCost (Instruction.drawFixed 1)
  }
  let gCol0 := (g0.addMana p1 .colorless 1 (cause := some testCause)).addMana p1 (.colored .blue) 1 (cause := some testCause)
  let gColP := gCol0.applyEffect p0 coloredUnlessEff #[.player p1]
  let gColPay := mustApply gColP p1 .accept
  let coloredUnlessOk :=
    (match gColP.pending with
     | .resolutionChoice who (.chooseBool prompt ..) =>
       who == p1 && mentions prompt "{1}{U}" && !mentions prompt "{0}"
     | _ => false) &&
    gColPay.pending == .none && (gColPay.player p0).hand.isEmpty

  let jaceAb := jaceMultiverseArchitect.triggeredAbilities[0]!
  let gJaceSame0 := addPermanent g0 jaceMultiverseArchitect p0 p0
  let jaceSameId := (gJaceSame0.permanentsOf p0).find? (·.name == jaceMultiverseArchitect.name) |>.get!.id
  let gJaceSameTurn := gJaceSame0.recordPutCounters jaceSameId .loyalty 4 (some p0) (cause := some testCause)
  let gJaceSkipped := gJaceSameTurn.applyTriggeredAbility p0 jaceAb (some jaceSameId)
  let gJaceOpp0 := addPermanent g0.startNextTurnAndBegin jaceMultiverseArchitect p0 p0
  let jaceOppId := (gJaceOpp0.permanentsOf p0).find? (·.name == jaceMultiverseArchitect.name) |>.get!.id
  let gJaceOppTurn0 := gJaceOpp0.recordPutCounters jaceOppId .loyalty 4 (some p0) (cause := some testCause)
  let jaceSeqEff : Effect := {
    targets := .opponent
    body := .seq #[jaceAb.effect.body, Instruction.loseLifeFixed 2 (.target 0)]
  }
  let gJaceP := gJaceOppTurn0.applyUnifiedAbility p0 jaceSeqEff #[.player p1] (some jaceOppId)
  let gJaceDecl := mustApply gJaceP p1 .decline
  let jaceParityOk :=
    gJaceSkipped.pending == .none &&
    !gJaceSkipped.cantAttackJace p0 (gJaceSkipped.object! jaceSameId) &&
    (match gJaceP.pending with
     | .resolutionChoice who (.chooseBool prompt ..) =>
       who == p1 && mentions prompt "{2}" && mentions prompt "Jace"
     | _ => false) &&
    gJaceDecl.pending == .none &&
    gJaceDecl.cantAttackJace p1 (gJaceDecl.object! jaceOppId) &&
    (gJaceDecl.player p1).life == (gJaceOppTurn0.player p1).life - 2
  let unlessPaysOk := nonJaceUnlessOk && coloredUnlessOk && jaceParityOk

  -- 7. Non-misattributed intervening-if failure logs.
  let falseCond : Condition := .cmp .ge (.playerMetric .life .you) (.const 100)
  let gIfBear0 := addPermanent g0 bear p0 p0
  let ifBearId := (gIfBear0.permanentsOf p0).find? (·.name == bear.name) |>.get!.id
  let gIfIron0 := addPermanent g0 ironManMasterOfMachines p0 p0
  let ifIronId := (gIfIron0.permanentsOf p0).find? (·.name == ironManMasterOfMachines.name) |>.get!.id
  let gIfTorch0 := addPermanent g0 humanTorchJohnnyStorm p0 p0
  let ifTorchId := (gIfTorch0.permanentsOf p0).find? (·.name == humanTorchJohnnyStorm.name) |>.get!.id
  let gIfWhip0 := addPermanent g0 whiplashVengefulEngineer p0 p0
  let ifWhipId := (gIfWhip0.permanentsOf p0).find? (·.name == whiplashVengefulEngineer.name) |>.get!.id
  let unrelatedDrawAb : TriggeredAbility :=
    { TriggeredAbility.mkTrigger .thisEnters (Effect.draw 1) with interveningIf? := some falseCond }
  let unrelatedDmgAb : TriggeredAbility :=
    { TriggeredAbility.mkTrigger .thisEnters { targets := .player, body := Instruction.dealDamageFixed (.players (.target 0)) 1 } with
      interveningIf? := some falseCond }
  let gIfUnrelDraw := gIfBear0.applyTriggeredAbility p0 unrelatedDrawAb (some ifBearId)
  let gIfUnrelDmg := gIfBear0.applyTriggeredAbility p0 unrelatedDmgAb (some ifBearId) #[.player p1]
  let gIfIron := gIfIron0.applyTriggeredAbility p0 ironManMasterOfMachines.triggeredAbilities[0]! (some ifIronId)
  let gIfTorch := gIfTorch0.applyTriggeredAbility p0 humanTorchJohnnyStorm.triggeredAbilities[0]! (some ifTorchId) #[.player p1]
  let gIfWhip := gIfWhip0.applyTriggeredAbility p0 whiplashVengefulEngineer.triggeredAbilities[0]! (some ifWhipId)
  let interveningIfLogsOk :=
    gIfUnrelDraw.log.any (fun s => mentions s "Event Bear's ability has no effect") &&
    !gIfUnrelDraw.log.any (fun s => mentions s "Iron Man") &&
    gIfUnrelDmg.log.any (fun s => mentions s "Event Bear's ability has no effect") &&
    !gIfUnrelDmg.log.any (fun s => mentions s "Human Torch") &&
    gIfIron.log.any (fun s => mentions s "No artifact entered under your control this turn" && mentions s "Iron Man, Master of Machines") &&
    gIfTorch.log.any (fun s => mentions s "Human Torch, Johnny Storm's ability has no effect") &&
    gIfWhip.log.any (fun s => mentions s "Whiplash, Vengeful Engineer isn't equipped")

  mustHold "p14_handToBottom" handToBottomOk &&
  mustHold "p14_handCrToBf" handCrToBfOk &&
  mustHold "p14_multiPlayerDiscard" multiPlayerDiscardOk &&
  mustHold "p14_modalTriggers" modalTriggersOk &&
  mustHold "p14_nivExactLife" nivExactLifeOk &&
  mustHold "p14_payLifeOnNoSeq" payLifeOnNoSeqOk &&
  mustHold "p14_kingpinSeq" kingpinSeqOk &&
  mustHold "p14_daredevilSeq" daredevilSeqOk &&
  mustHold "p14_customHero" customHeroOk &&
  mustHold "p14_villainExile" villainExileOk &&
  mustHold "p14_unlessPays" unlessPaysOk &&
  mustHold "p14_interveningIfLogs" interveningIfLogsOk &&
  mustHold "p14.replay" (replayOk #[
    gEmptyBot, gFiltBotDone, gRangeBotDecl, gRangeBotTwo, gShufBotDone, gStdBotP,
    gMandCrDone, gNonCtrlDone, gTappedCrDone, gOptCrDecl, gOptCrDone,
    gMpFiltDone, gMpRngDone,
    gKirkFullRes, gKirkEmptyDecl1, gKirkEmptyRes, gRng02Decl0, gRng02Decl1, gRng02Res,
    g12FinAfterLeave, g12ReopenDone, gUpToXDecl, gEvtAmtDecl,
    gNivDecl, gNivAcc, gNivCantChange, gPlSeqAcc, gPlSeqDecl, gPlSeqUnpay,
    gKpAcc, gKpDecl, gDdParsedAcc, gDdParsedDecl, gDdAcc, gDdDecl, gCustHeroAcc, gCustHeroDecl, gVilAcc,
    gNjDecl, gNjPay, gColPay, gJaceSkipped, gJaceDecl,
    gIfUnrelDraw, gIfUnrelDmg, gIfIron, gIfTorch, gIfWhip
  ])

end Phase14Regressions

/-!
## Phase 15 — Interactive Library Inspection / Hand Reveal & Residual Interpreter Shortcut Regressions

Verifies Defect #17 (interactive *Pattern Buffer Preservation*, *Satyr Wayfinder*, *Herald's Horn*,
mandatory *Hoshi Sato, Exolinguist*, *Hit It!*, *Branching Timeline* take-all parity, multiplayer
*Gift of Perfection*, interactive 2-player & 3-player *Fact or Fiction*, interactive `.reveal`
selection + bound discard on *Klaw, Sonic Subjugator* and filtered `.reveal`) and Defect #18
(`ctx`/`.bind`-preserving `isSacEachCreature` / `isNontokenSacEach` & multi-count/filtered
`.forEach` sacrifice, guarded `isSingleDiscardDraw`, `ctx`-preserving villain connive, and
source-attributed `.ifCond` logs), plus `replayOk` determinism.
-/
section Phase15Regressions

#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let p2 : PlayerId := ⟨2⟩
  let g0 := emptyHand miniAfterDraw p0
  let g3 := emptyHand miniThreePlayer p0
  let landA : CardDef := { name := "P15 Land A", types := #[.land], subtypes := #[.forest] }
  let landB : CardDef := { name := "P15 Land B", types := #[.land], subtypes := #[.island] }
  let landC : CardDef := { name := "P15 Land C", types := #[.land], subtypes := #[.mountain] }
  let crGreen : CardDef := {
    name := "P15 Green Bear", manaCost := ManaCost.ofColor .green,
    types := #[.creature], subtypes := #[.bear], power := some (.fixed 2), toughness := some (.fixed 2)
  }
  let crRed : CardDef := {
    name := "P15 Red Ogre", manaCost := ManaCost.ofColor .red,
    types := #[.creature], subtypes := #[.ogre], power := some (.fixed 3), toughness := some (.fixed 3)
  }
  let crVillain : CardDef := {
    name := "P15 Villain", manaCost := ManaCost.ofColor .black,
    types := #[.creature], subtypes := #[.villain], power := some (.fixed 2), toughness := some (.fixed 2)
  }
  let instA : CardDef := { name := "P15 Instant A", manaCost := ManaCost.ofColor .red, types := #[.instant] }
  let instB : CardDef := { name := "P15 Instant B", manaCost := ManaCost.ofColor .blue, types := #[.instant] }
  let relicDef : CardDef := { name := "P15 Test Relic", types := #[.artifact] }

  let revealedIdsSince (g : Game) (startIdx : Nat) : Array ObjectId :=
    (g.events.extract startIdx g.events.size).foldl (fun acc e =>
      match e.change with
      | .rules (.player (.revealed _ ids)) => acc ++ ids
      | _ => acc) #[]
  let hasRevealEventSince (g : Game) (startIdx : Nat) : Bool :=
    !(revealedIdsSince g startIdx).isEmpty

  -- 1. Interactive *Pattern Buffer Preservation*: mandatory 1-of-2 pick, rejects decline,
  --    emits no `GameEvent.revealed`, sends the unchosen card to graveyard.
  let gPbp0 := insertObject (insertObject g0 landA p0 (.library p0)) landB p0 (.library p0)
  let pbpIdx := gPbp0.events.size
  let pbpTop1 := (gPbp0.player p0).library.back!
  let pbpTop2 := (gPbp0.player p0).library[(gPbp0.player p0).library.size - 2]!
  let gPbpP := gPbp0.applyEffect p0 patternBufferPreservation.spellEffect.get! #[]
  let pbpRejectsDecline := !(gPbpP.applyAction p0 .decline).isOk
  let gPbpDone := mustApply gPbpP p0 (.choosePermanents #[pbpTop2])
  let patternBufferOk :=
    (match gPbpP.pending with
     | .resolutionChoice who (.chooseObjects spec) =>
       who == p0 && spec.candidates.size == 2 && spec.policy == .range 1 1 false
     | _ => false) &&
    pbpRejectsDecline &&
    !hasRevealEventSince gPbpP pbpIdx &&
    gPbpDone.pending == .none &&
    !hasRevealEventSince gPbpDone pbpIdx &&
    (gPbpDone.followMovedToZone? pbpTop2 (· == .hand p0)).isSome &&
    (gPbpDone.followMovedToZone? pbpTop1 (· == .graveyard p0)).isSome

  -- 2. Interactive *Satyr Wayfinder*: reveals top 4, prompts optional land pick,
  --    choosing land puts it to hand + rest to graveyard; declining puts all 4 to graveyard.
  let gSw0 :=
    insertObject (insertObject (insertObject (insertObject g0 instA p0 (.library p0)) landA p0 (.library p0))
      instB p0 (.library p0)) landB p0 (.library p0)
  let swIdx := gSw0.events.size
  let swGy0 := (gSw0.player p0).graveyard.size
  let gSwP := gSw0.applyTriggeredAbility p0 satyrWayfinder.triggeredAbilities[0]! none
  let swLands :=
    match gSwP.pending with
    | .resolutionChoice _ (.chooseObjects spec) => spec.candidates
    | _ => #[]
  let gSwTake := mustApply gSwP p0 (.choosePermanents #[swLands[0]!])
  let gSwDecl := mustApply gSwP p0 .decline
  let satyrWayfinderOk :=
    (match gSwP.pending with
     | .resolutionChoice who (.chooseObjects spec) =>
       who == p0 && spec.candidates.size == 2 && spec.policy == .range 0 1 true
     | _ => false) &&
    hasRevealEventSince gSwP swIdx &&
    gSwTake.pending == .none &&
    (gSwTake.player p0).hand.size == 1 &&
    (gSwTake.followMovedToZone? swLands[0]! (· == .hand p0)).isSome &&
    (gSwTake.player p0).graveyard.size == swGy0 + 3 &&
    gSwDecl.pending == .none &&
    (gSwDecl.player p0).hand.isEmpty &&
    (gSwDecl.player p0).graveyard.size == swGy0 + 4

  -- 3. Interactive *Herald's Horn*: matching top card prompts reveal+take vs decline;
  --    non-matching top card does not prompt.
  let gHhBase := insertObject g0 heraldsHorn p0 .battlefield (some p0) { chosenCreatureType := some .bear }
  let hhId := (gHhBase.permanentsOf p0).find? (·.name == heraldsHorn.name) |>.get!.id
  let hhAb := heraldsHorn.triggeredAbilities[0]!
  let gHhMatch0 := insertObject gHhBase crGreen p0 (.library p0)
  let hhMatchTop := (gHhMatch0.player p0).library.back!
  let hhMatchIdx := gHhMatch0.events.size
  let gHhMatchP := gHhMatch0.applyTriggeredAbility p0 hhAb (some hhId)
  let gHhMatchTake := mustApply gHhMatchP p0 (.choosePermanents #[hhMatchTop])
  let gHhMatchDecl := mustApply gHhMatchP p0 .decline
  let gHhMiss0 := insertObject gHhBase crRed p0 (.library p0)
  let hhMissTop := (gHhMiss0.player p0).library.back!
  let gHhMiss := gHhMiss0.applyTriggeredAbility p0 hhAb (some hhId)
  let heraldsHornOk :=
    (match gHhMatchP.pending with
     | .resolutionChoice who (.chooseObjects spec) =>
       who == p0 && spec.candidates == #[hhMatchTop] && spec.policy == .range 0 1 true
     | _ => false) &&
    !hasRevealEventSince gHhMatchP hhMatchIdx &&
    gHhMatchTake.pending == .none &&
    hasRevealEventSince gHhMatchTake hhMatchIdx &&
    (gHhMatchTake.followMovedToZone? hhMatchTop (· == .hand p0)).isSome &&
    gHhMatchDecl.pending == .none &&
    !hasRevealEventSince gHhMatchDecl hhMatchIdx &&
    (gHhMatchDecl.player p0).library.back? == some hhMatchTop &&
    gHhMiss.pending == .none &&
    (gHhMiss.player p0).library.back? == some hhMissTop

  -- 4. Mandatory *Hoshi Sato, Exolinguist*: rejects decline, emits no `GameEvent.revealed`.
  let gHoshi0 :=
    insertObject (insertObject (addPermanent g0 hoshiSatoExolinguist p0 p0) landA p0 (.library p0)) landB p0 (.library p0)
  let hoshiId := (gHoshi0.permanentsOf p0).find? (·.name == hoshiSatoExolinguist.name) |>.get!.id
  let hoshiIdx := gHoshi0.events.size
  let hoshiTop1 := (gHoshi0.player p0).library.back!
  let hoshiTop2 := (gHoshi0.player p0).library[(gHoshi0.player p0).library.size - 2]!
  let gHoshiP := gHoshi0.applyTriggeredAbility p0 hoshiSatoExolinguist.triggeredAbilities[0]! (some hoshiId)
  let hoshiRejectsDecline := !(gHoshiP.applyAction p0 .decline).isOk
  let gHoshiDone := mustApply gHoshiP p0 (.choosePermanents #[hoshiTop2])
  let hoshiOk :=
    (match gHoshiP.pending with
     | .resolutionChoice who (.chooseObjects spec) =>
       who == p0 && spec.candidates.size == 2 && spec.policy == .range 1 1 false
     | _ => false) &&
    hoshiRejectsDecline &&
    !hasRevealEventSince gHoshiP hoshiIdx &&
    gHoshiDone.pending == .none &&
    !hasRevealEventSince gHoshiDone hoshiIdx &&
    (gHoshiDone.followMovedToZone? hoshiTop2 (· == .hand p0)).isSome &&
    (gHoshiDone.followMovedToZone? hoshiTop1 (· == .library p0)).isSome

  -- 5. Interactive *Hit It!*: rejects decline, puts chosen land onto battlefield TAPPED
  --    (not graveyard), and puts the other 4 cards into graveyard.
  let gHit0 :=
    insertObject (insertObject (insertObject (insertObject (insertObject
      (addPermanent g0 hitIt p0 p0) instA p0 (.library p0)) landA p0 (.library p0))
      instB p0 (.library p0)) landB p0 (.library p0)) instA p0 (.library p0)
  let hitId := (gHit0.permanentsOf p0).find? (·.name == hitIt.name) |>.get!.id
  let hitGy0 := (gHit0.player p0).graveyard.size
  let gHitP := gHit0.applyTriggeredAbility p0 hitIt.triggeredAbilities[0]! (some hitId)
  let hitLands :=
    match gHitP.pending with
    | .resolutionChoice _ (.chooseObjects spec) => spec.candidates
    | _ => #[]
  let hitRejectsDecline := !(gHitP.applyAction p0 .decline).isOk
  let gHitDone := mustApply gHitP p0 (.choosePermanents #[hitLands[0]!])
  let hitLandOnBf? := gHitDone.followMovedToZone? hitLands[0]! (· == .battlefield)
  let hitItOk :=
    (match gHitP.pending with
     | .resolutionChoice who (.chooseObjects spec) =>
       who == p0 && spec.candidates.size == 2 && spec.policy == .range 1 1 false
     | _ => false) &&
    hitRejectsDecline &&
    gHitDone.pending == .none &&
    hitLandOnBf?.any (fun o => o.status.tapped && gHitDone.isLand o) &&
    (gHitDone.player p0).graveyard.size == hitGy0 + 4

  -- 6. *Branching Timeline* mandatory take-all parity: puts all revealed permanent cards
  --    onto the battlefield tapped without prompting, rest on bottom.
  let gBt0 :=
    insertObject (insertObject (insertObject
      (addPermanent (addPermanent (addPermanent g0 landA p0 p0) landB p0 p0) landC p0 p0)
      instA p0 (.library p0)) crGreen p0 (.library p0)) crRed p0 (.library p0)
  let btInstId := (gBt0.player p0).library[(gBt0.player p0).library.size - 3]!
  let gBtDone := gBt0.applyEffect p0 branchingTimeline.spellEffect.get! #[]
  let btGreen? := (gBtDone.permanentsOf p0).find? (·.name == crGreen.name)
  let btRed? := (gBtDone.permanentsOf p0).find? (·.name == crRed.name)
  let branchingTimelineOk :=
    gBtDone.pending == .none &&
    btGreen?.any (·.status.tapped) &&
    btRed?.any (·.status.tapped) &&
    (gBtDone.followMovedToZone? btInstId (· == .library p0)).isSome

  -- 7. Multiplayer *Gift of Perfection*: reveals across both opponents in APNAP order,
  --    prompts on multiple revealed creatures, assimilates chosen creature under controller,
  --    and puts each opponent's remaining revealed cards on bottom of their library.
  let gGop0 :=
    insertObject (insertObject (insertObject (insertObject g3
      crGreen p1 (.library p1)) instA p1 (.library p1))
      crRed p2 (.library p2)) instB p2 (.library p2)
  let p1CrId := (gGop0.player p1).library[(gGop0.player p1).library.size - 2]!
  let p1InstId := (gGop0.player p1).library.back!
  let p2CrId := (gGop0.player p2).library[(gGop0.player p2).library.size - 2]!
  let p2InstId := (gGop0.player p2).library.back!
  let p1Lib0 := (gGop0.player p1).library.size
  let p2Lib0 := (gGop0.player p2).library.size
  let gGopP := gGop0.applyEffect p0 giftOfPerfection.spellEffect.get! #[]
  let gopRejectsDecline := !(gGopP.applyAction p0 .decline).isOk
  let gGopMid := mustApply gGopP p0 (.choosePermanents #[p2CrId])
  let gGopDone := (gGopMid.resolvePendingRandom (Rng.ofSeed 15)).2
  let gopAssim? := gGopDone.followMovedToZone? p2CrId (· == .battlefield)
  let giftOfPerfectionOk :=
    (match gGopP.pending with
     | .resolutionChoice who (.chooseObjects spec) =>
       who == p0 && spec.candidates == #[p1CrId, p2CrId] && spec.policy == .range 1 1 false
     | _ => false) &&
    gopRejectsDecline &&
    gGopDone.pending == .none &&
    gopAssim?.any (fun o =>
      gGopDone.controlledBy o p0 &&
      o.status.plusOnePlusOne == 1 &&
      gGopDone.isArtifact o && gGopDone.isCreature o &&
      gGopDone.hasSubtype o .borg && !gGopDone.hasSubtype o .ogre) &&
    (gGopDone.player p1).library.size == p1Lib0 &&
    (gGopDone.followMovedToZone? p1CrId (· == .library p1)).isSome &&
    (gGopDone.followMovedToZone? p1InstId (· == .library p1)).isSome &&
    (gGopDone.player p2).library.size == p2Lib0 - 1 &&
    (gGopDone.followMovedToZone? p2InstId (· == .library p2)).isSome

  -- 8. Interactive *Fact or Fiction* (2-player direct opponent split + controller pick;
  --    3-player opponent selection + opponent split + controller pick).
  let gFof2Split := g0.applyEffect p0 factOrFiction.spellEffect.get! #[]
  let fof2Cands :=
    match gFof2Split.pending with
    | .resolutionChoice _ (.chooseObjects spec) => spec.candidates
    | _ => #[]
  let gFof2Pick := mustApply gFof2Split p1 (.choosePermanents (fof2Cands.extract 0 2))
  let gFof2Acc := mustApply gFof2Pick p0 .accept
  let gFof2Decl := mustApply gFof2Pick p0 .decline
  let gFof3Opp := g3.applyEffect p0 factOrFiction.spellEffect.get! #[]
  let gFof3Split := mustApply gFof3Opp p0 (.chooseMode 1) -- pick p2
  let fof3Cands :=
    match gFof3Split.pending with
    | .resolutionChoice _ (.chooseObjects spec) => spec.candidates
    | _ => #[]
  let gFof3Pick := mustApply gFof3Split p2 (.choosePermanents (fof3Cands.extract 0 1))
  let gFof3Done := mustApply gFof3Pick p0 .decline -- pick Pile 2 (4 cards)
  let factOrFictionOk :=
    (match gFof2Split.pending with
     | .resolutionChoice who (.chooseObjects spec) =>
       who == p1 && spec.candidates.size == 5 && spec.policy == .range 0 5 true
     | _ => false) &&
    (match gFof2Pick.pending with
     | .resolutionChoice who (.chooseBool ..) => who == p0
     | _ => false) &&
    gFof2Acc.pending == .none && (gFof2Acc.player p0).hand.size == 2 && (gFof2Acc.player p0).graveyard.size == 3 &&
    gFof2Decl.pending == .none && (gFof2Decl.player p0).hand.size == 3 && (gFof2Decl.player p0).graveyard.size == 2 &&
    (match gFof3Opp.pending with
     | .resolutionChoice who (.chooseOption (.player ps ..)) => who == p0 && ps == #[p1, p2]
     | _ => false) &&
    (match gFof3Split.pending with
     | .resolutionChoice who (.chooseObjects spec) => who == p2 && spec.candidates.size == 5
     | _ => false) &&
    gFof3Done.pending == .none && (gFof3Done.player p0).hand.size == 4 && (gFof3Done.player p0).graveyard.size == 1

  -- 9. Interactive `.reveal` selection + bound discard:
  --    (a) Live *Klaw, Sonic Subjugator* with `hand.size > n`: opponent picks `n` cards without
  --        revealing unchosen hand cards, then controller picks 1 of the revealed cards to discard.
  --    (b) General filtered `.reveal` with `.bind`.
  let gKlaw0 :=
    insertObject (insertObject (insertObject (insertObject
      (insertObject (emptyHand g0 p1) crGreen p0 (.graveyard p0))
      landA p1 (.hand p1)) landB p1 (.hand p1)) instA p1 (.hand p1)) instB p1 (.hand p1)
  let klawHand := (gKlaw0.player p1).hand
  let klawIdx := gKlaw0.events.size
  let gKlawRevP := gKlaw0.applyTriggeredAbility p0 klawSonicSubjugator.triggeredAbilities[0]! none #[.player p1]
  let klawChosenRev := #[klawHand[0]!, klawHand[2]!]
  let gKlawDiscP := mustApply gKlawRevP p1 (.choosePermanents klawChosenRev)
  let klawRevIds := revealedIdsSince gKlawDiscP klawIdx
  let gKlawDone := mustApply gKlawDiscP p0 (.choosePermanents #[klawHand[2]!])
  let klawOk :=
    (match gKlawRevP.pending with
     | .resolutionChoice who (.chooseObjects spec) =>
       who == p1 && spec.candidates.size == 4 && spec.policy == .range 2 2 false
     | _ => false) &&
    !hasRevealEventSince gKlawRevP klawIdx &&
    klawRevIds == klawChosenRev &&
    !klawRevIds.contains klawHand[1]! && !klawRevIds.contains klawHand[3]! &&
    (match gKlawDiscP.pending with
     | .resolutionChoice who (.chooseObjects spec) =>
       who == p0 && spec.candidates == klawChosenRev && spec.policy == .range 1 1 false
     | _ => false) &&
    gKlawDone.pending == .none &&
    (gKlawDone.player p1).hand.size == 3 &&
    (gKlawDone.followMovedToZone? klawHand[2]! (· == .graveyard p1)).isSome &&
    (gKlawDone.player p1).hand.contains klawHand[0]! &&
    (gKlawDone.player p1).hand.contains klawHand[1]! &&
    (gKlawDone.player p1).hand.contains klawHand[3]!

  let filtRevealEff : Effect := {
    body := .bind ⟨0⟩
      (.player (.reveal .you (.inZones .yourHand (.hasType .creature)) (some (.upTo (.const 1)))))
      (.ifCond (.stepSucceeded ⟨0⟩) (Instruction.gainLifeFixed 3) .noop)
  }
  let gFrev0 := insertObject (insertObject (insertObject g0 landA p0 (.hand p0)) crGreen p0 (.hand p0)) crRed p0 (.hand p0)
  let frevCands := ((gFrev0.player p0).hand).filter fun id => (gFrev0.findObject? id).any gFrev0.isCreature
  let frevIdx := gFrev0.events.size
  let gFrevP := gFrev0.applyEffect p0 filtRevealEff #[]
  let gFrevTake := mustApply gFrevP p0 (.choosePermanents #[frevCands[0]!])
  let gFrevDecl := mustApply gFrevP p0 .decline
  let filteredRevealOk :=
    (match gFrevP.pending with
     | .resolutionChoice who (.chooseObjects spec) =>
       who == p0 && spec.candidates == frevCands && spec.policy == .range 0 1 true
     | _ => false) &&
    gFrevTake.pending == .none &&
    revealedIdsSince gFrevTake frevIdx == #[frevCands[0]!] &&
    (gFrevTake.player p0).life == (gFrev0.player p0).life + 3 &&
    gFrevDecl.pending == .none &&
    !hasRevealEventSince gFrevDecl frevIdx &&
    (gFrevDecl.player p0).life == (gFrev0.player p0).life

  -- 10. `ctx`/`.bind`-preserving `isSacEachCreature` / `isNontokenSacEach` &
  --     multi-count / filtered `.forEach` sacrifice fallthrough.
  let boundEachSacEff : Effect := {
    body := .bind ⟨0⟩ Effect.triggerEachPlayerSacrificesCreature.body
      (.ifCond (.stepSucceeded ⟨0⟩) (Instruction.gainLifeFixed 4) .noop)
  }
  let gBsac0 := addPermanent (addPermanent g0 crGreen p0 p0) crRed p1 p1
  let bsac0 := (gBsac0.permanentsOf p0).find? (·.name == crGreen.name) |>.get!.id
  let bsac1 := (gBsac0.permanentsOf p1).find? (·.name == crRed.name) |>.get!.id
  let gBsacP0 := gBsac0.applyEffect p0 boundEachSacEff #[]
  let gBsacP1 := mustApply gBsacP0 p0 (.sacrifice bsac0)
  let gBsacDone := mustApply gBsacP1 p1 (.sacrifice bsac1)

  let boundNontokenSacEff : Effect := {
    body := .bind ⟨0⟩ Effect.deathDeathtouchOppSac.body
      (.ifCond (.stepSucceeded ⟨0⟩) (Instruction.gainLifeFixed 5) .noop)
  }
  let gBntP := gBsac0.applyEffect p0 boundNontokenSacEff #[]
  let gBntDone := mustApply gBntP p1 (.sacrifice bsac1)

  let twoSacEachEff : Effect := {
    body := .forEach (.eachPlayer .any) ⟨0⟩
      (.moveZone (.inZones .battlefield (.all #[.hasType .creature, .controlledBy (.ofExpr (.stepPlayers ⟨0⟩))]))
        .graveyard .sacrifice
        { choice? := some { chooser := .player (.stepPlayers ⟨0⟩), count := .exact (.const 2) } })
  }
  let gTwoSac0 := addPermanent (addPermanent (addPermanent g0 crGreen p0 p0) crRed p0 p0) crVillain p0 p0
  let tsIds := (gTwoSac0.creaturesControlledBy p0).map (·.id)
  let gTwoSacP := gTwoSac0.applyEffect p0 twoSacEachEff #[]
  let gTwoSacDone := mustApply gTwoSacP p0 (.choosePermanents #[tsIds[0]!, tsIds[1]!])

  let filtSacEachEff : Effect := {
    body := .forEach (.eachPlayer .any) ⟨0⟩
      (.moveZone (.inZones .battlefield (.all #[.hasType .creature, .controlledBy (.ofExpr (.stepPlayers ⟨0⟩))]))
        .graveyard .sacrifice
        { choice? := some ({
            chooser := .player (.stepPlayers ⟨0⟩)
            count := .exact (.const 1)
            filter? := some (.hasColor (.literal .green))
          }) })
  }
  let crGreen2 : CardDef := { crGreen with name := "P15 Green Elf" }
  let gFiltSac0 := addPermanent (addPermanent (addPermanent g0 crGreen p0 p0) crGreen2 p0 p0) crRed p0 p0
  let gFiltSacP := gFiltSac0.applyEffect p0 filtSacEachEff #[]
  let greenId := (gFiltSac0.permanentsOf p0).find? (·.name == crGreen.name) |>.get!.id
  let redId := (gFiltSac0.permanentsOf p0).find? (·.name == crRed.name) |>.get!.id
  let gFiltSacDone := mustApply gFiltSacP p0 (.choosePermanents #[greenId])
  let forEachSacOk :=
    gBsacDone.pending == .none &&
    (gBsacDone.player p0).life == (gBsac0.player p0).life + 4 &&
    gBntDone.pending == .none &&
    (gBntDone.player p0).life == (gBsac0.player p0).life + 5 &&
    (match gTwoSacP.pending with
     | .resolutionChoice who (.chooseObjects spec) =>
       who == p0 && spec.candidates.size == 3 && spec.policy == .range 2 2 false
     | _ => false) &&
    gTwoSacDone.pending == .none && (gTwoSacDone.creaturesControlledBy p0).size == 1 &&
    (match gFiltSacP.pending with
     | .resolutionChoice who (.chooseObjects spec) =>
       who == p0 && spec.candidates.size == 2 && spec.candidates.contains greenId &&
         !spec.candidates.contains redId && spec.policy == .range 1 1 false
     | _ => false) &&
    gFiltSacDone.pending == .none &&
    (gFiltSacDone.findObject? greenId).isNone &&
    (gFiltSacDone.findObject? redId).isSome

  -- 11. Guarded `isSingleDiscardDraw` (`onNo`, `drawWho != .you`, `cost.bindVar?`) &
  --     `ctx`-preserving villain connive (with `onNo` and trailing `.seq`).
  let discCost : CostSpec := { items := #[.discard (.count (.const 1)) .hand] }
  let discOnNoEff : Effect := {
    body := .optional .you (some discCost) (Instruction.drawFixed 1) (Instruction.loseLifeFixed 2) 1
  }
  let gDno0 := insertObject g0 landA p0 (.hand p0)
  let gDnoP := gDno0.applyEffect p0 discOnNoEff #[]
  let gDnoDecl := mustApply gDnoP p0 .decline
  let discDrawOppEff : Effect := {
    targets := .opponent
    body := .optional .you (some discCost) (Instruction.drawFixed 1 (.target 0)) .noop 1
  }
  let gDopp0 := insertObject (emptyHand g0 p1) landA p0 (.hand p0)
  let doppCard := (gDopp0.player p0).hand.back!
  let gDoppP := gDopp0.applyEffect p0 discDrawOppEff #[.player p1]
  let gDoppPay := mustApply gDoppP p0 (.choosePermanents #[doppCard])
  let discBindCost : CostSpec := { items := #[.discard (.count (.const 1)) .hand], bindVar? := some ⟨0⟩ }
  let discBindEff : Effect := {
    body := .seq #[
      .optional .you (some discBindCost) (Instruction.drawFixed 1) .noop 1,
      .ifCond (.exists (.filter (.stepObjects ⟨0⟩) (.hasType .land))) (Instruction.gainLifeFixed 6) .noop
    ]
  }
  let gDbind0 := insertObject g0 landA p0 (.hand p0)
  let dbindCard := (gDbind0.player p0).hand.back!
  let gDbindP := gDbind0.applyEffect p0 discBindEff #[]
  let gDbindPay := mustApply gDbindP p0 (.choosePermanents #[dbindCard])

  let villainSeqEff : Effect := {
    body := .seq #[
      .optional .you none (.player (.connive .triggerSubject)) (Instruction.gainLifeFixed 5) 1,
      Instruction.gainLifeFixed 2
    ]
  }
  let gVcon0 := insertObject (addPermanent (addPermanent g0 bear p0 p0) crVillain p0 p0) instA p0 (.hand p0)
  let vSrcId := (gVcon0.permanentsOf p0).find? (·.name == bear.name) |>.get!.id
  let vVilId := (gVcon0.permanentsOf p0).find? (·.name == crVillain.name) |>.get!.id
  let gVconP := gVcon0.applyUnifiedAbility p0 villainSeqEff #[.permanent vVilId] (some vSrcId)
  let gVconDecl := mustApply gVconP p0 .decline
  let gVconAcc0 := mustApply gVconP p0 .accept
  let gVconAcc := mustApply gVconAcc0 p0 (.discard ((gVconAcc0.player p0).hand.back!))
  let discardAndVillainOk :=
    gDnoDecl.pending == .none && (gDnoDecl.player p0).life == (gDno0.player p0).life - 2 &&
    gDoppPay.pending == .none && (gDoppPay.player p0).hand.isEmpty && (gDoppPay.player p1).hand.size == 1 &&
    gDbindPay.pending == .none && (gDbindPay.player p0).life == (gDbind0.player p0).life + 6 &&
    gVconDecl.pending == .none && (gVconDecl.player p0).life == (gVcon0.player p0).life + 7 &&
    gVconAcc.pending == .none && (gVconAcc.player p0).life == (gVcon0.player p0).life + 2 &&
    (gVconAcc.object! vVilId).status.plusOnePlusOne == 1

  -- 12. Source-attributed `.ifCond` failure logs (non-Viv-Vision power ≥ 4 and non-Mind-Stone harnessed).
  let gIf0 := addPermanent (addPermanent g0 bear p0 p0) relicDef p0 p0
  let ifBearId := (gIf0.permanentsOf p0).find? (·.name == bear.name) |>.get!.id
  let ifRelicId := (gIf0.permanentsOf p0).find? (·.name == relicDef.name) |>.get!.id
  let pow4Eff : Effect := {
    body := .ifCond (.cmp .ge (.objectStat .power .this) (.const 4)) (Instruction.drawFixed 1) .noop
  }
  let harnessEff : Effect := {
    body := .ifCond TriggeredAbility.condSourceHarnessed (Instruction.drawFixed 1) .noop
  }
  let gIfPow := gIf0.applyUnifiedAbility p0 pow4Eff #[] (some ifBearId)
  let gIfHar := gIf0.applyUnifiedAbility p0 harnessEff #[] (some ifRelicId)
  let ifCondLogsOk :=
    gIfPow.log.any (fun s => mentions s "Event Bear's power is not 4 or greater") &&
    !gIfPow.log.any (fun s => mentions s "Viv Vision") &&
    gIfHar.log.any (fun s => mentions s "P15 Test Relic is not harnessed") &&
    !gIfHar.log.any (fun s => mentions s "The Mind Stone")

  -- 13. PR #760 review regressions: *Proteus Staff* vs. *Jhoira, Weatherlight Corsair*
  --     (a) *Proteus Staff* targeting opponent's creature enters the revealed creature under
  --         the opponent's control and prompts `.orderObjects` (`.bottomAnyOrder`) for the rest.
  --     (b) *Jhoira, Weatherlight Corsair* targeting opponent enters the historic permanent
  --         under your control, leaves `.bottomRandom` (`Pending.resolveRandom`), and loses MV life.
  let gPs0 :=
    insertObject (insertObject (insertObject
      (addPermanent (addPermanent g0 proteusStaff p0 p0) crRed p1 p1)
      crGreen p1 (.library p1)) instA p1 (.library p1)) instB p1 (.library p1)
  let psId := (gPs0.permanentsOf p0).find? (·.name == proteusStaff.name) |>.get!.id
  let psTargetId := (gPs0.permanentsOf p1).find? (·.name == crRed.name) |>.get!.id
  let psLib := (gPs0.player p1).library
  let psTop1 := psLib.back!
  let psTop2 := psLib[psLib.size - 2]!
  let psHitCr := psLib[psLib.size - 3]!
  let gPsAsk := gPs0.applyUnifiedAbility p0 proteusStaff.activatedAbilities[0]!.effect #[.permanent psTargetId] (some psId)
  let gPsDone := mustApply gPsAsk p1 (.choosePermanents #[psTop2, psTop1])
  let psHitBf? := gPsDone.followMovedToZone? psHitCr (· == .battlefield)
  let psBot0? := (gPsDone.player p1).library[0]?
  let psBot1? := (gPsDone.player p1).library[1]?
  let proteusStaffOk :=
    (match gPsAsk.pending with
     | .resolutionChoice who (.orderObjects ids dest _ false) =>
       who == p1 && dest == .library p1 && ids == #[psTop1, psTop2]
     | _ => false) &&
    gPsDone.pending == .none &&
    psHitBf?.any (fun o => gPsDone.controlledBy o p1 && !gPsDone.controlledBy o p0) &&
    psBot0? == (gPsDone.followMovedToZone? psTop2 (· == .library p1)).map (·.id) &&
    psBot1? == (gPsDone.followMovedToZone? psTop1 (· == .library p1)).map (·.id)

  let historicArt3 : CardDef := { name := "P15 Historic Relic", manaCost := ManaCost.ofGeneric 3, types := #[.artifact] }
  let gJh0 :=
    insertObject (insertObject (insertObject
      (addPermanent g0 jhoiraWeatherlightCorsair p0 p0)
      historicArt3 p1 (.library p1)) instA p1 (.library p1)) instB p1 (.library p1)
  let jhId := (gJh0.permanentsOf p0).find? (·.name == jhoiraWeatherlightCorsair.name) |>.get!.id
  let jhLib := (gJh0.player p1).library
  let jhHit := jhLib[jhLib.size - 3]!
  let gJhAsk := gJh0.applyTriggeredAbility p0 jhoiraWeatherlightCorsair.triggeredAbilities[0]! (some jhId) #[.player p1]
  let gJhDone := (gJhAsk.resolvePendingRandom (Rng.ofSeed 15)).2
  let jhHitBf? := gJhDone.followMovedToZone? jhHit (· == .battlefield)
  let jhoiraOppOk :=
    (match gJhAsk.pending with
     | .resolveRandom (.orderInto ids (.library q) _) => q == p1 && ids.size == 2
     | _ => false) &&
    gJhDone.pending == .none &&
    jhHitBf?.any (fun o => gJhDone.controlledBy o p0 && !gJhDone.controlledBy o p1) &&
    (gJhDone.player p0).life == (gJh0.player p0).life - 3

  mustHold "p15_patternBuffer" patternBufferOk &&
  mustHold "p15_satyrWayfinder" satyrWayfinderOk &&
  mustHold "p15_heraldsHorn" heraldsHornOk &&
  mustHold "p15_hoshiSato" hoshiOk &&
  mustHold "p15_hitIt" hitItOk &&
  mustHold "p15_branchingTimeline" branchingTimelineOk &&
  mustHold "p15_giftOfPerfection" giftOfPerfectionOk &&
  mustHold "p15_factOrFiction" factOrFictionOk &&
  mustHold "p15_klaw" klawOk &&
  mustHold "p15_filteredReveal" filteredRevealOk &&
  mustHold "p15_forEachSac" forEachSacOk &&
  mustHold "p15_discardAndVillain" discardAndVillainOk &&
  mustHold "p15_ifCondLogs" ifCondLogsOk &&
  mustHold "p15_proteusStaff" proteusStaffOk &&
  mustHold "p15_jhoiraOpp" jhoiraOppOk &&
  mustHold "p15.replay" (replayOk #[
    gPbpP, gPbpDone, gSwTake, gSwDecl, gHhMatchTake, gHhMatchDecl, gHhMiss,
    gHoshiDone, gHitDone, gBtDone, gGopDone,
    gFof2Acc, gFof2Decl, gFof3Done,
    gKlawDiscP, gKlawDone, gFrevTake, gFrevDecl,
    gBsacDone, gBntDone, gTwoSacDone, gFiltSacDone,
    gDnoDecl, gDoppPay, gDbindPay, gVconDecl, gVconAcc,
    gIfPow, gIfHar, gPsAsk, gPsDone, gJhAsk, gJhDone
  ])

end Phase15Regressions

/-!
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
#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let p2 : PlayerId := ⟨2⟩
  let g0 := emptyHand miniAfterDraw p0
  let g3 := emptyHand (emptyHand (emptyHand miniThreePlayer p0) p1) p2
  let landA : CardDef := { name := "P16 Land A", types := #[.land], subtypes := #[.forest] }
  let landB : CardDef := { name := "P16 Land B", types := #[.land], subtypes := #[.island] }
  let landC : CardDef := { name := "P16 Land C", types := #[.land], subtypes := #[.mountain] }
  let shockLand : CardDef := {
    name := "P16 Shock Land", types := #[.land], subtypes := #[.plains]
    staticAbilities := #[StaticAbility.entersTappedUnlessPayLife 2]
  }
  let shockRelic3 : CardDef := {
    name := "P16 Shock Relic", manaCost := ManaCost.ofGeneric 3, types := #[.artifact]
    staticAbilities := #[StaticAbility.entersTappedUnlessPayLife 2]
  }
  let crBear : CardDef := creature "P16 Green Bear" (ManaCost.ofColor .green) #[.bear] 2 2
  let crElf : CardDef := creature "P16 Elf" (ManaCost.ofColor .green) #[.elf] 2 2
  let crBorg : CardDef := {
    creature "P16 Borg Drone" (ManaCost.ofGeneric 2) #[.borg] 2 2 with
    types := #[.artifact, .creature]
  }
  let crOfficer : CardDef := creature "P16 Officer" (ManaCost.ofGeneric 1) #[.human, .officer] 2 2
  let crBig10 : CardDef := creature "P16 Titan" (ManaCost.ofGeneric 6) #[.giant] 10 10
  let crOgre : CardDef := creature "P16 Ogre" (ManaCost.ofColor .red) #[.ogre] 3 3
  let instMv1 : CardDef := {
    name := "P16 Gain One", manaCost := ManaCost.ofColor .white, types := #[.instant]
    spellAbility := some { effect := Effect.gainLife 1 }
  }
  let sorcMv2 : CardDef := {
    name := "P16 Gain Two", manaCost := ManaCost.ofGeneric 2, types := #[.sorcery]
    spellAbility := some { effect := Effect.gainLife 2 }
  }
  let sorcMv3 : CardDef := {
    name := "P16 Gain Three", manaCost := ManaCost.ofGeneric 3, types := #[.sorcery]
    spellAbility := some { effect := Effect.gainLife 3 }
  }
  let sorcMv4 : CardDef := {
    name := "P16 Gain Four", manaCost := ManaCost.ofGeneric 4, types := #[.sorcery]
    spellAbility := some { effect := Effect.gainLife 4 }
  }
  let greenSorc1 : CardDef := {
    name := "P16 Green Boon", manaCost := ManaCost.ofColor .green, types := #[.sorcery]
    spellAbility := some { effect := Effect.gainLife 2 }
  }

  -- 1. Live *The Borg Queen* (`exileWhileRevealing` + assimilate + missed cards on bottom random)
  --    plus general multi-player APNAP `exileWhileRevealing`.
  let gBq0 :=
    insertObject (insertObject (insertObject
      (addPermanent g0 theBorgQueen p0 p0)
      crOgre p1 (.library p1)) instMv1 p1 (.library p1)) sorcMv2 p1 (.library p1)
  let bqId := (gBq0.permanentsOf p0).find? (·.name == theBorgQueen.name) |>.get!.id
  let bqLib := (gBq0.player p1).library
  let bqOgreId := bqLib[bqLib.size - 3]!
  let bqLib0 := bqLib.size
  let gBqMid := gBq0.applyTriggeredAbility p0 theBorgQueen.triggeredAbilities[0]! (some bqId) #[.player p1]
  let gBqDone := (gBqMid.resolvePendingRandom (Rng.ofSeed 16)).2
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

  let mpExileEff : Effect := {
    body := .player (.inspectLibrary {
      source := .revealUntil (.matching .opponent .any) (.hasType .creature) (.const 1) true
      action := .moveAll (.battlefield .controller) {} (.all #[])
      rest := .bottomRandom
      chooser := .you
    })
  }
  let gMpEx0 :=
    insertObject (insertObject (insertObject (insertObject g3
      crBear p1 (.library p1)) instMv1 p1 (.library p1))
      crOgre p2 (.library p2)) sorcMv2 p2 (.library p2)
  let mpP1Lib0 := (gMpEx0.player p1).library.size
  let mpP2Lib0 := (gMpEx0.player p2).library.size
  let gMpExDone := gMpEx0.applyEffect p0 mpExileEff #[]
  let mpExileOk :=
    gMpExDone.pending == .none &&
    (gMpExDone.permanentsOf p0).any (·.name == crBear.name) &&
    (gMpExDone.permanentsOf p0).any (·.name == crOgre.name) &&
    !(gMpExDone.objects.any (·.zone == .exile)) &&
    (gMpExDone.player p1).library.size == mpP1Lib0 - 1 &&
    (gMpExDone.player p2).library.size == mpP2Lib0 - 1

  -- 2. Paused-ETB *Jhoira, Weatherlight Corsair* & *Will Riker, First in the Field*:
  --    CR 616.1 ETB replacement pause must preserve bound `StepOutcome` for `.bindClose`.
  let gJhPause0 :=
    insertObject (insertObject (insertObject
      (addPermanent g0 jhoiraWeatherlightCorsair p0 p0)
      shockRelic3 p1 (.library p1)) instMv1 p1 (.library p1)) sorcMv2 p1 (.library p1)
  let jhPId := (gJhPause0.permanentsOf p0).find? (·.name == jhoiraWeatherlightCorsair.name) |>.get!.id
  let gJhPaused := gJhPause0.applyTriggeredAbility p0 jhoiraWeatherlightCorsair.triggeredAbilities[0]! (some jhPId) #[.player p1]
  let gJhAfterRepl := mustApply gJhPaused p0 .decline -- enter tapped
  let gJhResumed := (gJhAfterRepl.resolvePendingRandom (Rng.ofSeed 16)).2
  let jhoiraPausedOk :=
    (match gJhPaused.pending with | .chooseReplacement q _ => q == p0 | _ => false) &&
    gJhResumed.pending == .none &&
    (gJhResumed.permanentsOf p0).any (fun o => o.name == shockRelic3.name && o.status.tapped) &&
    (gJhResumed.player p0).life == (gJhPause0.player p0).life - 3

  -- *Will Riker* paused on `shockLand` (plus second land `landB`): both lands enter,
  -- `.bindClose` captures both, and the `.stepBegins .end (.player .you)` delayed trigger
  -- ignores opponent's end step and sacrifices both at `p0`'s next end step!
  let gWrOppTurn0 :=
    insertObject (insertObject (insertObject (insertObject
      (addPermanent g0.startNextTurnAndBegin willRikerFirstInTheField p0 p0)
      landB p0 (.library p0)) instMv1 p0 (.library p0))
      shockLand p0 (.library p0)) sorcMv2 p0 (.library p0)
  let wrId := (gWrOppTurn0.permanentsOf p0).find? (·.name == willRikerFirstInTheField.name) |>.get!.id
  let gWrPaused := gWrOppTurn0.applyTriggeredAbility p0 willRikerFirstInTheField.triggeredAbilities[0]! (some wrId)
  let gWrAfterRepl := mustApply gWrPaused p0 .decline
  let gWrDone := (gWrAfterRepl.resolvePendingRandom (Rng.ofSeed 16)).2
  let gWrOppEnd := gWrDone.beginStep .end
  let gWrMyTurn := gWrOppEnd.startNextTurnAndBegin
  let gWrMyEnd := gWrMyTurn.beginStep .end
  let gWrSacDone := gWrMyEnd.resolveTop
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

  -- 3. Optional hand-put multi-count & enter modifiers:
  --    *Lt. Arex, Ever-Adapting*, *Starfleet Communicator*, and *Chief Montgomery Scott*.
  let gArex0 :=
    insertObject (insertObject (insertObject (insertObject
      (addPermanent g0 ltArexEverAdapting p0 p0)
      landA p0 (.hand p0)) landB p0 (.hand p0)) landC p0 (.hand p0)) crBear p0 (.hand p0)
  let arexId := (gArex0.permanentsOf p0).find? (·.name == ltArexEverAdapting.name) |>.get!.id
  let arexHandLands := ((gArex0.player p0).hand).filter fun id => (gArex0.object! id).name.startsWith "P16 Land"
  let gArexP := gArex0.applyTriggeredAbility p0 ltArexEverAdapting.triggeredAbilities[0]! (some arexId)
  let gArexPut2 := mustApply gArexP p0 (.choosePermanents #[arexHandLands[0]!, arexHandLands[1]!])
  let gArexDecl := mustApply gArexP p0 .decline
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

  -- *Starfleet Communicator*: 3 creatures equipped with Communicators → 2 OTHER equipped creatures →
  -- draws 2, prompts `up to 2` lands from hand tapped!
  let gComm0 :=
    insertObject (insertObject (insertObject
      (addPermanent (addPermanent (addPermanent
        (addPermanent (addPermanent (addPermanent g0
          crBear p0 p0) crElf p0 p0) crOgre p0 p0)
          starfleetCommunicator p0 p0) starfleetCommunicator p0 p0) starfleetCommunicator p0 p0)
      landA p0 (.hand p0)) landB p0 (.hand p0)) landC p0 (.hand p0)
  let commHosts := #[
    (gComm0.permanentsOf p0).find? (·.name == crBear.name) |>.get!,
    (gComm0.permanentsOf p0).find? (·.name == crElf.name) |>.get!,
    (gComm0.permanentsOf p0).find? (·.name == crOgre.name) |>.get!
  ]
  let commEquips := (gComm0.permanentsOf p0).filter (·.name == starfleetCommunicator.name)
  let gCommEq :=
    ((gComm0.attachSourceTo commEquips[0]! commHosts[0]! (cause := some testCause)).attachSourceTo
      commEquips[1]! commHosts[1]! (cause := some testCause)).attachSourceTo
      commEquips[2]! commHosts[2]! (cause := some testCause)
  let commTrig := (gCommEq.triggeredAbilities (gCommEq.object! commHosts[0]!.id))[0]!
  let commHandBefore := (gCommEq.player p0).hand.size
  let commLandIds := ((gCommEq.player p0).hand).filter fun id => (gCommEq.object! id).name.startsWith "P16 Land"
  let gCommP := gCommEq.applyTriggeredAbility p0 commTrig (some commHosts[0]!.id)
  let gCommDone := mustApply gCommP p0 (.choosePermanents #[commLandIds[0]!, commLandIds[1]!])
  let starfleetCommOk :=
    (gCommP.player p0).hand.size == commHandBefore + 2 &&
    (match gCommP.pending with
     | .resolutionChoice who (.chooseObjects spec) =>
       who == p0 && spec.policy == .range 0 2 true
     | _ => false) &&
    gCommDone.pending == .none &&
    (gCommDone.permanentsOf p0).any (fun o => o.name == landA.name && o.status.tapped) &&
    (gCommDone.permanentsOf p0).any (fun o => o.name == landB.name && o.status.tapped)

  -- *Chief Montgomery Scott*: 2 `landA` + 1 `landB` + 1 `landC` = 3 differently named lands.
  -- Creature gets 3 +1/+1 counters (0 charge); Spacecraft gets 3 charge counters (0 +1/+1).
  let gScottBase :=
    insertObject (insertObject
      (addPermanent (addPermanent (addPermanent (addPermanent
        (addPermanent g0 chiefMontgomeryScott p0 p0)
        landA p0 p0) landA p0 p0) landB p0 p0) landC p0 p0)
      crBear p0 (.hand p0)) uSSFarragutBoldExplorer p0 (.hand p0)
  let scottId := (gScottBase.permanentsOf p0).find? (·.name == chiefMontgomeryScott.name) |>.get!.id
  let scottBearHandId := ((gScottBase.player p0).hand).find? (fun id => (gScottBase.object! id).name == crBear.name) |>.get!
  let scottShipHandId := ((gScottBase.player p0).hand).find? (fun id => (gScottBase.object! id).name == uSSFarragutBoldExplorer.name) |>.get!
  let gScottP := gScottBase.applyUnifiedAbility p0 chiefMontgomeryScott.activatedAbilities[0]!.effect #[] (some scottId)
  let gScottCr := mustApply gScottP p0 (.choosePermanents #[scottBearHandId])
  let gScottShip := mustApply gScottP p0 (.choosePermanents #[scottShipHandId])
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

  -- 4. Live *Infinite Diversity* (CR 707.12 exiled copies + multi-cast + cease on finish)
  --    and *Q, Stacking the Deck* (CR 707.12 paid exiled copy + cease on decline).
  let gId0 :=
    insertObject (addPermanent (addPermanent (addPermanent g0 crBear p0 p0) crElf p0 p0) crBorg p0 p0)
      instMv1 p0 (.graveyard p0)
  let idGyCard := (gId0.player p0).graveyard.back!
  let gIdP1 := gId0.applyEffect p0 infiniteDiversity.spellEffect.get! #[.card idGyCard]
  let idCopies :=
    match gIdP1.pending with
    | .resolutionChoice _ (.castDuringResolution spec) => spec.eligible
    | _ => #[]
  let gIdCast1 := mustApply gIdP1 p0 (.cast idCopies[0]!)
  let gIdCast2 := mustApply gIdCast1 p0 (.cast idCopies[1]!)
  let gIdDecl2 := mustApply gIdCast1 p0 .decline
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

  -- *Q, Stacking the Deck*: copy exiled nonland card, cast for mana or decline to cease copy.
  let qGrantedEff : Effect := {
    body := .bind ⟨0⟩
      (.stack (.copyStackObject .this (.const 1) false))
      (.stack (.mayCastOrPlay (.stepObjects ⟨0⟩)
        { duration := .untilEndOfTurn, landsAllowed := false, freeCast := false, castNow := true }))
  }
  let gQ0 :=
    (insertObject g0 greenSorc1 p0 .exile).addMana p0 (.colored .green) 1 (cause := some testCause)
  let qExId := (gQ0.objects.filter (·.zone == .exile)).back!.id
  let gQP := gQ0.applyUnifiedAbility p0 qGrantedEff #[] (some qExId)
  let qCopyId :=
    match gQP.pending with
    | .resolutionChoice _ (.castDuringResolution spec) => spec.eligible[0]!
    | _ => ⟨0⟩
  let gQDecl := mustApply gQP p0 .decline
  let gQCast0 := mustApply gQP p0 (.cast qCopyId)
  let gQCast := mustApply gQCast0 p0 .pay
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

  -- 5. Live *Mosswort Bridge* (face-down exiled land + nonland at power ≥ 10, land-play limits),
  --    general `permSpec.condition?` (`castNow` + non-`castNow`), and resolution-cast payment modifiers.
  let gMbLandLow0 := insertObject (addPermanent g0 mosswortBridge p0 p0) landA p0 .exile none { faceDown := true }
  let mbId := (gMbLandLow0.permanentsOf p0).find? (·.name == mosswortBridge.name) |>.get!.id
  let mbExLandId := (gMbLandLow0.objects.filter (·.zone == .exile)).back!.id
  let gMbLandLow := gMbLandLow0.changeObject mbId (.pushLinkedExile mbExLandId)
  let gMbLowAct := gMbLandLow.applyUnifiedAbility p0 mosswortBridge.activatedAbilities[1]!.effect #[] (some mbId)
  let gMbLandHigh := addPermanent gMbLandLow crBig10 p0 p0
  let gMbLandP := gMbLandHigh.applyUnifiedAbility p0 mosswortBridge.activatedAbilities[1]!.effect #[] (some mbId)
  let gMbLandPlay := mustApply gMbLandP p0 (.playLand mbExLandId)
  let gMbLandChoose := mustApply gMbLandP p0 (.choosePermanents #[mbExLandId])
  let gMbLandOppP :=
    (addPermanent (gMbLandLow.startNextTurnAndBegin) crBig10 p0 p0).applyUnifiedAbility p0
      mosswortBridge.activatedAbilities[1]!.effect #[] (some mbId)
  let mbOppTurnLandErr := !(gMbLandOppP.apply p0 (.playLand mbExLandId)).isOk
  let gMbSpell0 :=
    insertObject (addPermanent (addPermanent g0 mosswortBridge p0 p0) crBig10 p0 p0)
      sorcMv4 p0 .exile none { faceDown := true }
  let mbSpellBridgeId := (gMbSpell0.permanentsOf p0).find? (·.name == mosswortBridge.name) |>.get!.id
  let mbExSpellId := (gMbSpell0.objects.filter (·.zone == .exile)).back!.id
  let gMbSpellP :=
    (gMbSpell0.changeObject mbSpellBridgeId (.pushLinkedExile mbExSpellId)).applyUnifiedAbility p0
      mosswortBridge.activatedAbilities[1]!.effect #[] (some mbSpellBridgeId)
  let gMbSpellCast := mustApply gMbSpellP p0 (.cast mbExSpellId)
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

  -- General `permSpec.condition?` (artifact controlled) for both `castNow = true` and `castNow = false`:
  let artCond : Condition := .exists (.inZones .battlefield (.all #[.hasType .artifact, .controlledBy .you]))
  let artDef : CardDef := { name := "P16 Key Artifact", types := #[.artifact] }
  let condCastNowEff : Effect := {
    body := .stack (.mayCastOrPlay (.inZones { zones := #[.exile], owner := .any } .anyObject)
      { duration := .untilEndOfTurn, freeCast := true, castNow := true, condition? := some artCond })
  }
  let gCondNowNoArt := (insertObject g0 instMv1 p0 .exile).applyEffect p0 condCastNowEff #[]
  let gCondNowWithArt := (addPermanent (insertObject g0 instMv1 p0 .exile) artDef p0 p0).applyEffect p0 condCastNowEff #[]
  let condPermEff : Effect := {
    body := .moveZone (.inZones .yourHand .anyObject) .exile .exile
      { grantPlayPerm? := some { duration := .untilEndOfTurn, landsAllowed := false, condition? := some artCond } }
  }
  let gCondPermNoArt := (insertObject g0 instMv1 p0 (.hand p0)).applyEffect p0 condPermEff #[]
  let condPermExObj := (gCondPermNoArt.objects.filter (·.zone == .exile)).back!
  let gCondPermWithArt := addPermanent gCondPermNoArt artDef p0 p0
  -- Resolution-cast payment modifiers: `payLifeInsteadOfMana` (pays 2 life; rejected at 1 life)
  -- and `anyManaColor := true, extraGenericCost := 1` (pays `{1}{G}` with `{R}{R}`).
  let payLifeCastEff : Effect := {
    body := .stack (.mayCastOrPlay (.inZones { zones := #[.exile], owner := .any } .anyObject)
      { duration := .untilEndOfTurn, freeCast := false, payLifeInsteadOfMana := true, castNow := true })
  }
  let gPlCast0 := insertObject g0 sorcMv2 p0 .exile
  let plExId := (gPlCast0.objects.filter (·.zone == .exile)).back!.id
  let gPlCastP := gPlCast0.applyEffect p0 payLifeCastEff #[]
  let gPlCastProp := mustApply gPlCastP p0 (.cast plExId)
  let gPlCastDone := mustApply gPlCastProp p0 .pay
  let gPlCastLowP := (gPlCast0.loseLife p0 19 (cause := some testCause)).applyEffect p0 payLifeCastEff #[]
  let plCastLowErr := !(gPlCastLowP.apply p0 (.cast plExId)).isOk
  let anyTaxCastEff : Effect := {
    body := .stack (.mayCastOrPlay (.inZones { zones := #[.exile], owner := .any } .anyObject)
      { duration := .untilEndOfTurn, freeCast := false, anyManaColor := true, extraGenericCost := 1, castNow := true })
  }
  let gAtCast0 :=
    (insertObject g0 greenSorc1 p0 .exile).addMana p0 (.colored .red) 2 (cause := some testCause)
  let atExId := (gAtCast0.objects.filter (·.zone == .exile)).back!.id
  let gAtCastP := gAtCast0.applyEffect p0 anyTaxCastEff #[]
  let gAtCastProp := mustApply gAtCastP p0 (.cast atExId)
  let gAtCastPaid := mustApply gAtCastProp p0 .pay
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

  mustHold "p16_borgQueen" borgQueenOk &&
  mustHold "p16_mpExile" mpExileOk &&
  mustHold "p16_jhoiraPaused" jhoiraPausedOk &&
  mustHold "p16_willRikerPaused" willRikerPausedOk &&
  mustHold "p16_ltArex" ltArexOk &&
  mustHold "p16_starfleetComm" starfleetCommOk &&
  mustHold "p16_montgomeryScott" montgomeryScottOk &&
  mustHold "p16_infiniteDiversity" infiniteDiversityOk &&
  mustHold "p16_qCopy" qCopyOk &&
  mustHold "p16_mosswortBridge" mosswortBridgeOk &&
  mustHold "p16_condAndPayMods" condAndPayModsOk &&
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
#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let g0 := emptyHand miniAfterDraw p0
  let crBear : CardDef := creature "P16B Bear" (ManaCost.ofColor .green) #[.bear] 2 2
  let crOgre : CardDef := creature "P16B Ogre" (ManaCost.ofColor .red) #[.ogre] 3 3
  let crBig5 : CardDef := creature "P16B Giant" (ManaCost.ofGeneric 4) #[.giant] 5 5
  let crEtbLife : CardDef := {
    creature "P16B Medic" (ManaCost.ofGeneric 2) #[.cleric] 2 2 with
    triggeredAbilities := #[TriggeredAbility.mkTrigger .thisEnters (Effect.gainLife 3)]
  }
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
  let leyADef : CardDef := { name := "P16B LeyA", types := #[.enchantment] }
  let leyBDef : CardDef := { name := "P16B LeyB", types := #[.enchantment] }
  let mentions (s sub : String) : Bool := (s.splitOn sub).length > 1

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

  -- 10. Pause-safety regressions:
  -- (a) Paused-exile `linkToSource` & `grantPlayPerm?` (`afterExileMove`):
  let gExPauseBase :=
    insertObject (addPermanent (addPermanent (addPermanent g0 leyADef p0 p0) leyBDef p0 p0) crBear p0 p0)
      crOgre p0 (.hand p0)
  let pLeyA := (gExPauseBase.permanentsOf p0).find? (·.name == leyADef.name) |>.get!.id
  let pLeyB := (gExPauseBase.permanentsOf p0).find? (·.name == leyBDef.name) |>.get!.id
  let exSrcId := (gExPauseBase.permanentsOf p0).find? (·.name == crBear.name) |>.get!.id
  let exRidA : ReplacementId := { kind := .addNoncombatDamage, object := some pLeyA }
  let exRidB : ReplacementId := { kind := .multiplyDamage, object := some pLeyB }
  let gExPauseSetup :=
    (gExPauseBase.createEffect
      (.replacement {
        id := exRidA, source := some pLeyA, controller := some p0, affectedPlayer := p0,
        kind := .addNoncombatDamage none 1 }) (cause := some testCause)).createEffect
      (.replacement {
        id := exRidB, source := some pLeyB, controller := some p0, affectedPlayer := p0,
        kind := .multiplyDamage none 2 }) (cause := some testCause)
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
      (gExResumed.object! exSrcId).linkedExile.contains o.id &&
      gExResumed.mayPlayFromExile p0 o)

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

  mustHold "p16_wrathOfKhan" wrathOfKhanOk &&
  mustHold "p16_mcCoy" mcCoyOk &&
  mustHold "p16_farragut" farragutOk &&
  mustHold "p16_pausedExileMeta" pausedExileMetaOk &&
  mustHold "p16_multiTopBot" multiTopBotOk &&
  mustHold "p16_mayTransformParity" mayTransformParityOk &&
  mustHold "p16_assimilatePauseEtb" assimilatePauseEtbOk &&
  mustHold "p16.block2.replay" (replayOk #[
    gWokRes, gWokBoc2, gWokNextTurnBoc,
    gMcRet, gMcExEnd, gMcNextDied,
    gFarPut, gFarEndRes, gFarDrawRes,
    gExResumed, gTbDone, gTxUnpAcc, gTxUnpDecl, gTxPauAcc,
    gAssUnpRes, gAssPauRes
  ])

end Phase16Regressions

/-! ### Phase 17 Regressions: interactive `.addMana` (*Lotus Cobra*, *Qo'noS Quartermaster*,
*Culber and Stamets, Star-Crossed*, multi-player with restriction/riders/`damageYou`),
multi-player `.reveal` (*Alexander, Ship's Fool*, *Ambassador K'Ehleyr*, interactive `count?`),
multi-player `.shuffle` without clobbering, *Captain Kathryn Janeway* LKI/empty-target/pause-safe
multi-creature `.explore`, interactive *Mabel, Bitter Recluse* & *Dathon, His Heart Open*,
`choice?` on non-`.put` counter ops and `sbaPaused` `.double`, *H.M.S. Bounty, Unlikely Timeship*
extra-turn power-up legality vs. forbidden extra turns, interactive `.optional [.behold _]`,
`!cantSacrificeObject` in `.collectPlayersChoice` + cause-preserving inlined sacrifice-each-beast,
cancelled `.chooseBranch` / `.afterChoosePileSplitter` never executing branch 0,
`canDefaultCastCard` / `defaultChoiceAction` / `answerChooseObjects` / `Leaving` parity,
`.putFromHand` pause parity, `resumeTriggerModesAfterLeave` `facedDilemma`, and `replayOk` -/
section Phase17Regressions

-- Block 1: Defect #21 — interactive player/counter/behold/explore/extra-turn/sacrifice-each ops.
#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let p2 : PlayerId := ⟨2⟩
  let mustHold (label : String) (ok : Bool) : Bool :=
    if ok then true else panic! s!"Phase 17 regression guard failed: {label}"
  let replayOk (gs : Array Game) : Bool :=
    gs.all fun g => Game.replayEvents g.events == g
  let g0 : Game := emptyHand (emptyHand miniAfterDraw p0) p1
  let g3 : Game := emptyHand (g0.change (.addPlayer { id := p2, name := "Liliana" })) p2
  let crBear : CardDef := creature "P17 Bear" (ManaCost.ofGeneric 2) #[.bear] 2 2
  let crOgre : CardDef := creature "P17 Ogre" (ManaCost.ofGeneric 5) #[.ogre] 5 5
  let crElf : CardDef := creature "P17 Elf" (ManaCost.ofGeneric 1) #[.elf] 1 1
  let crDragon : CardDef := creature "P17 Dragon" (ManaCost.ofGeneric 4) #[.dragon] 4 4
  let crWhale : CardDef := creature "P17 Whale" (ManaCost.ofGeneric 4) #[CardSubtype.ofOracleD "Whale"] 4 4
  let enchDef : CardDef := { name := "P17 Ench", manaCost := ManaCost.ofGeneric 2, types := #[.enchantment] }

  -- 1. Interactive `.addMana` color prompts:
  -- (a) Live *Lotus Cobra*: Landfall prompts for color; choosing Blue (1) adds {U}, Red (3) adds {R}.
  let gCobra0 := addPermanent g0 lotusCobra p0 p0
  let cobraId := (gCobra0.permanentsOf p0).find? (·.name == lotusCobra.name) |>.get!.id
  let gCobraP := gCobra0.applyTriggeredAbility p0 lotusCobra.triggeredAbilities[0]! (some cobraId)
  let gCobraBlue := mustApply gCobraP p0 (.chooseMode 1)
  let gCobraRed := mustApply gCobraP p0 (.chooseMode 3)
  let cobraOk :=
    (match gCobraP.pending with | .resolutionChoice q (.chooseOption (.color ..)) => q == p0 | _ => false) &&
    (gCobraBlue.player p0).manaPool.blue == 1 &&
    (gCobraBlue.player p0).manaPool.total == 1 &&
    (gCobraRed.player p0).manaPool.red == 1 &&
    (gCobraRed.player p0).manaPool.total == 1

  -- (b) Live *Qo'noS Quartermaster*: attack trigger prompts for color and preserves `dontLoseUntilEot` across `emptyManaPools`.
  let gQon0 := addPermanent g0 qonosQuartermaster p0 p0
  let qonId := (gQon0.permanentsOf p0).find? (·.name == qonosQuartermaster.name) |>.get!.id
  let gQonP := gQon0.applyTriggeredAbility p0 qonosQuartermaster.triggeredAbilities[0]! (some qonId)
  let gQonGreen := mustApply gQonP p0 (.chooseMode 4)
  let gQonAfterStep := gQonGreen.emptyManaPools
  let qonosOk :=
    (match gQonP.pending with | .resolutionChoice q (.chooseOption (.color ..)) => q == p0 | _ => false) &&
    (gQonGreen.player p0).manaPool.green == 1 &&
    (gQonAfterStep.player p0).manaPool.green == 1

  -- (c) Live *Culber and Stamets, Star-Crossed*: mode 1 ("Add two mana of any one color") prompts and adds {B}{B}.
  let gCul0 := addPermanent g0 culberAndStametsStarCrossed p0 p0
  let culObj := (gCul0.permanentsOf p0).find? (·.name == culberAndStametsStarCrossed.name) |>.get!
  let gCulStack := gCul0.putTriggeredAbilityOnStack p0 culObj culberAndStametsStarCrossed.triggeredAbilities[0]! "enters"
  let gCulMode1 := mustApply gCulStack p0 (.chooseMode 1)
  let gCulPrompt := gCulMode1.resolveTop
  let gCulBlack := mustApply gCulPrompt p0 (.chooseMode 2)
  let culberOk :=
    (match gCulPrompt.pending with | .resolutionChoice q (.chooseOption (.color ..)) => q == p0 | _ => false) &&
    (gCulBlack.player p0).manaPool.black == 2 &&
    (gCulBlack.player p0).manaPool.total == 2

  -- (d) Multi-player `.addMana` with restriction, riders, and `damageYou`: prompts p0 then p1.
  let multiManaEff : Effect := {
    body := .player (.addMana (.matching .anyPlayer .any) {
      spec := .oneOf .anyColor (.const 1)
      restriction := some .artifactSpell
      damageYou := 1
    })
  }
  let gMmP0 := g0.applyEffect p0 multiManaEff #[]
  let gMmP1 := mustApply gMmP0 p0 (.chooseMode 0) -- p0 picks white
  let gMmDone := mustApply gMmP1 p1 (.chooseMode 3) -- p1 picks red
  let multiManaOk :=
    (match gMmP0.pending with | .resolutionChoice q (.chooseOption (.color ..)) => q == p0 | _ => false) &&
    (match gMmP1.pending with | .resolutionChoice q (.chooseOption (.color ..)) => q == p1 | _ => false) &&
    gMmDone.pending == .none &&
    (gMmDone.player p0).manaPool.restrictedEntries == #[(.colored .white, .artifactSpell)] &&
    (gMmDone.player p1).manaPool.restrictedEntries == #[(.colored .red, .artifactSpell)] &&
    (gMmDone.player p0).life == (g0.player p0).life - 1 &&
    (gMmDone.player p1).life == (g0.player p1).life - 1

  -- 2. Multi-player `.reveal`:
  -- (a) Live *Alexander, Ship's Fool*: 3 players reveal top card (MV 1, MV 5, MV 2), draw, and deal 5 damage to a random opponent.
  let gAlex0 :=
    insertObject
      (insertObject
        (insertObject (addPermanent g3 alexanderShipsFool p0 p0) crElf p0 (.library p0))
        crOgre p1 (.library p1))
      crBear p2 (.library p2)
  let alexId := (gAlex0.permanentsOf p0).find? (·.name == alexanderShipsFool.name) |>.get!.id
  let alexPreIdx := gAlex0.events.size
  let gAlexP := gAlex0.applyAbilityEffect p0 alexanderShipsFool.activatedAbilities[0]!.effect #[] (some alexId)
  let gAlexDone :=
    match gAlexP.pending with
    | .resolveRandom (.chooseIndex _) =>
      match gAlexP.supplyIndex 0 with
      | .ok g => g
      | .error e => panic! e
    | _ => gAlexP
  let alexRevPlayers :=
    (gAlexDone.events.extract alexPreIdx gAlexDone.events.size).filterMap fun e =>
      match e.change with | .rules (.player (.revealed p _)) => some p | _ => none
  let alexOk :=
    alexRevPlayers == #[p0, p1, p2] &&
    (gAlexDone.player p0).hand.size == 1 &&
    (gAlexDone.player p1).hand.size == 1 &&
    (gAlexDone.player p2).hand.size == 1 &&
    ((gAlexDone.player p1).life == (gAlex0.player p1).life - 5 ||
     (gAlexDone.player p2).life == (gAlex0.player p2).life - 5)

  -- (b) Live *Ambassador K'Ehleyr*: 3 players (2 nonlands, 1 land) -> 3 per-player revealed events + 2 +1/+1 counters.
  let gKeh0 :=
    insertObject
      (insertObject
        (insertObject (addPermanent g3 ambassadorKehleyr p0 p0) crBear p0 (.library p0))
        forest p1 (.library p1))
      crElf p2 (.library p2)
  let kehId := (gKeh0.permanentsOf p0).find? (·.name == ambassadorKehleyr.name) |>.get!.id
  let kehPreIdx := gKeh0.events.size
  let gKehDone := gKeh0.applyTriggeredAbility p0 ambassadorKehleyr.triggeredAbilities[0]! (some kehId)
  let kehRevPlayers :=
    (gKehDone.events.extract kehPreIdx gKehDone.events.size).filterMap fun e =>
      match e.change with | .rules (.player (.revealed p _)) => some p | _ => none
  let kehleyrOk :=
    kehRevPlayers == #[p0, p1, p2] &&
    (gKehDone.player p0).hand.size == 1 &&
    (gKehDone.player p1).hand.size == 1 &&
    (gKehDone.player p2).hand.size == 1 &&
    (gKehDone.object! kehId).status.plusOnePlusOne == 2

  -- (c) Interactive multi-player `count?` `.reveal` binds both chosen cards into enclosing `.bind`.
  let gRevInt0 :=
    insertObject (insertObject (insertObject (insertObject g0 crBear p0 (.hand p0)) crElf p0 (.hand p0))
      crOgre p1 (.hand p1)) crDragon p1 (.hand p1)
  let p0H0 := (gRevInt0.player p0).hand[0]!
  let p1H0 := (gRevInt0.player p1).hand[0]!
  let multiRevIntEff : Effect := {
    body := .bind ⟨0⟩
      (.player (.reveal (.matching .anyPlayer .any) (.inZones .yourHand .anyObject) (some (.exact (.const 1)))))
      (.life (.gain .you (.count (.stepObjects ⟨0⟩))))
  }
  let gRevIntP0 := gRevInt0.applyEffect p0 multiRevIntEff #[]
  let gRevIntP1 := mustApply gRevIntP0 p0 (.choosePermanents #[p0H0])
  let gRevIntDone := mustApply gRevIntP1 p1 (.choosePermanents #[p1H0])
  let multiRevIntOk :=
    (match gRevIntP0.pending with | .resolutionChoice q (.chooseObjects _) => q == p0 | _ => false) &&
    (match gRevIntP1.pending with | .resolutionChoice q (.chooseObjects _) => q == p1 | _ => false) &&
    gRevIntDone.pending == .none &&
    (gRevIntDone.player p0).life == (gRevInt0.player p0).life + 2

  -- 3. Multi-player `.shuffle` without clobbering under `--norandom`:
  let gShuf0 :=
    insertObject (insertObject (insertObject (insertObject (insertObject (insertObject g3
      crBear p0 (.library p0)) crElf p0 (.library p0))
      crBear p1 (.library p1)) crElf p1 (.library p1))
      crBear p2 (.library p2)) crElf p2 (.library p2)
  let shufPreIdx := gShuf0.events.size
  let gShufP0 := gShuf0.applyEffect p0 { body := .player (.shuffle (.matching .anyPlayer .any)) } #[]
  let gShufP1 := mustApply gShufP0 p0 (.supplyOrder #[])
  let gShufP2 := mustApply gShufP1 p1 (.supplyOrder #[])
  let gShufDone := mustApply gShufP2 p2 (.supplyOrder #[])
  let shufPlayers :=
    (gShufDone.events.extract shufPreIdx gShufDone.events.size).filterMap fun e =>
      match e.change with | .rules (.player (.shuffled p _)) => some p | _ => none
  let multiShuffleOk :=
    gShufP0.pending == .resolveRandom (.shuffleLibrary p0) &&
    gShufP1.pending == .resolveRandom (.shuffleLibrary p1) &&
    gShufP2.pending == .resolveRandom (.shuffleLibrary p2) &&
    gShufDone.pending == .none &&
    shufPlayers == #[p0, p1, p2]

  -- 4. *Captain Kathryn Janeway* LKI `.triggerSubject` explore, empty non-self target no-op,
  --    and pause-safe multi-creature explore preserving `interpCause`:
  let gJan0 := insertObject (insertObject (addPermanent g0 captainKathrynJaneway p0 p0) crBear p0 (.hand p0)) crOgre p0 (.library p0)
  let janId := (gJan0.permanentsOf p0).find? (·.name == captainKathrynJaneway.name) |>.get!.id
  let bearHandId := (gJan0.player p0).hand.back!
  let (gJanEnt, entBearId) := gJan0.putOntoBattlefield bearHandId p0 (cause := some testCause)
  let gJanStack := gJanEnt.receivePriority p0
  let gJanDead := gJanStack.destroyPermanent (gJanStack.object! entBearId) (cause := some testCause)
  let gJanRes := gJanDead.resolveTop -- crBear dead, LKI explores -> nonland Ogre offers graveyard choice; Janeway gets 0 counters!
  let gJanDecl := mustApply gJanRes p0 .accept -- put revealed Ogre into graveyard
  -- Empty non-self target `.explore (.target 0)` does NOT fall back to `ctx.sourceId`:
  let gExpNoop0 := insertObject (addPermanent g0 crBear p0 p0) crOgre p0 (.library p0)
  let expSrcId := (gExpNoop0.permanentsOf p0)[0]!.id
  let gExpNoop := gExpNoop0.applyAbilityEffect p0 { body := .player (.explore (.target 0)) } #[] (some expSrcId)
  -- Pause-safe multi-creature explore preserving `interpCause` (`oneShotEffectId` + `sourceId`):
  let gMultiExp0 :=
    insertObject (insertObject (addPermanent (addPermanent g0 crBear p0 p0) crElf p0 p0)
      crOgre p0 (.library p0)) crDragon p0 (.library p0)
  let multiExpSrcId := (gMultiExp0.permanentsOf p0)[0]!.id
  let multiExpPre := gMultiExp0.events.size
  let gMultiExpP1 := gMultiExp0.applyAbilityEffect p0
    { body := .bind ⟨0⟩
        (.player (.explore (.inZones .battlefield (.all #[.hasType .creature, .controlledBy .you]))))
        .noop }
    #[] (some multiExpSrcId)
  let gMultiExpP2 := mustApply gMultiExpP1 p0 .accept
  let gMultiExpDone := mustApply gMultiExpP2 p0 .accept
  let multiExpRevCauses :=
    (gMultiExpDone.events.extract multiExpPre gMultiExpDone.events.size).filterMap fun e =>
      match e.change with | .rules (.player (.revealed _ _)) => e.cause? | _ => none
  let exploreOk :=
    (match gJanRes.pending with | .resolutionChoice q (.chooseBool _ _ _ _ (.exploreGraveyard _ (some _)) ..) => q == p0 | _ => false) &&
    (gJanDecl.object! janId).status.plusOnePlusOne == 0 &&
    (gJanDecl.player p0).graveyard.any (fun id => (gJanDecl.object! id).name == crOgre.name) &&
    gExpNoop.pending == .none &&
    (gExpNoop.object! expSrcId).status.plusOnePlusOne == 0 &&
    (match gMultiExpP1.pending with | .resolutionChoice q (.chooseBool _ _ _ _ (.exploreGraveyard ..) ..) => q == p0 | _ => false) &&
    (match gMultiExpP2.pending with | .resolutionChoice q (.chooseBool _ _ _ _ (.exploreGraveyard ..) ..) => q == p0 | _ => false) &&
    gMultiExpDone.pending == .none &&
    (gMultiExpDone.permanentsOf p0).all (·.status.plusOnePlusOne == 1) &&
    multiExpRevCauses.size == 2 &&
    multiExpRevCauses[0]! == multiExpRevCauses[1]! &&
    multiExpRevCauses.all (fun c => match c with | .oneShotEffect (some _) (some sid) (some ctrl) => sid == multiExpSrcId && ctrl == p0 | _ => false)

  -- 5. Interactive counter modification:
  -- (a) Live *Mabel, Bitter Recluse*: choose count & distinct counter kinds, simultaneous removal,
  --     and rejecting under-`lo` `.decline`.
  let gMab0 := addPermanent (addPermanent g0 mabelBitterRecluse p0 p0) crBear p1 p1
  let mabId := (gMab0.permanentsOf p0).find? (·.name == mabelBitterRecluse.name) |>.get!.id
  let mabTgtId := (gMab0.permanentsOf p1).find? (·.name == crBear.name) |>.get!.id
  let gMabCnt := (gMab0.recordPutCounters mabTgtId .plusOnePlusOne 2 (some p0)).recordPutCounters mabTgtId .charge 2 (some p0)
  let gMabP0 := gMabCnt.applyTriggeredAbility p0 mabelBitterRecluse.triggeredAbilities[0]! (some mabId) #[.permanent mabTgtId]
  let gMabP1 := mustApply gMabP0 p0 (.chooseMode 0) -- pick first kind
  let gMabP2 := mustApply gMabP1 p0 (.chooseMode 1) -- pick second kind
  let gMabDone := mustApply gMabP2 p0 .decline -- stop at 2 removed (of up to 3)
  let mabTgtObj := gMabDone.object! mabTgtId
  -- Mandatory `lo := 2` rejects `.decline` with fewer than 2 chosen:
  let gMandRem0 := gMabCnt.applyEffect p0
    { targets := .creature
      body := .permanent (.modifyCounters (.remove none (.exact (.const 2))) (.target 0)) }
    #[.permanent mabTgtId]
  let mandDeclineRejected := !(gMandRem0.apply p0 .decline).isOk

  -- (b) Live *Dathon, His Heart Open*: multi-kind `.putAnotherOfChosen` prompt.
  let gDat0 := addPermanent (addPermanent g0 dathonHisHeartOpen p0 p0) enchDef p0 p0
  let datId := (gDat0.permanentsOf p0).find? (·.name == dathonHisHeartOpen.name) |>.get!.id
  let datEnchId := (gDat0.permanentsOf p0).find? (·.name == enchDef.name) |>.get!.id
  let gDatCnt := (gDat0.recordPutCounters datEnchId .lore 1 (some p0)).recordPutCounters datEnchId .charge 1 (some p0)
  let gDatP := gDatCnt.applyAbilityEffect p0 dathonHisHeartOpen.activatedAbilities[0]!.effect #[.permanent datEnchId] (some datId)
  let datChargeIdx :=
    match gDatP.pending with
    | .resolutionChoice _ (.chooseOption (.counterModify _ ks (.putAnother _))) =>
      (ks.findIdx? (· == .charge)).getD 0
    | _ => 0
  let gDatDone := mustApply gDatP p0 (.chooseMode datChargeIdx)

  -- (c) `choice?` on non-`.put` counter op (`.remove`) and `sbaPaused` pause-safety on multi-kind `.double`.
  let gCntCh0 :=
    let g := addPermanent (addPermanent g0 crBear p0 p0) crElf p0 p0
    let bId := (g.permanentsOf p0).find? (·.name == crBear.name) |>.get!.id
    let eId := (g.permanentsOf p0).find? (·.name == crElf.name) |>.get!.id
    (g.recordPutCounters bId .plusOnePlusOne 1 (some p0)).recordPutCounters eId .plusOnePlusOne 1 (some p0)
  let cntChElfId := (gCntCh0.permanentsOf p0).find? (·.name == crElf.name) |>.get!.id
  let gCntChP := gCntCh0.applyEffect p0
    { body := .permanent (.modifyCounters (.remove (some .plusOnePlusOne) (.exact (.const 1)))
        (.inZones .battlefield (.all #[.hasType .creature, .controlledBy .you]))
        (choice? := some { count := .exact (.const 1) })) } #[]
  let gCntChDone := mustApply gCntChP p0 (.choosePermanents #[cntChElfId])
  -- `sbaPaused` multi-kind `.double`:
  let leyADef : CardDef := { name := "P17 LeyA", types := #[.enchantment] }
  let leyBDef : CardDef := { name := "P17 LeyB", types := #[.enchantment] }
  let gDblBase := addPermanent (addPermanent (addPermanent g0 leyADef p0 p0) leyBDef p0 p0) crBear p0 p0
  let pLeyA := (gDblBase.permanentsOf p0).find? (·.name == leyADef.name) |>.get!.id
  let pLeyB := (gDblBase.permanentsOf p0).find? (·.name == leyBDef.name) |>.get!.id
  let dblId := (gDblBase.permanentsOf p0).find? (·.name == crBear.name) |>.get!.id
  let dblRidA : ReplacementId := { kind := .addNoncombatDamage, object := some pLeyA }
  let dblRidB : ReplacementId := { kind := .multiplyDamage, object := some pLeyB }
  let gDblSetup :=
    (((gDblBase.recordPutCounters dblId .plusOnePlusOne 2 (some p0)).recordPutCounters dblId .charge 3 (some p0)).createEffect
      (.replacement { id := dblRidA, source := some pLeyA, controller := some p0, affectedPlayer := p0,
                      kind := .addNoncombatDamage none 1 }) (cause := some testCause)).createEffect
      (.replacement { id := dblRidB, source := some pLeyB, controller := some p0, affectedPlayer := p0,
                      kind := .multiplyDamage none 2 }) (cause := some testCause)
  let gDblPaused :=
    (gDblSetup.change (.pending (.chooseReplacement p0 #[dblRidA, dblRidB]))).applyEffect p0
      { targets := .creature, body := .permanent (.modifyCounters (.double none) (.target 0)) }
      #[.permanent dblId]
  let gDblResumed := mustApply gDblPaused p0 (.chooseReplacement dblRidA)
  let counterOpsOk :=
    (match gMabP0.pending with | .resolutionChoice q (.chooseOption (.counterModify _ _ (.removeCounters 0 3 #[] _))) => q == p0 | _ => false) &&
    mabTgtObj.status.plusOnePlusOne == 1 &&
    mabTgtObj.status.charge == 1 &&
    mandDeclineRejected &&
    (match gDatP.pending with | .resolutionChoice q (.chooseOption (.counterModify _ _ (.putAnother _))) => q == p0 | _ => false) &&
    (gDatDone.object! datEnchId).status.charge == 2 &&
    (gDatDone.object! datEnchId).status.lore == 1 &&
    (match gCntChP.pending with | .resolutionChoice q (.chooseObjects _) => q == p0 | _ => false) &&
    (gCntChDone.object! cntChElfId).status.plusOnePlusOne == 0 &&
    gDblPaused.pending == .chooseReplacement p0 #[dblRidA, dblRidB] &&
    (gDblResumed.object! dblId).status.plusOnePlusOne == 4 &&
    (gDblResumed.object! dblId).status.charge == 6

  -- 6. *H.M.S. Bounty, Unlikely Timeship* extra-turn power-up legality vs. forbidden extra turn:
  let gBounty0 :=
    insertObject (addPermanent (addPermanent g0 hmsBountyUnlikelyTimeship p0 p0) crWhale p0 p0)
      crBear p0 (.library p0)
  let bountyId := (gBounty0.permanentsOf p0).find? (·.name == hmsBountyUnlikelyTimeship.name) |>.get!.id
  let gBounty8 := gBounty0.recordPutCounters bountyId .charge 8 (some p0)
  let bountyTrig := (gBounty8.triggeredAbilities (gBounty8.object! bountyId))[1]!
  let gBountyQueued := gBounty8.applyTriggeredAbility p0 bountyTrig (some bountyId)
  let gBountyExtra := gBountyQueued.startNextTurnAndBegin
  let gKangQueued := g0.applyEffect p0
    { body := .turn (.extraTurn .you (some (.player (.forbidAbilityActivation .any .powerUp)))) } #[]
  let gKangExtra := gKangQueued.startNextTurnAndBegin
  let extraTurnPowerUpOk :=
    gBountyExtra.activePlayer == p0 &&
    !gBountyExtra.powerUpsForbidden &&
    gKangExtra.activePlayer == p0 &&
    gKangExtra.powerUpsForbidden

  -- 7. Interactive `.optional [.behold _]`: choose permanent vs reveal hand card vs decline.
  let gBeh0 := insertObject (addPermanent g0 crDragon p0 p0) crDragon p0 (.hand p0)
  let behPermId := (gBeh0.permanentsOf p0).find? (·.name == crDragon.name) |>.get!.id
  let behHandId := (gBeh0.player p0).hand.back!
  let beholdEff : Effect := {
    body := .optional .you (some (CostSpec.ofItem (.behold .dragon)))
      (Instruction.drawFixed 1) (Instruction.gainLifeFixed 3)
  }
  let gBehP := gBeh0.applyEffect p0 beholdEff #[]
  let behPreIdx := gBehP.events.size
  let gBehPerm := mustApply gBehP p0 (.choosePermanents #[behPermId])
  let gBehHand := mustApply gBehP p0 (.choosePermanents #[behHandId])
  let gBehDecl := mustApply gBehP p0 .decline
  let behPermRevealed :=
    (gBehPerm.events.extract behPreIdx gBehPerm.events.size).any fun e =>
      match e.change with | .rules (.player (.revealed ..)) => true | _ => false
  let behHandRevealed :=
    (gBehHand.events.extract behPreIdx gBehHand.events.size).any fun e =>
      match e.change with | .rules (.player (.revealed p ids)) => p == p0 && ids == #[behHandId] | _ => false
  let beholdOk :=
    (match gBehP.pending with | .resolutionChoice q (.chooseObjects spec) => q == p0 && spec.candidates == #[behPermId, behHandId] | _ => false) &&
    (gBehPerm.beheldQualities p0).contains .dragon &&
    !behPermRevealed &&
    (gBehPerm.player p0).hand.size == (gBeh0.player p0).hand.size + 1 &&
    (gBehHand.beheldQualities p0).contains .dragon &&
    behHandRevealed &&
    (gBehHand.player p0).hand.size == (gBeh0.player p0).hand.size + 1 &&
    !(gBehDecl.beheldQualities p0).contains .dragon &&
    (gBehDecl.player p0).life == (gBeh0.player p0).life + 3

  -- 8. `!g.cantSacrificeObject` in `.collectPlayersChoice (.sacrificeCreatures ...)` +
  --    cause-preserving inlined `isSacEachBeast` (`ctx.sourceId` & `ctx.oneShotEffectId`):
  let cantSacDef : CardDef := {
    crBear with
    name := "P17 CantSac Bear"
    staticAbilities := #[.ruleModifying none (.player (.cantSacrifice .you (.hasType .creature)))]
  }
  let gNoSac0 := addPermanent (addPermanent g0 cantSacDef p0 p0) crBear p1 p1
  let noSacOppId := (gNoSac0.permanentsOf p1)[0]!.id
  let gNoSacP := gNoSac0.applyEffect p0 Effect.triggerEachPlayerSacrificesCreature #[]
  let gNoSacDone := mustApply gNoSacP p1 (.choosePermanents #[noSacOppId])
  let gSacBeast0 := addPermanent (addPermanent (addPermanent g0 crBear p0 p0) crElf p0 p0) crOgre p1 p1
  let beastSrcId := (gSacBeast0.permanentsOf p0).find? (·.name == crBear.name) |>.get!.id
  let beastSacId := (gSacBeast0.permanentsOf p0).find? (·.name == crElf.name) |>.get!.id
  let beastOppId := (gSacBeast0.permanentsOf p1)[0]!.id
  let sacEachBeastEff : Effect := {
    body := .bind ⟨0⟩
      (.bind ⟨1⟩
        (.forEach (.eachPlayer .any) ⟨2⟩
          (.moveZone (.inZones .battlefield (.all #[.hasType .creature, .controlledBy (.ofExpr (.stepPlayers ⟨2⟩))]))
            .graveyard .sacrifice
            { choice? := some { chooser := .player (.stepPlayers ⟨2⟩), count := .exact (.const 1) } }))
        (.ifCond (.exists (.filter (.stepObjects ⟨1⟩) (.controlledBy .you)))
          (.create (.tokens .you (.const 1) .beast44trample))
          .noop))
      .noop
  }
  let sbPreIdx := gSacBeast0.events.size
  let gSbP0 := gSacBeast0.applyAbilityEffect p0 sacEachBeastEff #[] (some beastSrcId)
  let gSbP1 := mustApply gSbP0 p0 (.choosePermanents #[beastSacId])
  let gSbDone := mustApply gSbP1 p1 (.choosePermanents #[beastOppId])
  let sbSacCauses :=
    (gSbDone.events.extract sbPreIdx gSbDone.events.size).filterMap fun e =>
      match e.change with | .rules (.zone (.moved _ _ .battlefield (.graveyard _) .sacrifice ..)) => e.cause? | _ => none
  let sbTokCauses :=
    (gSbDone.events.extract sbPreIdx gSbDone.events.size).filterMap fun e =>
      match e.change with | .rules (.zone (.created _ _)) => e.cause? | _ => none
  let sacCollectOk :=
    (match gNoSacP.pending with | .resolutionChoice q (.chooseObjects sp) => q == p1 && sp.candidates == #[noSacOppId] | _ => false) &&
    gNoSacDone.pending == .none &&
    (gNoSacDone.permanentsOf p0).any (·.name == cantSacDef.name) &&
    (gNoSacDone.permanentsOf p1).isEmpty &&
    (match gSbP0.pending with | .resolutionChoice q (.chooseObjects _) => q == p0 | _ => false) &&
    (match gSbP1.pending with | .resolutionChoice q (.chooseObjects sp) => q == p1 && sp.candidates == #[beastOppId] | _ => false) &&
    gSbDone.pending == .none &&
    sbSacCauses.size == 2 &&
    sbSacCauses.all (fun c => match c with | .oneShotEffect (some _) (some sid) (some ctrl) => sid == beastSrcId && ctrl == p0 | _ => false) &&
    sbTokCauses.size == 1 &&
    sbTokCauses.all (fun c => match c with | .oneShotEffect (some _) (some sid) (some ctrl) => sid == beastSrcId && ctrl == p0 | _ => false)

  mustHold "p17_cobra" cobraOk &&
  mustHold "p17_qonos" qonosOk &&
  mustHold "p17_culber" culberOk &&
  mustHold "p17_multiMana" multiManaOk &&
  mustHold "p17_alexander" alexOk &&
  mustHold "p17_kehleyr" kehleyrOk &&
  mustHold "p17_multiRevInt" multiRevIntOk &&
  mustHold "p17_multiShuffle" multiShuffleOk &&
  mustHold "p17_explore" exploreOk &&
  mustHold "p17_counterOps" counterOpsOk &&
  mustHold "p17_extraTurnPowerUp" extraTurnPowerUpOk &&
  mustHold "p17_behold" beholdOk &&
  mustHold "p17_sacCollect" sacCollectOk &&
  mustHold "p17.block1.replay" (replayOk #[
    gCobraBlue, gCobraRed, gQonAfterStep, gCulBlack, gMmDone,
    gAlexDone, gKehDone, gRevIntDone, gShufDone,
    gJanDecl, gExpNoop, gMultiExpDone,
    gMabDone, gDatDone, gCntChDone, gDblResumed,
    gBountyExtra, gKangExtra, gBehPerm, gBehHand, gBehDecl,
    gNoSacDone, gSbDone
  ])

-- Block 2: Defect #22 — cancelled `.chooseBranch` / `.afterChoosePileSplitter`,
-- `canDefaultCastCard`, `defaultChoiceAction`, `answerChooseObjects`, `Leaving`,
-- `.putFromHand` pause parity, and `resumeTriggerModesAfterLeave` `facedDilemma`.
#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let p2 : PlayerId := ⟨2⟩
  let mustHold (label : String) (ok : Bool) : Bool :=
    if ok then true else panic! s!"Phase 17 block 2 regression guard failed: {label}"
  let replayOk (gs : Array Game) : Bool :=
    gs.all fun g => Game.replayEvents g.events == g
  let g0 : Game := emptyHand (emptyHand miniAfterDraw p0) p1
  let g3 : Game := emptyHand (g0.change (.addPlayer { id := p2, name := "Liliana" })) p2
  let crBear : CardDef := creature "P17B Bear" (ManaCost.ofGeneric 2) #[.bear] 2 2
  let crZero : CardDef := creature "P17B Zero" ManaCost.empty #[.kobold] 0 1
  let artDef : CardDef := { name := "P17B Relic", manaCost := ManaCost.ofGeneric 2, types := #[.artifact] }
  let eqDef : CardDef := { name := "P17B Sword", manaCost := ManaCost.ofGeneric 1, types := #[.artifact], subtypes := #[.equipment] }

  -- 9. Cancelled `.chooseBranch` and `.afterChoosePileSplitter` never execute branch 0:
  let gBrEmpty0 :=
    g3.changes #[
      .pushContinuationFrame {},
      .pushTask (.interp {
        ctx := { controller := p0 }, queue := #[]
        stack := #[.chooseBranch #[Instruction.gainLifeFixed 9, Instruction.drawFixed 1] false]
      }),
      .pending (.resolutionChoice p0 (.chooseOption (.mode (.interp false "top" none false 0 none) #[] "choose a mode")))
    ]
  let gBrEmptyDecl := mustApply gBrEmpty0 p0 .decline
  let gBrLeave0 :=
    g3.changes #[
      .pushContinuationFrame {},
      .pushTask (.interp {
        ctx := { controller := p0 }, queue := #[]
        stack := #[.chooseBranch #[Instruction.gainLifeFixed 9, Instruction.drawFixed 1] false]
      }),
      .pending (.resolutionChoice p0 (.chooseOption (.mode (.interp false "top" none false 0 (some p1)) #[0, 1] "choose a mode")))
    ]
  let gBrLeaveDone := gBrLeave0.concede p1
  let gSplitLeave0 :=
    g3.changes #[
      .pushContinuationFrame {},
      .pushTask (.interp {
        ctx := { controller := p0 }, queue := #[Instruction.gainLifeFixed 2]
        stack := #[.afterChoosePileSplitter p0 #[] (.hand .owner) .graveyard testCause none]
      }),
      .pending (.resolutionChoice p0 (.chooseOption (.player #[p1] none "choose an opponent")))
    ]
  let gSplitLeaveDone := gSplitLeave0.concede p1
  let cancelBranchOk :=
    gBrEmptyDecl.pending == .none &&
    (gBrEmptyDecl.player p0).life == (g3.player p0).life &&
    gBrLeaveDone.pending == .none &&
    (gBrLeaveDone.player p0).life == (g3.player p0).life &&
    gSplitLeaveDone.pending == .none &&
    (gSplitLeaveDone.player p0).life == (g3.player p0).life + 2

  -- 10. `canDefaultCastCard` vs `validateResolutionCast` parity (`.multiFreeCopies` `isFree`,
  --     `castsLeft == 0`, negative `maxManaValue?`):
  let gCast0 := insertObject (insertObject g0 crBear p0 .exile) crZero p0 .exile
  let exBearId := (gCast0.objects.filter (fun o => o.zone == .exile && o.name == crBear.name))[0]!.id
  let exZeroId := (gCast0.objects.filter (fun o => o.zone == .exile && o.name == crZero.name))[0]!.id
  let freeCopiesSpec : ResolutionCastSpec := {
    eligible := #[exBearId], withoutPaying := false, cleanup := .multiFreeCopies 5 1
  }
  let zeroCastsLeftSpec : ResolutionCastSpec := {
    eligible := #[exZeroId], withoutPaying := true, cleanup := .multiFreeCopies 5 0
  }
  let negMvSpec : ResolutionCastSpec := {
    eligible := #[exZeroId], withoutPaying := true, maxManaValue? := some (-1)
  }
  let castParityOk :=
    (match gCast0.defaultChoiceAction p0 (.castDuringResolution freeCopiesSpec) with | .cast id => id == exBearId | _ => false) &&
    (match gCast0.defaultChoiceAction p0 (.castDuringResolution zeroCastsLeftSpec) with | .decline => true | _ => false) &&
    (match gCast0.defaultChoiceAction p0 (.castDuringResolution negMvSpec) with | .decline => true | _ => false)

  -- 11. `defaultChoiceAction` & `Leaving` parity:
  -- (a) LKI `.createTokenCopy` candidate:
  let gLkiTok0 := addPermanent g0 crBear p0 p0
  let lkiSrcId := (gLkiTok0.permanentsOf p0)[0]!.id
  let (gLkiTok1, _) := gLkiTok0.move lkiSrcId .exile none (cause := some testCause)
  let lkiCopySpec : ObjectChoiceSpec := {
    candidates := #[lkiSrcId], prompt := "choose a creature to copy",
    policy := .range 1 1 false, defaultPick := .first 1,
    action := .createTokenCopy #[] 1 false false none #[] (some testCause) none #[]
  }
  let lkiTokOk :=
    match gLkiTok1.defaultChoiceAction p0 (.chooseObjects lkiCopySpec) with
    | .choosePermanents ids => ids == #[lkiSrcId]
    | _ => false

  -- (b) `.agentArtifactOrLastHand` respects `spec.candidates` and `!cantSacrificeObject`:
  let cantSacArtDef : CardDef := {
    artDef with
    name := "P17B Locked Relic"
    staticAbilities := #[.ruleModifying none (.player (.cantSacrifice .you (.hasType .artifact)))]
  }
  let gArtHand0 := insertObject (insertObject (addPermanent g0 cantSacArtDef p0 p0) crBear p0 (.hand p0)) crZero p0 (.hand p0)
  let lockedArtId := (gArtHand0.permanentsOf p0)[0]!.id
  let handFirstId := (gArtHand0.player p0).hand[0]!
  let handLastId := (gArtHand0.player p0).hand[1]!
  let artHandSpec : ObjectChoiceSpec := {
    candidates := #[lockedArtId, handFirstId] -- excludes `handLastId`, and `lockedArtId` cannot be sacrificed
    prompt := "sacrifice an artifact or discard a card"
    policy := .range 1 1 false, defaultPick := .agentArtifactOrLastHand, action := .resumeInterp
  }
  let artHandOk :=
    (match gArtHand0.defaultChoiceAction p0 (.chooseObjects artHandSpec) (forAgent := true) with
     | .discard id => id == handFirstId
     | _ => false) &&
    handFirstId != handLastId

  -- (c) `.attackTarget` empty-opts fallback + `p != q` leave pruning of `remaining`:
  let gAtk0 := addPermanent (addPermanent g3 crBear p0 p0) crZero p1 p1
  let atk0Id := (gAtk0.permanentsOf p0)[0]!.id
  let atk1Id := (gAtk0.permanentsOf p1)[0]!.id
  let gAtkEmpty := gAtk0.defaultChoiceAction p0 (.chooseOption (.attackTarget #[atk0Id] false testCause))
  let gAtkMarked := (gAtk0.markAttacking atk0Id (some (.player p2))).markAttacking atk1Id (some (.player p2))
  let gAtkLeave :=
    (gAtkMarked.change (.pending (.resolutionChoice p0 (.chooseOption (.attackTarget #[atk1Id, atk0Id] false testCause))))).concede p1
  let atkTargetOk :=
    (match gAtkEmpty with | .decline => true | _ => false) &&
    (match gAtkLeave.pending with
     | .resolutionChoice q (.chooseOption (.attackTarget rem false _)) => q == p0 && rem == #[atk0Id]
     | _ => false)

  -- (d) `.canAttachTo` (`eq.attachedTo != some hostId` + `maxCount`) & `.agentAll` (`maxCount`):
  let gEq0 := addPermanent (addPermanent (addPermanent (addPermanent g0 crBear p0 p0) eqDef p0 p0) eqDef p0 p0) eqDef p0 p0
  let hostId := (gEq0.permanentsOf p0).find? (·.name == crBear.name) |>.get!.id
  let eqs := ((gEq0.permanentsOf p0).filter (·.name == eqDef.name)).map (·.id)
  let gEq1 := gEq0.attachSourceTo (gEq0.object! eqs[0]!) (gEq0.object! hostId)
  let eqAttachSpec : ObjectChoiceSpec := {
    candidates := eqs, prompt := "attach up to 1", policy := .range 0 1 true,
    defaultPick := .canAttachTo hostId, action := .attachEquipment hostId none true, liveZone? := some .battlefield
  }
  let agentAllSpec : ObjectChoiceSpec := {
    candidates := eqs, prompt := "choose up to 2", policy := .range 0 2 true,
    defaultPick := .agentAll, action := .resumeInterp, liveZone? := some .battlefield
  }
  let attachAndAgentAllOk :=
    (match gEq1.defaultChoiceAction p0 (.chooseObjects eqAttachSpec) with
     | .choosePermanents ids => ids == #[eqs[1]!]
     | _ => false) &&
    (match gEq1.defaultChoiceAction p0 (.chooseObjects agentAllSpec) (forAgent := true) with
     | .choosePermanents ids => ids == #[eqs[0]!, eqs[1]!]
     | _ => false)

  -- (e) `.discardChain` multi-player leave `policy` recomputation + multi-card `.discardOrType`:
  let gDc0 := insertObject (insertObject (insertObject g3 crBear p1 (.hand p1)) crBear p1 (.hand p1)) crZero p2 (.hand p2)
  let p1Hand := (gDc0.player p1).hand
  let gDcP := (gDc0.changes #[.pendingDiscardsLeft 2, .discardCountPerPlayer 2]).change
    (.pending (.resolutionChoice p1 (.chooseObjects {
      candidates := p1Hand, prompt := "discard 2 cards", policy := .range 2 2 false,
      defaultPick := .first 2, action := .discardChain #[p2] false 0 "", liveZone? := some .hand
    })))
  let gDcLeave := gDcP.concede p1
  let gDot0 := insertObject (insertObject (insertObject g0 crBear p0 (.hand p0)) crZero p0 (.hand p0)) crBear p0 (.hand p0)
  let dotH := (gDot0.player p0).hand
  let gDotP := (gDot0.change (.thirstDiscardsLeft 2)).change
    (.pending (.resolutionChoice p0 (.chooseObjects {
      candidates := dotH, prompt := "discard 2 cards unless artifact", policy := .discardOrType 2 .artifact,
      defaultPick := .first 2, action := .discardChain #[] false 0 "", liveZone? := some .hand
    })))
  let gDotDone := mustApply gDotP p0 (.choosePermanents #[dotH[0]!, dotH[1]!])
  let discardChainOk :=
    (match gDcLeave.pending with
     | .resolutionChoice q (.chooseObjects spec) =>
       q == p2 && spec.policy == .range 1 1 false && spec.candidates.size == 1
     | _ => false) &&
    gDotDone.pending == .none &&
    (gDotDone.player p0).hand.size == 1 &&
    (gDotDone.player p0).graveyard.size == 2

  -- (f) `.orderObjects` exiled-card leave filtering (`onTop := false`) & generic `liveZone?`:
  let gOrd0 := insertObject (insertObject (insertObject g3 crBear p0 .exile) crZero p0 .exile) crBear p1 .exile
  let p0Ex := (gOrd0.objects.filter (fun o => o.zone == .exile && o.owner == p0)).map (·.id)
  let p1Ex := (gOrd0.objects.filter (fun o => o.zone == .exile && o.owner == p1)).map (·.id)
  let gOrdLeave :=
    (gOrd0.change (.pending (.resolutionChoice p0 (.orderObjects (p0Ex ++ p1Ex) (.library p0) "order" false)))).concede p1
  let gLz0 :=
    let (g, stObj) := g0.allocObject crBear p0 .stack (some p0)
    let (g, cmdObj) := g.allocObject crZero p0 .command (some p0)
    let (g, outObj) := g.allocObject artDef p0 (.outside p0) none
    let g := insertObject g eqDef p0 (.library p0)
    (g, stObj.id, cmdObj.id, outObj.id, (g.player p0).library.back!)
  let lzCheck (zk : ZoneKind) (id : ObjectId) : Bool :=
    gLz0.1.liveObjectCandidates p0 {
      candidates := #[id], prompt := "", policy := .range 1 1 false, action := .resumeInterp, liveZone? := some zk
    } == #[id]
  let orderAndLiveZoneOk :=
    (match gOrdLeave.pending with
     | .resolutionChoice q (.orderObjects ids _ _ false) => q == p0 && ids == p0Ex
     | _ => false) &&
    lzCheck .stack gLz0.2.1 &&
    lzCheck .command gLz0.2.2.1 &&
    lzCheck .outside gLz0.2.2.2.1 &&
    lzCheck .library gLz0.2.2.2.2

  -- (g) `.putFromHand` pause parity (`isArtifact` log + ETB triggers after CR 616.1 pause):
  let shockArtEtbDef : CardDef := {
    name := "P17B Shock Relic"
    manaCost := ManaCost.ofGeneric 2
    types := #[.artifact]
    staticAbilities := #[.entersTappedUnlessPayLife 2]
    triggeredAbilities := #[TriggeredAbility.mkTrigger .thisEnters (Effect.gainLife 4)]
  }
  let gPut0 := insertObject g0 shockArtEtbDef p0 (.hand p0)
  let putHandId := (gPut0.player p0).hand.back!
  let gPutP := gPut0.change (.pending (.resolutionChoice p0 (.chooseObjects {
    candidates := #[putHandId], prompt := "may put an artifact from hand",
    policy := .range 0 1 true, action := .putFromHand false true, liveZone? := some .hand
  })))
  let gPutRepl := mustApply gPutP p0 (.choosePermanents #[putHandId])
  let gPutResumed := (mustApply gPutRepl p0 .decline).receivePriority p0
  let gPutResolved := gPutResumed.resolveTop
  let putFromHandPauseOk :=
    (match gPutRepl.pending with | .chooseReplacement q _ => q == p0 | _ => false) &&
    gPutResumed.log.any (fun s => mentions s "puts P17B Shock Relic onto the battlefield") &&
    gPutResumed.stack.size == 1 &&
    (gPutResolved.player p0).life == (gPut0.player p0).life + 4

  -- (h) `PostStep.resumeTriggerModesAfterLeave` emits `GameEvent.facedDilemma`:
  let modalLeaveTrig : TriggeredAbility := {
    word := .when
    pattern := .thisEnters
    effect := {
      body := .chooseModes {
        minModes := .const 1, maxModes := .const 2
        modes := #[
          Effect.gainLife 2,
          { targets := .ofDomain (.object .battlefield (.all #[.hasType .creature, .controlledBy .opponent])) (.exact 1)
            body := .permanent (.setTapped (.target 0) true) }
        ]
      }
    }
  }
  let modalSrcDef : CardDef := { crBear with name := "P17B Modal Src", triggeredAbilities := #[modalLeaveTrig] }
  let gMod0 := addPermanent (addPermanent g3 modalSrcDef p0 p0) crBear p1 p1
  let modSrcObj := (gMod0.permanentsOf p0).find? (·.name == modalSrcDef.name) |>.get!
  let gModStack := gMod0.putTriggeredAbilityOnStack p0 modSrcObj modalLeaveTrig "enters"
  let gModCh0 := mustApply gModStack p0 (.chooseMode 0)
  let modPreIdx := gModCh0.events.size
  let gModAfterLeave := gModCh0.concede p1
  let resumeDilemmaOk :=
    (gModAfterLeave.events.extract modPreIdx gModAfterLeave.events.size).any fun e =>
      match e.change with | .rules (.player (.facedDilemma q)) => q == p0 | _ => false

  mustHold "p17_cancelBranch" cancelBranchOk &&
  mustHold "p17_castParity" castParityOk &&
  mustHold "p17_lkiTok" lkiTokOk &&
  mustHold "p17_artHand" artHandOk &&
  mustHold "p17_atkTarget" atkTargetOk &&
  mustHold "p17_attachAndAgentAll" attachAndAgentAllOk &&
  mustHold "p17_discardChain" discardChainOk &&
  mustHold "p17_orderAndLiveZone" orderAndLiveZoneOk &&
  mustHold "p17_putFromHandPause" putFromHandPauseOk &&
  mustHold "p17_resumeDilemma" resumeDilemmaOk &&
  mustHold "p17.block2.replay" (replayOk #[
    gBrEmptyDecl, gBrLeaveDone, gSplitLeaveDone,
    gAtkLeave, gDcLeave, gDotDone, gOrdLeave,
    gPutResolved, gModAfterLeave
  ])

end Phase17Regressions

/-! ### Phase 18 Regressions: live *De-evolve* (can still attack, preserves noncreature subtypes
via `.setAndKeepNoncreatureSubtypes`), `StaticCombatRule.cantBlockMatching`, *Galvanizing Tenor* /
*Martok, Hero of the Empire* Battlefront `upToX` target bounds, *Dominion Infiltration* `chosenX`
bounds, *Pure Energy* CR 601.2d counter distribution & Ruling 1115 illegal target handling,
mandatory 2nd-mode enforcement on `"Choose two —"` and Teamwork modal spells (plus optional
1-mode decline preservation), *Quark, Humble Proprietor* blocking Treasure additional-cost
sacrifices, *Reconnaissance Partition* counter-removal cost (unambiguous & multi-kind), *Q, Stacking
the Deck* exile-zone grant + activation + casting copy + priority auto-pass (including Suspend),
self-sacrificing & modal `keepUntilEot`, non-boast `exileManaSymbols?`, scoped/emblem
`powerUpActivationLimit`, `interveningIf?` mana triggers, timed/finite `.preventDamage` &
`.preventDamageToPlayer`, and `replayOk` -/
section Phase18Regressions

-- Block 1: Defect #23 — layer/combat, targeting, divided counters, modal & sacrifice casting.
#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let p2 : PlayerId := ⟨2⟩
  let mustHold (label : String) (ok : Bool) : Bool :=
    if ok then true else panic! s!"Phase 18 regression guard failed: {label}"
  let fails {α : Type} : Except String α → Bool
    | .error _ => true
    | .ok _ => false
  let replayOk (gs : Array Game) : Bool :=
    gs.all fun g => Game.replayEvents g.events == g
  let g0 : Game := emptyHand (emptyHand miniAfterDraw p0) p1
  let g3 : Game := emptyHand (g0.change (.addPlayer { id := p2, name := "Liliana" })) p2
  let crBear : CardDef := creature "P18 Bear" (ManaCost.ofGeneric 2) #[.bear] 2 2
  let crElf : CardDef := creature "P18 Elf" (ManaCost.ofGeneric 1) #[.elf] 1 1
  let crOgre : CardDef := creature "P18 Ogre" (ManaCost.ofGeneric 4) #[.ogre] 4 4

  -- 1. Live *De-evolve* (can still attack, cannot block, loses other creature types, keeps noncreature subtypes):
  let salamanderSub : CardSubtype := CardSubtype.ofOracleD "Salamander"
  let foodElfDef : CardDef :=
    { creature "P18 Food Elf" (ManaCost.ofGeneric 3) #[.food, .elf] 5 4 with
      types := #[.artifact, .creature] }
  let gDe0 := addPermanent (addPermanent g0 foodElfDef p0 p0) deEvolve p0 p0
  let hostObj0 := (gDe0.permanentsOf p0).find? (·.name == foodElfDef.name) |>.get!
  let deObj0 := (gDe0.permanentsOf p0).find? (·.name == deEvolve.name) |>.get!
  let gDe := gDe0.attachSourceTo deObj0 hostObj0 (cause := some testCause)
  let hostObj := gDe.object! hostObj0.id
  let gDeBlk0 := addPermanent (addPermanent (addPermanent (addPermanent g0 crBear p0 p0) deEvolve p0 p0) foodElfDef p1 p1) crElf p1 p1
  let p0AtkId := ((gDeBlk0.permanentsOf p0).find? (·.name == crBear.name) |>.get!).id
  let deOnOpp := (gDeBlk0.permanentsOf p0).find? (·.name == deEvolve.name) |>.get!
  let oppHost := (gDeBlk0.permanentsOf p1).find? (·.name == foodElfDef.name) |>.get!
  let oppElfId := ((gDeBlk0.permanentsOf p1).find? (·.name == crElf.name) |>.get!).id
  let gDeBlk1 := gDeBlk0.attachSourceTo deOnOpp oppHost (cause := some testCause)
  let gDeOppAtk := mustApply (gDeBlk1.beginStep .declareAttackers) p0 (.declareAttackers #[p0AtkId] (some p1))
  let deAstKeepsNoncreature : Bool :=
    deEvolve.staticAbilities.any fun
      | .continuous _ _ mod =>
        mod.flatten.any fun
          | .modifyTypes tm => tm.mode == .setAndKeepNoncreatureSubtypes && tm.subtypes == #[salamanderSub]
          | _ => false
      | _ => false
  let deEvolveOk :=
    deAstKeepsNoncreature &&
    gDe.power hostObj == 1 &&
    gDe.toughness hostObj == 4 &&
    gDe.hasSubtype hostObj salamanderSub &&
    gDe.hasSubtype hostObj .food &&
    !gDe.hasSubtype hostObj .elf &&
    gDe.canAttack hostObj &&
    gDeOppAtk.canBlock (gDeOppAtk.object! oppElfId) (gDeOppAtk.object! p0AtkId) &&
    !gDeOppAtk.canBlock (gDeOppAtk.object! oppHost.id) (gDeOppAtk.object! p0AtkId)

  -- 2. `StaticCombatRule.cantBlockMatching` evaluated in `canBlock`:
  let redCreature : CardDef := creature "P18 Red Cr" (ManaCost.ofColor .red) #[.goblin] 2 2
  let blueCreature : CardDef := creature "P18 Blue Cr" (ManaCost.ofColor .blue) #[.merfolk] 2 2
  let greenCreature : CardDef := creature "P18 Green Cr" (ManaCost.ofColor .green) #[.elf] 2 2
  let cbmRuleDef : CardDef := {
    name := "P18 CantBlockMatching", types := #[.enchantment],
    staticAbilities := #[.ruleModifying none (.combat (.cantBlockMatching
      (.all #[.hasType .creature, .hasColor (.literal .red)])
      (.all #[.hasType .creature, .hasColor (.literal .blue)])))]
  }
  let gCbm0 :=
    addPermanent
      (addPermanent
        (addPermanent
          (addPermanent
            (addPermanent g0 cbmRuleDef p0 p0)
            blueCreature p0 p0)
          greenCreature p0 p0)
        redCreature p1 p1)
      greenCreature p1 p1
  let blueAtkId := ((gCbm0.permanentsOf p0).find? (·.name == blueCreature.name) |>.get!).id
  let greenAtkId := ((gCbm0.permanentsOf p0).find? (·.name == greenCreature.name) |>.get!).id
  let redBlkId := ((gCbm0.permanentsOf p1).find? (·.name == redCreature.name) |>.get!).id
  let greenBlkId := ((gCbm0.permanentsOf p1).find? (·.name == greenCreature.name) |>.get!).id
  let gCbm := mustApply (gCbm0.beginStep .declareAttackers) p0 (.declareAttackers #[blueAtkId, greenAtkId] (some p1))
  let cantBlockMatchingOk :=
    !gCbm.canBlock (gCbm.object! redBlkId) (gCbm.object! blueAtkId) &&
    gCbm.canBlock (gCbm.object! redBlkId) (gCbm.object! greenAtkId) &&
    gCbm.canBlock (gCbm.object! greenBlkId) (gCbm.object! blueAtkId)

  -- 3. Live *Galvanizing Tenor* and *Martok, Hero of the Empire* Battlefront `upToX` target bounds:
  let gTen0 :=
    addPermanent
      (addPermanent
        (addPermanent g3 galvanizingTenor p0 p0)
        crBear p1 p1)
      crElf p1 p1
  let tenId := (gTen0.permanentsOf p0).find? (·.name == galvanizingTenor.name) |>.get!.id
  let p1Cr1 := (gTen0.permanentsOf p1).find? (·.name == crBear.name) |>.get!.id
  let p1Cr2 := (gTen0.permanentsOf p1).find? (·.name == crElf.name) |>.get!.id
  let gTenAtk := mustApply (gTen0.beginStep .declareAttackers) p0 (.declareAttackers #[tenId] (some p1))
  let tenTrigObj := gTenAtk.objectAwaitingTargets.get!
  let gTenChosen := mustApply gTenAtk p0 (.target (.permanent p1Cr1))
  let gTenRes := gTenChosen.resolveTop
  let tenorOk :=
    gTenAtk.pending == .chooseTargets p0 &&
    gTenAtk.announcedTargetBounds tenTrigObj == (0, 1) &&
    fails (gTenAtk.apply p0 (.targets #[.permanent p1Cr1, .permanent p1Cr2])) &&
    (gTenRes.object! p1Cr1).status.goaded &&
    !(gTenRes.object! p1Cr2).status.goaded

  let gMar0 :=
    addPermanent
      (addPermanent
        (addPermanent
          (addPermanent g3 martokHeroOfTheEmpire p0 p0)
          crBear p0 p0)
        crElf p0 p0)
      crOgre p0 p0
  let marBear := (gMar0.permanentsOf p0).find? (·.name == crBear.name) |>.get!.id
  let marElf := (gMar0.permanentsOf p0).find? (·.name == crElf.name) |>.get!.id
  let marOgre := (gMar0.permanentsOf p0).find? (·.name == crOgre.name) |>.get!.id
  let gMarAtk := mustApply (gMar0.beginStep .declareAttackers) p0
    (.declareAttackers #[marBear, marElf] none #[some p1, some p2])
  let marTrigObj := gMarAtk.objectAwaitingTargets.get!
  let gMarChosen := mustApply gMarAtk p0 (.targets #[.permanent marBear, .permanent marOgre])
  let gMarRes := gMarChosen.resolveTop
  let martokOk :=
    gMarAtk.pending == .chooseTargets p0 &&
    gMarAtk.announcedTargetBounds marTrigObj == (0, 2) &&
    fails (gMarAtk.apply p0 (.targets #[.permanent marBear, .permanent marElf, .permanent marOgre])) &&
    (gMarRes.object! marBear).status.plusOnePlusOne == 1 &&
    (gMarRes.object! marOgre).status.plusOnePlusOne == 1 &&
    (gMarRes.object! marElf).status.plusOnePlusOne == 0

  -- 4. Live *Dominion Infiltration* `chosenX` bounds (`X = 2`, `X = 0`, and reversal when < X targets):
  let gDom0 :=
    (insertObject
      (addPermanent
        (addPermanent
          (addPermanent g0 crBear p1 p1)
          crElf p1 p1)
        crOgre p1 p1)
      dominionInfiltration p0 (.hand p0)).addMana p0 (.colored .red) 5 (cause := some testCause)
  let domId := (gDom0.player p0).hand.back!
  let d1 := (gDom0.permanentsOf p1).find? (·.name == crBear.name) |>.get!.id
  let d2 := (gDom0.permanentsOf p1).find? (·.name == crElf.name) |>.get!.id
  let d3 := (gDom0.permanentsOf p1).find? (·.name == crOgre.name) |>.get!.id
  let gDomCast := mustApply gDom0 p0 (.cast domId)
  let gDomX2 := mustApply gDomCast p0 (.chooseX 2)
  let domObjX2 := gDomX2.objectAwaitingTargets.get!
  let gDomT2 := mustApply gDomX2 p0 (.targets #[.permanent d1, .permanent d2])
  let gDomPaid := mustApply gDomT2 p0 .pay
  let gDomRes := gDomPaid.resolveTop
  let gDomX0 := mustApply gDomCast p0 (.chooseX 0)
  let domObjX0 := gDomX0.objectAwaitingTargets.get!
  let gDomX0Decl := mustApply gDomX0 p0 .decline
  -- With only 1 opponent creature, announcing X = 2 must reverse cleanly instead of accepting 0 targets.
  let gDomFew0 :=
    (insertObject (addPermanent g0 crBear p1 p1) dominionInfiltration p0 (.hand p0)).addMana
      p0 (.colored .red) 5 (cause := some testCause)
  let domFewId := (gDomFew0.player p0).hand.back!
  let gDomFewX2 := mustApply (mustApply gDomFew0 p0 (.cast domFewId)) p0 (.chooseX 2)
  let dominionOk :=
    gDomX2.pending == .chooseTargets p0 &&
    gDomX2.announcedTargetBounds domObjX2 == (2, 2) &&
    fails (gDomX2.apply p0 .decline) &&
    fails (gDomX2.apply p0 (.target (.permanent d1))) &&
    fails (gDomX2.apply p0 (.targets #[.permanent d1, .permanent d2, .permanent d3])) &&
    ((gDomRes.permanentsOf p0).filter (·.printed.isToken)).size == 2 &&
    gDomX0.pending == .chooseTargets p0 &&
    gDomX0.announcedTargetBounds domObjX0 == (0, 0) &&
    fails (gDomX0.apply p0 (.target (.permanent d1))) &&
    gDomX0Decl.pending == .activateManaAbilities p0 &&
    gDomFewX2.proposedSpell.isNone &&
    gDomFewX2.pending == .none &&
    (gDomFewX2.object! domFewId).zone == .hand p0

  -- 5. Live *Pure Energy* CR 601.2d counter distribution & Ruling 1115 illegal target handling:
  let gPe0 :=
    (insertObject
      (addPermanent (addPermanent g0 crBear p0 p0) crElf p0 p0)
      pureEnergy p0 (.hand p0)).addMana p0 (.colored .white) 2 (cause := some testCause)
  let peId := (gPe0.player p0).hand.back!
  let peA := (gPe0.permanentsOf p0).find? (·.name == crBear.name) |>.get!.id
  let peB := (gPe0.permanentsOf p0).find? (·.name == crElf.name) |>.get!.id
  let gPeCast := mustApply gPe0 p0 (.cast peId)
  let gPeSplit := mustApply (mustApply gPeCast p0 (.divideDamage #[(.permanent peA, 1), (.permanent peB, 1)])) p0 .pay
  let gPeSplitRes := gPeSplit.resolveTop
  let gPeSingle := mustApply (mustApply gPeCast p0 (.target (.permanent peA))) p0 .pay
  let gPeSingleRes := gPeSingle.resolveTop
  -- Ruling 1115: target 0 (`peA`) leaves before resolution; target 1 (`peB`) still receives only 1 counter.
  let gPeIll := (gPeSplit.move peA .exile none (cause := some testCause)).1.resolveTop
  let pureEnergyOk :=
    gPeCast.pending == .chooseTargets p0 &&
    gPeCast.announcingDividedDamage &&
    fails (gPeCast.apply p0 (.divideDamage #[(.permanent peA, 0), (.permanent peB, 2)])) &&
    fails (gPeCast.apply p0 (.divideDamage #[(.permanent peA, 1)])) &&
    fails (gPeCast.apply p0 (.divideDamage #[(.permanent peA, 2), (.permanent peB, 1)])) &&
    (gPeSplitRes.object! peA).status.plusOnePlusOne == 1 &&
    (gPeSplitRes.object! peB).status.plusOnePlusOne == 1 &&
    (gPeSingleRes.object! peA).status.plusOnePlusOne == 2 &&
    (gPeSingleRes.object! peB).status.plusOnePlusOne == 0 &&
    (gPeIll.object! peB).status.plusOnePlusOne == 1

  -- 6. Mandatory 2nd-mode enforcement ("Choose two —" and Teamwork) + optional 1-mode decline preservation:
  let gAus0 :=
    (insertObject g0 austereCommand p0 (.hand p0)).addMana p0 (.colored .white) 6 (cause := some testCause)
  let ausId := (gAus0.player p0).hand.back!
  let gAusM0 := mustApply (mustApply gAus0 p0 (.cast ausId)) p0 (.chooseMode 0)
  let gAusM1 := mustApply gAusM0 p0 (.chooseMode 1)
  -- Teamwork modal spell: `minModesFor` raises from 1 to 2 when teamwork is announced, and 1-mode decline fails.
  let twThreeModal : CardDef := {
    widowSBite with
    name := "P18 Teamwork Three"
    spellAbility := some {
      effect := {
        body := .chooseModes {
          minModes := .const 1, maxModes := .const 1
          altCountIf? := some (.castPred (.teamworkPaid .this), .const 2, .const 3)
          modes := #[Effect.gainLife 1, Effect.gainLife 2, Effect.gainLife 3]
        }
      }
    }
  }
  let gTw0 :=
    (insertObject (addPermanent g0 crOgre p0 p0) twThreeModal p0 (.hand p0)).addMana
      p0 (.colored .black) 2 (cause := some testCause)
  let twId := (gTw0.player p0).hand.back!
  let twOgreId := (gTw0.permanentsOf p0).find? (·.name == crOgre.name) |>.get!.id
  let gTwCast := mustApply gTw0 p0 (.cast twId)
  let twSpellId := gTwCast.proposedSpell.get!.spellId
  let twMinBefore := gTwCast.minModesFor p0 twThreeModal
  let gTwMode0 := mustApply gTwCast p0 (.chooseMode 0)
  let gTwWithTw :=
    ((gTwMode0.record (GameEvent.announced gTwMode0.turnNumber twSpellId (costs := #[.teamwork #[twOgreId]])
      (cause := some (.costPayment .teamwork p0 (some twSpellId))))).changeProposal (.teamworkPaid true)).change
      (.pending (.chooseMode p0))
  let twMinAfter := gTwWithTw.minModesFor p0 twThreeModal
  -- Optional "you may choose two instead" (*Flame of Anor* while controlling a Wizard): 1-mode decline still works!
  let wizDef : CardDef := creature "P18 Wizard" (ManaCost.ofGeneric 2) #[.wizard] 2 2
  let gFla0 :=
    (insertObject
      (addPermanent (addPermanent g0 wizDef p0 p0) crBear p1 p1)
      flameOfAnor p0 (.hand p0))
      |>.addMana p0 (.colored .blue) 2 (cause := some testCause)
      |>.addMana p0 (.colored .red) 1 (cause := some testCause)
  let flaId := (gFla0.player p0).hand.back!
  let gFlaCast := mustApply gFla0 p0 (.cast flaId)
  let gFlaM0 := mustApply gFlaCast p0 (.chooseMode 0)
  let gFlaDecl1 := mustApply gFlaM0 p0 .decline
  let modalEnforceOk :=
    gAusM0.pending == .chooseMode p0 &&
    fails (gAusM0.apply p0 .decline) &&
    gAusM1.pending == .activateManaAbilities p0 &&
    twMinBefore == 1 &&
    twMinAfter == 2 &&
    fails (gTwWithTw.apply p0 .decline) &&
    gFlaCast.maxModesFor p0 flameOfAnor == 2 &&
    gFlaCast.minModesFor p0 flameOfAnor == 1 &&
    gFlaM0.pending == .chooseMode p0 &&
    gFlaDecl1.pending == .chooseTargets p0

  -- 7. Live *Quark, Humble Proprietor* blocking Treasure additional-cost sacrifices:
  let gQk0 :=
    (insertObject
      (insertObject
        (addPermanent (addPermanent (addPermanent g0 quarkHumbleProprietor p0 p0) Game.treasureToken p0 p0) crBear p1 p1)
        improvisedClub p0 (.hand p0))
      stirUpTrouble p0 (.hand p0))
      |>.addMana p0 (.colored .red) 2 (cause := some testCause)
      |>.addMana p0 (.colored .black) 1 (cause := some testCause)
  let qkTreas := (gQk0.permanentsOf p0).find? (·.name == Game.treasureToken.name) |>.get!
  let qkQuark := (gQk0.permanentsOf p0).find? (·.name == quarkHumbleProprietor.name) |>.get!
  let clubId := (gQk0.player p0).hand[0]!
  let stirId := (gQk0.player p0).hand[1]!
  let qkChoicesNoSelf := gQk0.sacrificeCreatureOrArtifactChoices p0 qkQuark.id
  let artOnlyClub : CardDef :=
    fromOracle [
      "P18 Art Sac Spell",
      "{1}{R}",
      "Instant",
      "As an additional cost to cast this spell, sacrifice an artifact.",
      "P18 Art Sac Spell deals 4 damage to any target."
    ]
  let gQkArt := insertObject gQk0 artOnlyClub p0 (.hand p0)
  let artClubId := (gQkArt.player p0).hand.back!
  let artSacOrPay : CardDef :=
    fromOracle [
      "P18 Art Sac Or Pay",
      "{B}",
      "Sorcery",
      "As an additional cost to cast this spell, sacrifice an artifact or pay {4}.",
      "Destroy target creature."
    ]
  let gQkOrPay := insertObject gQk0 artSacOrPay p0 (.hand p0)
  let artOrPayId := (gQkOrPay.player p0).hand.back!
  let gQkOrPayRich := gQkOrPay.addMana p0 .colorless 4 (cause := some testCause)
  -- Casting *Improvised Club* with Quark + Treasure in play: trying to sacrifice Treasure must fail, Quark succeeds!
  let gClubCast := mustApply gQk0 p0 (.cast clubId)
  let gClubTgt := mustApply gClubCast p0 (.target (.player p1))
  let gClubPay := mustApply gClubTgt p0 .pay
  let quarkOk :=
    gQk0.cantSacrificeObject p0 qkTreas &&
    !gQk0.cantSacrificeObject p0 qkQuark &&
    qkChoicesNoSelf.isEmpty &&
    (gQkArt.mandatorySacrificeError? p0 artClubId artOnlyClub).isSome &&
    fails (gQkArt.apply p0 (.cast artClubId)) &&
    !gQkOrPay.canPayAnnouncedAdditionalWith p0 (gQkOrPay.object! artOrPayId)
      (fun _ _ c => (gQkOrPay.player p0).manaPool.canPay c {}) &&
    gQkOrPayRich.canPayAnnouncedAdditionalWith p0 (gQkOrPayRich.object! artOrPayId)
      (fun _ _ c => (gQkOrPayRich.player p0).manaPool.canPay c {}) &&
    fails (gClubPay.apply p0 (.sacrifice qkTreas.id)) &&
    !(fails (gClubPay.apply p0 (.sacrifice qkQuark.id))) &&
    (gQk0.findObject? stirId).isSome

  mustHold "p18_deEvolve" deEvolveOk &&
  mustHold "p18_cantBlockMatching" cantBlockMatchingOk &&
  mustHold "p18_tenor" tenorOk &&
  mustHold "p18_martok" martokOk &&
  mustHold "p18_dominionInfiltration" dominionOk &&
  mustHold "p18_pureEnergy" pureEnergyOk &&
  mustHold "p18_modalEnforce" modalEnforceOk &&
  mustHold "p18_quark" quarkOk &&
  mustHold "p18.block1.replay" (replayOk #[
    gDe, gDeOppAtk, gCbm, gTenRes, gMarRes, gDomRes, gDomX0Decl, gDomFewX2,
    gPeSplitRes, gPeSingleRes, gPeIll, gAusM1, gFlaDecl1, gClubPay
  ])

-- Block 2: Defect #24 — self counter-removal cost, exile-zone activation & priority,
-- ManaAbilities fixes, and timed/finite damage prevention.
#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let mustHold (label : String) (ok : Bool) : Bool :=
    if ok then true else panic! s!"Phase 18 regression guard failed: {label}"
  let fails {α : Type} : Except String α → Bool
    | .error _ => true
    | .ok _ => false
  let replayOk (gs : Array Game) : Bool :=
    gs.all fun g => Game.replayEvents g.events == g
  let g0 : Game := emptyHand (emptyHand miniAfterDraw p0) p1
  let crBear : CardDef := creature "P18B Bear" (ManaCost.ofGeneric 2) #[.bear] 2 2
  let crElf : CardDef := creature "P18B Elf" (ManaCost.ofGeneric 1) #[.elf] 1 1

  -- 1. Live *Reconnaissance Partition* (`.removeCounters cnt none .self`):
  --    blocked at 0 counters, removes 1 charge counter unambiguously, prompts `.counterKinds` with 2 kinds.
  let gRp0 := addPermanent g0 reconnaissancePartition p0 p0
  let rpId := (gRp0.permanentsOf p0).find? (·.name == reconnaissancePartition.name) |>.get!.id
  let rpAb := (gRp0.activatedAbilitiesOf (gRp0.object! rpId))[0]!
  -- At 0 counters, cannot activate.
  let rpZeroBlocked :=
    !gRp0.canActivate p0 (gRp0.object! rpId) rpAb (idx? := some 0) &&
    fails (gRp0.apply p0 (.activate rpId 0))
  -- Add 2 charge counters -> activates unambiguously (mode 1: draw a card), removes 1 charge counter.
  let gRp2 :=
    insertObject (gRp0.putCountersCore rpId .charge 2 (cause := some testCause)) crBear p0 (.library p0)
  let gRpAct := mustApply gRp2 p0 (.activate rpId 0)
  let gRpDone := mustApply gRpAct p0 (.chooseMode 1)
  let gRpRes := gRpDone.resolveTop
  -- Add a +1/+1 counter alongside the charge counters -> activating opens `.counterKinds` prompt.
  let gRpMix := gRp2.putCountersCore rpId .plusOnePlusOne 1 (cause := some testCause)
  let gRpMixAct := mustApply gRpMix p0 (.activate rpId 0)
  let gRpMixPrompt := mustApply gRpMixAct p0 (.chooseMode 1)
  let gRpMixChosen := mustApply gRpMixPrompt p0 (.chooseMode 0)
  let rpPromptKindsOk : Bool :=
    match gRpMixPrompt.pending with
    | .resolutionChoice q (.payProposalCost sid (.counterKinds _ _ tid kinds _ _)) =>
      q == p0 && sid == rpId && tid == rpId &&
        kinds.contains .charge && kinds.contains .plusOnePlusOne
    | _ => false
  let rpOk :=
    rpZeroBlocked &&
    gRp2.canActivate p0 (gRp2.object! rpId) rpAb (idx? := some 0) &&
    gRpDone.pending == .none &&
    (gRpDone.object! rpId).status.charge == 1 &&
    (gRpDone.object! rpId).status.tapped &&
    (gRpRes.player p0).hand.size == 1 &&
    rpPromptKindsOk &&
    gRpMixChosen.pending == .none &&
    (gRpMixChosen.object! rpId).status.charge + (gRpMixChosen.object! rpId).status.plusOnePlusOne == 2

  -- 2. Live *Q, Stacking the Deck* exile-zone grant + activation + cast copy + priority auto-pass (incl. Suspend):
  let clearLib (g : Game) (p : PlayerId) : Game :=
    (g.player p).library.foldl (fun acc id => (acc.move id (.graveyard p) none (cause := some testCause)).1) g
  let gQ0 :=
    (insertObject
      (insertObject
        (addPermanent (clearLib g0 p0) qStackingTheDeck p0 p0)
        crBear p0 (.library p0))
      crElf p0 (.hand p0))
      |>.addMana p0 (.colored .green) 2 (cause := some testCause)
  let qId := (gQ0.permanentsOf p0).find? (·.name == qStackingTheDeck.name) |>.get!.id
  let handCardId := (gQ0.player p0).hand.back!
  let qTrig := qStackingTheDeck.triggeredAbilities[0]!
  let gQTrig0 := gQ0.applyTriggeredAbility p0 qTrig (some qId)
  let gQTrig :=
    match gQTrig0.pending with
    | .resolveRandom (.shuffleLibrary _) => mustApply gQTrig0 p0 (.supplyOrder #[])
    | _ => gQTrig0
  let qExBear? := (gQTrig.zoneObjects .exile).find? (·.name == crBear.name)
  let qExId := (qExBear?.map (·.id)).getD ⟨0⟩
  let qExAbs := match qExBear? with | some o => gQTrig.activatedAbilitiesOf o | none => #[]
  -- Remove `qId` and give `p0` an uncastable expensive card in hand so ONLY the exiled card's ability gives priority action!
  let bigUnplayable : CardDef := creature "P18B Big" (ManaCost.ofGeneric 9) #[.dragon] 9 9
  let gQPrio :=
    insertObject
      ((emptyHand ((gQTrig.move qId (.graveyard p0) none (cause := some testCause)).1) p0).emptyManaPools)
      bigUnplayable p0 (.hand p0)
  let gQPrioOppTurn := { gQPrio with activePlayer := p1 }
  -- Activate the exiled card's granted ability, exile `handCardId` from hand, resolve, and cast the copy!
  let gQAct0 := mustApply gQTrig p0 (.activate qExId 0)
  let gQAct1 := mustApply gQAct0 p0 (.choosePermanents #[handCardId])
  let gQRes := gQAct1.resolveTop
  let qCopyId :=
    match gQRes.pending with
    | .resolutionChoice _ (.castDuringResolution spec) => spec.eligible[0]!
    | _ => ⟨0⟩
  let gQCastCopy := mustApply (mustApply gQRes p0 (.cast qCopyId)) p0 .pay
  let gQCopyEntered := gQCastCopy.resolveTop
  -- `hasGameStatePriorityAction` detects affordable Suspend cards in hand (and returns false when unaffordable).
  let gSuspNoMana := insertObject g0 chronomanticEscape p0 (.hand p0)
  let gSuspWithMana := gSuspNoMana.addMana p0 (.colored .white) 3 (cause := some testCause)
  let qAndPriorityOk :=
    qExBear?.isSome &&
    qExAbs.size == 1 &&
    qExAbs[0]!.isFromExile &&
    gQPrio.hasGameStatePriorityAction p0 &&
    !gQPrioOppTurn.hasGameStatePriorityAction p0 &&
    gQAct1.pending == .none &&
    (gQAct1.findObject? handCardId).isNone &&
    (gQAct1.zoneObjects .exile).any (·.name == crElf.name) &&
    gQCopyEntered.pending == .none &&
    (gQCopyEntered.permanentsOf p0).any (·.name == crBear.name) &&
    !gSuspNoMana.hasGameStatePriorityAction p0 &&
    gSuspWithMana.hasGameStatePriorityAction p0

  -- 3. `ManaAbilities.lean` fixes:
  -- (a) Self-sacrificing and modal `keepUntilEot` mana abilities preserve mana through `emptyManaPools`:
  let sacKeepManaDef : CardDef := {
    name := "P18B Sac Keep Mana"
    types := #[.artifact]
    activatedAbilities := #[{
      cost := CostSpec.ofItems #[.sacrifice (.count (.const 1)) .self]
      effect := { body := .player (.addMana .you {
        spec := .sequence #[(.colored .red, .const 2)]
        dontLoseUntilEot := true
      }) }
    }]
  }
  let modalKeepManaDef : CardDef := {
    name := "P18B Modal Keep Mana"
    types := #[.artifact]
    activatedAbilities := #[{
      cost := CostSpec.ofItems #[.sacrifice (.count (.const 1)) .self]
      effect := { body := .chooseModes {
        minModes := .const 1, maxModes := .const 1
        modes := #[
          { body := .player (.addMana .you {
              spec := .sequence #[(.colored .green, .const 1)]
              dontLoseUntilEot := true
            }) },
          { body := .player (.addMana .you {
              spec := .sequence #[(.colored .blue, .const 1)]
              dontLoseUntilEot := false
            }) }
        ]
      } }
    }]
  }
  let gKm0 := addPermanent (addPermanent g0 sacKeepManaDef p0 p0) modalKeepManaDef p0 p0
  let kmSacId := (gKm0.permanentsOf p0).find? (·.name == sacKeepManaDef.name) |>.get!.id
  let kmModId := (gKm0.permanentsOf p0).find? (·.name == modalKeepManaDef.name) |>.get!.id
  let gKm1 := mustApply gKm0 p0 (.activateManaAbility kmSacId 0 #[.colored .red, .colored .red])
  let gKm2 := mustApply gKm1 p0 (.activateManaAbility kmModId 0 #[.colored .green])
  let gKmStep := gKm2.emptyManaPools
  let gKmEot := (gKm2.beginStep .cleanup).emptyManaPools
  let keepUntilEotOk :=
    (gKm1.findObject? kmSacId).isNone &&
    (gKm1.player p0).graveyard.any (fun id => (gKm1.object! id).name == sacKeepManaDef.name) &&
    (gKm2.findObject? kmModId).isNone &&
    (gKm2.player p0).graveyard.any (fun id => (gKm2.object! id).name == modalKeepManaDef.name) &&
    (gKmStep.player p0).manaPool.red == 2 &&
    (gKmStep.player p0).manaPool.green == 1 &&
    (gKmEot.player p0).manaPool.total == 0

  -- (b) Non-boast `exileManaSymbols?` abilities (non-mana and mana) activate without attacking and do not record `isBoast`:
  let nonBoastAb : ActivatedAbility := {
    cost := CostSpec.ofItems #[.exile (.totalManaSymbolsAtLeast (some .black) (.const 15))
      { zones := #[.graveyard], owner := .ofPlayer .you } (.filter .anyObject)]
    effect := Effect.gainLife 2
    tag? := none
  }
  let nonBoastManaAb : ActivatedAbility := {
    cost := CostSpec.ofItems #[.exile (.totalManaSymbolsAtLeast (some .black) (.const 2))
      { zones := #[.graveyard], owner := .ofPlayer .you } (.filter .anyObject)]
    effect := { body := .player (.addMana .you { spec := .sequence #[(.colored .black, .const 1)] }) }
    tag? := none
  }
  let nonBoastSrcDef : CardDef := { crBear with name := "P18B NonBoast", activatedAbilities := #[nonBoastAb, nonBoastManaAb] }
  let blackCardDef : CardDef := {
    name := "P18B Black Card"
    manaCost := { symbols := Array.replicate 15 (.colored .black) }
    types := #[.sorcery]
  }
  let gNb0 := insertObject (addPermanent g0 nonBoastSrcDef p0 p0) blackCardDef p0 (.graveyard p0)
  let nbId := (gNb0.permanentsOf p0).find? (·.name == nonBoastSrcDef.name) |>.get!.id
  let nbGyId := (gNb0.player p0).graveyard.back!
  let nbPreIdx := gNb0.events.size
  let gNbAct := mustApply gNb0 p0 (.activate nbId 0)
  let gNbPaid := mustApply gNbAct p0 (.choosePermanents #[nbGyId])
  let gNbMana := mustApply gNb0 p0 (.activateManaAbility nbId 0 #[.colored .black] #[nbGyId])
  let nbRecordedBoast : Bool :=
    (gNbPaid.events.extract nbPreIdx gNbPaid.events.size).any fun e =>
      match e.change with
      | .rules (.cast (.abilityActivated _ _ _ (.nonMana _ _ _ isBoast _ _))) => isBoast
      | _ => false
  let nonBoastOk :=
    gNb0.canActivate p0 (gNb0.object! nbId) nonBoastAb (idx? := some 0) &&
    gNbPaid.pending == .none &&
    (gNbPaid.findObject? nbGyId).isNone &&
    (gNbPaid.zoneObjects .exile).any (·.name == blackCardDef.name) &&
    !nbRecordedBoast &&
    (gNbMana.player p0).manaPool.black == 1

  -- (c) `powerUpActivationLimit` honors `ObjectFilter` scope and command-zone emblems:
  let heroDef : CardDef := creature "P18B Hero" (ManaCost.ofGeneric 2) #[.hero] 2 2
  let scopedPuDef : CardDef := {
    name := "P18B Hero PU Scope", types := #[.enchantment],
    staticAbilities := #[.ruleModifying none (.player (.extraAbilityActivation .powerUp
      { zones := .battlefield, pred := .all #[.hasSubtype (.literal .hero), .controlledBy .you] } 1))]
  }
  let emblemPuDef : CardDef := {
    name := "P18B PU Emblem", types := #[],
    staticAbilities := #[.ruleModifying none (.player (.extraAbilityActivation .powerUp
      { zones := .battlefield, pred := .all #[.hasType .creature, .controlledBy .you] } 1))]
  }
  let gPu0 := addPermanent (addPermanent (addPermanent g0 scopedPuDef p0 p0) heroDef p0 p0) crBear p0 p0
  let puHero := (gPu0.permanentsOf p0).find? (·.name == heroDef.name) |>.get!
  let puBear := (gPu0.permanentsOf p0).find? (·.name == crBear.name) |>.get!
  let gPuEmb := insertObject gPu0 emblemPuDef p0 .command
  let powerUpScopeOk :=
    gPu0.powerUpActivationLimit p0 (some puHero) == 2 &&
    gPu0.powerUpActivationLimit p0 (some puBear) == 1 &&
    gPuEmb.powerUpActivationLimit p0 (some puHero) == 3 &&
    gPuEmb.powerUpActivationLimit p0 (some puBear) == 2

  -- (d) `triggeredTapForManaUnits` honors `ab.interveningIf?`:
  let condTapManaTrig : TriggeredAbility := {
    word := .whenever
    pattern := .activateAbility .you (.hasType .land) (.tappedForMana none)
    interveningIf? := some (.playerPred .you (.controls { zones := .battlefield, pred := .hasSubtype (.literal .hero) } (.const 1)))
    effect := { body := .player (.addMana .you { spec := .sequence #[(.colored .green, .const 1)] }) }
  }
  let condManaEnchDef : CardDef := {
    name := "P18B Cond Mana Trig", types := #[.enchantment],
    triggeredAbilities := #[condTapManaTrig]
  }
  let gTmNoHero := addPermanent (addPermanent g0 condManaEnchDef p0 p0) forest p0 p0
  let tmForestNo := (gTmNoHero.permanentsOf p0).find? (·.name == forest.name) |>.get!.id
  let gTmTapNo := mustApply gTmNoHero p0 (.tapForMana tmForestNo (.colored .green))
  let gTmWithHero := addPermanent gTmNoHero heroDef p0 p0
  let gTmTapYes := mustApply gTmWithHero p0 (.tapForMana tmForestNo (.colored .green))
  let triggeredManaIfOk :=
    (gTmTapNo.player p0).manaPool.green == 1 &&
    (gTmTapYes.player p0).manaPool.green == 2

  -- 4. Timed (`.untilEndOfTurn`) and finite (`some (.const 3)`) `.preventDamage` & `.preventDamageToPlayer`:
  let gPrev0 := addPermanent (addPermanent g0 crBear p0 p0) crBear p1 p1
  let p0BearId := (gPrev0.permanentsOf p0).find? (·.name == crBear.name) |>.get!.id
  let p1BearId := (gPrev0.permanentsOf p1).find? (·.name == crBear.name) |>.get!.id
  -- (a) Timed `.untilEndOfTurn` prevent all damage from `p1Bear`: prevents this turn, expires at end of turn!
  let timedPrevEff : Effect := {
    body := .installEffect (.applyReplacement .untilEndOfTurn
      (.preventDamage (.matching { zones := .battlefield, pred := .sameAs (.target 0) }) none))
  }
  let gPrevTimed := gPrev0.applyEffect p0 timedPrevEff #[.permanent p1BearId]
  let gPrevBlocked := gPrevTimed.dealDamageToPlayer p0 3 (source := some (gPrevTimed.object! p1BearId))
    (cause := some testCause)
  let gPrevAfterEot := gPrevTimed.expireMatching (·.duration.endsAtCleanup)
  let gPrevDeals := gPrevAfterEot.dealDamageToPlayer p0 3 (source := some (gPrevAfterEot.object! p1BearId))
    (cause := some testCause)
  -- (b) Finite 3-damage shield on `p0Bear`: first 2 prevented (1 left), next 2 prevents 1 & marks 1 (0 left), next 1 marks 1!
  let finitePermEff : Effect := {
    body := .installEffect (.applyReplacement .untilEndOfTurn (.preventDamage .self (some (.const 3))))
  }
  let gFinP0 := gPrev0.applyUnifiedAbility p0 finitePermEff #[] (some p0BearId)
  let gFinP1 := gFinP0.dealDamageFrom "Shock" (gFinP0.object! p0BearId) 2 (cause := some testCause)
  let gFinP2 := gFinP1.dealDamageFrom "Shock" (gFinP1.object! p0BearId) 2 (cause := some testCause)
  let gFinP3 := gFinP2.dealDamageFrom "Ping" (gFinP2.object! p0BearId) 1 (cause := some testCause)
  let gFinPEot := gFinP1.expireMatching (·.duration.endsAtCleanup)
  let gFinPAfterEot := gFinPEot.dealDamageFrom "Ping" (gFinPEot.object! p0BearId) 1 (cause := some testCause)
  -- (c) Finite 3-damage shield on player `p0`: prevents 2, then prevents 1 of next 2 (takes 1), then exhausted!
  let finitePlayerEff : Effect := {
    body := .installEffect (.applyReplacement .untilEndOfTurn (.preventDamageToPlayer .you (some (.const 3))))
  }
  let gFinPl0 := gPrev0.applyEffect p0 finitePlayerEff #[]
  let gFinPl1 := gFinPl0.dealDamageToPlayer p0 2 (cause := some testCause)
  let gFinPl2 := gFinPl1.dealDamageToPlayer p0 2 (cause := some testCause)
  let gFinPl3 := gFinPl2.dealDamageToPlayer p0 2 (cause := some testCause)
  -- (d) CR 616.1 choice between two finite permanent shields (`.untilEndOfTurn` vs `.indefinite`):
  let finitePerm2Eot : Effect := {
    body := .installEffect (.applyReplacement .untilEndOfTurn (.preventDamage .self (some (.const 2))))
  }
  let finitePerm2Perm : Effect := {
    body := .installEffect (.applyReplacement .indefinite (.preventDamage .self (some (.const 2))))
  }
  let gTwoSh0 := gPrev0.applyUnifiedAbility p0 finitePerm2Eot #[] (some p0BearId)
  let eotShieldEid := gTwoSh0.activeEffects.back!.1
  let gTwoSh1 := gTwoSh0.applyUnifiedAbility p0 finitePerm2Perm #[] (some p0BearId)
  let permShieldEid := gTwoSh1.activeEffects.back!.1
  let gTwoShPrompt := gTwoSh1.dealDamageFrom "Shock" (gTwoSh1.object! p0BearId) 2 (cause := some testCause)
  let (twoShPromptOk, idEotSh?, idPermSh?) :=
    match gTwoShPrompt.pending with
    | .chooseReplacement chooser choices =>
      let eotId? := choices.find? (fun (c : ReplacementId) => c.effectId == some eotShieldEid)
      let permId? := choices.find? (fun (c : ReplacementId) => c.effectId == some permShieldEid)
      (chooser == p0 && choices.size == 2 && eotId?.isSome && permId?.isSome, eotId?, permId?)
    | _ => (false, none, none)
  let gPickEot1 :=
    match idEotSh? with
    | some cid => mustApply gTwoShPrompt p0 (.chooseReplacement cid)
    | none => gTwoShPrompt
  let gPickEot2 := (gPickEot1.expireMatching (·.duration.endsAtCleanup)).dealDamageFrom
    "Shock" (gPickEot1.object! p0BearId) 2 (cause := some testCause)
  let gPickPerm1 :=
    match idPermSh? with
    | some cid => mustApply gTwoShPrompt p0 (.chooseReplacement cid)
    | none => gTwoShPrompt
  let gPickPerm2 := (gPickPerm1.expireMatching (·.duration.endsAtCleanup)).dealDamageFrom
    "Shock" (gPickPerm1.object! p0BearId) 2 (cause := some testCause)
  -- (e) CR 616.1 choice between finite player shield (`.indefinite`) and prevent-all player effect (`.untilEndOfTurn`):
  let finitePl2Perm : Effect := {
    body := .installEffect (.applyReplacement .indefinite (.preventDamageToPlayer .you (some (.const 2))))
  }
  let preventAllPlEot : Effect := {
    body := .installEffect (.applyReplacement .untilEndOfTurn (.preventDamageToPlayer .you none))
  }
  let gMixPl0 := gPrev0.applyEffect p0 finitePl2Perm #[]
  let finPlEid := gMixPl0.activeEffects.back!.1
  let gMixPl1 := gMixPl0.applyEffect p0 preventAllPlEot #[]
  let gMixPlPrompt := gMixPl1.dealDamageToPlayer p0 2 (cause := some testCause)
  let (mixPlPromptOk, idFinPl?, idAllPl?) :=
    match gMixPlPrompt.pending with
    | .chooseReplacement chooser choices =>
      let finId? := choices.find? (fun (c : ReplacementId) => c.effectId == some finPlEid)
      let allId? := choices.find? (fun (c : ReplacementId) => c.kind == .preventAllDamageToPlayer && c.effectId.isNone)
      (chooser == p0 && choices.size == 2 && finId?.isSome && allId?.isSome, finId?, allId?)
    | _ => (false, none, none)
  let gMixPickAll :=
    match idAllPl? with
    | some cid => mustApply gMixPlPrompt p0 (.chooseReplacement cid)
    | none => gMixPlPrompt
  let gMixPickAllAfter := (gMixPickAll.expireMatching (·.duration.endsAtCleanup)).dealDamageToPlayer
    p0 2 (cause := some testCause)
  let gMixPickFin :=
    match idFinPl? with
    | some cid => mustApply gMixPlPrompt p0 (.chooseReplacement cid)
    | none => gMixPlPrompt
  let gMixPickFinAfter := (gMixPickFin.expireMatching (·.duration.endsAtCleanup)).dealDamageToPlayer
    p0 2 (cause := some testCause)
  -- (f) CR 616.1 choice between finite permanent shield (2) and `multiplyDamage` (x2) on 3 damage:
  let gMulSh0 := gPrev0.applyUnifiedAbility p0 finitePerm2Eot #[] (some p0BearId)
  let mulFinEid := gMulSh0.activeEffects.back!.1
  let idMulDmg : ReplacementId := { kind := .multiplyDamage, object := some p1BearId }
  let gMulSh1 := gMulSh0.createEffect (.replacement {
    id := idMulDmg
    source := some p1BearId
    controller := some p1
    affectedPlayer := p0
    kind := .multiplyDamage none 2
  }) (cause := some testCause)
  let gMulPrompt := gMulSh1.dealDamageFrom "Bolt" (gMulSh1.object! p0BearId) 3 (cause := some testCause)
  let (mulPromptOk, idMulFin?) :=
    match gMulPrompt.pending with
    | .chooseReplacement chooser choices =>
      let finId? := choices.find? (fun (c : ReplacementId) => c.effectId == some mulFinEid)
      (chooser == p0 && choices.size == 2 && finId?.isSome && choices.contains idMulDmg, finId?)
    | _ => (false, none)
  let gMulPickFin :=
    match idMulFin? with
    | some cid => mustApply gMulPrompt p0 (.chooseReplacement cid)
    | none => gMulPrompt
  let gMulPickMul := mustApply gMulPrompt p0 (.chooseReplacement idMulDmg)
  let prevOk :=
    (gPrevBlocked.player p0).life == (gPrev0.player p0).life &&
    (gPrevDeals.player p0).life == (gPrev0.player p0).life - 3 &&
    (gFinP1.object! p0BearId).status.damage == 0 &&
    (gFinP2.object! p0BearId).status.damage == 1 &&
    (gFinP3.object! p0BearId).status.damage == 2 &&
    (gFinPAfterEot.object! p0BearId).status.damage == 1 &&
    (gFinPl1.player p0).life == (gPrev0.player p0).life &&
    (gFinPl2.player p0).life == (gPrev0.player p0).life - 1 &&
    (gFinPl3.player p0).life == (gPrev0.player p0).life - 3 &&
    twoShPromptOk &&
    (gPickEot1.object! p0BearId).status.damage == 0 &&
    (gPickEot2.object! p0BearId).status.damage == 0 &&
    (gPickPerm1.object! p0BearId).status.damage == 0 &&
    (gPickPerm2.object! p0BearId).status.damage == 2 &&
    mixPlPromptOk &&
    (gMixPickAllAfter.player p0).life == (gPrev0.player p0).life &&
    (gMixPickFinAfter.player p0).life == (gPrev0.player p0).life - 2 &&
    mulPromptOk &&
    (gMulPickFin.object! p0BearId).status.damage == 2 &&
    (gMulPickMul.object! p0BearId).status.damage == 4

  mustHold "p18_reconPartition" rpOk &&
  mustHold "p18_qAndPriority" qAndPriorityOk &&
  mustHold "p18_keepUntilEot" keepUntilEotOk &&
  mustHold "p18_nonBoast" nonBoastOk &&
  mustHold "p18_powerUpScope" powerUpScopeOk &&
  mustHold "p18_triggeredManaIf" triggeredManaIfOk &&
  mustHold "p18_preventDamage" prevOk &&
  mustHold "p18.block2.replay" (replayOk #[
    gRpRes, gRpMixChosen, gQCopyEntered, gKmStep, gKmEot,
    gNbPaid, gTmTapNo, gTmTapYes, gPrevBlocked, gPrevDeals,
    gFinP3, gFinPAfterEot, gFinPl3, gPickEot2, gPickPerm2,
    gMixPickAllAfter, gMixPickFinAfter, gMulPickFin, gMulPickMul
  ])

end Phase18Regressions

/-! ### Phase 19: Live-Catalog Silent Parser Drops, Trigger `eventAmount`, & CR 608.2c Regressions -/
section Phase19Regressions

#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let p2 : PlayerId := ⟨2⟩
  let g0 := (emptyHand (emptyHand miniAfterDraw p0) p1).beginStep .precombatMain
  let g0 := g0.change (.priority p0)
  let bear : CardDef := creature "P19 Bear" ManaCost.empty #[.bear] 2 2
  let boltDef : CardDef := {
    name := "P19 Bolt", manaCost := ManaCost.ofColor .red, types := #[.instant]
    spellAbility := some { effect := { targets := .anyTarget, body := Instruction.dealDamageFixed (.targetSlot 0) 1 } }
  }
  let plainsDef : CardDef := { name := "P19 Plains", types := #[.land], subtypes := #[.plains] }

  -- 1. Live `Catalog.cloakAndDaggerEntwined`:
  --    (a) Cross-slot targeting legality (opponent slot 0 + up-to-1 creature they control slot 1)
  --    (b) Exiling nonland hand card & returning to hand when Cloak and Dagger leaves (Ruling 586)
  --    (c) Exiling chosen creature & returning to battlefield when Cloak and Dagger leaves (Ruling 586) + decline
  --    (d) Ruling 485: Cloak and Dagger leaves before resolution -> still reveals hand, exiles nothing
  --    (e) Ruling 556: chosen creature changes control -> illegal slot 1, hand reveal + hand exile still work
  --    (f) Ruling 577: opponent gains hexproof -> illegal slot 0 (no reveal, no hand exile), creature exile still works
  let g3 := g0.change (.addPlayer { id := p2, name := "P19 Third" })
  let gCd0 :=
    addPermanent (addPermanent (addPermanent (addPermanent g3 Catalog.cloakAndDaggerEntwined p0 p0)
      bear p1 p1) (creature "P19 P2Bear" ManaCost.empty #[.bear] 2 2) p2 p2)
      (creature "P19 P0Bear" ManaCost.empty #[.bear] 2 2) p0 p0
  let gCd0 := insertObject (insertObject gCd0 boltDef p1 (.hand p1)) plainsDef p1 (.hand p1)
  let cdId := (gCd0.permanentsOf p0).find? (·.name == Catalog.cloakAndDaggerEntwined.name) |>.get!.id
  let p1BearId := (gCd0.permanentsOf p1).find? (·.name == "P19 Bear") |>.get!.id
  let p2BearId := (gCd0.permanentsOf p2).find? (·.name == "P19 P2Bear") |>.get!.id
  let p0BearId := (gCd0.permanentsOf p0).find? (·.name == "P19 P0Bear") |>.get!.id
  let p1BoltId := (gCd0.player p1).hand.find? (fun id => (gCd0.findObject? id).any (·.name == "P19 Bolt")) |>.get!
  let p1PlainsId := (gCd0.player p1).hand.find? (fun id => (gCd0.findObject? id).any (·.name == "P19 Plains")) |>.get!
  let cdAb := Catalog.cloakAndDaggerEntwined.triggeredAbilities[0]!
  let cdSpec := cdAb.effect.targets
  let slot1ForP1 := gCd0.legalTargetsForSlot p0 cdSpec.slots[1]! (some cdId) none #[#[.player p1]]
  let cdTargetLegalityOk :=
    slot1ForP1.contains (.permanent p1BearId) &&
    !slot1ForP1.contains (.permanent p2BearId) &&
    !slot1ForP1.contains (.permanent p0BearId)
  -- (b)/(c) Normal resolution: hand revealed, single `.chooseObjects` offers nonland hand card + chosen creature (not land)
  let gCdPrompt := gCd0.applyTriggeredAbility p0 cdAb (some cdId) #[.player p1, .permanent p1BearId]
  let cdCands :=
    match gCdPrompt.pending with
    | .resolutionChoice q (.chooseObjects spec) => if q == p0 then spec.candidates else #[]
    | _ => #[]
  let gCdExHand := mustApply gCdPrompt p0 (.choosePermanents #[p1BoltId])
  let gCdRetHand := (gCdExHand.move cdId (.graveyard p0) none (cause := some testCause)).1
  let gCdExCrea := mustApply gCdPrompt p0 (.choosePermanents #[p1BearId])
  let gCdRetCrea := (gCdExCrea.move cdId (.graveyard p0) none (cause := some testCause)).1
  let gCdDecline := mustApply gCdPrompt p0 .decline
  -- (d) Ruling 485: Cloak and Dagger leaves before resolution -> still reveals hand, no prompt, nothing exiled
  let gCdLeft0 := (gCd0.move cdId (.graveyard p0) none (cause := some testCause)).1
  let gCdLeftRes := gCdLeft0.applyTriggeredAbility p0 cdAb (some cdId) #[.player p1, .permanent p1BearId]
  -- (e) Ruling 556: chosen creature changes control to p2 before resolution -> only nonland hand card offered
  let gCdCtrl0 := gCd0.createEffect (.layered (.objects #[p1BearId]) (.control p2) .indefinite) (cause := some testCause)
  let gCdCtrlPrompt := gCdCtrl0.applyTriggeredAbility p0 cdAb (some cdId) #[.player p1, .permanent p1BearId]
  let cdCtrlCands :=
    match gCdCtrlPrompt.pending with
    | .resolutionChoice q (.chooseObjects spec) => if q == p0 then spec.candidates else #[]
    | _ => #[]
  let gCdCtrlDone := mustApply gCdCtrlPrompt p0 (.choosePermanents #[p1BoltId])
  -- (f) Ruling 577: opponent gains hexproof before resolution -> no reveal, only chosen creature offered
  let gCdHex0 := gCd0.createEffect (.playerRule p1 (.hexproof none) .untilEndOfTurn) (cause := some testCause)
  let gCdHexPreRev := gCdHex0.events.size
  let gCdHexPrompt := gCdHex0.applyTriggeredAbility p0 cdAb (some cdId) #[.player p1, .permanent p1BearId]
  let cdHexCands :=
    match gCdHexPrompt.pending with
    | .resolutionChoice q (.chooseObjects spec) => if q == p0 then spec.candidates else #[]
    | _ => #[]
  let cdHexRevealed := (gCdHexPrompt.events.extract gCdHexPreRev gCdHexPrompt.events.size).any fun e =>
    match e.change with | .rules (.player (.revealed _ _)) => true | _ => false
  let gCdHexDone := mustApply gCdHexPrompt p0 (.choosePermanents #[p1BearId])
  let cloakAndDaggerOk :=
    cdTargetLegalityOk &&
    cdCands.contains p1BoltId && cdCands.contains p1BearId && !cdCands.contains p1PlainsId &&
    gCdExHand.pending == .none &&
    (gCdExHand.followMovedToZone? p1BoltId (· == .exile)).isSome &&
    (gCdRetHand.player p1).hand.any (fun id => (gCdRetHand.findObject? id).any (·.name == "P19 Bolt")) &&
    gCdExCrea.pending == .none &&
    (gCdExCrea.followMovedToZone? p1BearId (· == .exile)).isSome &&
    (gCdRetCrea.permanentsOf p1).any (·.name == "P19 Bear") &&
    gCdDecline.pending == .none &&
    (gCdDecline.player p1).hand.contains p1BoltId &&
    (gCdDecline.findObject? p1BearId).any (·.isOnBattlefield) &&
    gCdLeftRes.pending == .none &&
    (gCdLeftRes.player p1).hand.contains p1BoltId &&
    (gCdLeftRes.findObject? p1BearId).any (·.isOnBattlefield) &&
    (gCdLeftRes.log.any (·.contains "reveals their hand")) &&
    cdCtrlCands == #[p1BoltId] &&
    (gCdCtrlDone.followMovedToZone? p1BoltId (· == .exile)).isSome &&
    !cdHexRevealed &&
    cdHexCands == #[p1BearId] &&
    (gCdHexDone.followMovedToZone? p1BearId (· == .exile)).isSome

  -- 2. Live `Catalog.namorTheSubMariner`:
  --    2-blue noncreature spell -> 2 Merfolk tokens; red noncreature spell -> no trigger;
  --    blue creature spell -> no trigger; countering the blue spell still resolves Namor's trigger (Ruling 612).
  let blue2Spell : CardDef := {
    name := "P19 Blue2", manaCost := { symbols := #[.colored .blue, .colored .blue] }, types := #[.instant]
    spellAbility := some { effect := Effect.gainLife 1 }
  }
  let blueCrea : CardDef := creature "P19 BlueCrea" { symbols := #[.colored .blue, .colored .blue] } #[.merfolk] 2 2
  let redSpell : CardDef := {
    name := "P19 Red1", manaCost := ManaCost.ofColor .red, types := #[.instant]
    spellAbility := some { effect := Effect.gainLife 1 }
  }
  let gNamBase := addPermanent g0 Catalog.namorTheSubMariner p0 p0
  let gNamBlue0 :=
    (insertObject gNamBase blue2Spell p0 (.hand p0)).record
      (GameEvent.manaAdded g0.turnNumber p0 #[{ mana := .colored .blue }, { mana := .colored .blue }])
  let gNamBlueCast := mustApply (mustApply gNamBlue0 p0 (.cast (gNamBlue0.player p0).hand.back!)) p0 .pay
  -- Stack has [blue2Spell, Namor trigger]. Resolve Namor trigger first (normal):
  let gNamBlueRes := mustApply (mustApply gNamBlueCast p0 .pass) p1 .pass
  let namBlueToks := (gNamBlueRes.permanentsOf p0).filter (fun o => o.printed.isToken && o.name == "Merfolk")
  -- Ruling 612: counter blue2Spell while Namor trigger is still on stack -> Namor trigger STILL creates 2 Merfolk!
  let blueSpellStackId := gNamBlueCast.stack[0]!.objectId
  let gNamCountered := gNamBlueCast.counterStackSpell blueSpellStackId
  let gNamCounteredRes := mustApply (mustApply gNamCountered p0 .pass) p1 .pass
  let namCounteredToks := (gNamCounteredRes.permanentsOf p0).filter (fun o => o.printed.isToken && o.name == "Merfolk")
  -- Non-blue noncreature spell -> does NOT trigger Namor!
  let gNamRed0 :=
    (insertObject gNamBase redSpell p0 (.hand p0)).record
      (GameEvent.manaAdded g0.turnNumber p0 #[{ mana := .colored .red }])
  let gNamRedCast := mustApply (mustApply gNamRed0 p0 (.cast (gNamRed0.player p0).hand.back!)) p0 .pay
  -- Blue creature spell -> does NOT trigger Namor!
  let gNamCrea0 :=
    (insertObject gNamBase blueCrea p0 (.hand p0)).record
      (GameEvent.manaAdded g0.turnNumber p0 #[{ mana := .colored .blue }, { mana := .colored .blue }])
  let gNamCreaCast := mustApply (mustApply gNamCrea0 p0 (.cast (gNamCrea0.player p0).hand.back!)) p0 .pay
  let namorOk :=
    gNamBlueCast.stack.size == 2 &&
    namBlueToks.size == 2 &&
    namCounteredToks.size == 2 &&
    gNamRedCast.stack.size == 1 &&
    gNamCreaCast.stack.size == 1

  -- 3. Live `Catalog.occultEpiphany`:
  --    (a) X = 3: draws enchantment/sorcery/instant, discards 2 creatures + 1 land -> creates 2 Spirits (not 3, not 5!).
  --    (b) Ruling 992: X = 2 discarding artifact creature + legendary instant -> creates 3 Spirits (artifact, creature, instant).
  let enchDef : CardDef := { name := "P19 Ench", types := #[.enchantment] }
  let sorcDef : CardDef := { name := "P19 Sorc", types := #[.sorcery] }
  let instDef : CardDef := { name := "P19 Inst", types := #[.instant] }
  let artCreaDef : CardDef := {
    name := "P19 ArtCrea", types := #[.artifact, .creature], subtypes := #[.construct]
    power := some (.fixed 1), toughness := some (.fixed 1)
  }
  let legInstDef : CardDef := {
    name := "P19 LegInst", supertypes := #[.legendary], types := #[.instant]
  }
  let gOcc0 := emptyLibrary g0 p0
  let gOcc0 := insertObject (insertObject (insertObject gOcc0 enchDef p0 (.library p0)) sorcDef p0 (.library p0)) instDef p0 (.library p0)
  let gOcc0 := insertObject (insertObject (insertObject gOcc0 bear p0 (.hand p0)) bear p0 (.hand p0)) plainsDef p0 (.hand p0)
  let gOcc0 := insertObject gOcc0 Catalog.occultEpiphany p0 (.hand p0)
  let occId := (gOcc0.player p0).hand.back!
  let gOcc0 := gOcc0.record (GameEvent.manaAdded g0.turnNumber p0 #[
    { mana := .colored .blue }, { mana := .colorless }, { mana := .colorless }, { mana := .colorless }])
  let gOccCast := mustApply (mustApply (mustApply gOcc0 p0 (.cast occId)) p0 (.chooseX 3)) p0 .pay
  let gOccDisc0 := mustApply (mustApply gOccCast p0 .pass) p1 .pass
  -- Discard the 2 Bears + 1 Plains (2 distinct card types: creature, land) while keeping the 3 drawn spells!
  let occDiscIds := (gOccDisc0.player p0).hand.filter fun id =>
    (gOccDisc0.findObject? id).any (fun o => o.name == "P19 Bear" || o.name == "P19 Plains")
  let gOccDone := Id.run do
    let mut g := gOccDisc0
    for cid in occDiscIds do
      if g.pending != .none then
        g := mustApply g p0 (.discard cid)
    return g
  let occSpirits := (gOccDone.permanentsOf p0).filter (fun o => o.printed.isToken && o.name == "Spirit")
  -- (b) Ruling 992: artifact creature + legendary instant -> 3 distinct card types (artifact, creature, instant)
  let gOcc2_0 := emptyLibrary g0 p0
  let gOcc2_0 := insertObject (insertObject gOcc2_0 plainsDef p0 (.library p0)) plainsDef p0 (.library p0)
  let gOcc2_0 := insertObject (insertObject gOcc2_0 artCreaDef p0 (.hand p0)) legInstDef p0 (.hand p0)
  let gOcc2_0 := insertObject gOcc2_0 Catalog.occultEpiphany p0 (.hand p0)
  let occ2Id := (gOcc2_0.player p0).hand.back!
  let gOcc2_0 := gOcc2_0.record (GameEvent.manaAdded g0.turnNumber p0 #[
    { mana := .colored .blue }, { mana := .colorless }, { mana := .colorless }])
  let gOcc2Cast := mustApply (mustApply (mustApply gOcc2_0 p0 (.cast occ2Id)) p0 (.chooseX 2)) p0 .pay
  let gOcc2Disc0 := mustApply (mustApply gOcc2Cast p0 .pass) p1 .pass
  let occ2DiscIds := (gOcc2Disc0.player p0).hand.filter fun id =>
    (gOcc2Disc0.findObject? id).any (fun o => o.name == "P19 ArtCrea" || o.name == "P19 LegInst")
  let gOcc2Done := Id.run do
    let mut g := gOcc2Disc0
    for cid in occ2DiscIds do
      if g.pending != .none then
        g := mustApply g p0 (.discard cid)
    return g
  let occ2Spirits := (gOcc2Done.permanentsOf p0).filter (fun o => o.printed.isToken && o.name == "Spirit")
  let occultEpiphanyOk :=
    occDiscIds.size == 3 &&
    gOccDone.pending == .none &&
    occSpirits.size == 2 &&
    occ2DiscIds.size == 2 &&
    gOcc2Done.pending == .none &&
    occ2Spirits.size == 3

  -- 4. Live `Catalog.ironFistLivingWeapon` & `Catalog.redHulk`: `"any other target"` rejects self-target.
  let gIf0 := addPermanent (addPermanent g0 Catalog.ironFistLivingWeapon p0 p0) bear p1 p1
  let ifId := (gIf0.permanentsOf p0).find? (·.name == Catalog.ironFistLivingWeapon.name) |>.get!.id
  let ifOppBearId := (gIf0.permanentsOf p1).find? (·.name == "P19 Bear") |>.get!.id
  let pumpSpell : CardDef := {
    name := "P19 Pump", manaCost := ManaCost.ofColor .red, types := #[.instant]
    spellAbility := some { effect := { targets := .creature, body := Instruction.pump (.target 0) (.const 1) (.const 1) } }
  }
  let gIf1 :=
    (insertObject gIf0 pumpSpell p0 (.hand p0)).record
      (GameEvent.manaAdded g0.turnNumber p0 #[{ mana := .colored .red }])
  let gIfCast := mustApply (mustApply (mustApply gIf1 p0 (.cast (gIf1.player p0).hand.back!)) p0 (.target (.permanent ifId))) p0 .pay
  -- Resolve Iron Fist's cast trigger (grants tap ability until EOT)
  let gIfGranted := mustApply (mustApply gIfCast p0 .pass) p1 .pass
  let ifGrantedAb? := (gIfGranted.activatedAbilitiesOf (gIfGranted.object! ifId))[0]?
  let ifLegalTargets :=
    match ifGrantedAb? with
    | some ab => gIfGranted.legalTargets p0 ab.effect (some ifId)
    | none => #[]
  -- Red Hulk: Enrage puts +1/+1 counter and queues reflexive trigger rejecting Red Hulk itself!
  let gRh0 := addPermanent (addPermanent g0 Catalog.redHulk p0 p0) bear p1 p1
  let rhId := (gRh0.permanentsOf p0).find? (·.name == Catalog.redHulk.name) |>.get!.id
  let rhOppBearId := (gRh0.permanentsOf p1).find? (·.name == "P19 Bear") |>.get!.id
  let gRhDmg := gRh0.withBatch (some testCause) fun g =>
    g.dealDamageFrom "Ping" (g.object! rhId) 1 (cause := some testCause)
  let gRhTrig := gRhDmg.receivePriority p0
  let gRhRefl := mustApply (mustApply gRhTrig p0 .pass) p1 .pass
  let rhReflEntry? := gRhRefl.stack.back?
  let rhLegalTargets :=
    match rhReflEntry?.bind (fun se => gRhRefl.findObject? se.objectId) with
    | some obj => gRhRefl.legalProposedTargets p0 obj
    | none => #[]
  let gRhDone := mustApply (mustApply (mustApply gRhRefl p0 (.target (.player p1))) p0 .pass) p1 .pass
  let selfTargetRejectOk :=
    ifGrantedAb?.isSome &&
    !ifLegalTargets.contains (.permanent ifId) &&
    ifLegalTargets.contains (.permanent ifOppBearId) &&
    ifLegalTargets.contains (.player p1) &&
    !rhLegalTargets.contains (.permanent rhId) &&
    rhLegalTargets.contains (.permanent rhOppBearId) &&
    rhLegalTargets.contains (.player p1) &&
    (gRhDone.player p1).life == (gRh0.player p1).life - 1

  -- 5. Live `Catalog.saltVampire`:
  --    Empty / lands-only opponent hand -> accepting does NOT make opponent draw;
  --    opponent with nonland card -> exiles nonland card AND opponent draws 1.
  let svAb := Catalog.saltVampire.triggeredAbilities[0]!
  let gSvLand0 := insertObject (addPermanent g0 Catalog.saltVampire p0 p0) plainsDef p1 (.hand p1)
  let svId1 := (gSvLand0.permanentsOf p0).find? (·.name == Catalog.saltVampire.name) |>.get!.id
  let gSvLand1 := gSvLand0.applyTriggeredAbility p0 svAb (some svId1) #[.player p1]
  let gSvLandDone :=
    match gSvLand1.pending with
    | .resolutionChoice q (.chooseBool ..) => mustApply gSvLand1 q .accept
    | _ => gSvLand1
  let gSvNonland0 := insertObject gSvLand0 boltDef p1 (.hand p1)
  let svBoltId := (gSvNonland0.player p1).hand.find? (fun id => (gSvNonland0.findObject? id).any (·.name == "P19 Bolt")) |>.get!
  let gSvNl1 := gSvNonland0.applyTriggeredAbility p0 svAb (some svId1) #[.player p1]
  let gSvNl2 :=
    match gSvNl1.pending with
    | .resolutionChoice q (.chooseBool ..) => mustApply gSvNl1 q .accept
    | _ => gSvNl1
  let gSvNlDone :=
    match gSvNl2.pending with
    | .resolutionChoice q (.chooseObjects ..) => mustApply gSvNl2 q (.choosePermanents #[svBoltId])
    | _ => gSvNl2
  let saltVampireOk :=
    gSvLandDone.pending == .none &&
    (gSvLandDone.player p1).hand.size == 1 &&
    gSvNlDone.pending == .none &&
    (gSvNlDone.followMovedToZone? svBoltId (· == .exile)).isSome &&
    (gSvNlDone.player p1).hand.size == 2

  -- 6. Live Plan enchantment (`Catalog.doomReignsSupreme`) CR 608.2c order:
  --    life loss and life gain RulesEvents precede the `.put .plan` counter RulesEvent.
  let gPlan0 := addPermanent g0 Catalog.doomReignsSupreme p0 p0
  let planId := (gPlan0.permanentsOf p0).find? (·.name == Catalog.doomReignsSupreme.name) |>.get!.id
  let planAb := Catalog.doomReignsSupreme.triggeredAbilities[0]!
  let prePlanEvs := gPlan0.events.size
  let gPlanRes := gPlan0.applyTriggeredAbility p0 planAb (some planId) #[]
  let planSlice := gPlanRes.events.extract prePlanEvs gPlanRes.events.size
  let loseIdx? := planSlice.findIdx? fun e => match e.change with | .rules (.life (.lost ..)) => true | _ => false
  let gainIdx? := planSlice.findIdx? fun e => match e.change with | .rules (.life (.gained ..)) => true | _ => false
  let planCtrIdx? := planSlice.findIdx? fun e => match e.change with | .rules (.permanent (.counters _ .plan (.put 1) _)) => true | _ => false
  let planOrderOk :=
    match loseIdx?, gainIdx?, planCtrIdx? with
    | some li, some gi, some pi =>
      li < pi && gi < pi &&
      (gPlanRes.object! planId).status.counterCount .plan == 1 &&
      (gPlanRes.player p1).life == (gPlan0.player p1).life - 1 &&
      (gPlanRes.player p0).life == (gPlan0.player p0).life + 1
    | _, _, _ => false

  mustHold "p19_cloakAndDagger" cloakAndDaggerOk &&
  mustHold "p19_namor" namorOk &&
  mustHold "p19_occultEpiphany" occultEpiphanyOk &&
  mustHold "p19_selfTargetReject" selfTargetRejectOk &&
  mustHold "p19_saltVampire" saltVampireOk &&
  mustHold "p19_planOrder" planOrderOk &&
  mustHold "p19.replay" (replayOk #[
    gCdRetHand, gCdRetCrea, gCdDecline, gCdLeftRes, gCdCtrlDone, gCdHexDone,
    gNamBlueRes, gNamCounteredRes, gOccDone, gOcc2Done,
    gIfGranted, gRhDone, gSvLandDone, gSvNlDone, gPlanRes
  ])

end Phase19Regressions

/-! ### Phase 20: Static-Rule `.continuous` Scope Loss, Multiplayer `cantBeBlockedByPlayer`, Indefinite-Clone ETB, `.entersTappedAndAttacking`, & Multi-Slot Target Bucketing Regressions -/
section Phase20Regressions

-- Block 1: Koloth, Aura untap self-locking, multiplayer The Black Gate, and indefinite clone ETBs
#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let p2 : PlayerId := ⟨2⟩
  let g0 := (emptyHand (emptyHand miniAfterDraw p0) p1).beginStep .precombatMain
  let g0 := g0.change (.priority p0)
  let g3 := g0.change (.addPlayer { id := p2, name := "P20 Third" })
  let tribbleSub : CardSubtype := CardSubtype.ofOracleD "Tribble"
  let spySub : CardSubtype := CardSubtype.ofOracleD "Spy"
  let trillSub : CardSubtype := CardSubtype.ofOracleD "Trill"
  let bear22 : CardDef := creature "P20 Bear" ManaCost.empty #[.bear] 2 2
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

  -- 4. Live indefinite clone ETB cards:
  --    (a) `Catalog.dominionSaboteur`: copies legendary permanent with counters -> non-legendary, keeps counters.
  let leg44Def : CardDef := {
    creature "P20 Legend" ManaCost.empty #[.warrior] 4 4 with supertypes := #[.legendary]
  }
  let gSab0 :=
    insertObject (addPermanent g0 leg44Def p0 p0) Catalog.dominionSaboteur p0 (.hand p0)
  let legId := (gSab0.permanentsOf p0).find? (·.name == "P20 Legend") |>.get!.id
  let sabHandId := (gSab0.player p0).hand.back!
  let gSab0 :=
    (gSab0.putCountersCore legId .plusOnePlusOne 2 (cause := some testCause)).putCountersCore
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

  mustHold "p20_koloth" kolothOk &&
  mustHold "p20_auraUntap" auraUntapOk &&
  mustHold "p20_blackGateMulti" blackGateMultiOk &&
  mustHold "p20_dominionSaboteur" dominionSaboteurOk &&
  mustHold "p20_colossalClone" colossalCloneOk &&
  mustHold "p20_voq" voqOk &&
  mustHold "p20_ezri" ezriOk &&
  mustHold "p20.block1.replay" (replayOk #[
    gKolAtkP2, gTryUntapBearA, gTryUntapFrozen, gUntapStep,
    gBgAtkP1, gBgAtkP2, gSabDone, gCcm3Lands, gVoqDone, gEzDone
  ])

-- Block 2: Kira Nerys ETB attacking, Common Goal, Thorin Mountain-king, Quarrel `sequenceAllTargetsIllegal` & cross-slot `legalTargetsForSpec`
#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let p2 : PlayerId := ⟨2⟩
  let g0 := (emptyHand (emptyHand miniAfterDraw p0) p1).beginStep .precombatMain
  let g0 := g0.change (.priority p0)
  let g3 := g0.change (.addPlayer { id := p2, name := "P20 Third" })
  let bear22 : CardDef := creature "P20 Bear" ManaCost.empty #[.bear] 2 2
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

  mustHold "p20_kiraNerys" kiraOk &&
  mustHold "p20_commonGoal" commonGoalOk &&
  mustHold "p20_thorin" thorinOk &&
  mustHold "p20_quarrelAndDep" quarrelAndDepOk &&
  mustHold "p20.block2.replay" (replayOk #[
    gKira2Tok, gKira2Move, gKira3TokDone, gKira3MoveDone,
    gCgOneDone, gCgTwoDone, gThOneDone, gThZeroDone, gQSwap
  ])

end Phase20Regressions

/-! ### Phase 21: Live-Catalog Silent Parser Drops, `Effect.beneficialHint` Inversion & `CombatQueries` Delegation -/
section Phase21Regressions

-- Block 1: Live Hawkeye, Night Nurse, Commander Spock, Rules of Acquisition (Modes 1 & 2),
-- Jace Multiverse Architect, and Winter Tormented Loner.
#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let g0 := emptyHand miniAfterDraw p0
  let bear22 : CardDef := creature "P21 Bear" (ManaCost.ofGeneric 2) #[.bear] 2 2
  let bearB : CardDef := creature "P21 BearB" (ManaCost.ofGeneric 2) #[.bear] 2 2

  -- 1. Live `Catalog.hawkeyeMasterMarksman`:
  --    (a) Declining `{1}` queues NO reflexive trigger.
  --    (b) Paying `{1}` twice queues the CR 603.12 reflexive modal trigger with `maxModes = 2`;
  --        choosing Net (mode 0) + Explosive (mode 1) stops oppBear blocking & deals 2 to p1.
  let gHawk0 :=
    (addPermanent (addPermanent g0 Catalog.hawkeyeMasterMarksman p0 p0) bear22 p1 p1).record
      (GameEvent.manaAdded g0.turnNumber p0 #[{ mana := .colored .red }, { mana := .colored .red }])
  let hawkId := (gHawk0.permanentsOf p0).find? (·.name == Catalog.hawkeyeMasterMarksman.name) |>.get!.id
  let hawkOppBearId := (gHawk0.permanentsOf p1).find? (·.name == "P21 Bear") |>.get!.id
  let hawkAb := Catalog.hawkeyeMasterMarksman.triggeredAbilities[0]!
  let gHawkPrompt := gHawk0.applyTriggeredAbility p0 hawkAb (some hawkId)
  let gHawkDeclined := mustApply gHawkPrompt p0 .decline
  let gHawkPaid2 := mustApply gHawkPrompt p0 (.chooseMode 2)
  let gHawkModes := mustApply (mustApply gHawkPaid2 p0 (.chooseMode 0)) p0 (.chooseMode 1)
  let gHawkTgts := mustApply (mustApply gHawkModes p0 (.target (.permanent hawkOppBearId))) p0 (.target (.player p1))
  let gHawkDone := mustApply (mustApply gHawkTgts p0 .pass) p1 .pass
  let hawkeyeOk :=
    gHawkDeclined.pending == .none &&
    gHawkDeclined.stack.isEmpty &&
    (gHawkDeclined.player p0).manaPool.red == 2 &&
    (gHawkDone.player p0).manaPool.red == 0 &&
    gHawkDone.cantBlockUntilEot (gHawkDone.object! hawkOppBearId) &&
    (gHawkDone.player p1).life == (gHawk0.player p1).life - 2

  -- 2. Live `Catalog.nightNurseHealerOfHeroes`:
  --    Only permanent cards put into your graveyard from anywhere THIS turn are legal targets
  --    (card discarded/moved from hand this turn is legal; card put into graveyard on a prior turn is rejected).
  let gNnTurn1 := insertObject g0 bear22 p0 (.graveyard p0)
  let nnOldId := (gNnTurn1.player p0).graveyard.back!
  let gNnTurn2 := insertObject gNnTurn1.startNextTurnAndBegin.startNextTurnAndBegin bearB p0 (.hand p0)
  let nnHandId := (gNnTurn2.player p0).hand.back!
  let (gNnMoved, nnFreshId) := gNnTurn2.move nnHandId (.graveyard p0) none (cause := some testCause)
  let gNnEnter0 := insertObject gNnMoved Catalog.nightNurseHealerOfHeroes p0 (.hand p0)
  let nnHandCardId := (gNnEnter0.player p0).hand.back!
  let (gNnEntered, _) := gNnEnter0.move nnHandCardId .battlefield (some p0) (cause := some testCause)
  let gNnPrompt := gNnEntered.receivePriority p0
  let nnOldRejected :=
    match gNnPrompt.apply p0 (.target (.card nnOldId)) with
    | .error _ => true
    | .ok _ => false
  let gNnChosen := mustApply gNnPrompt p0 (.target (.card nnFreshId))
  let gNnDone := mustApply (mustApply gNnChosen p0 .pass) p1 .pass
  let nightNurseOk :=
    gNnPrompt.pending == .chooseTargets p0 &&
    nnOldRejected &&
    gNnDone.pending == .none &&
    (gNnDone.player p0).hand.any (fun id => (gNnDone.object! id).name == "P21 BearB") &&
    (gNnDone.player p0).graveyard.any (fun id => (gNnDone.object! id).name == "P21 Bear")

  -- 3. Live `Catalog.commanderSpock`:
  --    (a) Nonland revealed (MV 2, 0 lands controlled) stays on top -> final `ifCond` sees it on top -> draws it!
  --    (b) Land revealed and put onto battlefield tapped -> no longer on top -> does NOT draw a card!
  let spockAb := Catalog.commanderSpock.triggeredAbilities[0]!
  let gSpNon0 := insertObject (addPermanent g0 Catalog.commanderSpock p0 p0) bear22 p0 (.library p0)
  let spNonId := (gSpNon0.permanentsOf p0).find? (·.name == Catalog.commanderSpock.name) |>.get!.id
  let gSpNonDone := gSpNon0.applyTriggeredAbility p0 spockAb (some spNonId)
  let gSpLand0 := insertObject (addPermanent g0 Catalog.commanderSpock p0 p0) forest p0 (.library p0)
  let spLandId := (gSpLand0.permanentsOf p0).find? (·.name == Catalog.commanderSpock.name) |>.get!.id
  let gSpLandPrompt := gSpLand0.applyTriggeredAbility p0 spockAb (some spLandId)
  let gSpLandDone := mustApply gSpLandPrompt p0 .accept
  let spockOk :=
    gSpNonDone.pending == .none &&
    (gSpNonDone.player p0).hand.size == (gSpNon0.player p0).hand.size + 1 &&
    (gSpNonDone.player p0).hand.any (fun id => (gSpNonDone.object! id).name == "P21 Bear") &&
    gSpLandDone.pending == .none &&
    (gSpLandDone.permanentsOf p0).any (fun o => o.name == forest.name && o.status.tapped) &&
    (gSpLandDone.player p0).hand.size == (gSpLand0.player p0).hand.size

  -- 4. Live `Catalog.rulesOfAcquisition`:
  --    (a) Mode 1: p0 steals p1's nonland permanent AND p1 (the prior controller) draws 3 cards, p0 draws 0!
  --    (b) Mode 2 (both legal): p1 steals p0's nonland permanent AND p0 draws 3 cards!
  --    (c) Mode 2 (permanent leaves before resolution -> illegal): p1 gains no control AND p0 draws 0 (Ruling 1171)!
  let gRoaBase :=
    (insertObject (addPermanent (addPermanent g0 bear22 p0 p0) bearB p1 p1)
      Catalog.rulesOfAcquisition p0 (.hand p0)).record
      (GameEvent.manaAdded g0.turnNumber p0 #[
        { mana := .colored .blue }, { mana := .colored .blue },
        { mana := .colorless }, { mana := .colorless }, { mana := .colorless }])
  let roaMyBearId := (gRoaBase.permanentsOf p0).find? (·.name == "P21 Bear") |>.get!.id
  let roaOppBearId := (gRoaBase.permanentsOf p1).find? (·.name == "P21 BearB") |>.get!.id
  let roaCardId := (gRoaBase.player p0).hand.back!
  let roaP0Hand0 := (gRoaBase.player p0).hand.size - 1
  let roaP1Hand0 := (gRoaBase.player p1).hand.size
  -- Mode 1
  let gRoaM1Cast :=
    mustApply (mustApply (mustApply (mustApply gRoaBase p0 (.cast roaCardId))
      p0 (.chooseMode 0)) p0 (.target (.permanent roaOppBearId))) p0 .pay
  let gRoaM1Done := mustApply (mustApply gRoaM1Cast p0 .pass) p1 .pass
  -- Mode 2 (legal)
  let gRoaM2Cast :=
    mustApply (mustApply (mustApply (mustApply (mustApply gRoaBase p0 (.cast roaCardId))
      p0 (.chooseMode 1)) p0 (.target (.player p1))) p0 (.target (.permanent roaMyBearId))) p0 .pay
  let gRoaM2Done := mustApply (mustApply gRoaM2Cast p0 .pass) p1 .pass
  -- Mode 2 (permanent removed before resolution)
  let (gRoaM2Gone, _) := gRoaM2Cast.move roaMyBearId (.exile) none (cause := some testCause)
  let gRoaM2Fail := mustApply (mustApply gRoaM2Gone p0 .pass) p1 .pass
  let rulesOfAcqOk :=
    gRoaM1Done.controlledBy (gRoaM1Done.object! roaOppBearId) p0 &&
    (gRoaM1Done.player p1).hand.size == roaP1Hand0 + 3 &&
    (gRoaM1Done.player p0).hand.size == roaP0Hand0 &&
    gRoaM2Done.controlledBy (gRoaM2Done.object! roaMyBearId) p1 &&
    (gRoaM2Done.player p0).hand.size == roaP0Hand0 + 3 &&
    (gRoaM2Fail.player p0).hand.size == roaP0Hand0

  -- 5. Live `Catalog.jaceMultiverseArchitect`:
  --    Declining `{2}` stops p1's creatures from attacking Jaces p0 controls ONLY—NOT p0
  --    and NOT a non-Jace planeswalker p0 controls! Also verified for static & one-shot `.cantAttackPlayer ... false`.
  let nonJacePwDef : CardDef := {
    name := "P21 NonJace Walker", types := #[.planeswalker], subtypes := #[.chandra], loyalty := some 4
  }
  let gJace0 :=
    addPermanent
      (insertObject
        (insertObject g0.startNextTurnAndBegin Catalog.jaceMultiverseArchitect p0 .battlefield (some p0)
          { counters := #[(.loyalty, 4)] })
        nonJacePwDef p0 .battlefield (some p0) { counters := #[(.loyalty, 4)] })
      bear22 p1 p1
  let jaceId := (gJace0.permanentsOf p0).find? (·.name == Catalog.jaceMultiverseArchitect.name) |>.get!.id
  let otherPwId := (gJace0.permanentsOf p0).find? (·.name == "P21 NonJace Walker") |>.get!.id
  let jaceOppBearId := (gJace0.permanentsOf p1).find? (·.name == "P21 Bear") |>.get!.id
  let gJacePrompt := gJace0.applyTriggeredAbility p0 Catalog.jaceMultiverseArchitect.triggeredAbilities[0]! (some jaceId)
  let gJaceDecl := mustApply gJacePrompt p1 .decline
  let staticJaceGuardDef : CardDef := {
    name := "P21 Jace Ward", types := #[.enchantment]
    staticAbilities := #[
      .ruleModifying none (.combat (.cantAttackPlayer .anyObject .you
        (some (.all #[.hasSubtype (.literal .jace), .controlledBy .you])) false))
    ]
  }
  let gStaticJace := addPermanent gJace0 staticJaceGuardDef p0 p0
  let chandraOnlyEff : Effect := {
    body := .installEffect (.applyRule .untilEndOfTurn
      (.combat (.cantAttackPlayer .anyObject .you
        (some (.all #[.hasSubtype (.literal .chandra), .hasType .planeswalker])) false)))
  }
  let jaceNounPhraseEff : Effect := {
    body := .installEffect (.applyRule .untilEndOfTurn
      (.combat (.cantAttackPlayer
        (.all #[.hasType .creature, .controlledBy { relation := .anyPlayer, pred := .matchesExpr .activePlayer }])
        .you (some (.all #[.hasSubtype (.literal .jace), .controlledBy .you])) false)))
  }
  let youOrChandraEff : Effect := {
    body := .installEffect (.applyRule .untilEndOfTurn
      (.combat (.cantAttackPlayer (.hasType .creature) .you
        (some (.all #[.hasSubtype (.literal .chandra), .controlledBy .you])) true)))
  }
  let gChandraRule0 := gJace0.applyUnified p0 chandraOnlyEff #[]
  let gChandraRule := addPermanent gChandraRule0 bearB p1 p1
  let chandraLateBearId := (gChandraRule.permanentsOf p1).find? (·.name == "P21 BearB") |>.get!.id
  let gJaceNpRule := gJace0.applyUnified p0 jaceNounPhraseEff #[]
  let gYouOrChandra0 := gJace0.applyUnified p0 youOrChandraEff #[]
  let gYouOrChandra := addPermanent gYouOrChandra0 bearB p1 p1
  let yocLateBearId := (gYouOrChandra.permanentsOf p1).find? (·.name == "P21 BearB") |>.get!.id
  let jaceOk :=
    !gJaceDecl.creatureCantAttackDest (gJaceDecl.object! jaceOppBearId) p0 false none &&
    !gJaceDecl.cantAttackJace p1 (gJaceDecl.object! otherPwId) &&
    gJaceDecl.cantAttackJace p1 (gJaceDecl.object! jaceId) &&
    gJaceNpRule.cantAttackJace p1 (gJaceNpRule.object! jaceId) &&
    !gJaceNpRule.cantAttackJace p1 (gJaceNpRule.object! otherPwId) &&
    !gStaticJace.creatureCantAttackDest (gStaticJace.object! jaceOppBearId) p0 false none &&
    !gStaticJace.creatureCantAttackDest (gStaticJace.object! jaceOppBearId) p0 true (some (gStaticJace.object! otherPwId)) &&
    gStaticJace.creatureCantAttackDest (gStaticJace.object! jaceOppBearId) p0 true (some (gStaticJace.object! jaceId)) &&
    !gChandraRule.creatureCantAttackDest (gChandraRule.object! jaceOppBearId) p0 false none &&
    !gChandraRule.creatureCantAttackDest (gChandraRule.object! jaceOppBearId) p0 true (some (gChandraRule.object! jaceId)) &&
    gChandraRule.creatureCantAttackDest (gChandraRule.object! jaceOppBearId) p0 true (some (gChandraRule.object! otherPwId)) &&
    !gChandraRule.creatureCantAttackDest (gChandraRule.object! chandraLateBearId) p0 false none &&
    !gChandraRule.creatureCantAttackDest (gChandraRule.object! chandraLateBearId) p0 true (some (gChandraRule.object! jaceId)) &&
    gChandraRule.creatureCantAttackDest (gChandraRule.object! chandraLateBearId) p0 true (some (gChandraRule.object! otherPwId)) &&
    gYouOrChandra.creatureCantAttackDest (gYouOrChandra.object! yocLateBearId) p0 false none &&
    !gYouOrChandra.creatureCantAttackDest (gYouOrChandra.object! yocLateBearId) p0 true (some (gYouOrChandra.object! jaceId)) &&
    gYouOrChandra.creatureCantAttackDest (gYouOrChandra.object! yocLateBearId) p0 true (some (gYouOrChandra.object! otherPwId))

  -- 6. Live `Catalog.winterTormentedLoner`:
  --    Sacrificing a creature on ETB queues a CR 603.12 reflexive trigger onto the stack (leaving
  --    opponent's creature alive during the priority window) before resolving to force opponent sacrifice!
  let gWin0 := insertObject (addPermanent (addPermanent g0 bear22 p0 p0) bearB p1 p1)
    Catalog.winterTormentedLoner p0 (.hand p0)
  let winHandId := (gWin0.player p0).hand.back!
  let winSacId := (gWin0.permanentsOf p0).find? (·.name == "P21 Bear") |>.get!.id
  let winOppSacId := (gWin0.permanentsOf p1).find? (·.name == "P21 BearB") |>.get!.id
  let (gWinEntered, _) := gWin0.move winHandId .battlefield (some p0) (cause := some testCause)
  let gWinStack := gWinEntered.receivePriority p0
  let gWinPrompt := mustApply (mustApply gWinStack p0 .pass) p1 .pass
  let gWinAfterSac := mustApply gWinPrompt p0 (.choosePermanents #[winSacId])
  let gWinReflRes := mustApply (mustApply gWinAfterSac p0 .pass) p1 .pass
  let gWinDone := mustApply gWinReflRes p1 (.choosePermanents #[winOppSacId])
  let winterOk :=
    gWinAfterSac.pending == .none &&
    gWinAfterSac.stack.size == 1 &&
    (gWinAfterSac.permanentsOf p1).any (·.name == "P21 BearB") &&
    gWinDone.pending == .none &&
    gWinDone.stack.isEmpty &&
    !(gWinDone.permanentsOf p1).any (·.name == "P21 BearB")

  mustHold "p21_hawkeye" hawkeyeOk &&
  mustHold "p21_nightNurse" nightNurseOk &&
  mustHold "p21_spock" spockOk &&
  mustHold "p21_rulesOfAcq" rulesOfAcqOk &&
  mustHold "p21_jace" jaceOk &&
  mustHold "p21_winter" winterOk &&
  mustHold "p21.block1.replay" (replayOk #[
    gHawkDeclined, gHawkDone, gNnDone, gSpNonDone, gSpLandDone,
    gRoaM1Done, gRoaM2Done, gRoaM2Fail, gJaceDecl, gJaceNpRule, gChandraRule, gYouOrChandra, gWinAfterSac, gWinDone
  ])

-- Block 2: Live Ant-Man's Army, Super Hero Civil War Ch. III, Windcrag Siege stacking,
-- Extrapolate the Impossible (2p + 3p interactive opponent choice), `Effect.beneficialHint` / Agent
-- own-creature targeting on 4 live cards, and `isLandwalkUnblockable` via `EvalExpr`.
#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let p2 : PlayerId := ⟨2⟩
  let g0 := emptyHand miniAfterDraw p0
  let g3 := (g0.change (.addPlayer { id := p2, name := "Liliana" }))
  let bear22 : CardDef := creature "P21 Bear" (ManaCost.ofGeneric 2) #[.bear] 2 2
  let bearB : CardDef := creature "P21 BearB" (ManaCost.ofGeneric 2) #[.bear] 2 2

  -- 7. Live `Catalog.antManSArmy`:
  --    ETB trigger stacks WITHOUT prompting at trigger announcement (CR 603.3c);
  --    mode choice happens ON RESOLUTION (CR 608.2d), creating the chosen Treasure token.
  let gAnt0 := insertObject g0 Catalog.antManSArmy p0 (.hand p0)
  let antHandId := (gAnt0.player p0).hand.back!
  let (gAntEntered, _) := gAnt0.move antHandId .battlefield (some p0) (cause := some testCause)
  let gAntStacked := gAntEntered.receivePriority p0
  let gAntResPrompt := mustApply (mustApply gAntStacked p0 .pass) p1 .pass
  let gAntDone := mustApply gAntResPrompt p0 (.chooseMode 1)
  let antManOk :=
    gAntStacked.pending == .none &&
    gAntStacked.stack.size == 1 &&
    (match gAntResPrompt.pending with
     | .resolutionChoice q (.chooseOption (.mode ..)) => q == p0
     | _ => false) &&
    gAntDone.pending == .none &&
    (gAntDone.permanentsOf p0).any (fun o => o.printed.isToken && gAntDone.hasSubtype o .treasure) &&
    !(gAntDone.permanentsOf p0).any (fun o => o.printed.isToken && gAntDone.hasSubtype o .food)

  -- 8. Live `Catalog.theSuperHeroCivilWar` Chapter III:
  --    `.distinct` cross-slot constraint rejects targeting the same creature twice and accepts two distinct creatures.
  let gCw0 :=
    addPermanent
      (addPermanent
        (insertObject g0 Catalog.theSuperHeroCivilWar p0 .battlefield (some p0) { counters := #[(.lore, 2)] })
        bear22 p0 p0)
      bearB p0 p0
  let cwSagaId := (gCw0.permanentsOf p0).find? (·.name == Catalog.theSuperHeroCivilWar.name) |>.get!.id
  let cwBear1Id := (gCw0.permanentsOf p0).find? (·.name == "P21 Bear") |>.get!.id
  let cwBear2Id := (gCw0.permanentsOf p0).find? (·.name == "P21 BearB") |>.get!.id
  let gCwLore3 := gCw0.withBatch (some testCause) fun g =>
    g.recordPutCounters cwSagaId .lore 1 (some p0) (cause := some testCause)
  let gCwTrigger := gCwLore3.receivePriority p0
  let gCwSlot0 := mustApply gCwTrigger p0 (.target (.permanent cwBear1Id))
  let cwSelfFightRejected :=
    match gCwSlot0.apply p0 (.target (.permanent cwBear1Id)) with
    | .error _ => true
    | .ok _ => false
  let gCwSlot1 := mustApply gCwSlot0 p0 (.target (.permanent cwBear2Id))
  let civilWarOk :=
    gCwTrigger.pending == .chooseTargets p0 &&
    cwSelfFightRejected &&
    gCwSlot1.pending == .none &&
    gCwSlot1.stack.size == 1

  -- 9. Live `Catalog.windcragSiege`:
  --    0 copies -> 1 attack trigger; 1 copy on Mardu -> 2 triggers;
  --    2 copies on Mardu -> 3 triggers (proving additive stacking rather than `.any` cap).
  let atkTrigDef : CardDef := {
    creature "P21 AttackHealer" ManaCost.empty #[.soldier] 2 2 with
    triggeredAbilities := #[TriggeredAbility.ofPattern .thisAttacks (Instruction.gainLifeFixed 1)]
  }
  let addMarduSiege (g : Game) : Game :=
    let g1 := insertObject g Catalog.windcragSiege p0 (.hand p0)
    let cid := (g1.player p0).hand.back!
    let (g2, _) := g1.putOntoBattlefield cid p0 (cause := some testCause)
    mustApply g2 p0 (.chooseMode 0)
  let runAttack (g : Game) : Nat :=
    let gComb := g.beginStep .declareAttackers
    let atkId := (gComb.permanentsOf p0).find? (·.name == "P21 AttackHealer") |>.get!.id
    let gAtk := mustApply gComb p0 (.declareAttackers #[atkId] (some p1))
    gAtk.stack.size
  let gWsBase := addPermanent g0 atkTrigDef p0 p0
  let gWsOne := addMarduSiege gWsBase
  let gWsTwo := addMarduSiege gWsOne
  let windcragOk :=
    runAttack gWsBase == 1 &&
    runAttack gWsOne == 2 &&
    runAttack gWsTwo == 3

  -- 10. Live `Catalog.extrapolateTheImpossible`:
  --     (a) 2-player: prompts sole opponent `p1` directly.
  --     (b) 3-player: prompts `p0` to choose an opponent (`#[p1, p2]`), and picking `p2` prompts `p2`!
  let castExtrap (gBase : Game) : Game :=
    let g1 :=
      (insertObject (insertObject (insertObject gBase hillGiant p0 (.outside p0))
        crawWurm p0 (.outside p0)) Catalog.extrapolateTheImpossible p0 (.hand p0)).record
        (GameEvent.manaAdded gBase.turnNumber p0 #[{ mana := .colored .black }, { mana := .colorless }])
    let cid := (g1.player p0).hand.back!
    let gCast := mustApply (mustApply g1 p0 (.cast cid)) p0 .pay
    let gRes := mustApply (mustApply gCast p0 .pass) p1 .pass
    let gRes := if gRes.pending == .none && gRes.priority == p2 then mustApply gRes p2 .pass else gRes
    let outIds := (gRes.objects.filter (·.zone == .outside p0)).map (·.id)
    mustApply gRes p0 (.choosePermanents outIds)
  let gEx2OppPrompt := castExtrap g0
  let ex2Ids := match gEx2OppPrompt.pending with
    | .resolutionChoice q (.chooseObjects { candidates := ids, action := .extrapolatePick _, .. }) =>
      if q == p1 then ids else #[]
    | _ => #[]
  let gEx2Done := mustApply gEx2OppPrompt p1 (.choosePermanents (ex2Ids.extract 0 1))
  let gEx3PickOpp := castExtrap g3
  let gEx3P2Prompt := mustApply gEx3PickOpp p0 (.chooseMode 1)
  let ex3P2Ids := match gEx3P2Prompt.pending with
    | .resolutionChoice q (.chooseObjects { candidates := ids, action := .extrapolatePick _, .. }) =>
      if q == p2 then ids else #[]
    | _ => #[]
  let gEx3Done := mustApply gEx3P2Prompt p2 (.choosePermanents (ex3P2Ids.extract 1 2))
  let extrapolateOk :=
    ex2Ids.size == 2 &&
    (gEx2Done.player p0).hand.any (fun id => (gEx2Done.object! id).name == hillGiant.name) &&
    (match gEx3PickOpp.pending with
     | .resolutionChoice q (.chooseOption (.player ps ..)) => q == p0 && ps == #[p1, p2]
     | _ => false) &&
    ex3P2Ids.size == 2 &&
    (gEx3Done.player p0).hand.any (fun id => (gEx3Done.object! id).name == crawWurm.name)

  -- 11. Live `Effect.beneficialHint` & `Agent.choose` own-creature targeting on live
  --     `academicAscent`, `rampartHunter`, `tethermagesAdvantage`, and `smaugsFury`.
  let gAgentBoard := addPermanent (addPermanent g0 bear22 p0 p0) bearB p1 p1
  let agMyBearId := (gAgentBoard.permanentsOf p0).find? (·.name == "P21 Bear") |>.get!.id
  let agentTargetsOwn (card : CardDef) (mana : Array ManaUnit) : Bool :=
    let g1 := (insertObject gAgentBoard card p0 (.hand p0)).record (GameEvent.manaAdded g0.turnNumber p0 mana)
    let cid := (g1.player p0).hand.back!
    let gCast := mustApply g1 p0 (.cast cid)
    match Agent.choose gCast p0 with
    | some (.target (.permanent oid)) => oid == agMyBearId
    | _ => false
  let gRhBoard := insertObject gAgentBoard Catalog.rampartHunter p0 (.hand p0)
  let rhHandId := (gRhBoard.player p0).hand.back!
  let (gRhEntered, _) := gRhBoard.move rhHandId .battlefield (some p0) (cause := some testCause)
  let gRhPrompt := gRhEntered.receivePriority p0
  let rhChoice := Agent.choose gRhPrompt p0
  let rhPicksOwn :=
    match rhChoice with
    | some (.target (.permanent oid)) => (gRhPrompt.findObject? oid).any (fun o => gRhPrompt.controlledBy o p0)
    | _ => false
  let beneficialAgentOk :=
    Catalog.academicAscent.spellEffect.any (·.targetPreference == .own) &&
    Catalog.rampartHunter.triggeredAbilities[0]!.effect.targetPreference == .own &&
    Catalog.tethermagesAdvantage.spellEffect.any (·.targetPreference == .own) &&
    Catalog.smaugsFury.spellEffect.any (·.targetPreference == .own) &&
    agentTargetsOwn Catalog.academicAscent #[{ mana := .colored .white }, { mana := .colorless }] &&
    agentTargetsOwn Catalog.tethermagesAdvantage #[{ mana := .colored .green }] &&
    agentTargetsOwn Catalog.smaugsFury #[{ mana := .colored .red }, { mana := .colorless }] &&
    rhPicksOwn

  -- 12. `Game.isLandwalkUnblockable` delegated to `EvalExpr`:
  --     evaluates arbitrary land predicates (nonbasic landwalk & tapped landwalk).
  let nonbasicWalkDef : CardDef := {
    creature "P21 NonbasicWalker" ManaCost.empty #[.scout] 2 2 with
    keywords := #[.landwalk (.all #[.hasType .land, .not (.hasSupertype .basic)])]
  }
  let tappedWalkDef : CardDef := {
    creature "P21 TappedWalker" ManaCost.empty #[.scout] 2 2 with
    keywords := #[.landwalk (.all #[.hasType .land, .tapped true])]
  }
  let nonbasicLandDef : CardDef := { name := "P21 NonbasicLand", types := #[.land] }
  let gLwBasic := addPermanent (addPermanent (addPermanent g0 nonbasicWalkDef p0 p0) tappedWalkDef p0 p0) forest p1 p1
  let lwNbId := (gLwBasic.permanentsOf p0).find? (·.name == "P21 NonbasicWalker") |>.get!.id
  let lwTapId := (gLwBasic.permanentsOf p0).find? (·.name == "P21 TappedWalker") |>.get!.id
  let lwForId := (gLwBasic.permanentsOf p1).find? (·.name == forest.name) |>.get!.id
  let gLwNonbasic := addPermanent gLwBasic nonbasicLandDef p1 p1
  let gLwTapped := gLwBasic.record (GameEvent.tapped gLwBasic.turnNumber (gLwBasic.snapshot (gLwBasic.object! lwForId)) (cause := testCause))
  let landwalkOk :=
    !gLwBasic.isLandwalkUnblockable (gLwBasic.object! lwNbId) p1 &&
    gLwNonbasic.isLandwalkUnblockable (gLwNonbasic.object! lwNbId) p1 &&
    !gLwBasic.isLandwalkUnblockable (gLwBasic.object! lwTapId) p1 &&
    gLwTapped.isLandwalkUnblockable (gLwTapped.object! lwTapId) p1

  mustHold "p21_antMan" antManOk &&
  mustHold "p21_civilWar" civilWarOk &&
  mustHold "p21_windcrag" windcragOk &&
  mustHold "p21_extrapolate" extrapolateOk &&
  mustHold "p21_beneficialAgent" beneficialAgentOk &&
  mustHold "p21_landwalk" landwalkOk &&
  mustHold "p21.block2.replay" (replayOk #[
    gAntDone, gCwSlot1, gWsTwo, gEx2Done, gEx3Done, gLwTapped
  ])

end Phase21Regressions

/-! ### Phase 22: Live-catalog interpreter, resolution, retargeting, `ManaSolver`, and reversal fixes
(Mister Hyde Mode 2 untargeted + multi-kind counter removal, Sylvia Tilly compound `.optional` cost,
Khan Noonien Singh non-mana `.unlessPays`, A.I.M. Scientists self-connive LKI controller,
Cloak and Dagger cross-slot retargeting legality, Forsaken Monument reachability,
`ProposalReversal` `linkedObjects` remapping, Countersculpt interactive behold,
non-indestructible `.loseKeywords`, and `orderObjects` `onTop` library owner) -/
section Phase22Regressions

-- Block 1 (Tests 1–5): Mister Hyde Mode 2, Sylvia Tilly compound cost, Khan Noonien Singh
-- non-mana `.unlessPays`, A.I.M. Scientists self-connive LKI, and Cloak & Dagger cross-slot retargeting.
#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let p2 : PlayerId := ⟨2⟩
  let g0 := emptyHand (emptyHand miniAfterDraw p0) p1
  let g3 := g0.change (.addPlayer { id := p2, name := "Liliana" })
  let bearA : CardDef := creature "P22 BearA" ManaCost.empty #[.bear] 2 2
  let bearB : CardDef := creature "P22 BearB" ManaCost.empty #[.bear] 2 2

  -- 1. Live `Catalog.misterHydeMonsterWithin` Mode 2:
  --    (a) 1 creature with 1 counter kind -> auto-removes counter and draws a card;
  --    (b) 1 creature with 2 counter kinds (`+1/+1` + `shield`) -> opens `.counterModify`,
  --        rejects `.decline`, and choosing `.shield` removes only shield and draws;
  --    (c) 2 creatures -> opens `.chooseObjects`, rejects `.decline`, picking multi-kind creature
  --        opens `.counterModify`, choosing `.shield` removes only shield and draws.
  let runHydeMode2 (gBase : Game) : Game :=
    let gWithLib := insertObject gBase forest p0 (.library p0)
    let gUpk := gWithLib.beginStep .upkeep
    let gMode := mustApply gUpk p0 (.chooseMode 1)
    mustApply (mustApply gMode p0 .pass) p1 .pass

  let gHyde1Base :=
    addPermanent
      (addPermanent g0 Catalog.misterHydeMonsterWithin p0 p0)
      bearA p0 p0
  let hBear1Id := (gHyde1Base.permanentsOf p0).find? (·.name == "P22 BearA") |>.get!.id
  let gHyde1 := gHyde1Base.recordPutCounters hBear1Id .plusOnePlusOne 1 (byPlayer := some p0) (cause := some testCause)
  let gHyde1Done := runHydeMode2 gHyde1

  let gHydeMulti :=
    gHyde1.recordPutCounters hBear1Id .shield 1 (byPlayer := some p0) (cause := some testCause)
  let gHydeMultiPrompt := runHydeMode2 gHydeMulti
  let hydeMultiKinds :=
    match gHydeMultiPrompt.pending with
    | .resolutionChoice q (.chooseOption (.counterModify tid ks (.removeCounters 1 1 #[] _))) =>
      if q == p0 && tid == hBear1Id then ks else #[]
    | _ => #[]
  let hydeMultiDeclineErr :=
    match gHydeMultiPrompt.apply p0 .decline with
    | .error _ => true
    | .ok _ => false
  let shieldIdx1 := (hydeMultiKinds.findIdx? (· == .shield)).getD 99
  let gHydeMultiDone := mustApply gHydeMultiPrompt p0 (.chooseMode shieldIdx1)

  let gHyde2Base := addPermanent gHydeMulti bearB p0 p0
  let hBear2Id := (gHyde2Base.permanentsOf p0).find? (·.name == "P22 BearB") |>.get!.id
  let gHyde2 := gHyde2Base.recordPutCounters hBear2Id .plusOnePlusOne 1 (byPlayer := some p0) (cause := some testCause)
  let gHyde2PickObj := runHydeMode2 gHyde2
  let hyde2DeclineErr :=
    match gHyde2PickObj.apply p0 .decline with
    | .error _ => true
    | .ok _ => false
  let gHyde2PickKind := mustApply gHyde2PickObj p0 (.choosePermanents #[hBear1Id])
  let hyde2Kinds :=
    match gHyde2PickKind.pending with
    | .resolutionChoice q (.chooseOption (.counterModify tid ks (.removeCounters 1 1 #[] _))) =>
      if q == p0 && tid == hBear1Id then ks else #[]
    | _ => #[]
  let shieldIdx2 := (hyde2Kinds.findIdx? (· == .shield)).getD 99
  let gHyde2Done := mustApply gHyde2PickKind p0 (.chooseMode shieldIdx2)

  let hydeOk :=
    gHyde1Done.pending == .none &&
    (gHyde1Done.object! hBear1Id).status.plusOnePlusOne == 0 &&
    (gHyde1Done.player p0).hand.size == 1 &&
    hydeMultiKinds.size == 2 &&
    hydeMultiDeclineErr &&
    gHydeMultiDone.pending == .none &&
    (gHydeMultiDone.object! hBear1Id).status.counterCount .shield == 0 &&
    (gHydeMultiDone.object! hBear1Id).status.plusOnePlusOne == 1 &&
    (gHydeMultiDone.player p0).hand.size == 1 &&
    (match gHyde2PickObj.pending with
     | .resolutionChoice q (.chooseObjects { candidates := cs, .. }) =>
       q == p0 && cs.contains hBear1Id && cs.contains hBear2Id
     | _ => false) &&
    hyde2DeclineErr &&
    hyde2Kinds.size == 2 &&
    gHyde2Done.pending == .none &&
    (gHyde2Done.object! hBear1Id).status.counterCount .shield == 0 &&
    (gHyde2Done.object! hBear1Id).status.plusOnePlusOne == 1 &&
    (gHyde2Done.object! hBear2Id).status.plusOnePlusOne == 1 &&
    (gHyde2Done.player p0).hand.size == 1

  -- 2. Live `Catalog.sylviaTillyJoyOfDiscovery` compound `.optional` (`{1}` + exile card from GY):
  --    (a) With `{1}` in pool and 0 GY cards: `.accept` errors and leaves `{1}` unspent; `.decline` resolves cleanly.
  --    (b) With `{1}` in pool and a GY card: `.accept` pays `{1}` and opens non-declinable `.chooseObjects`
  --        (rejects `.decline`), choosing the GY card exiles it and triggers reflexive `+1/+1` counter ability.
  let gSylBase :=
    (addPermanent (addPermanent g0 Catalog.sylviaTillyJoyOfDiscovery p0 p0) bearA p0 p0).record
      (GameEvent.manaAdded g0.turnNumber p0 #[{ mana := .colorless }])
  let sylBearId := (gSylBase.permanentsOf p0).find? (·.name == "P22 BearA") |>.get!.id
  let gSylEmptyPrompt :=
    let gComb := gSylBase.beginStep .beginningOfCombat
    mustApply (mustApply gComb p0 .pass) p1 .pass
  let sylEmptyAcceptErr :=
    match gSylEmptyPrompt.apply p0 .accept with
    | .error _ => true
    | .ok _ => false
  let gSylEmptyDeclined := mustApply gSylEmptyPrompt p0 .decline

  let gSylWithGy := insertObject gSylBase forest p0 (.graveyard p0)
  let sylGyId := (gSylWithGy.player p0).graveyard.back!
  let gSylGyPrompt :=
    let gComb := gSylWithGy.beginStep .beginningOfCombat
    mustApply (mustApply gComb p0 .pass) p1 .pass
  let gSylAfterMana := mustApply gSylGyPrompt p0 .accept
  let sylExileDeclineErr :=
    match gSylAfterMana.apply p0 .decline with
    | .error _ => true
    | .ok _ => false
  let gSylExiled := mustApply gSylAfterMana p0 (.choosePermanents #[sylGyId])
  let gSylTargeted := mustApply gSylExiled p0 (.target (.permanent sylBearId))
  let gSylDone := mustApply (mustApply gSylTargeted p0 .pass) p1 .pass
  let sylviaOk :=
    (match gSylEmptyPrompt.pending with | .resolutionChoice q (.chooseBool ..) => q == p0 | _ => false) &&
    sylEmptyAcceptErr &&
    (gSylEmptyPrompt.player p0).manaPool.total == 1 &&
    gSylEmptyDeclined.pending == .none &&
    (gSylEmptyDeclined.player p0).manaPool.total == 1 &&
    (match gSylAfterMana.pending with
     | .resolutionChoice q (.chooseObjects { candidates := cs, action := .payPickThen .., .. }) =>
       q == p0 && cs == #[sylGyId]
     | _ => false) &&
    (gSylAfterMana.player p0).manaPool.total == 0 &&
    sylExileDeclineErr &&
    (gSylExiled.player p0).graveyard.isEmpty &&
    gSylExiled.objects.any (fun o => o.zone == .exile && o.name == forest.name) &&
    gSylExiled.pending == .chooseTargets p0 &&
    gSylDone.pending == .none &&
    (gSylDone.object! sylBearId).status.plusOnePlusOne == 1

  -- 3. Live `Catalog.khanNoonienSingh` non-mana `.unlessPays` (`.or` sacrifice nonland or discard):
  --    (a) With a nonland permanent and hand card: opens `.chooseObjects` (not `.chooseBool`),
  --        sacrificing nonland prevents 3 life loss, discarding prevents 3 life loss, declining loses 3 life,
  --        and `Agent.choose` pays rather than declining.
  --    (b) With only a land and empty hand: resolves immediately and `p1` loses 3 life without prompting.
  let triggerKhan (gBase : Game) : Game :=
    let gH := insertObject gBase Catalog.khanNoonienSingh p0 (.hand p0)
    let kId := (gH.player p0).hand.back!
    let (gEnt, _) := gH.putOntoBattlefield kId p0 (cause := some testCause)
    let gTrig := gEnt.receivePriority p0
    mustApply (mustApply gTrig p0 .pass) p1 .pass

  let gKhanFullBase := insertObject (addPermanent g0 bearB p1 p1) forest p1 (.hand p1)
  let kBearId := (gKhanFullBase.permanentsOf p1).find? (·.name == "P22 BearB") |>.get!.id
  let kHandId := (gKhanFullBase.player p1).hand.back!
  let gKhanPrompt := triggerKhan gKhanFullBase
  let gKhanSac := mustApply gKhanPrompt p1 (.choosePermanents #[kBearId])
  let gKhanDisc := mustApply gKhanPrompt p1 (.choosePermanents #[kHandId])
  let gKhanDecl := mustApply gKhanPrompt p1 .decline
  let khanAgentPays :=
    match Agent.choose gKhanPrompt p1 with
    | some (.choosePermanents ids) => ids.size == 1 && (ids[0]! == kBearId || ids[0]! == kHandId)
    | _ => false

  let gKhanUnpayableBase := addPermanent g0 forest p1 p1
  let gKhanUnpayableDone := triggerKhan gKhanUnpayableBase
  let khanOk :=
    (match gKhanPrompt.pending with
     | .resolutionChoice q (.chooseObjects { candidates := cs, action := .payPickThen .., .. }) =>
       q == p1 && cs.contains kBearId && cs.contains kHandId
     | _ => false) &&
    gKhanSac.pending == .none &&
    (gKhanSac.player p1).life == 20 &&
    (gKhanSac.permanentsOf p1).isEmpty &&
    gKhanDisc.pending == .none &&
    (gKhanDisc.player p1).life == 20 &&
    (gKhanDisc.player p1).hand.isEmpty &&
    gKhanDecl.pending == .none &&
    (gKhanDecl.player p1).life == 17 &&
    khanAgentPays &&
    gKhanUnpayableDone.pending == .none &&
    (gKhanUnpayableDone.player p1).life == 17

  -- 4. Live `Catalog.aIMScientists` self-connive LKI (CR 701.50a):
  --    `p0` enters `aIMScientists` (ETB trigger controlled by `p0`), `p1` gains control of it,
  --    then it dies before resolution -> `p1` (the LKI controller, not `p0`) draws 1 and discards 1.
  let gConn0 :=
    insertObject (insertObject (insertObject g0 forest p0 (.library p0)) forest p1 (.library p1))
      Catalog.aIMScientists p0 (.hand p0)
  let aimHandId := (gConn0.player p0).hand.back!
  let (gConnEnt, _) := gConn0.putOntoBattlefield aimHandId p0 (cause := some testCause)
  let aimBfId := (gConnEnt.permanentsOf p0).find? (·.name == Catalog.aIMScientists.name) |>.get!.id
  let gConnTrig := gConnEnt.receivePriority p0
  let gConnStolen := gConnTrig.createEffect
    (.layered (.objects #[aimBfId]) (.control p1) .indefinite) (cause := some testCause)
  let (gConnDied, _) := gConnStolen.move aimBfId (.graveyard p0) (cause := some testCause)
  let gConnRes := mustApply (mustApply gConnDied p0 .pass) p1 .pass
  let conniveLkiOk :=
    (gConnRes.player p0).hand.isEmpty &&
    (gConnRes.player p1).hand.size == 1 &&
    gConnRes.conniveSource.isSome &&
    (match gConnRes.pending with
     | .resolutionChoice q (.chooseObjects { action := .discardChain .., .. }) => q == p1
     | _ => false)

  -- 5. Live `Catalog.cloakAndDaggerEntwined` cross-slot retargeting legality (CR 115.7d / 707.10c):
  --    3-player game: ETB trigger targets `(p1, p1Bear)`.
  --    `validTargetArrayForEntry (allowUnchangedIllegal := true)` rejects `(p2, p1Bear)` and accepts `(p2, p2Bear)`;
  --    interactive `offerSpellRetarget` changing slot 0 to `p2` rejects `p1Bear`, reverts to `(p1, p1Bear)` on
  --    declining slot 1, and updates to `(p2, p2Bear)` on choosing `p2Bear`.
  let gCd0 :=
    insertObject
      (addPermanent (addPermanent g3 bearA p1 p1) bearB p2 p2)
      Catalog.cloakAndDaggerEntwined p0 (.hand p0)
  let cdP1BearId := (gCd0.permanentsOf p1).find? (·.name == "P22 BearA") |>.get!.id
  let cdP2BearId := (gCd0.permanentsOf p2).find? (·.name == "P22 BearB") |>.get!.id
  let cdHandId := (gCd0.player p0).hand.back!
  let (gCdEnt, _) := gCd0.putOntoBattlefield cdHandId p0 (cause := some testCause)
  let gCdT0 := gCdEnt.receivePriority p0
  let gCdT1 := mustApply gCdT0 p0 (.target (.player p1))
  let gCdStacked := mustApply gCdT1 p0 (.target (.permanent cdP1BearId))
  let cdEntry := gCdStacked.stack[0]!
  let cdObj := gCdStacked.object! cdEntry.objectId
  let cdSpec := gCdStacked.targetSpecOf cdObj
  let cdOrigValid := gCdStacked.validTargetArrayForEntry cdEntry cdObj cdSpec
    #[Target.player p1, Target.permanent cdP1BearId] (allowUnchangedIllegal := true)
  let cdCrossSlotInvalid := !gCdStacked.validTargetArrayForEntry cdEntry cdObj cdSpec
    #[Target.player p2, Target.permanent cdP1BearId] (allowUnchangedIllegal := true)
  let cdNewPairValid := gCdStacked.validTargetArrayForEntry cdEntry cdObj cdSpec
    #[Target.player p2, Target.permanent cdP2BearId] (allowUnchangedIllegal := true)
  let gCdRetStrict0 := gCdStacked.beginResolutionChoice p0
    (.retargetStackObjects #[cdEntry.objectId] 0 cdEntry.targets (strictErrors := true))
    "Choose new targets for the copy"
  let gCdRetSlot1 := mustApply gCdRetStrict0 p0 (.chooseMode p2.idx)
  let cdRetRejectsP1Bear :=
    match gCdRetSlot1.apply p0 (.choosePermanents #[cdP1BearId]) with
    | .error _ => true
    | .ok _ => false
  let gCdRetDeclined := mustApply gCdRetSlot1 p0 .decline
  let gCdRetUpdated := mustApply gCdRetSlot1 p0 (.choosePermanents #[cdP2BearId])
  let gCdOffer0 := gCdStacked.offerSpellRetarget p0 cdEntry.objectId 0
  let gCdOfferUpdated := mustApply (mustApply gCdOffer0 p0 (.chooseMode p2.idx)) p0 (.choosePermanents #[cdP2BearId])
  let cloakRetargetOk :=
    cdOrigValid &&
    cdCrossSlotInvalid &&
    cdNewPairValid &&
    cdRetRejectsP1Bear &&
    gCdRetDeclined.pending == .none &&
    gCdRetDeclined.stack[0]!.targets == #[Target.player p1, Target.permanent cdP1BearId] &&
    gCdRetUpdated.pending == .none &&
    gCdRetUpdated.stack[0]!.targets == #[Target.player p2, Target.permanent cdP2BearId] &&
    gCdOfferUpdated.pending == .none &&
    gCdOfferUpdated.stack[0]!.targets == #[Target.player p2, Target.permanent cdP2BearId]

  mustHold "p22_hyde" hydeOk &&
  mustHold "p22_sylvia" sylviaOk &&
  mustHold "p22_khan" khanOk &&
  mustHold "p22_conniveLki" conniveLkiOk &&
  mustHold "p22_cloakRetarget" cloakRetargetOk &&
  mustHold "p22.block1.replay" (replayOk #[
    gHyde1Done, gHydeMultiDone, gHyde2Done, gSylEmptyDeclined, gSylDone,
    gKhanSac, gKhanDisc, gKhanDecl, gKhanUnpayableDone, gConnRes,
    gCdRetDeclined, gCdRetUpdated
  ])

-- Block 2 (Tests 6–10): Forsaken Monument reachability, `ProposalReversal` `linkedObjects` remapping,
-- Countersculpt interactive behold, non-indestructible `.loseKeywords`, and `orderObjects` `onTop` library owner.
#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let g0 := emptyHand (emptyHand miniAfterDraw p0) p1

  -- 6. Live `Catalog.forsakenMonument` reachability (`hasUsableNonPlainManaAbility`):
  --    A non-plain `{T}, Pay 1 life: Add {G}` source does NOT falsely gain `{C}` from Forsaken Monument
  --    for a proposed `{C}` spell, whereas `{T}, Pay 1 life: Add {C}` does satisfy it.
  let painGreenArt : CardDef := {
    name := "P22 PainGreen"
    types := #[.artifact]
    activatedAbilities := #[{
      cost := { items := #[.tapSelf, .payLife (.const 1)] }
      effect := { body := .player (.addMana .you { spec := .fixed #[.colored .green] }) }
    }]
  }
  let painColorlessArt : CardDef := {
    name := "P22 PainColorless"
    types := #[.artifact]
    activatedAbilities := #[{
      cost := { items := #[.tapSelf, .payLife (.const 1)] }
      effect := { body := .player (.addMana .you { spec := .fixed #[.colorless] }) }
    }]
  }
  let colorlessSpell : CardDef := {
    name := "P22 ColorlessSpell"
    manaCost := { symbols := #[.colorless] }
    types := #[.instant]
    spellAbility := some { effect := Effect.gainLife 1 }
  }
  let gFmGreen0 :=
    insertObject
      (addPermanent (addPermanent g0 Catalog.forsakenMonument p0 p0) painGreenArt p0 p0)
      colorlessSpell p0 (.hand p0)
  let gFmGreenProp := mustApply gFmGreen0 p0 (.cast (gFmGreen0.player p0).hand.back!)
  let gFmColorless0 :=
    insertObject
      (addPermanent (addPermanent g0 Catalog.forsakenMonument p0 p0) painColorlessArt p0 p0)
      colorlessSpell p0 (.hand p0)
  let gFmColorlessProp := mustApply gFmColorless0 p0 (.cast (gFmColorless0.player p0).hand.back!)
  let forsakenOk :=
    !gFmGreenProp.hasUsableNonPlainManaAbility p0 gFmGreenProp.proposedSpell &&
    gFmColorlessProp.hasUsableNonPlainManaAbility p0 gFmColorlessProp.proposedSpell

  -- 7. `ProposalReversal` `GameObject.linkedObjects` & `ObjectChange.{linkedObjects, pushLinkedObject}` remapping:
  --    A reversible mana-ability sacrifice moves `sacBfId -> sacGyId` (`revMap` maps `sacGyId -> sacBfId`);
  --    an irreversible mana-ability action draws a card and records `sacGyId` on `GameObject.linkedObjects`,
  --    `.pushLinkedObject`, and `.linkedObjects`; reversing the proposal remaps all three back to `sacBfId`.
  let holderDef : CardDef := { name := "P22 Holder", types := #[.artifact] }
  let holderBDef : CardDef := { name := "P22 HolderB", types := #[.artifact] }
  let sacArtDef : CardDef := {
    name := "P22 SacArt"
    types := #[.artifact]
    activatedAbilities := #[{
      cost := { items := #[.sacrifice (.exact 1) .self] }
      effect := { body := .player (.addMana .you { spec := .fixed #[.colored .blue] }) }
    }]
  }
  let dummySpell : CardDef := {
    name := "P22 DummySpell"
    manaCost := ManaCost.ofColors [.blue, .blue]
    types := #[.instant]
    spellAbility := some { effect := Effect.gainLife 1 }
  }
  let gLk0 :=
    insertObject
      (addPermanent (addPermanent (addPermanent g0 holderDef p0 p0) holderBDef p0 p0) sacArtDef p0 p0)
      dummySpell p0 (.hand p0)
  let h1Id := (gLk0.permanentsOf p0).find? (·.name == "P22 Holder") |>.get!.id
  let h2Id := (gLk0.permanentsOf p0).find? (·.name == "P22 HolderB") |>.get!.id
  let sacBfId := (gLk0.permanentsOf p0).find? (·.name == "P22 SacArt") |>.get!.id
  let gLkProp := mustApply gLk0 p0 (.cast (gLk0.player p0).hand.back!)
  let gLkSac := mustApply gLkProp p0 (.activate sacBfId 0)
  let sacGyId := (gLkSac.player p0).graveyard.back!
  let gLkWithKept :=
    gLkSac.withProposalAction (.manaAbility none) fun g =>
      let g := g.draw p0 1
      let keptMatId : ObjectId := ⟨g.nextObjectId⟩
      let keptMatObj : GameObject := {
        id := keptMatId, printed := mountain, owner := p0, controller := some p0, zone := .exile,
        linkedObjects := #[sacGyId]
      }
      g.changes #[
        .materializeObject keptMatObj (isInitial := false),
        .object h1Id (.pushLinkedObject sacGyId),
        .object h2Id (.linkedObjects #[sacGyId])
      ]
  let gLkRev := gLkWithKept.reverseProposedSpell (resumeContinuation := false)
  let remappedMat? := gLkRev.objects.find? (fun o => o.zone == .exile && o.name == mountain.name)
  let linkedRemapOk :=
    sacGyId != sacBfId &&
    (gLkRev.object! h1Id).linkedObjects == #[sacBfId] &&
    (gLkRev.object! h2Id).linkedObjects == #[sacBfId] &&
    remappedMat?.any (fun o => o.linkedObjects == #[sacBfId])

  -- 8. Live `Catalog.countersculpt` interactive behold (CR 701.4b):
  --    (a) 2 Jace candidates (1 on battlefield + 1 in hand): `.pay` opens `ProposalCostKind.beholdQuality .jace _`,
  --        rejects `.decline`; choosing hand Jace records `.revealed` + `.beheld` and casts Countersculpt;
  --        choosing battlefield Jace records `.beheld` WITHOUT `.revealed` and casts Countersculpt.
  --    (b) 1 Jace candidate: `.pay` auto-commits directly without prompting.
  let mkCountersculptReady (withHandJace : Bool) : Game × ObjectId × Option ObjectId :=
    let g1 :=
      (insertObject
        (insertObject g0 Catalog.jaceRealitySculptor p0 .battlefield (some p0) { counters := #[(.loyalty, 4)] })
        shock p1 (.hand p1)).record
        (GameEvent.manaAdded g0.turnNumber p1 #[{ mana := .colored .red }])
    let g1 := g1.record (GameEvent.manaAdded g0.turnNumber p0 #[{ mana := .colored .blue }, { mana := .colored .blue }])
    let g1 := insertObject g1 Catalog.countersculpt p0 (.hand p0)
    let g1 := if withHandJace then insertObject g1 Catalog.jaceMultiverseArchitect p0 (.hand p0) else g1
    let bfJaceId := (g1.permanentsOf p0).find? (·.name == Catalog.jaceRealitySculptor.name) |>.get!.id
    let handJaceId? :=
      if withHandJace then some (g1.player p0).hand.back! else none
    let csHandId :=
      (g1.player p0).hand.find? (fun id => (g1.object! id).name == Catalog.countersculpt.name) |>.get!
    let shockHandId := (g1.player p1).hand.back!
    let gP1 := mustApply g1 p0 .pass
    let gShock0 := mustApply gP1 p1 (.cast shockHandId)
    let gShock1 := mustApply gShock0 p1 (.target (.player p0))
    let gShockCast := mustApply gShock1 p1 .pay
    let shockStackId := gShockCast.stack.back!.objectId
    let gP0Resp := mustApply gShockCast p1 .pass
    let gCs0 := mustApply gP0Resp p0 (.cast csHandId)
    let gCs1 := mustApply gCs0 p0 (.chooseAdditionalCost false)
    let gCs2 := mustApply gCs1 p0 (.target (.card shockStackId))
    let gCsPaid := mustApply gCs2 p0 .pay
    (gCsPaid, bfJaceId, handJaceId?)

  let (gCsTwoPrompt, csBfJaceId, csHandJaceId?) := mkCountersculptReady true
  let csHandJaceId := csHandJaceId?.get!
  let csDeclineErr :=
    match gCsTwoPrompt.apply p0 .decline with
    | .error _ => true
    | .ok _ => false
  let evBeforeBehold := gCsTwoPrompt.events.size
  let gCsHandChosen := mustApply gCsTwoPrompt p0 (.choosePermanents #[csHandJaceId])
  let gCsBfChosen := mustApply gCsTwoPrompt p0 (.choosePermanents #[csBfJaceId])
  let hasRevealSince (g : Game) (idx : Nat) (id : ObjectId) : Bool :=
    (g.events.extract idx g.events.size).any fun ev =>
      match ev.change with
      | .rules (.player (.revealed _ ids)) => ids.contains id
      | _ => false
  let hasBeheldSince (g : Game) (idx : Nat) : Bool :=
    (g.events.extract idx g.events.size).any fun ev =>
      match ev.change with
      | .rules (.player (.beheld q sub)) => q == p0 && sub == CardSubtype.jace
      | _ => false
  let (gCsOneAuto, _, _) := mkCountersculptReady false
  let countersculptOk :=
    (match gCsTwoPrompt.pending with
     | .resolutionChoice q (.payProposalCost _ (.beholdQuality sub _)) => q == p0 && sub == CardSubtype.jace
     | _ => false) &&
    csDeclineErr &&
    gCsHandChosen.pending == .none &&
    gCsHandChosen.proposedSpell.isNone &&
    gCsHandChosen.stack.any (fun e => (gCsHandChosen.object! e.objectId).name == Catalog.countersculpt.name) &&
    hasRevealSince gCsHandChosen evBeforeBehold csHandJaceId &&
    hasBeheldSince gCsHandChosen evBeforeBehold &&
    gCsBfChosen.pending == .none &&
    gCsBfChosen.proposedSpell.isNone &&
    gCsBfChosen.stack.any (fun e => (gCsBfChosen.object! e.objectId).name == Catalog.countersculpt.name) &&
    !hasRevealSince gCsBfChosen evBeforeBehold csBfJaceId &&
    hasBeheldSince gCsBfChosen evBeforeBehold &&
    gCsOneAuto.pending == .none &&
    gCsOneAuto.proposedSpell.isNone &&
    gCsOneAuto.stack.any (fun e => (gCsOneAuto.object! e.objectId).name == Catalog.countersculpt.name)

  -- 9. Non-indestructible `.loseKeywords` (`InstallEffect.lean` / `Layer56.lean`):
  --    (a) Losing flying removes flying while preserving vigilance (does not fall back to `.all`).
  --    (b) Losing keyword abilities with expanded triggers/activated abilities or specific ward costs
  --        drops only the removed keywords' derived triggers, activated abilities, and matching ward costs
  --        (preserving unrelated triggers, other ward costs like ward {1}, prowess, and cycling/equip).
  let angelDef : CardDef := {
    creature "P22 Angel" ManaCost.empty #[.angel] 3 3 with
    keywords := #[Keyword.flying, Keyword.vigilance]
  }
  let gKw0 := addPermanent g0 angelDef p0 p0
  let angelId := (gKw0.permanentsOf p0).find? (·.name == "P22 Angel") |>.get!.id
  let gKwLost := gKw0.applyEffect p0
    (Effect.mkSpell .anyTarget (Instruction.loseKeywords (.target 0) #[Keyword.flying]))
    #[Target.permanent angelId]
  let ward1 := CostSpec.ofGeneric 1
  let ward2 := CostSpec.ofGeneric 2
  let cyc2 := KeywordAbility.cycling none (CostSpec.ofGeneric 2)
  let kwRichDef : CardDef := {
    creature "P22 KwRich" ManaCost.empty #[.knight] 2 2 with
    keywords := #[Keyword.exalted, Keyword.undying, .ward ward1, .ward ward2, Keyword.prowess, cyc2]
  }
  let eqKw := KeywordAbility.equip (.hasType .creature) (CostSpec.ofGeneric 1)
  let eqDef : CardDef := {
    name := "P22 Sword"
    types := #[.artifact]
    subtypes := #[.equipment]
    keywords := #[eqKw]
  }
  let gRich0 := addPermanent (addPermanent g0 kwRichDef p0 p0) eqDef p0 p0
  let richId := (gRich0.permanentsOf p0).find? (·.name == "P22 KwRich") |>.get!.id
  let eqId := (gRich0.permanentsOf p0).find? (·.name == "P22 Sword") |>.get!.id
  let gRichLostExW2 := gRich0.applyEffect p0
    (Effect.mkSpell .anyTarget (Instruction.loseKeywords (.target 0) #[Keyword.exalted, .ward ward2]))
    #[Target.permanent richId]
  let gRichLostCyc := gRichLostExW2.applyEffect p0
    (Effect.mkSpell .anyTarget (Instruction.loseKeywords (.target 0) #[cyc2]))
    #[Target.permanent richId]
  let gEqLost := gRich0.applyEffect p0
    (Effect.mkSpell .permanent (Instruction.loseKeywords (.target 0) #[eqKw]))
    #[Target.permanent eqId]
  -- (c) Multi-source non-cumulative keywords (printed + earlier Layer-6 grant):
  --     losing `undying`, `cycling {2}`, or `equip {1}` drops EVERY expanded trigger/activated copy,
  --     while a later-timestamp grant after removal still re-adds one copy.
  let gRichDup0 :=
    (gRich0.createEffect
      (.layered (.objects #[richId]) (.abilities { keywords := #[Keyword.undying, cyc2] } .none) .untilEndOfTurn)
      (cause := some testCause)).createEffect
      (.layered (.objects #[eqId]) (.abilities { keywords := #[eqKw] } .none) .untilEndOfTurn)
      (cause := some testCause)
  let gRichDupLost :=
    (gRichDup0.applyEffect p0
      (Effect.mkSpell .anyTarget (Instruction.loseKeywords (.target 0) #[Keyword.undying, cyc2]))
      #[Target.permanent richId]).applyEffect p0
      (Effect.mkSpell .permanent (Instruction.loseKeywords (.target 0) #[eqKw]))
      #[Target.permanent eqId]
  let gRichDupRegranted :=
    gRichDupLost.createEffect
      (.layered (.objects #[richId]) (.abilities { keywords := #[Keyword.undying] } .none) .untilEndOfTurn)
      (cause := some testCause)
  -- (d) Shared-trigger distinct-parameter keywords (`suspend`, `impending`):
  --     - Printed `suspend 3—{U}` + granted `suspend 3—{U}` + granted `suspend 5—{1}{U}` -> 2 keywords, 2 triggers;
  --       losing `suspend 3—{U}` leaves `suspend 5—{1}{U}` and 1 trigger; losing `suspend 5—{1}{U}` leaves 0 triggers.
  --     - Printed `impending 4—{2}` + granted `impending 2—{1}` -> 1 `impendingEndStep`;
  --       losing `impending 2—{1}` keeps `impending 4—{2}` and 1 `impendingEndStep`;
  --       losing `impending 4—{2}` leaves 0 `impendingEndStep`.
  let susp3 := KeywordAbility.suspend 3 (CostSpec.ofMana (ManaCost.ofColor .blue))
  let susp5 := KeywordAbility.suspend 5 (CostSpec.ofMana (ManaCost.ofGenericAndColor 1 .blue))
  let suspDef : CardDef := {
    creature "P22 Suspended" ManaCost.empty #[.illusion] 2 2 with
    keywords := #[susp3]
  }
  let imp4 := KeywordAbility.impending 4 (CostSpec.ofGeneric 2)
  let imp2 := KeywordAbility.impending 2 (CostSpec.ofGeneric 1)
  let impDef : CardDef := {
    creature "P22 Impending" ManaCost.empty #[.avatar] 5 5 with
    types := #[.enchantment, .creature]
    keywords := #[imp4]
  }
  let gSusp0 := insertObject g0 suspDef p0 .exile
  let suspId := (gSusp0.zoneObjects .exile).find? (·.name == "P22 Suspended") |>.get!.id
  let gSuspDup :=
    (gSusp0.createEffect
      (.layered (.objects #[suspId]) (.abilities { keywords := #[susp3] } .none) .untilEndOfTurn)
      (cause := some testCause)).createEffect
      (.layered (.objects #[suspId]) (.abilities { keywords := #[susp5] } .none) .untilEndOfTurn)
      (cause := some testCause)
  let gSuspLost3 :=
    gSuspDup.createEffect
      (.layered (.objects #[suspId]) (.abilities {} (.loseKeywords #[susp3])) .untilEndOfTurn)
      (cause := some testCause)
  let gSuspLostBoth :=
    gSuspLost3.createEffect
      (.layered (.objects #[suspId]) (.abilities {} (.loseKeywords #[susp5])) .untilEndOfTurn)
      (cause := some testCause)
  let gImp0 := addPermanent g0 impDef p0 p0
  let impId := (gImp0.permanentsOf p0).find? (·.name == "P22 Impending") |>.get!.id
  let gImpGranted :=
    gImp0.createEffect
      (.layered (.objects #[impId]) (.abilities { keywords := #[imp2] } .none) .untilEndOfTurn)
      (cause := some testCause)
  let gImpLost2 :=
    gImpGranted.applyEffect p0
      (Effect.mkSpell .permanent (Instruction.loseKeywords (.target 0) #[imp2]))
      #[Target.permanent impId]
  let gImpLostBoth :=
    gImpLost2.applyEffect p0
      (Effect.mkSpell .permanent (Instruction.loseKeywords (.target 0) #[imp4]))
      #[Target.permanent impId]
  let loseKwOk :=
    gKw0.hasKeyword (gKw0.object! angelId) (· == Keyword.flying) &&
    gKw0.hasKeyword (gKw0.object! angelId) (· == Keyword.vigilance) &&
    !gKwLost.hasKeyword (gKwLost.object! angelId) (· == Keyword.flying) &&
    gKwLost.hasKeyword (gKwLost.object! angelId) (· == Keyword.vigilance) &&
    (gRich0.triggeredAbilities (gRich0.object! richId)).size == 2 &&
    (gRich0.wardCostsOn (gRich0.object! richId)) == #[ward1, ward2] &&
    (gRich0.activatedAbilitiesOf (gRich0.object! richId)).size == 1 &&
    (gRich0.prowessTriggers (gRich0.object! richId)).size == 1 &&
    !gRichLostExW2.hasKeyword (gRichLostExW2.object! richId) (· == Keyword.exalted) &&
    gRichLostExW2.hasKeyword (gRichLostExW2.object! richId) (· == Keyword.undying) &&
    (gRichLostExW2.triggeredAbilities (gRichLostExW2.object! richId)).size == 1 &&
    (gRichLostExW2.wardCostsOn (gRichLostExW2.object! richId)) == #[ward1] &&
    (gRichLostExW2.activatedAbilitiesOf (gRichLostExW2.object! richId)).size == 1 &&
    (gRichLostExW2.prowessTriggers (gRichLostExW2.object! richId)).size == 1 &&
    (gRichLostCyc.activatedAbilitiesOf (gRichLostCyc.object! richId)).isEmpty &&
    (gRich0.activatedAbilitiesOf (gRich0.object! eqId)).size == 1 &&
    gRich0.liveObjectHasExtraKeyword (gRich0.object! eqId) (.param .equip) &&
    !gEqLost.hasKeyword (gEqLost.object! eqId) (· == eqKw) &&
    (gEqLost.activatedAbilitiesOf (gEqLost.object! eqId)).isEmpty &&
    !gEqLost.liveObjectHasExtraKeyword (gEqLost.object! eqId) (.param .equip) &&
    !gRichDupLost.hasKeyword (gRichDupLost.object! richId) (· == Keyword.undying) &&
    (gRichDupLost.triggeredAbilities (gRichDupLost.object! richId)).size == 1 &&
    (gRichDupLost.activatedAbilitiesOf (gRichDupLost.object! richId)).isEmpty &&
    !gRichDupLost.hasKeyword (gRichDupLost.object! eqId) (· == eqKw) &&
    (gRichDupLost.activatedAbilitiesOf (gRichDupLost.object! eqId)).isEmpty &&
    gRichDupRegranted.hasKeyword (gRichDupRegranted.object! richId) (· == Keyword.undying) &&
    (gRichDupRegranted.triggeredAbilities (gRichDupRegranted.object! richId)).size == 2 &&
    (gSuspDup.currentKeywords (gSuspDup.object! suspId)) == #[susp3, susp5] &&
    (gSuspDup.triggeredAbilities (gSuspDup.object! suspId)).size == 2 &&
    (gSuspLost3.currentKeywords (gSuspLost3.object! suspId)) == #[susp5] &&
    (gSuspLost3.triggeredAbilities (gSuspLost3.object! suspId)).size == 1 &&
    (gSuspLostBoth.currentKeywords (gSuspLostBoth.object! suspId)).isEmpty &&
    (gSuspLostBoth.triggeredAbilities (gSuspLostBoth.object! suspId)).isEmpty &&
    (gImpGranted.triggeredAbilities (gImpGranted.object! impId)) == #[TriggeredAbility.impendingEndStep] &&
    gImpLost2.hasKeyword (gImpLost2.object! impId) (· == imp4) &&
    !gImpLost2.hasKeyword (gImpLost2.object! impId) (· == imp2) &&
    (gImpLost2.triggeredAbilities (gImpLost2.object! impId)) == #[TriggeredAbility.impendingEndStep] &&
    !gImpLostBoth.hasKeyword (gImpLostBoth.object! impId) (· == imp4) &&
    (gImpLostBoth.triggeredAbilities (gImpLostBoth.object! impId)).isEmpty

  -- 10. `orderObjects` (`onTop := true`) library owner when `chooser != p`:
  --     Inspecting opponent's top 2 cards with `chooser := .you`, `action := .none`, `rest := .topAnyOrder`
  --     targets `.library p1` and reorders `p1`'s library (leaving `p0`'s untouched) on both reorder and decline.
  let gOrd0 :=
    insertObject
      (insertObject
        (insertObject g0 mountain p0 (.library p0))
        forest p1 (.library p1))
      plains p1 (.library p1)
  let p0LibBefore := (gOrd0.player p0).library
  let p1LibBefore := (gOrd0.player p1).library
  let p1Top := p1LibBefore[p1LibBefore.size - 1]!
  let p1Second := p1LibBefore[p1LibBefore.size - 2]!
  let gOrdPrompt := gOrd0.applyEffect p0
    { body := .player (.inspectLibrary {
        source := .topCards (.matching .opponent .any) (.const 2)
        action := .none
        rest := .topAnyOrder
        chooser := .you
      }) }
    #[]
  let gOrdReordered := mustApply gOrdPrompt p0 (.choosePermanents #[p1Top, p1Second])
  let gOrdDeclined := mustApply gOrdPrompt p0 .decline
  let p1LibReordered := (gOrdReordered.player p1).library
  let p1LibDeclined := (gOrdDeclined.player p1).library
  let orderTopOwnerOk :=
    (match gOrdPrompt.pending with
     | .resolutionChoice q (.orderObjects ids (.library owner) _ true) =>
       q == p0 && owner == p1 && ids.size == 2
     | _ => false) &&
    (gOrdReordered.player p0).library == p0LibBefore &&
    p1LibReordered[p1LibReordered.size - 1]! == p1Second &&
    p1LibReordered[p1LibReordered.size - 2]! == p1Top &&
    (gOrdDeclined.player p0).library == p0LibBefore &&
    p1LibDeclined == p1LibBefore

  -- 11. CR 101.4 / 121.2c / 805.6–7: Multi-player `.drawCards` uses `apnapOrder` (shared-turn team order).
  --     With interleaved 2HG seats `(p0, p2)` active team vs `(p1, p3)` opposing team, targeting `(p1, p2)`
  --     with `gleamingSplendor` draws active teammate `p2` BEFORE opponent `p1`.
  let p2 : PlayerId := ⟨2⟩
  let p3 : PlayerId := ⟨3⟩
  let g2hg0 : Game :=
    match Start.start {
      seats := #[
        { name := "P0", deck := testRedDeck, teammate := some p2 },
        { name := "P1", deck := testGreenDeck, teammate := some p3 },
        { name := "P2", deck := testRedDeck, teammate := some p0 },
        { name := "P3", deck := testGreenDeck, teammate := some p1 }
      ]
      format := .constructed
      seed := 222
      startingPlayer := some 0
    } with
    | .ok g => keepOpeningHands g 30
    | .error e => panic! e
  let pre2hgDrawIdx := g2hg0.events.size
  let g2hgDrawn :=
    g2hg0.applyAbilityEffect p0 Catalog.gleamingSplendor.activatedAbilities[0]!.effect
      #[.player p1, .player p2] none
  let drawOrder2hg := (g2hgDrawn.events.extract pre2hgDrawIdx g2hgDrawn.events.size).filterMap fun e =>
    match e.change with
    | .rules (.zone (.moved _ _ (.library _) (.hand pl) (.draw _) ..)) => some pl
    | _ => none
  let apnapDraw2hgOk := drawOrder2hg == #[p2, p1]

  mustHold "p22_forsaken" forsakenOk &&
  mustHold "p22_linkedRemap" linkedRemapOk &&
  mustHold "p22_countersculpt" countersculptOk &&
  mustHold "p22_loseKeywords" loseKwOk &&
  mustHold "p22_orderTopOwner" orderTopOwnerOk &&
  mustHold "p22_apnapDraw2hg" apnapDraw2hgOk &&
  mustHold "p22.block2.replay" (replayOk #[
    gLkRev, gCsHandChosen, gCsBfChosen, gCsOneAuto, gKwLost,
    gRichLostExW2, gRichLostCyc, gEqLost, gOrdReordered, gOrdDeclined, g2hgDrawn
  ])

end Phase22Regressions

end Mtg.Engine.EventTests




