import Mtg.Engine.Tests.Builders
import Mtg.Engine.Tests.Events.Common

namespace Mtg.Engine.EventTests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Game
open Mtg.Engine.Tests

/-! ### Phase 61 Item 1: `probeRestorePendingCore.afterFlushed` `.seq` ordering / multi-entry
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
  -- 4b. Layer-6 Morph/Kicker/Gift/Teamwork across `announceKicker`, `announceTeamwork`, `announceX`,
  --     `afterModesChosen`, `afterAdditionalCostAnnounced`, and `afterOptionalAdditionalCost`!
  --     (i) Layer-6 Morph on a `{X}` spell: accepting logs `"face down"` (not `"kicks"`),
  --         declining opens `.chooseX p0`!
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
  --     (ii) Layer-6 Teamwork on a `{X}` spell: `announceX` opens `.chooseTeamwork`, AND
  --          `announceTeamwork` accepts Layer-6 granted Teamwork cleanly!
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
  --     (iii) Layer-6 Kicker after modal choice (`afterModesChosen`) & mandatory additional cost
  --           (`afterAdditionalCostAnnounced`) & optional additional cost (`afterOptionalAdditionalCost`)!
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
  let layer6PropContsOk :=
    mustHold "4b_morphCastPending" (gMorphXCast.pending == .chooseAlternativeCast p0 .morph) &&
    mustHold "4b_morphAcceptLog" (gMorphXAccept.log.any (fun s => (s.splitOn "face down").length > 1)) &&
    mustHold "4b_morphNoKicksLog" (!gMorphXAccept.log.any (fun s => (s.splitOn "kicks").length > 1)) &&
    mustHold "4b_morphDeclineChooseX" (gMorphXDecline.pending == .chooseX p0) &&
    mustHold "4b_twXChosen" (gTwXChosen.pending == .chooseTeamwork p0) &&
    mustHold "4b_twXAnnounced" (gTwXAnnounced.proposedSpell.any (fun pr => pr.teamworkCreatures == #[twBearId])) &&
    mustHold "4b_modKChosen" (gModKChosen.pending == .chooseKicker p0) &&
    mustHold "4b_addKAfter" (gAddKAfter.pending == .chooseKicker p0) &&
    mustHold "4b_optKAfter" (gOptKAfter.pending == .chooseTeamwork p0)
  mustHold "4b_layer6PropConts" layer6PropContsOk &&
  mustHold "4.replay" (replayOk #[gMorphXAccept]) &&
  mustHold "4.replay" (replayOk #[gMorphXDecline]) &&
  mustHold "4.replay" (replayOk #[gTwXAnnounced]) &&
  mustHold "4.replay" (replayOk #[gModKChosen]) &&
  mustHold "4.replay" (replayOk #[gAddKAfter]) &&
  mustHold "4.replay" (replayOk #[gOptKAfter])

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
    !(gCopyFbDone.activeEffects.any fun (_, s) => match s with | .permission _ (.flashback _) _ => true | _ => false) &&
    (gCardFbDone.activeEffects.any fun (_, s) => match s with | .permission _ (.flashback _) _ => true | _ => false) &&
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

end Mtg.Engine.EventTests
