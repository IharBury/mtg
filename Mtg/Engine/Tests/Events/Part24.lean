import Mtg.Engine.Tests.Builders
import Mtg.Engine.Tests.Events.Common

namespace Mtg.Engine.EventTests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Game
open Mtg.Engine.Tests

/-! ### Phase 58 Item 1: `advanceLiveQueueStep` `nextQ`/`alreadyOrderedCycle`, multi-frame empty
top frames, `currentInterpWait?` & non-`sbaPaused` runtime-vs-post-prompt top-level queue probing,
`drainProbeNonPriorityCont` / `.afterTriggerTargetsChosen` / `wrapOuter` -> `chainProposalOuterCont`
/ `stepCanReverseProposal` probe parity & `outerDepth` safety, `chainProposalOuterCont` &
`reverseProposedSpellCore?` implicit-priority preservation, `.crew`/`.costPicks`/`.zemoBoastExile`/
`.turnFaceUp` `openCont`, and `.restorePending`/`stackTriggers`/`afterTriggerTargetsChosen`/
`keepLegend`/`finishScry` continuation ordering -/
section Phase58Item1EventAlignment

namespace Part24G1

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def g3 := miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })

private def leyADef : CardDef := { name := "P58i1 LeyA", types := #[.enchantment] }

private def leyBDef : CardDef := { name := "P58i1 LeyB", types := #[.enchantment] }

private def gRep0 := addPermanent (addPermanent g3 leyADef p0 p0) leyBDef p0 p0

private def qLeyA := (gRep0.permanentsOf p0).find? (·.name == leyADef.name) |>.get!.id

private def qLeyB := (gRep0.permanentsOf p0).find? (·.name == leyBDef.name) |>.get!.id

private def dRidA : ReplacementId := { kind := .addNoncombatDamage, object := some qLeyA }

private def dRidB : ReplacementId := { kind := .multiplyDamage, object := some qLeyB }

-- 1a(iii). Suspended `.interp` ahead of lower drivers on `g.tasks`:
--          an interpreter wait that opens a blocking prompt (scry 1) pauses ahead of
--          a lower `.driver (.receivePriority p2)` or `.driver .finishResolution`, and
--          finishing the scry hands control cleanly to that lower driver.
private def gWithLib := insertObject (insertObject g3 bear p0 (.library p0)) bear p0 (.library p0)

private def scryWait : InterpState :=
  { ctx := { controller := p0 }
    queue := #[.player (.scry .you (.const 1))]
    stack := #[] }

private def gP1Prio := g3.change (.priority p1)

private def instCostDef : CardDef := {
  name := "P58i1 Inst"
  manaCost := { symbols := #[.colored .red] }
  types := #[.instant]
  spellAbility := some { effect := Effect.gainLife 1 }
}

private def gRev0 := insertObject gP1Prio instCostDef p1 (.hand p1)

private def instId := (gRev0.player p1).hand.back!

private def gRevProp := mustApply gRev0 p1 (.cast instId)

-- 1b. Interactive continuation ordering on the unified LIFO `Game.tasks` stack:
--     - `afterTriggerTargetsChosen` & `stackTriggers` drain queued `.work` before `.driver (.receivePriority ..)`;
--     - `finishScry` runs `.finishPostCast` -> `.interp` -> outer `.work` in LIFO order;
--     - `keepLegend` runs `.interp` ahead of outer `.work`;
--     - `.restorePending` for `.resolveRandom (.chooseObject ids)` runs `.interp`
--       ahead of inner and outer `.work`;
--     - `.turnFaceUp` preserves queued outer `.work` cleanly.
private def logIdx? (base g : Game) (msg : String) : Option Nat :=
  (g.events.extract base.events.size g.events.size).findIdx? fun e =>
    match e.change with
    | .engine (.logMsg s) => s == msg
    | _ => false

private def prioIdx? (base g : Game) (who : PlayerId) : Option Nat :=
  (g.events.extract base.events.size g.events.size).findIdx? fun e =>
    match e.change with
    | .engine (.priority r) => r == who
    | _ => false

private def gainIdx? (base g : Game) : Option Nat :=
  (g.events.extract base.events.size g.events.size).findIdx? fun e =>
    match e.change with
    | .rules (.life _) => true
    | _ => false

private def interpLogWait : InterpState :=
  { ctx := { controller := p0 }
    queue := #[.life (.gain .you (.const 1))]
    stack := #[] }

#guard
  let gRep :=
    (gRep0.createEffect
      (.replacement {
        id := dRidA, source := some qLeyA, controller := some p0, affectedPlayer := p0,
        kind := .addNoncombatDamage none 1 }) (cause := some testCause)).createEffect
      (.replacement {
        id := dRidB, source := some qLeyB, controller := some p0, affectedPlayer := p0,
        kind := .multiplyDamage none 2 }) (cause := some testCause)
  -- 1a(i). Replacement pauses preserve enclosing drivers cleanly:
  --        a subsequent `.driver (.turnStep (.beginStepCont .untap))` runs untap WITHOUT granting
  --        priority (CR 502.4), `.driver (.receivePriority p2)` hands priority to `p2` after
  --        answering `.chooseReplacement`, and pre-ordered `replacementOrder` drains without spinning.
  let dmgStep : WorkStep := .dealDamageToPlayer p0 1 none false (some testCause) false
  let gNextQUntap :=
    gRep.pushTasks #[.work dmgStep, .driver (.turnStep (.beginStepCont .untap))]
  let gNextQUntapPaused := gNextQUntap.runUntilIdleOrPrompt 0
  let gNextQUntapDone := mustApply gNextQUntapPaused p0 (.chooseReplacement dRidA)
  let untapGrantedPrio :=
    (gNextQUntapDone.events.extract gNextQUntapPaused.events.size gNextQUntapDone.events.size).any fun e =>
      match e.change with
      | .engine (.priority _) => true
      | _ => false
  let gNextQPrio :=
    gRep.pushTasks #[.work dmgStep, .driver (.receivePriority p2)]
  let gNextQPrioPaused := gNextQPrio.runUntilIdleOrPrompt 0
  let gNextQPrioDone := mustApply gNextQPrioPaused p0 (.chooseReplacement dRidA)
  let gAlreadyOrdered :=
    (gRep.change (.replacementOrder #[dRidA, dRidB])).pushTasks #[
      .work dmgStep,
      .work (.logMessage "after"),
      .driver (.receivePriority p2)
    ]
  let gAlreadyOrderedRun := gAlreadyOrdered.runUntilIdleOrPrompt 0
  let advLiveQueueOk :=
    gNextQUntap.hasControlOwner &&
    gNextQUntap.queuedPriorityRecipient? == none &&
    (match gNextQUntapPaused.pending with | .chooseReplacement q _ => q == p0 | _ => false) &&
    gNextQUntapDone.pending == .none &&
    gNextQUntapDone.tasks.isEmpty &&
    gNextQUntapDone.step == .untap &&
    !gNextQUntapDone.playersReceivePriority &&
    !untapGrantedPrio &&
    gNextQPrio.queuedPriorityRecipient? == some p2 &&
    (match gNextQPrioPaused.pending with | .chooseReplacement q _ => q == p0 | _ => false) &&
    gNextQPrioPaused.queuedPriorityRecipient? == some p2 &&
    gNextQPrioDone.pending == .none &&
    gNextQPrioDone.priority == p2 &&
    gAlreadyOrderedRun.pending == .none &&
    gAlreadyOrderedRun.tasks.isEmpty &&
    gAlreadyOrderedRun.log.contains "after" &&
    gAlreadyOrderedRun.priority == p2
  -- 1a(ii). Multi-frame empty top frames (`#[{}, {}]`): `drainPendingContinuations` pops
  --         empty continuation frames so queued drivers on `g.tasks` are never stranded.
  let gMultiFrame :=
    g3.changes #[
      .pushContinuationFrame {},
      .pushContinuationFrame {},
      .pushTask (.driver (.receivePriority p2))
    ]
  let gMultiFrameDrained := gMultiFrame.drainPendingContinuations
  let multiFrameOk :=
    gMultiFrame.hasControlOwner &&
    gMultiFrame.queuedPriorityRecipient? == some p2 &&
    gMultiFrameDrained.priority == p2 &&
    gMultiFrameDrained.continuations.isEmpty &&
    gMultiFrameDrained.tasks.isEmpty
  mustHold "1a_advLiveQueue" advLiveQueueOk &&
  mustHold "1.replay" (replayOk #[gNextQUntapDone]) &&
  mustHold "1.replay" (replayOk #[gNextQPrioDone]) &&
  mustHold "1.replay" (replayOk #[gAlreadyOrderedRun]) &&
  mustHold "1a_multiFrame" multiFrameOk &&
  mustHold "1.replay" (replayOk #[gMultiFrameDrained])

#guard
  let gInterpAheadExplicit :=
    gWithLib.pushTasks #[.interp scryWait, .driver (.receivePriority p2)]
  let gInterpAheadExplicitRun := gInterpAheadExplicit.runUntilIdleOrPrompt 0
  let gInterpAheadExplicitDone :=
    mustApply gInterpAheadExplicitRun p0 (.scry #[(gWithLib.player p0).library.back!] #[])
  let gInterpAheadImplicit :=
    gWithLib.pushTasks #[.interp scryWait, .driver .finishResolution]
  let gInterpAheadImplicitRun := gInterpAheadImplicit.runUntilIdleOrPrompt 0
  let gInterpAheadImplicitDone :=
    mustApply gInterpAheadImplicitRun p0 (.scry #[(gWithLib.player p0).library.back!] #[])
  let interpWaitProbeOk :=
    gInterpAheadExplicitRun.pending == .scry p0 1 &&
    gInterpAheadExplicitRun.priority == p0 &&
    gInterpAheadExplicitRun.queuedPriorityRecipient? == some p2 &&
    gInterpAheadExplicitDone.pending == .none &&
    gInterpAheadExplicitDone.priority == p2 &&
    gInterpAheadImplicitRun.pending == .scry p0 1 &&
    gInterpAheadImplicitRun.hasDriver &&
    !gInterpAheadImplicitRun.hasControlOwner &&
    gInterpAheadImplicitDone.pending == .none &&
    gInterpAheadImplicitDone.priority == p0 &&
    gInterpAheadImplicitDone.tasks.isEmpty
  -- 1a(iv). Open non-`sbaPaused` prompt (`.scry p0 1`):
  --         `drainPendingContinuations` stops immediately while `.scry p0 1` is open;
  --         `finishAndGrantPriority p1` preserves an existing `.driver (.receivePriority p2)`
  --         without clobbering it, while inserting `.driver (.receivePriority p1)` beneath
  --         `.driver .finishResolution` (which is not a control owner)!
  let gOpenNonSba :=
    (gWithLib.change (.pending (.scry p0 1))).pushTask (.driver (.receivePriority p2))
  let gOpenNonSbaDrained := gOpenNonSba.drainPendingContinuations
  let gOpenNonSbaFin := gOpenNonSba.finishAndGrantPriority p1
  let gOpenNonSbaFinDone :=
    mustApply gOpenNonSbaFin p0 (.scry #[(gWithLib.player p0).library.back!] #[])
  let gOpenNonSbaImplicit :=
    (gWithLib.change (.pending (.scry p0 1))).pushTask (.driver .finishResolution)
  let gOpenNonSbaImplicitFin := gOpenNonSbaImplicit.finishAndGrantPriority p1
  let gOpenNonSbaImplicitFinDone :=
    mustApply gOpenNonSbaImplicitFin p0 (.scry #[(gWithLib.player p0).library.back!] #[])
  let runtimeVsPostPromptOk :=
    gOpenNonSbaDrained.pending == .scry p0 1 &&
    gOpenNonSbaDrained.priority == p0 &&
    gOpenNonSbaFin.pending == .scry p0 1 &&
    gOpenNonSbaFin.queuedPriorityRecipient? == some p2 &&
    gOpenNonSbaFinDone.pending == .none &&
    gOpenNonSbaFinDone.priority == p2 &&
    gOpenNonSbaImplicitFin.pending == .scry p0 1 &&
    gOpenNonSbaImplicitFin.queuedPriorityRecipient? == some p1 &&
    gOpenNonSbaImplicitFinDone.pending == .none &&
    gOpenNonSbaImplicitFinDone.priority == p1
  mustHold "1a_interpWaitProbe" interpWaitProbeOk &&
  mustHold "1.replay" (replayOk #[gInterpAheadExplicitDone]) &&
  mustHold "1.replay" (replayOk #[gInterpAheadImplicitDone]) &&
  mustHold "1a_runtimeVsPostPrompt" runtimeVsPostPromptOk &&
  mustHold "1.replay" (replayOk #[gOpenNonSbaFinDone]) &&
  mustHold "1.replay" (replayOk #[gOpenNonSbaImplicitFinDone])

#guard
  -- 1a(v). Unified `.interp`, `.work (.shuffleThen ..)`, and `.work (.finishPostStep .afterTriggerTargetsChosen)`
  --        open their respective prompts while preserving an enclosing `.driver (.receivePriority p2)`:
  let gContInterpRun :=
    (gWithLib.pushTasks #[.interp scryWait, .driver (.receivePriority p2)]).runUntilIdleOrPrompt 0
  let gShuffleTwoRun :=
    (gWithLib.pushTasks #[.work (.shuffleThen p0 .none), .driver (.receivePriority p2)]).runUntilIdleOrPrompt 0
  let gTrigWaitRun :=
    let g1 := addPermanent g3 bear p1 p1
    let trigSrc := (g1.permanentsOf p1)[0]!
    let trigAb : TriggeredAbility :=
      TriggeredAbility.mkTrigger .thisEnters
        { targets := TargetSpec.creature, body := .life (.gain .you (.const 1)) }
    let g2 := g1.change (.enqueueWaitingTriggers #[{
      controller := p0, source := trigSrc, ability := trigAb, pattern := .thisEnters
    }])
    (g2.pushTasks #[
      .work (.finishPostStep .afterTriggerTargetsChosen),
      .driver (.receivePriority p2)
    ]).runUntilIdleOrPrompt 0
  let unifiedDrainAndTrigOk :=
    gContInterpRun.pending == .scry p0 1 &&
    gContInterpRun.queuedPriorityRecipient? == some p2 &&
    gShuffleTwoRun.pendingRandom?.isSome &&
    gShuffleTwoRun.queuedPriorityRecipient? == some p2 &&
    gTrigWaitRun.pending == .chooseTargets p0 &&
    gTrigWaitRun.queuedPriorityRecipient? == some p2
  -- 1a(vi). `ensureControlOwner` & `reverseProposedSpellCore?` preserve non-active caster `p1`
  --         when `.driver .finishResolution` (with or without `.work`) has no control owner,
  --         while respecting an existing explicit `.driver (.receivePriority p2)`.
  let gChImp0 := (g3.pushTask (.driver .finishResolution)).ensureControlOwner p1
  let gChImp0Run := gChImp0.runUntilIdleOrPrompt 0
  let gChImp1 :=
    (g3.pushTasks #[.work (.logMessage "after"), .driver .finishResolution]).ensureControlOwner p1
  let gChImp1Run := gChImp1.runUntilIdleOrPrompt 0
  let gChExp := (g3.pushTask (.driver (.receivePriority p2))).ensureControlOwner p1
  let gChExpRun := gChExp.runUntilIdleOrPrompt 0
  let gRevPaused :=
    let g0' :=
      ((gRev0.change (.pending (.chooseReplacement p0 #[dRidA, dRidB]))).pushTask
        (.driver .finishResolution)).pushProposalScope p1 (.spell true)
    g0'.change (.proposedSpell gRevProp.proposedSpell)
  let revImplOk :=
    match gRevPaused.reverseProposedSpellCore? (resumeContinuation := true) with
    | .ok (gR, _, _) => gR.queuedPriorityRecipient? == some p1
    | .error _ => false
  let implicitProposalOk :=
    gChImp0.queuedPriorityRecipient? == some p1 &&
    gChImp0Run.priority == p1 &&
    gChImp1.queuedPriorityRecipient? == some p1 &&
    gChImp1Run.priority == p1 &&
    gChImp1Run.log.contains "after" &&
    gChExp.queuedPriorityRecipient? == some p2 &&
    gChExpRun.priority == p2 &&
    revImplOk
  mustHold "1a_unifiedDrainAndTrig" unifiedDrainAndTrigOk &&
  mustHold "1a_implicitProposal" implicitProposalOk &&
  mustHold "1.replay" (replayOk #[gChImp0Run]) &&
  mustHold "1.replay" (replayOk #[gChImp1Run]) &&
  mustHold "1.replay" (replayOk #[gChExpRun])

#guard
  -- 1a(vii). Reversing a dead caster's proposal unwinds the delimited `.proposalScope` boundary
  --          (dropping speculative tasks above it), `finishResolutionChoice` reverses an orphaned
  --          proposal cleanly, and `.sbaFixpoint` + `.restorePending .none` flows into `.receivePriority p2`.
  let gDeadProp :=
    let g1 := (gRevProp.change (.pending .none)).record (GameEvent.playerLeftGame gRevProp.turnNumber p1)
    (g1.pushTasks #[
      .work (.finishProposedSpellCosts .finalize true),
      .work (.logMessage "SHOULD_NOT_RUN")
    ]).runUntilIdleOrPrompt 0
  let gDeadProp2 :=
    let g1 := (gRevProp.change (.pending .none)).record (GameEvent.playerLeftGame gRevProp.turnNumber p1)
    g1.finishResolutionChoice
  let gOuterDepthQueued :=
    g3.pushTasks #[
      .sbaFixpoint { departed := #[p1] },
      .work (.restorePending .none none #[] false),
      .driver (.receivePriority p2)
    ]
  let gOuterDepthRun := gOuterDepthQueued.runUntilIdleOrPrompt 0
  let stepCanReverseOk :=
    gDeadProp.proposedSpell.isNone &&
    !gDeadProp.hasProposalScope &&
    !gDeadProp.log.any (· == "SHOULD_NOT_RUN") &&
    gDeadProp2.proposedSpell.isNone &&
    !gDeadProp2.hasProposalScope &&
    gDeadProp2.priority == p2 &&
    gOuterDepthQueued.queuedPriorityRecipient? == some p2 &&
    gOuterDepthRun.pending == .none &&
    gOuterDepthRun.tasks.isEmpty &&
    gOuterDepthRun.priority == p2
  let gAfterTrigQueued :=
    g3.pushTasks #[.work (.logMessage "QUEUED_BEFORE_PRIO"), .driver (.receivePriority p1)]
  let gAfterTrigDone := gAfterTrigQueued.afterTriggerTargetsChosen
  let afterTrigOrderOk :=
    match logIdx? gAfterTrigQueued gAfterTrigDone "QUEUED_BEFORE_PRIO",
          prioIdx? gAfterTrigQueued gAfterTrigDone p1 with
    | some li, some pi => li < pi
    | _, _ => false
  mustHold "1a_stepCanReverse" stepCanReverseOk &&
  mustHold "1.replay" (replayOk #[gDeadProp]) &&
  mustHold "1.replay" (replayOk #[gDeadProp2]) &&
  mustHold "1.replay" (replayOk #[gOuterDepthRun]) &&
  mustHold "1b_afterTrigOrder" afterTrigOrderOk &&
  mustHold "1.replay" (replayOk #[gAfterTrigDone])

#guard
  let gStackTrig0 :=
    let g1 := addPermanent g3 bear p0 p0
    let bObj := (g1.permanentsOf p0)[0]!
    let tAb1 := TriggeredAbility.mkTrigger .thisEnters (Effect.gainLife 1)
    let tAb2 := TriggeredAbility.mkTrigger .thisEnters (Effect.gainLife 2)
    let g2 := g1.change (.enqueueWaitingTriggers #[
      { controller := p0, source := bObj, ability := tAb1, pattern := .thisEnters },
      { controller := p0, source := bObj, ability := tAb2, pattern := .thisEnters }
    ])
    let g3' := g2.change (.pending (.chooseTriggerToStack p0))
    g3'.pushTasks #[
      .work (.logMessage "QUEUED_BEFORE_STACK_TRIG_PRIO"),
      .driver (.receivePriority p1 .stackingTriggers)
    ]
  let gStackTrigDone :=
    match gStackTrig0.stackTriggers p0 #[0, 1] with
    | .ok g => g
    | .error _ => gStackTrig0
  let stackTrigOrderOk :=
    match logIdx? gStackTrig0 gStackTrigDone "QUEUED_BEFORE_STACK_TRIG_PRIO",
          prioIdx? gStackTrig0 gStackTrigDone p1 with
    | some li, some pi => li < pi
    | _, _ => false
  let gScrySplit0 :=
    (gWithLib.beginScry p0 1).pushTasks #[
      .work (.finishPostCast p0 false),
      .interp interpLogWait,
      .work (.logMessage "POST_OUTER")
    ]
  let gScrySplit1 := mustApply gScrySplit0 p0 (.scry #[] #[(gWithLib.player p0).library.back!])
  let scrySplitOk :=
    match gainIdx? gScrySplit0 gScrySplit1, logIdx? gScrySplit0 gScrySplit1 "POST_OUTER" with
    | some gi, some li => gi < li
    | _, _ => false
  let legDef : CardDef := {
    creature "P58i1 Legend" ManaCost.empty #[.hero] 2 2 with
    supertypes := #[.legendary]
  }
  let gLeg0 := addPermanent (addPermanent g3 legDef p0 p0) legDef p0 p0
  let legIds := (gLeg0.permanentsOf p0).map (·.id)
  let gLegPrompt :=
    (gLeg0.change (.pending (.chooseLegend p0 legDef.name legIds))).pushTasks #[
      .interp interpLogWait,
      .work (.logMessage "LEGEND_OUTER")
    ]
  let gLegDone := mustApply gLegPrompt p0 (.keepLegend legIds[0]!)
  let keepLegendOrderOk :=
    match gainIdx? gLegPrompt gLegDone, logIdx? gLegPrompt gLegDone "LEGEND_OUTER" with
    | some gi, some li => gi < li
    | _, _ => false
  mustHold "1b_stackTrigOrder" stackTrigOrderOk &&
  mustHold "1.replay" (replayOk #[gStackTrigDone]) &&
  mustHold "1b_scrySplit" scrySplitOk &&
  mustHold "1.replay" (replayOk #[gScrySplit1]) &&
  mustHold "1b_keepLegendOrder" keepLegendOrderOk &&
  mustHold "1.replay" (replayOk #[gLegDone])

#guard
  let gRestoreChoice0 :=
    g3.pushTasks #[
      .work (.restorePending (.resolveRandom (.chooseObject #[⟨99999⟩]))),
      .interp interpLogWait,
      .work (.logMessage "INLINE_OUTER"),
      .work (.logMessage "POPPED_OUTER")
    ]
  let gRestoreChoice1 := gRestoreChoice0.runUntilIdleOrPrompt 0
  let restoreOrderOk :=
    match gainIdx? gRestoreChoice0 gRestoreChoice1,
          logIdx? gRestoreChoice0 gRestoreChoice1 "INLINE_OUTER",
          logIdx? gRestoreChoice0 gRestoreChoice1 "POPPED_OUTER" with
    | some gi, some ii, some pi => gi < ii && ii < pi
    | _, _, _ => false
  -- `.turnFaceUp` outer work: queued `.work (.logMessage "TFU_OUTER")` runs cleanly
  -- after turning a face-down creature with Morph `{0}` face up!
  let morphZeroDef : CardDef := {
    creature "P58i1 FreeMorph" ManaCost.empty #[.shapeshifter] 2 2 with
    keywords := #[.morph {}]
  }
  let gTfu0 := addPermanent g3 morphZeroDef p0 p0
  let morphId := (gTfu0.permanentsOf p0).find? (·.name == morphZeroDef.name) |>.get!.id
  let gTfuFd :=
    (gTfu0.record (GameEvent.turnedFaceDown gTfu0.turnNumber (gTfu0.snapshot (gTfu0.object! morphId))
      (cause := testCause))).pushTask (.work (.logMessage "TFU_OUTER"))
  let gTfuDone := mustApply gTfuFd p0 (.activate morphId 0)
  let turnFaceUpOpenContOk :=
    !(gTfuDone.object! morphId).status.faceDown &&
    gTfuDone.log.any (· == "TFU_OUTER")
  mustHold "1b_restoreOrder" restoreOrderOk &&
  mustHold "1.replay" (replayOk #[gRestoreChoice1]) &&
  mustHold "1b_turnFaceUpOpenCont" turnFaceUpOpenContOk &&
  mustHold "1.replay" (replayOk #[gTfuDone])

end Part24G1

end Phase58Item1EventAlignment

/-! ### Phase 58 Item 2: `.playFromExile` emitter predicates, `hasPlayFromExileLoggedInSlice`
`batchEnd`/`preIdx`/bipartite `resolveSaturated`/pre-log `mkHistoricalGameAt`,
`isPlayFromExileDeferBoundaryLeaf` + `containsProposalReversal` + `emitExpiredPlayFromExileLogs`
boundary stop, `expireLeavingObjectEffectsWithLogs` live-emblem deferral, `playerLeavesGameCore`
`exileQueue` order, `createEffects` single-end reconciliation, CR 704.5d/e/q SBA & `keepLegend`
`deferPfe`, `Turns.untapStepPermanents` stun-pause, and remaining simultaneous move/counter loops -/
section Phase58Item2EventAlignment

namespace Part24G2

private def p0 : PlayerId := ⟨0⟩

private def p2 : PlayerId := ⟨2⟩

private def g3 := miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })

private def exCardDef : CardDef := { name := "P58i2 ExCard", types := #[.sorcery] }

#guard
  let srcADef : CardDef := { name := "P58i2 SrcA", types := #[.artifact] }
  let srcBDef : CardDef := { name := "P58i2 SrcB", types := #[.artifact] }
  -- 2a(i). Live-emblem `.playFromExile` deferral inside a batch + `pendingPfeCheck` flush:
  let gEmb0 := insertObject (addPermanent g3 srcADef p0 p0) exCardDef p0 .exile
  let srcAId := (gEmb0.permanentsOf p0).find? (·.name == srcADef.name) |>.get!.id
  let exCardId := (gEmb0.objects.find? (·.name == exCardDef.name)).get!.id
  let gEmb1 := gEmb0.createCommandObject p0 { name := "P58i2 Emblem", types := #[] }
  let embId := (gEmb1.objects.find? (·.name == "P58i2 Emblem")).get!.id
  let gEmb2 :=
    (gEmb1.createEffect (.gameRule (.commandEmblem embId) (.untilSourceLeaves srcAId))
      (cause := some testCause)).createEffect
      (.permission (some p0) (.playFromExile exCardId { player := p0 }) (.whileInZone embId .command))
      (cause := some testCause)
  let gEmbDeferred :=
    (gEmb2.change (.pending (.chooseReplacement p0 #[]))).expireLeavingObjectEffectsWithLogs
      (gEmb2.object! srcAId) (includeWhileSource := true)
  let pfeLogsDuringDefer :=
    (gEmbDeferred.log.extract gEmb2.log.size gEmbDeferred.log.size).filter
      (·.contains "can no longer be played from exile")
  let gEmbEmitted := (gEmbDeferred.change (.pending .none)).drainPendingContinuations
  let pfeLogsAfterEmit :=
    (gEmbEmitted.log.extract gEmb2.log.size gEmbEmitted.log.size).filter
      (·.contains "can no longer be played from exile")
  let emblemDeferOk :=
    pfeLogsDuringDefer.isEmpty &&
    gEmbDeferred.pendingPfeCheck.contains exCardId &&
    pfeLogsAfterEmit.size == 1 &&
    gEmbEmitted.pendingPfeCheck.isEmpty
  -- 2a(ii). Overlapping `.playFromExile` expirations across interleaved events in a single batch
  --         and idempotent re-flush:
  let gSlice0 :=
    insertObject (insertObject (addPermanent (addPermanent g3 srcADef p0 p0) srcBDef p0 p0)
      exCardDef p0 .exile)
      { exCardDef with name := "P58i2 ExCard2" } p0 .exile
  let sA := (gSlice0.permanentsOf p0).find? (·.name == srcADef.name) |>.get!.id
  let sB := (gSlice0.permanentsOf p0).find? (·.name == srcBDef.name) |>.get!.id
  let ex1 := (gSlice0.objects.find? (·.name == exCardDef.name)).get!.id
  let ex2 := (gSlice0.objects.find? (·.name == "P58i2 ExCard2")).get!.id
  let gSlice1 :=
    ((gSlice0.createEffect (.permission (some p0) (.playFromExile ex1 { player := p0 }) (.untilSourceLeaves sA))
        (cause := some testCause)).createEffect
      (.permission (some p0) (.playFromExile ex2 { player := p0 }) (.untilSourceLeaves sA))
        (cause := some testCause)).createEffect
      (.permission (some p0) (.playFromExile ex2 { player := p0 }) (.untilSourceLeaves sB))
        (cause := some testCause)
  let gSlice3 :=
    gSlice1.withBatch (some testCause) fun g =>
      let g := g.gainLife p0 1 (cause := some testCause)
      let g := g.logMsg "interleaved"
      let g := g.expireMatching (fun e => e.duration == .untilSourceLeaves sA) (cause := some testCause)
      let g := g.logMsg "between"
      g.expireMatching (fun e => e.duration == .untilSourceLeaves sB) (cause := some testCause)
  let gSlice4 := gSlice3.flushPendingPfeCheck
  let slicePfeLogs :=
    (gSlice3.log.extract gSlice1.log.size gSlice3.log.size).filter
      (·.contains "can no longer be played from exile")
  let sliceDedupLogs :=
    (gSlice4.log.extract gSlice3.log.size gSlice4.log.size).filter
      (·.contains "can no longer be played from exile")
  let sliceBipartiteOk :=
    slicePfeLogs.size == 2 && sliceDedupLogs.isEmpty
  mustHold "2a_emblemDefer" emblemDeferOk &&
  mustHold "2.replay" (replayOk #[gEmbDeferred]) &&
  mustHold "2.replay" (replayOk #[gEmbEmitted]) &&
  mustHold "2a_sliceBipartite" sliceBipartiteOk &&
  mustHold "2.replay" (replayOk #[gSlice3])

#guard
  let p1 : PlayerId := ⟨1⟩
  -- 2a(iv). `createEffects` reconciles control once at the end of a multi-effect batch, and
  --         `playerLeavesGameCore` processes `exileQueue` cleanly in order!
  let gCtrl0 := addPermanent g3 bear p0 p0
  let ctrlBearId := (gCtrl0.permanentsOf p0).find? (·.name == bear.name) |>.get!.id
  let gCtrl1 :=
    gCtrl0.createEffects #[
      .layered (.objects #[ctrlBearId]) (.control p1) .indefinite,
      .layered (.objects #[ctrlBearId]) (.control p0) .indefinite
    ] (cause := some testCause)
  let ctrlReturnLogs :=
    (gCtrl1.log.extract gCtrl0.log.size gCtrl1.log.size).filter (·.contains "control")
  let createEffectsBatchOk :=
    gCtrl1.controlledBy (gCtrl1.object! ctrlBearId) p0 && ctrlReturnLogs.isEmpty
  let gLeave0 := addPermanent (addPermanent g3 bear p0 p1) { bear with name := "P58i2 P1Ctrl" } p0 p1
  let (gLeave1, _, _) := gLeave0.playerLeavesGameCore p1
  let playerLeaveOk :=
    (gLeave1.player p1).leftTheGame &&
    (gLeave1.permanentsOf p1).isEmpty &&
    !(gLeave1.objects.any (fun o => o.owner == p0 && o.zone == .battlefield && gLeave1.controlledBy o p1))
  -- 2b(i). CR 704.5d/e/q SBA: token outside battlefield ceases to exist, +1/+1 & -1/-1 annihilate
  --        without ghost events on leaving creatures.
  let tokSbaDef : CardDef := {
    creature "P58i2 SbaTok" ManaCost.empty #[.goblin] 1 1 with
    isToken := true
  }
  let gSba0 := addPermanent (addPermanent g3 bear p0 p0) { bear with name := "P58i2 Bear2" } p0 p0
  let (gSbaT0, tokSba) := gSba0.createOneToken p0 tokSbaDef (cause := some testCause)
  let (gSbaT1, tokGyId) := gSbaT0.move tokSba.id (.graveyard p0) none (cause := some testCause)
  let b1 := (gSbaT1.permanentsOf p0).find? (·.name == bear.name) |>.get!.id
  let b2 := (gSbaT1.permanentsOf p0).find? (·.name == "P58i2 Bear2") |>.get!.id
  let gSba1 :=
    ((gSbaT1.recordPutCounters b1 .plusOnePlusOne 2 (cause := some testCause)).recordPutCounters
      b1 .minusOneMinusOne 2 (cause := some testCause)).recordPutCounters
      b2 .minusOneMinusOne 2 (cause := some testCause)
  let gSbaAfter := gSba1.checkSBA
  let sbaOk :=
    (gSbaAfter.findObject? b1).any (fun o => o.isOnBattlefield && o.status.plusOnePlusOne == 0 && o.status.minusOneMinusOne == 0) &&
    !(gSbaAfter.findObject? b2).any (·.isOnBattlefield) &&
    (gSbaAfter.findObject? tokGyId).isNone
  -- 2b(ii). `Turns.untapStepPermanents` defers `.playFromExile` and removes stun counter cleanly;
  --         `Interpreter.execCounterOp` removes multiple counter kinds per permanent via `recordRemoveCountersMulti`.
  let gUntap0 :=
    insertObject (addPermanent (addPermanent g3 bear p0 p0) { bear with name := "P58i2 Untap2" } p0 p0)
      exCardDef p0 .exile
  let u1 := (gUntap0.permanentsOf p0).find? (·.name == bear.name) |>.get!.id
  let u2 := (gUntap0.permanentsOf p0).find? (·.name == "P58i2 Untap2") |>.get!.id
  let gUntap1 :=
    ((gUntap0.record (GameEvent.tapped gUntap0.turnNumber (gUntap0.snapshot (gUntap0.object! u1)) true (cause := testCause))).record
      (GameEvent.tapped gUntap0.turnNumber (gUntap0.snapshot (gUntap0.object! u2)) true (cause := testCause))).recordPutCounters
      u1 .stun 1 (cause := some testCause)
  let gUntapDone := gUntap1.untapStepPermanents #[u1, u2]
  let untapStunOk :=
    (gUntapDone.object! u1).status.tapped &&
    (gUntapDone.object! u1).status.stun == 0 &&
    !(gUntapDone.object! u2).status.tapped
  let gCtrOp0 :=
    (gUntap0.recordPutCounters u1 .plusOnePlusOne 1 (cause := some testCause)).recordPutCounters
      u1 .shield 1 (cause := some testCause)
  let gCtrOp1 :=
    gCtrOp0.applyUnified p0
      { body := .permanent (.modifyCounters (.remove none .anyNumber true) .this) } #[]
      (sourceId := some u1)
  let ctrOpOk :=
    (gCtrOp1.object! u1).status.plusOnePlusOne == 0 &&
    (gCtrOp1.object! u1).status.shield == 0
  -- 2b(iii). Simultaneous move loops (`discardHandIdsLoop`, `millCardsLoop`) complete cleanly
  --          with deferred `.playFromExile` logging.
  let gDiscLoop0 := insertObject (insertObject g3 bear p0 (.hand p0)) { bear with name := "P58i2 BearHand2" } p0 (.hand p0)
  let hand2 := (gDiscLoop0.player p0).hand
  let gDiscLoop1 := gDiscLoop0.discardHandIdsLoop p0 hand2 (logEach := true) (cause := some testCause)
  let gMillLoop0 := insertObject (insertObject g3 bear p0 (.library p0)) { bear with name := "P58i2 BearLib2" } p0 (.library p0)
  let lib2 := (gMillLoop0.player p0).library
  let gMillLoop1 := gMillLoop0.millCardsLoop p0 lib2 (cause := some testCause)
  let simLoopsOk :=
    (gDiscLoop1.player p0).hand.isEmpty &&
    (gMillLoop1.player p0).library.isEmpty
  mustHold "2a_createEffectsBatch" createEffectsBatchOk &&
  mustHold "2.replay" (replayOk #[gCtrl1]) &&
  mustHold "2a_playerLeave" playerLeaveOk &&
  mustHold "2.replay" (replayOk #[gLeave1]) &&
  mustHold "2b_sba" sbaOk &&
  mustHold "2.replay" (replayOk #[gSbaAfter]) &&
  mustHold "2b_untapStun" untapStunOk &&
  mustHold "2.replay" (replayOk #[gUntapDone]) &&
  mustHold "2b_ctrOp" ctrOpOk &&
  mustHold "2.replay" (replayOk #[gCtrOp1]) &&
  mustHold "2b_simLoops" simLoopsOk &&
  mustHold "2.replay" (replayOk #[gDiscLoop1]) &&
  mustHold "2.replay" (replayOk #[gMillLoop1])

end Part24G2

end Phase58Item2EventAlignment

/-! ### Phase 58 Item 3: Layer 6 `ownUncondDelta.rem`/`grantedDelta.rem` & fast paths (self-static,
attached-host non-attached-scope, transitive `.grantStatic`, `hasKwDepAttStatic`, stack-spell Layer-6),
Layer-6 Cascade & cumulative Extort, `mkHistoricalGameAt` & `wasPreparedAtDeparture?` designation LKI,
`Turns` self-`untilNextTurnOf` & `Damage.replaceDamage` duplicate `.protectionFrom .everything` &
`.subtype (.fromStep v)` & Hexproof from quality, `.nthResolutionThisTurn` cross-source /
`.scriedThisTurn` departed player / `.manaSpent` copy & bound, and face-down exile
`actualPrintedManaCost?` / `playManaCost` `cardForCaster` / `spellFaceView` `.stack` + Layer-6
keywords / card-type & cumulative Affinity -/
section Phase58Item3EventAlignment

namespace Part24G3

private def p0 : PlayerId := ⟨0⟩

private def p2 : PlayerId := ⟨2⟩

private def g3 := miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })

private def srcA3Def : CardDef := { name := "P58i3 SrcA", types := #[.artifact] }

-- 3a(i) & 3a(ii). Layer 6:
--   - `ownUncondDelta.rem` (self-static removing own printed keyword) honored!
--   - `grantedDelta.rem` (active-effect `.loseIndestructible` / `.all` removal at timestamp) honored!
--   - self-applied `.continuous` static (`src.id == o.id`) honored by fast paths!
--   - non-attached-host static on an attached Aura honored by fast paths!
--   - `hasKwDepAttStatic` (attached Aura with keyword-dependent condition) honored by fast paths!
--   - transitive `.grantStatic` from a peer granting a Layer-6 static honored!
--   - battlefield peer / command emblem Layer-6 static applying to a stack spell honored!
private def selfRemDef : CardDef := {
  creature "P58i3 SelfRem" ManaCost.empty #[.human] 2 2 with
  keywords := #[Keyword.flying]
  staticAbilities := #[
    .continuous none { zones := .battlefield, pred := .sameAs .this }
      .loseAllAbilities
  ]
}

private def selfGrantDef : CardDef := {
  creature "P58i3 SelfGrant" ManaCost.empty #[.human] 2 2 with
  staticAbilities := #[
    .continuous none { zones := .battlefield, pred := .sameAs .this }
      (.grantKeywords #[Keyword.vigilance])
  ]
}

private def auraGlobalDef : CardDef := {
  name := "P58i3 GlobalAura"
  types := #[.enchantment]
  subtypes := #[.aura]
  staticAbilities := #[
    .continuous none
      { zones := .battlefield, pred := .all #[.hasType .creature, .controlledBy .you] }
      (.grantKeywords #[Keyword.trample]),
    .continuous
      (some (.forAll .attachedHost (.hasKeyword (.simple .vigilance))))
      { zones := .battlefield, pred := .sameAs .attachedHost }
      (.grantKeywords #[Keyword.reach])
  ]
}

private def peerGrantStaticDef : CardDef := {
  name := "P58i3 PeerGrantStatic"
  types := #[.enchantment]
  staticAbilities := #[
    .continuous none
      { zones := .battlefield, pred := .all #[.hasType .artifact, .controlledBy .you] }
      (.grantStatic #[
        .continuous none
          { zones := .battlefield, pred := .all #[.hasType .creature, .controlledBy .you] }
          (.grantKeywords #[Keyword.haste])
      ])
  ]
}

private def gL6_0 :=
  addPermanent
    (addPermanent
      (addPermanent
        (addPermanent (addPermanent g3 selfRemDef p0 p0) selfGrantDef p0 p0)
        auraGlobalDef p0 p0)
      srcA3Def p0 p0)
    peerGrantStaticDef p0 p0

private def selfGrantId := (gL6_0.permanentsOf p0).find? (·.name == selfGrantDef.name) |>.get!.id

private def auraId := (gL6_0.permanentsOf p0).find? (·.name == auraGlobalDef.name) |>.get!.id

-- Attach `auraGlobalDef` to `selfGrantId` via `GameEvent.attached`:
private def gL6_1 :=
  gL6_0.record (GameEvent.attached gL6_0.turnNumber (gL6_0.snapshot (gL6_0.object! auraId))
    selfGrantId (cause := testCause))

-- Test `grantedDelta.rem`: grant indestructible via active effect, then remove via `.loseIndestructible`:
private def gL6_2 :=
  (gL6_1.createEffect
    (.layered (.objects #[selfGrantId]) (.abilities { keywords := #[Keyword.indestructible] } .none) .indefinite)
    (cause := some testCause)).createEffect
    (.layered (.objects #[selfGrantId]) (.abilities {} .loseIndestructible) .indefinite)
    (cause := some testCause)

-- Also test stack-spell Layer-6 grant from a command-zone emblem:
private def stackSpellDef : CardDef := {
  name := "P58i3 StackSpell"
  manaCost := { symbols := #[.colored .red] }
  types := #[.instant]
  spellAbility := some { effect := Effect.gainLife 1 }
}

private def stackEmblemDef : CardDef := {
  name := "P58i3 StackEmblem"
  types := #[]
  staticAbilities := #[
    .continuous none
      { zones := { zones := #[.stack], owner := .ofPlayer .you }, pred := .hasType .instant }
      (.grantKeywords #[Keyword.cascade])
  ]
}

private def gL6_3 :=
  insertObject (gL6_2.createCommandObject p0 stackEmblemDef) stackSpellDef p0 .stack

private def stackSpellObj := (gL6_3.objects.find? (·.name == stackSpellDef.name)).get!

-- 3a(iii). Layer-6 Cascade (via emblem above!) & cumulative Extort (two Extort instances -> 2 triggers):
private def extortDef : CardDef := {
  creature "P58i3 DoubleExtort" ManaCost.empty #[.cleric] 2 2 with
  keywords := #[Keyword.extort, Keyword.extort]
}

private def gExt0 := insertObject (addPermanent gL6_3 extortDef p0 p0)
  { name := "P58i3 CastMe", manaCost := ManaCost.empty, types := #[.instant],
    spellAbility := some { effect := Effect.gainLife 1 } } p0 (.hand p0)

private def castMeId := (gExt0.player p0).hand.back!

private def gExt1 := mustApply gExt0 p0 (.cast castMeId)

private def spellView := EvalExpr.spellFaceView gL6_3 stackSpellObj stackSpellDef p0 (stackSpellDef.manaCost.manaValue)

#guard
  let selfRemId := (gL6_0.permanentsOf p0).find? (·.name == selfRemDef.name) |>.get!.id
  let layer6Ok :=
    mustHold "3a_l6_selfRem" (!gL6_2.hasSimpleKeyword (gL6_2.object! selfRemId) .flying) &&
    mustHold "3a_l6_selfGrant" (gL6_2.hasSimpleKeyword (gL6_2.object! selfGrantId) .vigilance) &&
    mustHold "3a_l6_auraGlobal" (gL6_2.hasSimpleKeyword (gL6_2.object! selfGrantId) .trample) &&
    mustHold "3a_l6_auraKwDep" (gL6_2.hasSimpleKeyword (gL6_2.object! selfGrantId) .reach) &&
    mustHold "3a_l6_peerGrantStatic" (gL6_2.hasSimpleKeyword (gL6_2.object! selfGrantId) .haste) &&
    mustHold "3a_l6_grantedRem" (!gL6_2.hasSimpleKeyword (gL6_2.object! selfGrantId) .indestructible) &&
    mustHold "3a_l6_stackEmblem" (KeywordAbility.cascadeCount (gL6_3.currentKeywords stackSpellObj) == 1)
  mustHold "3a_layer6" layer6Ok

#guard
  let extortTrigCount :=
    gExt1.waitingTriggers.foldl (fun acc w =>
      if w.source.name == extortDef.name then acc + 1 else acc) 0
  mustHold "3a_cascadeExtort" (extortTrigCount == 2)

#guard
  let cascadeTrigCount :=
    gExt1.waitingTriggers.foldl (fun acc w =>
      if w.source.name == "P58i3 CastMe" then acc + 1 else acc) 0
  mustHold "3a_cascadeExtort" (cascadeTrigCount == 1) &&
  mustHold "3.replay" (replayOk #[gExt1])

#guard
  -- 3a(iv). Designation LKI: `wasPreparedAtDeparture?` returns `none` when no entry/designation
  --         event exists, preserving `eo.prepared` on pre-log snapshots in `damageSourceFromSnapshot`,
  --         AND `mkHistoricalGameAt` preserves `status.prepared` across `copiable.isSome` entries!
  let preLogPrepEo : EventObject := {
    id := some ⟨77777⟩
    name := "P58i3 PreLogPrep"
    owner := p0
    controller := some p0
    types := #[.creature]
    prepared := true
  }
  let snapRestored := g3.damageSourceFromSnapshot preLogPrepEo
  let gPrep0 := addPermanent g3 bear p0 p0
  let prepId := (gPrep0.permanentsOf p0).find? (·.name == bear.name) |>.get!.id
  let gPrep1 :=
    gPrep0.record (GameEvent.designation gPrep0.turnNumber (gPrep0.snapshot (gPrep0.object! prepId))
      .prepared true (cause := testCause))
  let designationLkiOk :=
    g3.wasPreparedAtDeparture? ⟨77777⟩ == none &&
    snapRestored.status.prepared &&
    (gPrep1.findObject? prepId).any (·.status.prepared)
  mustHold "3a_designationLki" designationLkiOk &&
  mustHold "3.replay" (replayOk #[gPrep1])

#guard
  let p1 : PlayerId := ⟨1⟩
  -- 3b(i). Player protection & Hexproof from quality:
  --   - Self-`untilNextTurnOf` `.protectionFrom` survives `expireUntilTurnCommandEffects`,
  --     and logs CR 800.4m expiry on departure in `expireUntilNextTurnEffects`;
  --   - `Damage.replaceDamage` does NOT produce duplicate prevention candidates for `.protectionFrom .everything`;
  --   - `Interpreter.applyRuleMod` resolves `.protectionFrom (.subtype (.fromStep v))`;
  --   - `KeywordAbility.hexproof (some q)` & `PlayerRule.hexproof who (some q)` enforced!
  let gProt0 :=
    g3.createEffect (.playerRule p0 (.protectionFrom .everything) (.untilNextTurnOf p0))
      (cause := some testCause)
  let gProtAfterCmd := gProt0.expireUntilTurnCommandEffects p0
  let gProtDmg := gProtAfterCmd.dealDamageToPlayer p0 3 (source := none) (cause := some testCause)
  let gProtLeave := gProtAfterCmd.expireUntilNextTurnEffects p0
  let gProtStep0 :=
    g3.changes #[
      .pushContinuationFrame {
        stepEnv := #[(⟨1⟩, { chosenSubtype? := some .goblin, succeeded := true })]
      }
    ]
  let gProtStep1 :=
    gProtStep0.applyUnified p0
      { body := .installEffect (.applyRule .untilEndOfTurn
          (.player (.protectionFrom .you (.subtype (.fromStep ⟨1⟩))))) } #[]
  let redGoblinDef : CardDef := {
    creature "P58i3 RedGoblin" { symbols := #[.colored .red] } #[.goblin] 1 1 with
    colorIndicator := some (ColorSet.singleton .red)
  }
  let blueBearDef : CardDef := {
    creature "P58i3 BlueBear" { symbols := #[.colored .blue] } #[.bear] 2 2 with
    colorIndicator := some (ColorSet.singleton .blue)
  }
  let hexRedDef : CardDef := {
    creature "P58i3 HexRed" ManaCost.empty #[.knight] 2 2 with
    keywords := #[.hexproof (some (.color (.literal .red)))]
  }
  let playerHexRedEmblem : CardDef := {
    name := "P58i3 PlayerHexRedEmblem"
    types := #[]
    staticAbilities := #[
      .ruleModifying none (.player (.hexproof .you (some (.color (.literal .red)))))
    ]
  }
  let gHex0 :=
    addPermanent
      (addPermanent
        (addPermanent (gProtStep1.createCommandObject p0 playerHexRedEmblem) hexRedDef p0 p0)
        redGoblinDef p1 p1)
      blueBearDef p1 p1
  let hexRedObj := (gHex0.permanentsOf p0).find? (·.name == hexRedDef.name) |>.get!
  let redGobObj := (gHex0.permanentsOf p1).find? (·.name == redGoblinDef.name) |>.get!
  let blueBearObj := (gHex0.permanentsOf p1).find? (·.name == blueBearDef.name) |>.get!
  let protAndHexOk :=
    gProtAfterCmd.protectionFromEverything p0 &&
    gProtDmg.pending == .none &&
    (gProtDmg.player p0).life == (gProtAfterCmd.player p0).life &&
    (gProtLeave.log.extract gProtAfterCmd.log.size gProtLeave.log.size).any
      (·.contains "protection") &&
    gHex0.playerProtectedFrom p0 (some redGobObj) &&
    !gHex0.playerProtectedFrom p0 (some blueBearObj) &&
    !gHex0.canBeTargetedBy p1 hexRedObj (some redGobObj.id) &&
    gHex0.canBeTargetedBy p1 hexRedObj (some blueBearObj.id) &&
    !gHex0.playerCanBeTargetedBy p1 p0 (some redGobObj.id) &&
    gHex0.playerCanBeTargetedBy p1 p0 (some blueBearObj.id)
  mustHold "3b_protAndHex" protAndHexOk &&
  mustHold "3.replay" (replayOk #[gProtAfterCmd]) &&
  mustHold "3.replay" (replayOk #[gProtDmg]) &&
  mustHold "3.replay" (replayOk #[gProtLeave]) &&
  mustHold "3.replay" (replayOk #[gProtStep1]) &&
  mustHold "3.replay" (replayOk #[gHex0])

#guard
  -- 3b(ii). `.nthResolutionThisTurn` cross-source check, `.scriedThisTurn` departed player,
  --         and `.manaSpent` returning 0 for an uncast stack copy!
  let gScryDep :=
    (g3.record (GameEvent.looked g3.turnNumber p2 1)).record
      (GameEvent.playerLeftGame g3.turnNumber p2)
  let scryDepHolds :=
    EvalExpr.evalCondition gScryDep { controller := p0 }
      (.turnHistory (.scriedThisTurn { relation := .anyPlayer, pred := .any }))
  let gNth0 := addPermanent (addPermanent g3 bear p0 p0) { bear with name := "P58i3 OtherSrc" } p0 p0
  let src1 := (gNth0.permanentsOf p0).find? (·.name == bear.name) |>.get!.id
  let src2 := (gNth0.permanentsOf p0).find? (·.name == "P58i3 OtherSrc") |>.get!.id
  let trig0 : TriggeredAbility := TriggeredAbility.mkTrigger .thisEnters (Effect.gainLife 1)
  let trig1 : TriggeredAbility := TriggeredAbility.mkTrigger .thisAttacks (Effect.gainLife 1)
  let gNth1 :=
    (gNth0.record (GameEvent.rules gNth0.turnNumber
      (.stackObject (.resolved (gNth0.snapshot (gNth0.object! src1)) 1 (some src1) (some trig0))) testCause)).putTriggerBatch
      #[{ controller := p0, source := gNth0.object! src2, ability := trig1, pattern := .thisAttacks }]
  let abOnStackId := gNth1.stack.back!.objectId
  let gNth2 := gNth1.change (.resolvingAbility (some abOnStackId))
  let nthOtherSourceOk :=
    -- Resolving `src2`'s `trig1` must NOT filter `src1`'s `.nthResolutionThisTurn 1` by `trig1`!
    EvalExpr.evalCondition gNth2 { controller := p0, sourceId := some src1 }
      (.turnHistory (.nthResolutionThisTurn 1))
  let copySpellId : ObjectId := ⟨88881⟩
  let copySpellEo : EventObject := {
    id := some copySpellId, name := "P58i3 StackCopy", owner := p0, controller := some p0,
    types := #[.instant], zone := .stack, isCopy := true
  }
  let gCopySpent :=
    (g3.record (GameEvent.rules g3.turnNumber (.stackObject (.copied src1 copySpellEo p0)) testCause)).record
      (GameEvent.rules g3.turnNumber (.player (.manaSpent p0 #[{ mana := .colored .red }] (some copySpellId))) testCause)
  let manaSpentCopyZero :=
    EvalExpr.evalValue gCopySpent { controller := p0, sourceId := some copySpellId } (.manaSpent .this) == 0
  let historyFixesOk := scryDepHolds && nthOtherSourceOk && manaSpentCopyZero
  -- 3b(iii). Face-down exiled card (`actualPrintedManaCost?` / `actualCastManaValue` / `playManaCost`
  --          with `withoutManaCost` & `cardForCaster` Layer-5 color static), `spellFaceView` `.stack`
  --          + Layer-6 keywords, and card-type & cumulative Affinity in `Costs.evalSpellCostMods`:
  let fdCardDef : CardDef := {
    name := "P58i3 FdExileSpell"
    manaCost := { symbols := #[.generic 3, .colored .red] }
    types := #[.sorcery]
    spellAbility := some { effect := Effect.gainLife 1 }
  }
  let gFd0 := insertObject g3 fdCardDef p0 .exile
  let fdId := (gFd0.objects.find? (·.name == fdCardDef.name)).get!.id
  let gFd1 :=
    (gFd0.record (GameEvent.turnedFaceDown gFd0.turnNumber (gFd0.snapshot (gFd0.object! fdId))
      (cause := testCause))).createEffect
      (.permission (some p0) (.playFromExile fdId { player := p0, withoutManaCost := true }) .untilEndOfTurn)
      (cause := some testCause)
  let fdObj := gFd1.object! fdId
  let fdCostFree := gFd1.playManaCost { fdObj with controller := some p0 } (gFd1.unmaskedCopiableValues fdObj)
  -- Layer-5 color-changing static affecting a spell on the stack + blue-spell cost reducer:
  let painterBlueDef : CardDef := {
    name := "P58i3 PainterBlue"
    types := #[.artifact]
    staticAbilities := #[
      .continuous none
        { zones := { zones := #[.stack], owner := .ofPlayer .you }, pred := .anyObject }
        (.modifyColors { mode := .add, colors := ColorSet.singleton .blue }),
      .costModifier none
        (.spells .you (.hasColor (.literal .blue)))
        (.reduceGeneric (.const 2))
    ]
  }
  let gColorCost0 := insertObject (addPermanent g3 painterBlueDef p0 p0) fdCardDef p0 (.hand p0)
  let colorCostObj := (gColorCost0.objects.find? (·.name == fdCardDef.name)).get!
  let colorCostReduced := gColorCost0.playManaCost colorCostObj fdCardDef
  mustHold "3b_historyFixes" historyFixesOk &&
  mustHold "3.replay" (replayOk #[gScryDep]) &&
  mustHold "3.replay" (replayOk #[gNth2]) &&
  mustHold "3.replay" (replayOk #[gCopySpent]) &&
  mustHold "3b_fdAndAff" (mustHold "3b_fd_printedMc" (gFd1.actualPrintedManaCost? fdObj fdCardDef == some fdCardDef.manaCost)) &&
  mustHold "3b_fdAndAff" (mustHold "3b_fd_mv" (gFd1.actualCastManaValue fdObj fdCardDef == 4)) &&
  mustHold "3b_fdAndAff" (mustHold "3b_fd_free" (fdCostFree == { symbols := #[.generic 0] })) &&
  mustHold "3.replay" (replayOk #[gFd1]) &&
  mustHold "3b_fdAndAff" (mustHold "3b_colorCost" (colorCostReduced == { symbols := #[.generic 1, .colored .red] })) &&
  mustHold "3.replay" (replayOk #[gColorCost0])

#guard
  let srcB3Def : CardDef := { name := "P58i3 SrcB", types := #[.artifact] }
  let affCardDef : CardDef := {
    name := "P58i3 DoubleAffArt"
    manaCost := { symbols := #[.generic 4, .colored .blue] }
    types := #[.sorcery]
    keywords := #[
      .affinity { zones := .battlefield, pred := .hasType .artifact },
      .affinity { zones := .battlefield, pred := .hasType .artifact }
    ]
    spellAbility := some { effect := Effect.gainLife 1 }
  }
  let gAff0 :=
    insertObject (addPermanent (addPermanent g3 srcA3Def p0 p0) srcB3Def p0 p0) affCardDef p0 (.hand p0)
  let affObj := (gAff0.objects.find? (·.name == affCardDef.name)).get!
  -- 2 artifacts on battlefield * 2 Affinity for artifacts instances = 4 generic reduction -> `{U}`!
  let affCost := gAff0.playManaCost { affObj with controller := some p0 } affCardDef
  mustHold "3b_fdAndAff" (mustHold "3b_affCost" (affCost == { symbols := #[.colored .blue] })) &&
  mustHold "3.replay" (replayOk #[gAff0])

#guard
  let spellViewIsSpell :=
    EvalExpr.evalObjectPred gL6_3 { controller := p0 } spellView (.isKind .spell)
  mustHold "3b_fdAndAff" (mustHold "3b_spellViewSpell" spellViewIsSpell)

#guard
  let spellViewZoneAndKwOk :=
    match spellView with
    | .lki eo => eo.zone == .stack && KeywordAbility.cascadeCount eo.keywords == 1
    | _ => false
  mustHold "3b_fdAndAff" (mustHold "3b_spellViewZoneKw" spellViewZoneAndKwOk) &&
  mustHold "3.replay" (replayOk #[gL6_3])

end Part24G3

end Phase58Item3EventAlignment

/-! ### Phase 58 Item 4: Hybrid/twobrid `ManaPool.payUnits?`/`coveredMana`, `{X}` `isPlainTap`,
`tapChoicesForSource` multi-ability permanent, unprojected mana-ability `CostItem`s, same-permanent
non-plain chaining & `zemoOk`, `mayPlayLand` cast-only exclusion, non-card guards (`copyAndCast`,
`.reveal`, `discardNonlandFrom`, `.mayCastExiledElseDamage`, `graveyardCardsNamed`), and
`defaultChoiceAction` (`.extrapolateReveal`, `.mayPutMilledPermanent`, `.mayTapSourceThen`) -/
section Phase58Item4EventAlignment

namespace Part24G4

private def p0 : PlayerId := ⟨0⟩

private def g0 := emptyHand miniAfterDraw p0

#guard
  -- 4a(i). Hybrid/twobrid `ManaPool.payUnits?` & `coveredMana` exact backtracking solver:
  let poolBG : ManaPool := { units := #[{ mana := .colored .black }, { mana := .colored .green }] }
  let costHybridB : ManaCost := { symbols := #[.hybrid .black .green, .colored .black] }
  let poolWU : ManaPool := { units := #[{ mana := .colored .white }, { mana := .colored .blue }] }
  let costHybridOverlap : ManaCost := { symbols := #[.hybrid .white .blue, .hybrid .white .black] }
  let poolWCC : ManaPool := { units := #[{ mana := .colored .white }, { mana := .colorless }, { mana := .colorless }] }
  let costTwobridW : ManaCost := { symbols := #[.twobrid .white, .colored .white] }
  let poolWC : ManaPool := { units := #[{ mana := .colored .white }, { mana := .colorless }] }
  let hybridSolverOk :=
    (poolBG.payUnits? costHybridB).isSome &&
    poolBG.coveredMana costHybridB == 2 &&
    (poolWU.payUnits? costHybridOverlap).isSome &&
    poolWU.coveredMana costHybridOverlap == 2 &&
    (poolWCC.payUnits? costTwobridW).isSome &&
    poolWCC.coveredMana costTwobridW == 3 &&
    (poolWC.payUnits? costTwobridW).isNone
  -- 4a(ii) & 4a(iv). `{X}, {T}: Add {G}` and unprojected `CostItem`s (`.putCounters`):
  let xManaDef : CardDef := {
    name := "P58i4 XMana"
    types := #[.artifact]
    activatedAbilities := #[{
      cost := CostSpec.ofItems #[.mana { symbols := #[.x] }, .tapSelf]
      effect := Effect.addMana #[.colored .green]
    }]
  }
  let unprojManaDef : CardDef := {
    name := "P58i4 UnprojMana"
    types := #[.artifact]
    activatedAbilities := #[{
      cost := CostSpec.ofItems #[.tapSelf, .putCounters (.const 1) .charge .self]
      effect := Effect.addMana #[.colored .green]
    }]
  }
  let gMana0 := addPermanent (addPermanent g0 xManaDef p0 p0) unprojManaDef p0 p0
  let xManaObj := (gMana0.permanentsOf p0).find? (·.name == xManaDef.name) |>.get!
  let unprojObj := (gMana0.permanentsOf p0).find? (·.name == unprojManaDef.name) |>.get!
  let xDef := (gMana0.manaAbilityDefs xManaObj)[0]!
  let unprojDef := (gMana0.manaAbilityDefs unprojObj)[0]!
  let xAndUnprojOk :=
    !xDef.isPlainTap &&
    !gMana0.isPlainTapManaAbilityDef p0 xManaObj xDef &&
    !gMana0.manaAbilityDefUsable p0 xManaObj xDef &&
    (gMana0.manaAbilityIndexFor xManaObj (.colored .green) (plainOnly := false)).isNone &&
    !(gMana0.activateManaAbility p0 xManaObj.id 0 #[.colored .green]).isOk &&
    unprojDef.hasUnmodeledCostItem &&
    !unprojDef.isPlainTap &&
    !gMana0.manaAbilityDefUsable p0 unprojObj unprojDef &&
    (gMana0.manaAbilityIndexFor unprojObj (.colored .green) (plainOnly := false)).isNone &&
    !(gMana0.activateManaAbility p0 unprojObj.id 0 #[.colored .green]).isOk
  mustHold "4a_hybridSolver" hybridSolverOk &&
  mustHold "4a_xAndUnproj" xAndUnprojOk &&
  mustHold "4.replay" (replayOk #[gMana0])

#guard
  -- 4a(iii). `tapChoicesForSource` enumerates multiple plain `{T}` abilities on one permanent
  --          without collapsing restricted 2-mana behind unrestricted 1-mana:
  let multiTapDef : CardDef := {
    name := "P58i4 MultiTap"
    types := #[.artifact]
    activatedAbilities := #[
      { cost := CostSpec.ofItems #[.tapSelf]
        effect := Effect.addMana #[.colored .green] },
      { cost := CostSpec.ofItems #[.tapSelf]
        effect := { body := .player (.addMana .you {
          spec := ManaSpec.fixed #[.colored .green, .colored .green]
          restriction := some (.onlyForSpells (.hasType .creature))
        }) } }
    ]
  }
  let gMultiTap := addPermanent g0 multiTapDef p0 p0
  let mtObj := (gMultiTap.permanentsOf p0).find? (·.name == multiTapDef.name) |>.get!
  let creatureSpend : ManaSpend := { spell := true, types := #[.creature] }
  let choices :=
    gMultiTap.tapChoicesForSource mtObj #[.colored .green]
      { symbols := #[.colored .green, .colored .green] } (spend := creatureSpend)
  let canPayGGCreature :=
    gMultiTap.canPayFromSources {} { symbols := #[.colored .green, .colored .green] }
      [(mtObj, #[.colored .green])] creatureSpend
  let multiTapOk :=
    choices.size == 2 &&
    choices.any (fun ch => ch.baseAdded == #[.colored .green, .colored .green]) &&
    canPayGGCreature
  -- 4a(v). Same-permanent non-plain chaining (`Pay 1 life: Add {G}` -> `{G}: Add {R}`) &
  --        non-black `canPayExileManaSymbols`:
  let chainPermDef : CardDef := {
    name := "P58i4 ChainPerm"
    types := #[.artifact]
    activatedAbilities := #[
      { cost := CostSpec.ofItems #[.payLife (.const 1)]
        effect := Effect.addMana #[.colored .green] },
      { cost := CostSpec.ofItems #[.mana { symbols := #[.colored .green] }]
        effect := Effect.addMana #[.colored .red] }
    ]
  }
  let gChainPerm := addPermanent g0 chainPermDef p0 p0
  let redPipsDef : CardDef := {
    name := "P58i4 RedPips"
    manaCost := { symbols := #[.colored .red, .colored .red, .colored .red] }
    types := #[.sorcery]
  }
  let gExSym := insertObject gChainPerm redPipsDef p0 (.graveyard p0)
  let chainPermId := (gExSym.permanentsOf p0).find? (·.name == chainPermDef.name) |>.get!.id
  let samePermChainOk :=
    gChainPerm.hasUsableNonPlainManaAbility p0 &&
    gExSym.canPayExileManaSymbols p0 chainPermId (some .red) 3 .anyObject &&
    !gExSym.canPayExileManaSymbols p0 chainPermId (some .black) 3 .anyObject
  mustHold "4a_multiTap" multiTapOk &&
  mustHold "4.replay" (replayOk #[gMultiTap]) &&
  mustHold "4a_samePermChain" samePermChainOk &&
  mustHold "4.replay" (replayOk #[gChainPerm])

#guard
  -- 4b(i). `mayPlayLand` excludes cast-only permissions (Elven Chorus creature-only library top,
  --        flashback, `withoutManaCost` exile permission):
  let elvenDef : CardDef := {
    name := "P58i4 ElvenPerm"
    types := #[.enchantment]
    staticAbilities := #[
      .ruleModifying none (.play (.mayPlayFrom .you .library (.hasType .creature) false false false false))
    ]
  }
  let dryadArborDef : CardDef := {
    name := "P58i4 DryadArbor"
    types := #[.land, .creature]
    subtypes := #[.forest, .dryad]
    power := some (.fixed 1)
    toughness := some (.fixed 1)
  }
  let gLand0 :=
    insertObject
      (insertObject
        (insertObject
          (insertObject (addPermanent g0 elvenDef p0 p0) dryadArborDef p0 (.library p0))
          forest p0 (.graveyard p0))
        forest p0 .exile)
      mountain p0 .exile
  let libLand := (gLand0.objects.find? (·.name == dryadArborDef.name)).get!
  let gyLand := (gLand0.objects.find? (fun o => o.zone == .graveyard p0 && o.name == forest.name)).get!
  let exCastOnlyLand := (gLand0.objects.find? (fun o => o.zone == .exile && o.name == forest.name)).get!
  let exPlayableLand := (gLand0.objects.find? (fun o => o.zone == .exile && o.name == mountain.name)).get!
  let gLand1 :=
    ((gLand0.createEffect (.permission (some p0) (.flashback gyLand.id) .untilEndOfTurn)
        (cause := some testCause)).createEffect
      (.permission (some p0) (.playFromExile exCastOnlyLand.id { player := p0, withoutManaCost := true })
        .untilEndOfTurn)
        (cause := some testCause)).createEffect
      (.permission (some p0) (.playFromExile exPlayableLand.id { player := p0 }) .untilEndOfTurn)
        (cause := some testCause)
  let mayPlayLandOk :=
    !gLand1.mayPlayLand p0 libLand &&
    !(gLand1.apply p0 (.playLand libLand.id)).isOk &&
    !gLand1.mayPlayLand p0 gyLand &&
    !(gLand1.apply p0 (.playLand gyLand.id)).isOk &&
    !gLand1.mayPlayLand p0 exCastOnlyLand &&
    !(gLand1.apply p0 (.playLand exCastOnlyLand.id)).isOk &&
    gLand1.mayPlayLand p0 exPlayableLand &&
    (gLand1.apply p0 (.playLand exPlayableLand.id)).isOk
  mustHold "4b_mayPlayLand" mayPlayLandOk &&
  mustHold "4.replay" (replayOk #[gLand1])

#guard
  let p1 : PlayerId := ⟨1⟩
  -- 4b(ii). Remaining non-card guards: `discardNonlandFrom`, `graveyardCardsNamed`,
  --         `Interpreter` `.mayCastExiledElseDamage`, `.reveal` general arm, and `copyAndCast` of a token!
  let nonlandTokDef : CardDef := {
    creature "P58i4 NonlandTok" ManaCost.empty #[.goblin] 1 1 with
    isToken := true
  }
  let (gNc0, tok1) := g0.createOneToken p1 nonlandTokDef (cause := some testCause)
  let (gNc1, tokHandId) := gNc0.move tok1.id (.hand p1) none (cause := some testCause)
  let gDiscNonland := gNc1.beginRevealDiscard p0 p1 false
  let gRevealTok :=
    gNc1.applyUnified p1
      { body := .player (.reveal .you (.inZones { zones := #[.hand], owner := .ofPlayer .you } .anyObject) (some (.exact (.const 1)))) } #[]
  let (gOnlyTok0, tokOnly) := (emptyHand g0 p1).createOneToken p1 nonlandTokDef (cause := some testCause)
  let (gOnlyTok1, _) := gOnlyTok0.move tokOnly.id (.hand p1) none (cause := some testCause)
  let gRevealOnlyTok :=
    gOnlyTok1.applyUnified p1
      { body := .player (.reveal .you (.inZones { zones := #[.hand], owner := .ofPlayer .you } .anyObject) (some (.exact (.const 1)))) } #[]
  let (gGyNc0, tok2) := g0.createOneToken p0 nonlandTokDef (cause := some testCause)
  let (gGyNc1, _) := gGyNc0.move tok2.id (.graveyard p0) none (cause := some testCause)
  let (gExNc0, tok3) := g0.createOneToken p0 nonlandTokDef (cause := some testCause)
  let (gExNc1, _) := gExNc0.move tok3.id .exile none (cause := some testCause)
  let gMayCastElseDmg :=
    gExNc1.applyUnified p0
      { body := .bind ⟨1⟩
          (.stack (.mayCastOrPlay (.inZones .exile (.named (.literal nonlandTokDef.name)))
            { duration := .untilEndOfTurn, landsAllowed := false, castNow := true }))
          (.ifCond (.not (.stepSucceeded ⟨1⟩))
            (.damage (.deal .this (.players (.matching .opponent .any)) (.const 2)))
            .noop) } #[]
  let gCopyCastTok :=
    gExNc0.applyUnified p0
      { body := .moveZone (.inZones .battlefield (.named (.literal nonlandTokDef.name)))
          .exile .exile
          { grantPlayPerm? := some { duration := .untilEndOfTurn, copyAndCast := true, freeCast := true } } } #[]
  let nonCardGuardsOk :=
    (gDiscNonland.player p1).hand.contains tokHandId &&
    (match gRevealTok.pending with
     | .resolutionChoice q (.chooseObjects spec) =>
       q == p1 && !spec.candidates.contains tokHandId
     | _ => false) &&
    gRevealOnlyTok.pending == .none &&
    (gGyNc1.graveyardCardsNamed p0 nonlandTokDef.name).isEmpty &&
    gMayCastElseDmg.pending == .none &&
    (gMayCastElseDmg.player p1).life == (gExNc1.player p1).life - 2 &&
    gCopyCastTok.pending == .none
  mustHold "4b_nonCardGuards" nonCardGuardsOk &&
  mustHold "4.replay" (replayOk #[gDiscNonland]) &&
  mustHold "4.replay" (replayOk #[gRevealTok]) &&
  mustHold "4.replay" (replayOk #[gMayCastElseDmg]) &&
  mustHold "4.replay" (replayOk #[gCopyCastTok])

#guard
  -- 4b(iii). `defaultChoiceAction` guards for extrapolate reveal (`picks.size < 2`),
  --          milled permanent pick (departed card), and optional tap-source (already tapped):
  let gDef0 := addPermanent g0 bear p0 p0
  let defBearId := (gDef0.permanentsOf p0).find? (·.name == bear.name) |>.get!.id
  let gDefTapped :=
    gDef0.record (GameEvent.tapped gDef0.turnNumber (gDef0.snapshot (gDef0.object! defBearId)) true (cause := testCause))
  let gExtrapIdle :=
    Mtg.Engine.applyIdle
      (g0.change (.pending (.resolutionChoice p0 (.chooseObjects {
        candidates := #[]
        prompt := "may reveal two cards with different names from outside the game, or decline"
        policy := .range 2 2 true (distinctNames := true)
        defaultPick := .distinctNames 2
        action := .resumeInterp
      }))))
  let gMillPutIdle :=
    Mtg.Engine.applyIdle
      (g0.change (.pending (.resolutionChoice p0 (.chooseObjects {
        candidates := #[⟨99992⟩]
        prompt := "choose up to 1 milled permanent card for your hand"
        policy := .range 0 1 true
        defaultPick := .first 1
        action := .toHand
      }))))
  let gTapThenIdle :=
    Mtg.Engine.applyIdle
      (gDefTapped.change (.pending (.resolutionChoice p0 (.chooseBool "may tap source"
        (cost? := some (CostSpec.ofItems #[.tapSelf]))
        (defaultAns := .acceptIfPayable)
        (sourceId := some defBearId)
        (guard := { untappedSource? := some defBearId })))))
  let defaultChoiceOk :=
    gExtrapIdle.pending == .none &&
    gMillPutIdle.pending == .none &&
    gTapThenIdle.pending == .none &&
    (gTapThenIdle.player p0).life == (gDefTapped.player p0).life
  mustHold "4b_defaultChoice" defaultChoiceOk &&
  mustHold "4.replay" (replayOk #[gExtrapIdle]) &&
  mustHold "4.replay" (replayOk #[gMillPutIdle]) &&
  mustHold "4.replay" (replayOk #[gTapThenIdle])

end Part24G4

end Phase58Item4EventAlignment

end Mtg.Engine.EventTests
