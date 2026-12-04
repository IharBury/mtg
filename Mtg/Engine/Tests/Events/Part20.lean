import Mtg.Engine.Tests.Builders
import Mtg.Engine.Tests.Events.Common

namespace Mtg.Engine.EventTests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Game
open Mtg.Engine.Tests

section Phase54Item1EventAlignment

namespace Part20G1

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def p3 : PlayerId := ⟨3⟩

private def g4 :=
  (miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })).change
    (.addPlayer { id := p3, name := "Jace" })

private def zeroInstDef : CardDef := {
  name := "P54i1 ZeroInst"
  manaCost := ManaCost.zero
  types := #[.instant]
  spellAbility := some { effect := Effect.gainLife 1 }
}

private def ridA : ReplacementId := { kind := .replaceDraw, player := some p0 }

private def ridB : ReplacementId := { kind := .replaceDraw, player := some p1 }

-- 1a(iii). Resolution-cast reversal, orphaned proposal unwind, and stale priority-owner re-validation:
private def gResRev0 :=
  (insertObject (emptyHand g4 p0) zeroInstDef p0 (.hand p0)).changes #[
    .priority p2,
    .pushContinuationFrame {},
    .pushProposalScope p0 (.spell false)
  ]

private def resSpellId := (gResRev0.player p0).hand[0]!

private def resOrig := gResRev0.object! resSpellId

private def _sharedTuple39 := gResRev0.move resSpellId .stack (some p0) (verb := some .cast) (actor := some p0)
private def gResRev1 := _sharedTuple39.1
private def resStackId := _sharedTuple39.2

private def resProp : ProposedSpell := {
  caster := p0
  spellId := resStackId
  original := resOrig
  originalSnapshot := gResRev0.snapshot resOrig
  cost := ManaCost.empty
  resolutionCast := true
  needsDiscardCard := true
}

private def gResRev2 := gResRev1.change (.proposedSpell (some resProp))

#guard
  -- 1a(i). `.finishPostCast` with `grantPriority == false`:
  --        (a) Idle `.work (.finishPostCast p1 false)` does not invent priority on its own, so
  --            `finishAndGrantPriority p2` inserts `.driver (.receivePriority p2 .full)` + `.driver .finishResolution`
  --            and grants priority to `p2` once (and under `.chooseReplacement`, `receivePriority p2` queues `some p2`);
  --        (b) When `pendingMayCastFromExile` opens a prompt on `.chooseReplacement`, `receivePriority p2` and
  --            `finishAndGrantPriority p2` preserve `queuedPriorityRecipient? == some p2` across opening the exile prompt.
  let gPcIdle0 :=
    g4.changes #[
      .pushContinuationFrame {},
      .pushTask (.work (.finishPostCast p1 false))
    ]
  let gPcIdleRun := gPcIdle0.finishAndGrantPriority p2
  let gPcIdleRecv :=
    (gPcIdle0.change (.pending (.chooseReplacement p0 #[ridA, ridB]))).receivePriority p2
  let gEx0 := insertObject g4 zeroInstDef p0 .exile
  let exCardId := (gEx0.objects.filter (·.zone == .exile)).back!.id
  let gPcPromptRep :=
    gEx0.changes #[
      .pushContinuationFrame {},
      .pendingMayCastFromExile (some (p0, #[exCardId], 1)),
      .pushTask (.work (.finishPostCast p0 false)),
      .pending (.chooseReplacement p0 #[ridA, ridB])
    ]
  let gPcPromptRecv := gPcPromptRep.receivePriority p2
  let gPcPromptRecvRun := (gPcPromptRecv.change (.pending .none)).runUntilIdleOrPrompt 0
  let gPcPromptFinish := gPcPromptRep.finishAndGrantPriority p2
  let gPcPromptFinishRun := (gPcPromptFinish.change (.pending .none)).runUntilIdleOrPrompt 0
  mustHold "1a" (mustHold "1a_finishPostCastNoGrantDelegates"
      (!gPcIdle0.hasControlOwner &&
       gPcIdleRun.pending == .none &&
       gPcIdleRun.priority == p2 &&
       gPcIdleRun.tasks.isEmpty &&
       gPcIdleRecv.queuedPriorityRecipient? == some p2 &&
       gPcIdleRecv.tasks == #[.driver (.receivePriority p2 .full), .work (.finishPostCast p1 false)] &&
       gPcPromptRecv.queuedPriorityRecipient? == some p2 &&
       gPcPromptRecvRun.pending == .resolutionChoice p0 (.castDuringResolution (.exileCasts #[exCardId] 1)) &&
       gPcPromptRecvRun.queuedPriorityRecipient? == some p2 &&
       gPcPromptFinish.queuedPriorityRecipient? == some p2 &&
       gPcPromptFinishRun.pending == .resolutionChoice p0 (.castDuringResolution (.exileCasts #[exCardId] 1)) &&
       gPcPromptFinishRun.queuedPriorityRecipient? == some p2)) &&
  mustHold "1.replay"
    (replayOk #[gPcIdleRun]) &&
  mustHold "1.replay"
    (replayOk #[gPcIdleRecv]) &&
  mustHold "1.replay"
    (replayOk #[gPcPromptRecv]) &&
  mustHold "1.replay"
    (replayOk #[gPcPromptRecvRun]) &&
  mustHold "1.replay"
    (replayOk #[gPcPromptFinish]) &&
  mustHold "1.replay"
    (replayOk #[gPcPromptFinishRun])

#guard
  -- 1a(ii). `finishAndGrantPriority` post-drain prompt priority preservation & prompt-opening work/driver frames:
  let gDiscPrompt0 :=
    (insertObject g4 zeroInstDef p0 (.hand p0)).changes #[
      .pushContinuationFrame {},
      .pushTask (.work (.finishPostStep (.beginDiscardCardsStep #[p0])))
    ]
  let gDiscPromptRun := gDiscPrompt0.finishAndGrantPriority p2
  let gRecruitPrompt0 :=
    (insertObject g4 zeroInstDef p0 (.hand p0)).changes #[
      .pushContinuationFrame {},
      .pushTask (.work (.finishBeginRecruit p0))
    ]
  let gRecruitPromptRun := gRecruitPrompt0.finishAndGrantPriority p2
  let gInfl0 := addPermanent (insertObject g4 bear p0 (.library p0)) bear p0 p0
  let inflSrcId := (gInfl0.permanentsOf p0)[0]!.id
  let gInflPrompt :=
    gInfl0.changes #[
      .pushContinuationFrame {},
      .pushTask (.work (.finishPostStep (.logInfluenceThenScryTwo inflSrcId 0))),
      .pending (.chooseReplacement p0 #[ridA, ridB])
    ]
  let gInflPromptRun :=
    (gInflPrompt.change (.pending .none)).finishAndGrantPriority p2
  let gShuf0 := insertObject g4 bear p0 (.library p0)
  let gShufPrompt :=
    gShuf0.changes #[
      .pushContinuationFrame {},
      .pushTask (.work (.shuffleThen p0 (.gainLife p0 1))),
      .pending (.chooseReplacement p0 #[ridA, ridB])
    ]
  let gShufPromptRecv := gShufPrompt.receivePriority p2
  let gShufPromptRun := (gShufPrompt.change (.pending .none)).finishAndGrantPriority p2
  let gRestorePromptRep :=
    g4.changes #[
      .pushContinuationFrame {},
      .pushTask (.work (.restorePending (.chooseTargets p0))),
      .pending (.chooseReplacement p0 #[ridA, ridB])
    ]
  let gRestorePromptRecv := gRestorePromptRep.receivePriority p2
  let gRestorePromptRun := (gRestorePromptRep.change (.pending .none)).finishAndGrantPriority p2
  let gFcPromptImplicit :=
    g4.changes #[
      .pushContinuationFrame {},
      .pushTask (.driver (.concedeTail { savedPending := some (.chooseTargets p0) })),
      .pending (.chooseReplacement p0 #[ridA, ridB])
    ]
  let gFcPromptRun := (gFcPromptImplicit.change (.pending .none)).runUntilIdleOrPrompt 0
  mustHold "1a" (mustHold "1a_finishAndGrantPostDrainPromptAndQueuedPriority"
      ((match gDiscPromptRun.pending with
        | .resolutionChoice q (.chooseObjects { action := .discardChain #[] false 0 "", .. }) => q == p0
        | _ => false) &&
       gDiscPromptRun.queuedPriorityRecipient? == some p2 &&
       (match gRecruitPromptRun.pending with
        | .resolutionChoice q (.chooseObjects { action := .discardChain #[] true 0 "", .. }) => q == p0
        | _ => false) &&
       gRecruitPromptRun.queuedPriorityRecipient? == some p2 &&
       gInflPromptRun.pending == .scry p0 2 &&
       gInflPromptRun.queuedPriorityRecipient? == some p2 &&
       gShufPromptRecv.queuedPriorityRecipient? == some p2 &&
       gShufPromptRun.pending == .resolveRandom (.shuffleLibrary p0) &&
       gShufPromptRun.queuedPriorityRecipient? == some p2 &&
       gRestorePromptRecv.queuedPriorityRecipient? == some p2 &&
       gRestorePromptRun.pending == .chooseTargets p0 &&
       gRestorePromptRun.queuedPriorityRecipient? == some p2 &&
       gFcPromptRun.pending == .chooseTargets p0)) &&
  mustHold "1.replay"
    (replayOk #[gDiscPromptRun]) &&
  mustHold "1.replay"
    (replayOk #[gRecruitPromptRun]) &&
  mustHold "1.replay"
    (replayOk #[gInflPromptRun]) &&
  mustHold "1.replay"
    (replayOk #[gShufPromptRecv]) &&
  mustHold "1.replay"
    (replayOk #[gShufPromptRun]) &&
  mustHold "1.replay"
    (replayOk #[gRestorePromptRecv]) &&
  mustHold "1.replay"
    (replayOk #[gRestorePromptRun]) &&
  mustHold "1.replay"
    (replayOk #[gFcPromptRun])

#guard
  let gResRev2Run :=
    (gResRev2.pushTask (.work (.finishProposedSpellCosts .finalize true))).runUntilIdleOrPrompt 0
  let gResRev2OuterRun :=
    ((gResRev2.change (.insertTask 0 (.driver (.receivePriority p2 .full)))).pushTask
      (.work (.finishProposedSpellCosts .finalize true))).runUntilIdleOrPrompt 0
  -- Orphaned proposal (spell exiled) inside `finishResolutionChoice` reverses to checkpoint and grants enclosing priority:
  let (gResOrphan, _) := gResRev2.move resStackId .exile none (cause := some testCause)
  let gResOrphanRun := gResOrphan.finishResolutionChoice
  let gResOrphanOuterRun :=
    (gResOrphan.change (.insertTask 0 (.driver (.receivePriority p2 .full)))).finishResolutionChoice
  -- Stale queued priority recipient: outer has `.driver (.receivePriority p1 .full)`, while `.sbaFixpoint` kills `p1`;
  -- `stepReceivePriority` re-validates `p1` -> living next player `p2`!
  let gStaleExp0 :=
    (g4.loseLife p1 20 (cause := some testCause)).changes #[
      .pushContinuationFrame {},
      .pushTask (.driver (.receivePriority p1 .full)),
      .pushTask (.driver .finishResolution),
      .pushTask (.sbaFixpoint {})
    ]
  let gStaleExpRun := gStaleExp0.runUntilIdleOrPrompt 0
  mustHold "1a" (mustHold "1a_resCastReversalAndStaleExplicitGrant"
      (gResRev2Run.pending == .none &&
       gResRev2Run.proposedSpell.isNone &&
       !gResRev2Run.hasProposalScope &&
       gResRev2Run.priority == p0 &&
       gResRev2OuterRun.pending == .none &&
       gResRev2OuterRun.proposedSpell.isNone &&
       !gResRev2OuterRun.hasProposalScope &&
       gResRev2OuterRun.priority == p2 &&
       gResOrphanRun.pending == .none &&
       gResOrphanRun.proposedSpell.isNone &&
       !gResOrphanRun.hasProposalScope &&
       gResOrphanRun.priority == p0 &&
       gResOrphanOuterRun.pending == .none &&
       gResOrphanOuterRun.proposedSpell.isNone &&
       !gResOrphanOuterRun.hasProposalScope &&
       gResOrphanOuterRun.priority == p2 &&
       (gStaleExpRun.player p1).leftTheGame &&
       gStaleExpRun.pending == .none &&
       gStaleExpRun.priority == p2 &&
       gStaleExpRun.tasks.isEmpty)) &&
  mustHold "1.replay"
    (replayOk #[gResRev2Run]) &&
  mustHold "1.replay"
    (replayOk #[gResRev2OuterRun]) &&
  mustHold "1.replay"
    (replayOk #[gResOrphanRun]) &&
  mustHold "1.replay"
    (replayOk #[gResOrphanOuterRun]) &&
  mustHold "1.replay"
    (replayOk #[gStaleExpRun])

#guard
  let legBearDef : CardDef := { bear with name := "P54i1 LegBear", supertypes := #[.legendary] }
  -- 1a(iv). `finishPostLoyaltyActivated` outer-task ordering & `noSourceSentinelId`:
  let loyGainWork : WorkStep := .gainLife p0 3 (some testCause)
  let gLoyOuter0 :=
    g4.changes #[
      .pushContinuationFrame {},
      .pushTask (.driver (.receivePriority p2 .full)),
      .pushTask (.work loyGainWork),
      .pending (.chooseReplacement p0 #[ridA, ridB])
    ]
  let gLoyOuter1 :=
    gLoyOuter0.finishPostLoyaltyActivated p0 "P54i1 PW" none none none none none
  let gLoyOuterNoOwner0 :=
    g4.changes #[
      .pushContinuationFrame {},
      .pushTask (.work loyGainWork),
      .pending (.chooseReplacement p0 #[ridA, ridB])
    ]
  let gLoyOuterNoOwner1 :=
    gLoyOuterNoOwner0.finishPostLoyaltyActivated p0 "P54i1 PW" none none none none none
  -- Verify `finishPostLoyaltyActivated` with `abilityId := none` & `sourceId := none` does NOT leak `g.nextObjectId`:
  let gLoyNoSrc0 := addPermanent g4 bear p0 p0
  let preNextObjId := gLoyNoSrc0.nextObjectId
  let gLoyNoSrc1 :=
    gLoyNoSrc0.finishPostLoyaltyActivated p0 "P54i1 PW" none none none none none
  let noNextObjLeak :=
    !(gLoyNoSrc1.events.extract gLoyNoSrc0.events.size gLoyNoSrc1.events.size).any fun ev =>
      match ev.change with
      | .rules (.cast (.abilityActivated abId _ _ _)) => abId == ⟨preNextObjId⟩
      | _ => false
  -- 1b(i). `.finishProposedSpellCosts` pre-`.finalize` Sneak `linkedExile` legendary -> `.chooseLegend`
  --        and proposal reversal aborting trailing in-proposal `.gainLife`:
  let gSnkLeg0 :=
    let g := addPermanent (addPermanent (insertObject (emptyHand g4 p0) zeroInstDef p0 (.hand p0)) bear p0 p0) legBearDef p0 p0
    let atkId := (g.permanentsOf p0).find? (·.name == bear.name) |>.get!.id
    let g := insertObject g legBearDef p0 .exile
    let exLegId := (g.objects.filter (·.zone == .exile)).back!.id
    let g := g.changeObject atkId (.linkedExile #[exLegId])
    let g := mustApply (g.beginStep .declareAttackers) p0 (.declareAttackers #[atkId] none #[] #[])
    let g := mustApply g.advanceStep p1 (.declareBlockers #[])
    let spId := (g.player p0).hand.back!
    let orig := g.object! spId
    let g := g.pushProposalScope p0 (.spell true)
    let (g, stId) := g.move spId .stack (some p0) (verb := some .cast) (actor := some p0)
    g.change (.proposedSpell (some {
      caster := p0, spellId := stId, original := orig, originalSnapshot := g.snapshot orig,
      cost := ManaCost.empty, sneakAttacker := some atkId
    }))
  let gSnkLegRun :=
    match gSnkLeg0.finishProposedSpellCosts .sneak true with
    | .ok g => g
    | .error e => panic! s!"gSnkLegRun failed: {e}"
  -- Reversal unwinds `.proposalScope`, discarding trailing in-proposal `.gainLife p0 5` and granting `p0` priority:
  let gHadOuterRev0 :=
    let g := (insertObject (emptyHand g4 p0) zeroInstDef p0 (.hand p0)).pushProposalScope p0 (.spell true)
    let spId := (g.player p0).hand[0]!
    let orig := g.object! spId
    let (g, stId) := g.move spId .stack (some p0) (verb := some .cast) (actor := some p0)
    g.change (.proposedSpell (some {
      caster := p0, spellId := stId, original := orig, originalSnapshot := g.snapshot orig,
      cost := ManaCost.empty, needsDiscardCard := true
    }))
  let gHadOuterRevRun :=
    (gHadOuterRev0.changes #[
      .pushTask (.work (.gainLife p0 5 (some testCause))),
      .pushTask (.work (.finishProposedSpellCosts .finalize true))
    ]).runUntilIdleOrPrompt 0
  mustHold "1a" (mustHold "1a_loyaltyOuterOrderingAndSentinel"
      (gLoyOuter1.tasks == gLoyOuter0.tasks &&
       gLoyOuterNoOwner1.tasks == #[.driver (.receivePriority p0 .full), .work loyGainWork] &&
       noNextObjLeak)) &&
  mustHold "1.replay"
    (replayOk #[gLoyOuter1]) &&
  mustHold "1.replay"
    (replayOk #[gLoyOuterNoOwner1]) &&
  mustHold "1.replay"
    (replayOk #[gLoyNoSrc1]) &&
  mustHold "1b" (mustHold "1b_finishProposedSpellCostsSneakAndProposalUnwind"
      ((match gSnkLegRun.pending with | .chooseLegend q _ _ => q == p0 | _ => false) &&
       gSnkLegRun.proposedSpell.isNone &&
       !gSnkLegRun.hasProposalScope &&
       gSnkLegRun.queuedPriorityRecipient? == some p0 &&
       gHadOuterRevRun.pending == .none &&
       gHadOuterRevRun.proposedSpell.isNone &&
       !gHadOuterRevRun.hasProposalScope &&
       gHadOuterRevRun.priority == p0 &&
       (gHadOuterRevRun.player p0).life == (g4.player p0).life)) &&
  mustHold "1.replay"
    (replayOk #[gSnkLegRun]) &&
  mustHold "1.replay"
    (replayOk #[gHadOuterRevRun])

#guard
  -- 1b(ii). `WorkStep.restorePending` on valid/stale `.chooseReplacement` & opened live prompt blocking lower frames:
  let gRestRepRun :=
    (g4.changes #[
      .pushContinuationFrame {},
      .pushTask (.driver (.receivePriority p2 .full)),
      .pushTask (.work (.restorePending (.chooseReplacement p0 #[ridA, ridB])))
    ]).runUntilIdleOrPrompt 0
  let staleRid : ReplacementId := { kind := .replaceDraw, object := some ⟨999999⟩ }
  let gRestRepStaleRun :=
    (g4.changes #[
      .pushContinuationFrame {},
      .pushTask (.driver (.receivePriority p2 .full)),
      .pushTask (.work (.restorePending (.chooseReplacement p0 #[staleRid])))
    ]).runUntilIdleOrPrompt 0
  let gSeqLivePromptRun :=
    (g4.changes #[
      .pushTask (.driver (.receivePriority p3 .full)),
      .pushTask (.work (.restorePending (.chooseTargets p0)))
    ]).runUntilIdleOrPrompt 0
  mustHold "1b" (mustHold "1b_restorePendingPoppedAndOpenedPending"
      (gRestRepRun.pending == .chooseReplacement p0 #[ridA, ridB] &&
       gRestRepRun.queuedPriorityRecipient? == some p2 &&
       gRestRepStaleRun.pending == .none &&
       gRestRepStaleRun.priority == p2 &&
       gSeqLivePromptRun.pending == .chooseTargets p0 &&
       gSeqLivePromptRun.queuedPriorityRecipient? == some p3 &&
       gSeqLivePromptRun.priority != p3)) &&
  mustHold "1.replay"
    (replayOk #[gRestRepRun]) &&
  mustHold "1.replay"
    (replayOk #[gRestRepStaleRun]) &&
  mustHold "1.replay"
    (replayOk #[gSeqLivePromptRun])

#guard
  -- 1b(iii). `.sbaFixpoint`, pure post-log leaf, and `.gainLife` preserving lower `.driver (.receivePriority ...)`:
  let gDrainLethal0 := g4.loseLife p0 20 (cause := some testCause)
  let gDrainLeaveRun :=
    (gDrainLethal0.changes #[
      .pushTask (.driver (.receivePriority p0 .full)),
      .pushTask (.sbaFixpoint { departed := #[p0] })
    ]).runUntilIdleOrPrompt 0
  let gDrainLogPfeRun :=
    (g4.changes #[
      .pushTask (.driver (.receivePriority p2 .full)),
      .pushTask (.work (.finishPostStep (.logCreatedTokensSummary p0 0)))
    ]).runUntilIdleOrPrompt 0
  let gDrainGainRun :=
    (g4.changes #[
      .pushTask (.driver (.receivePriority p2 .full)),
      .pushTask (.work (.gainLife p0 3 (some testCause)))
    ]).runUntilIdleOrPrompt 0
  mustHold "1b" (mustHold "1b_sbaAndWorkLeavesPreservePriorityDriver"
      ((gDrainLeaveRun.player p0).leftTheGame &&
       gDrainLeaveRun.pending == .none &&
       gDrainLeaveRun.priority == p1 &&
       gDrainLogPfeRun.pending == .none &&
       gDrainLogPfeRun.priority == p2 &&
       gDrainGainRun.pending == .none &&
       gDrainGainRun.priority == p2 &&
       (gDrainGainRun.player p0).life == (g4.player p0).life + 3)) &&
  mustHold "1.replay"
    (replayOk #[gDrainLeaveRun]) &&
  mustHold "1.replay"
    (replayOk #[gDrainLogPfeRun]) &&
  mustHold "1.replay"
    (replayOk #[gDrainGainRun])

#guard
  -- 1b(iv). `ConcedeTailState` `midResolutionOrBatch := true` and `savedPriority := none` (ambient priority):
  let gCplMidRun :=
    g4.runConcedeTail { remaining := #[p1], midResolutionOrBatch := true, savedPriority := some p2 }
  let gFcImplicitP2Run := (g4.change (.priority p2)).runConcedeTail {}
  let gFcImplicitP3Run := (g4.change (.priority p3)).runConcedeTail {}
  mustHold "1b" (mustHold "1b_concedeTailMidAndAmbientPriority"
      ((gCplMidRun.player p1).leftTheGame &&
       gCplMidRun.pending == .none &&
       gCplMidRun.priority == p2 &&
       gFcImplicitP2Run.pending == .none &&
       gFcImplicitP2Run.priority == p2 &&
       gFcImplicitP3Run.pending == .none &&
       gFcImplicitP3Run.priority == p3)) &&
  mustHold "1.replay"
    (replayOk #[gCplMidRun]) &&
  mustHold "1.replay"
    (replayOk #[gFcImplicitP2Run]) &&
  mustHold "1.replay"
    (replayOk #[gFcImplicitP3Run])

#guard
  -- 1b(v). `.finishBecomeCast`, `.driver .afterWard`, and `.finishActivateManaAbilityPostSac`:
  let gBcOpenRep :=
    gResRev2.change (.pending (.chooseReplacement p0 #[ridA, ridB]))
  let gBcOpenRun := gBcOpenRep.stepWorkStep (.finishBecomeCast p0 resStackId true)
  let gWardWithPropRun := (gResRev2.pushTask (.driver .afterWard)).runUntilIdleOrPrompt 0
  let gWardWithOuterRun :=
    (g4.changes #[
      .pushContinuationFrame {},
      .pushTask (.driver (.receivePriority p2 .full)),
      .pushTask (.driver .afterWard)
    ]).runUntilIdleOrPrompt 0
  let gManaStep0 := addPermanent g4 forest p0 p0
  let mForestId := (gManaStep0.permanentsOf p0)[0]!.id
  let mForestSnap := gManaStep0.snapshot (gManaStep0.object! mForestId)
  let wsManaIdle : WorkStep :=
    .finishActivateManaAbilityPostSac p0 mForestId "Forest" mForestSnap #[.colored .green] false none none 0 false .none
  let wsManaInPrompt : WorkStep :=
    .finishActivateManaAbilityPostSac p0 mForestId "Forest" mForestSnap #[.colored .green] false none none 0 false (.activateManaAbilities p0)
  let gManaIdleRun :=
    ((gManaStep0.change (.priority p1)).pushTask (.work wsManaIdle)).runUntilIdleOrPrompt 0
  let gManaInPromptNoPropRun :=
    ((gManaStep0.change (.priority p1)).pushTask (.work wsManaInPrompt)).runUntilIdleOrPrompt 0
  let gManaPropStep0 := addPermanent gResRev2 forest p0 p0
  let mPropForestId := (gManaPropStep0.permanentsOf p0)[0]!.id
  let mPropForestSnap := gManaPropStep0.snapshot (gManaPropStep0.object! mPropForestId)
  let wsManaInPromptProp : WorkStep :=
    .finishActivateManaAbilityPostSac p0 mPropForestId "Forest" mPropForestSnap #[.colored .green] false none none 0 false (.activateManaAbilities p0)
  let gManaInPromptPropRun :=
    (gManaPropStep0.pushTask (.work wsManaInPromptProp)).runUntilIdleOrPrompt 0
  let gManaSeqRun :=
    (gManaStep0.changes #[
      .pushTask (.driver (.receivePriority p2 .full)),
      .pushTask (.work wsManaIdle)
    ]).runUntilIdleOrPrompt 0
  mustHold "1b" (mustHold "1b_becomeCastWardAndManaAbilityRuntime"
      (gBcOpenRun.pending == .chooseReplacement p0 #[ridA, ridB] &&
       gBcOpenRun.proposedSpell.isSome &&
       gBcOpenRun.tasks.back? == some (.work (.finishBecomeCast p0 resStackId true)) &&
       gWardWithPropRun.proposedSpell.isSome &&
       gWardWithPropRun.hasProposalScope &&
       gWardWithPropRun.queuedPriorityRecipient?.isNone &&
       gWardWithOuterRun.pending == .none &&
       gWardWithOuterRun.priority == p2 &&
       gWardWithOuterRun.tasks.isEmpty &&
       gManaIdleRun.pending == .none &&
       gManaIdleRun.priority == p0 &&
       (gManaIdleRun.player p0).manaPool.green == 1 &&
       gManaInPromptNoPropRun.priority == p1 &&
       gManaInPromptNoPropRun.queuedPriorityRecipient?.isNone &&
       (gManaInPromptNoPropRun.player p0).manaPool.green == 1 &&
       gManaInPromptPropRun.pending == .activateManaAbilities p0 &&
       (gManaInPromptPropRun.player p0).manaPool.green == 1 &&
       gManaSeqRun.pending == .none &&
       gManaSeqRun.priority == p2 &&
       (gManaSeqRun.player p0).manaPool.green == 1)) &&
  mustHold "1.replay"
    (replayOk #[gBcOpenRun]) &&
  mustHold "1.replay"
    (replayOk #[gWardWithPropRun]) &&
  mustHold "1.replay"
    (replayOk #[gWardWithOuterRun]) &&
  mustHold "1.replay"
    (replayOk #[gManaIdleRun]) &&
  mustHold "1.replay"
    (replayOk #[gManaInPromptNoPropRun]) &&
  mustHold "1.replay"
    (replayOk #[gManaInPromptPropRun]) &&
  mustHold "1.replay"
    (replayOk #[gManaSeqRun])

end Part20G1


end Phase54Item1EventAlignment

section Phase54Item2EventAlignment

namespace Part20G2

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def p3 : PlayerId := ⟨3⟩

private def g4 :=
  (miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })).change
    (.addPlayer { id := p3, name := "Jace" })

private def relicDef : CardDef := { name := "P54i2 Relic", types := #[.artifact] }

#guard
  let exCardDef : CardDef := {
    name := "P54i2 TwinSpell", manaCost := ManaCost.ofGeneric 1,
    types := #[.instant], spellAbility := some { effect := Effect.gainLife 1 }
  }
  let nullCastExDef : CardDef := {
    relicDef with
    name := "P54i2 NullCastRelic"
    staticAbilities := #[.castExiledWithSevenInGraveyard]
  }
  -- 2a(i). Same-name distinct-`ObjectId` `.playFromExile` expiry logs (synchronous & deferred):
  let gTwin0 := insertObject (insertObject g4 exCardDef p0 .exile) exCardDef p0 .exile
  let twinIds := (gTwin0.objects.filter (fun o => o.zone == .exile && o.name == exCardDef.name)).map (·.id)
  let twinId1 := twinIds[0]!
  let twinId2 := twinIds[1]!
  let gTwin1 :=
    (gTwin0.createEffect (.permission (some p0) (.playFromExile twinId1 { player := p0 }) .untilEndOfTurn)
      (cause := some testCause)).createEffect
      (.permission (some p0) (.playFromExile twinId2 { player := p0 }) .untilEndOfTurn)
      (cause := some testCause)
  let twinPreLogs := gTwin1.log.size
  let gTwinExp := gTwin1.expireEffectsByDuration (fun _ d => d == .untilEndOfTurn) (some testCause)
  let twinLogs1 :=
    (gTwinExp.log.extract twinPreLogs gTwinExp.log.size).filter (·.endsWith "can no longer be played from exile")
  -- Calling `flushPendingPfeCheck` again must NOT emit duplicates:
  let gTwinExp2 := gTwinExp.flushPendingPfeCheck
  let twinLogs2 :=
    (gTwinExp2.log.extract twinPreLogs gTwinExp2.log.size).filter (·.endsWith "can no longer be played from exile")
  -- 2a(ii). `runEndControlExileLoop` outer `.playFromExile` pass:
  --         `p0` has 7 cards in graveyard and controls two permanents (`pfeRelic`, `nullRelic`) both exiled in one
  --         `runEndControlExileLoop` (`pfeRelic` first, `nullRelic` second); `exCard` is exiled by `nullRelic` AND
  --         has `.playFromExile` while `pfeRelic` is on battlefield -> single outer pass logs expiry once both leave!
  let gLoopBase :=
    Id.run do
      let mut g := insertObject (addPermanent (addPermanent g4 relicDef p0 p0) nullCastExDef p0 p0) exCardDef p0 .exile
      for _ in [0:7] do
        g := insertObject g bear p0 (.graveyard p0)
      return g
  let loopRelicId := (gLoopBase.permanentsOf p0).find? (·.name == relicDef.name) |>.get!.id
  let loopNullId := (gLoopBase.permanentsOf p0).find? (·.name == nullCastExDef.name) |>.get!.id
  let loopExId := (gLoopBase.objects.filter (fun o => o.zone == .exile && o.name == exCardDef.name)).back!.id
  let gLoop1 :=
    (gLoopBase.changeObject loopExId (.exiledBy (some loopNullId))).createEffect
      (.permission (some p0) (.playFromExile loopExId { player := p0 }) (.whileSourceOnBattlefield loopRelicId))
      (cause := some testCause)
  let loopPreLogs := gLoop1.log.size
  let gLoopAfter :=
    gLoop1.runEndControlExileLoop
      #[(loopRelicId, relicDef.name, some p0), (loopNullId, nullCastExDef.name, some p0)] (some testCause)
  let loopPfeLogs :=
    (gLoopAfter.log.extract loopPreLogs gLoopAfter.log.size).filter (·.endsWith "can no longer be played from exile")
  -- 2a(iii). Simultaneous multi-player `leavePlayersWhoLostCore` `.playFromExile` deferral:
  --          `p1` owns `pfeRelic`, `p2` owns `nullRelic`; BOTH lose simultaneously (`leavePlayersWhoLostCore`);
  --          single outer `.playFromExile` pass logs expiry of `exCard` even though `p1` left first while `p2`'s `nullRelic` was still live!
  let gMultiBase :=
    Id.run do
      let mut g := insertObject (addPermanent (addPermanent g4 relicDef p1 p1) nullCastExDef p2 p2) exCardDef p0 .exile
      for _ in [0:7] do
        g := insertObject g bear p0 (.graveyard p0)
      return g
  let mpRelicId := (gMultiBase.permanentsOf p1)[0]!.id
  let mpNullId := (gMultiBase.permanentsOf p2)[0]!.id
  let mpExId := (gMultiBase.objects.filter (fun o => o.zone == .exile && o.name == exCardDef.name)).back!.id
  let gMulti1 :=
    (((gMultiBase.changeObject mpExId (.exiledBy (some mpNullId))).createEffect
        (.permission (some p0) (.playFromExile mpExId { player := p0 }) (.whileSourceOnBattlefield mpRelicId))
        (cause := some testCause)).loseLife p1 20 (cause := some testCause)).loseLife p2 20 (cause := some testCause)
  let mpPreLogs := gMulti1.log.size
  let gMultiAfter := gMulti1.checkSBA
  let mpPfeLogs :=
    (gMultiAfter.log.extract mpPreLogs gMultiAfter.log.size).filter (·.endsWith "can no longer be played from exile")
  let item2aOk :=
    mustHold "2a_sameNameDistinctIdPlayFromExile"
      (twinLogs1.size == 2 && twinLogs2.size == 2) &&
    mustHold "2a_runEndControlExileLoopOuterPlayFromExile"
      (loopPfeLogs.size == 1 && (gLoopAfter.followMovedToZone? loopRelicId (· == .exile)).isSome &&
       (gLoopAfter.followMovedToZone? loopNullId (· == .exile)).isSome) &&
    mustHold "2a_multiPlayerLeaveGamePlayFromExileDeferral"
      (mpPfeLogs.size == 1 && (gMultiAfter.player p1).leftTheGame && (gMultiAfter.player p2).leftTheGame)
  mustHold "2a" item2aOk &&
  mustHold "2.replay"
    (replayOk #[gTwinExp2]) &&
  mustHold "2.replay"
    (replayOk #[gLoopAfter]) &&
  mustHold "2.replay"
    (replayOk #[gMultiAfter])

#guard
  let copy1Def : CardDef := { bear with name := "P54i2 CopyOne" }
  let copy2Def : CardDef := { bear with name := "P54i2 CopyTwo" }
  let embDef : CardDef := { name := "P54i2 Emb", types := #[.enchantment] }
  -- 2b(i). Simultaneous direct + emblem `.copy` collapse (`Turns.expireEffectsByDuration`) AND
  --        `.whileInZone` + `.whileSourceOnBattlefield` `.copy` & `.control` collapse (`Movement.move`):
  let gDirEmb0 := insertObject (addPermanent g4 bear p0 p0) embDef p1 .command (some p1)
  let deTgtId := (gDirEmb0.permanentsOf p0)[0]!.id
  let deEmbId := (gDirEmb0.objects.filter (·.zone == .command)).back!.id
  let gDirEmb1 :=
    (((gDirEmb0.createEffect (.gameRule (.commandEmblem deEmbId) .untilEndOfTurn) (cause := some testCause)).createEffect
        (.layered (.objects #[deTgtId]) (.copy copy1Def) (.whileInZone deEmbId .command)) (cause := some testCause)).createEffect
        (.layered (.objects #[deTgtId]) (.copy copy2Def) .untilEndOfTurn) (cause := some testCause))
  let dePreLogs := gDirEmb1.log.size
  let gDirEmbAfter := gDirEmb1.expireEffectsByDuration (fun _ d => d == .untilEndOfTurn) (some testCause)
  let deCopyLogs :=
    (gDirEmbAfter.log.extract dePreLogs gDirEmbAfter.log.size).filter (fun s => mentions s "is no longer a copy of")
  let gWws0 := addPermanent (addPermanent (addPermanent g4 relicDef p0 p0) bear p1 p1) bear p2 p2
  let wwsAncId := (gWws0.permanentsOf p0)[0]!.id
  let wwsCtrlId := (gWws0.permanentsOf p1)[0]!.id
  let wwsCopyId := (gWws0.permanentsOf p2)[0]!.id
  let gWws1 :=
    ((((gWws0.createEffect (.layered (.objects #[wwsCtrlId]) (.control p0) (.whileInZone wwsAncId .battlefield)) (cause := some testCause)).createEffect
        (.layered (.objects #[wwsCtrlId]) (.control p0) (.whileSourceOnBattlefield wwsAncId)) (cause := some testCause)).createEffect
        (.layered (.objects #[wwsCopyId]) (.copy copy1Def) (.whileInZone wwsAncId .battlefield)) (cause := some testCause)).createEffect
        (.layered (.objects #[wwsCopyId]) (.copy copy2Def) (.whileSourceOnBattlefield wwsAncId)) (cause := some testCause))
  let wwsPreLogs := gWws1.log.size
  let (gWwsAfter, _) := gWws1.move wwsAncId .exile none (cause := some testCause)
  let wwsCopyLogs :=
    (gWwsAfter.log.extract wwsPreLogs gWwsAfter.log.size).filter (fun s => mentions s "is no longer a copy of")
  let wwsCtrlLogs :=
    (gWwsAfter.log.extract wwsPreLogs gWwsAfter.log.size).filter (fun s => mentions s "returns to")
  -- 2b(ii). `Core.restoreCopiesWhere` inactive-copy guard:
  --         `.whileSourceHasCounter srcId .charge` copy effect whose source has 0 charge counters is ALREADY inactive;
  --         expiring it must emit ZERO `"is no longer a copy of"` logs!
  let gInact0 := addPermanent (addPermanent g4 relicDef p0 p0) bear p1 p1
  let inactSrcId := (gInact0.permanentsOf p0)[0]!.id
  let inactTgtId := (gInact0.permanentsOf p1)[0]!.id
  let gInact1 :=
    gInact0.createEffect
      (.layered (.objects #[inactTgtId]) (.copy copy1Def) (.whileSourceHasCounter inactSrcId .charge))
      (cause := some testCause)
  let inactPreLogs := gInact1.log.size
  let gInactAfter := gInact1.restoreCopiesWhere (fun _ _ _ _ => true) (some testCause)
  let inactCopyLogs :=
    (gInactAfter.log.extract inactPreLogs gInactAfter.log.size).filter (fun s => mentions s "is no longer a copy of")
  -- 2b(iii). Multi-target `.control` return logs (`restoreControlUntilSourceLeaves`, `expireWhileSourceEffects`)
  --          AND direct `reconcileControl := true` `.control`-only CR 800.4c exile:
  let gMultiCtrl0 := addPermanent (addPermanent (addPermanent g4 relicDef p0 p0) bear p1 p1) hero p2 p2
  let mcSrcId := (gMultiCtrl0.permanentsOf p0)[0]!.id
  let mcB1 := (gMultiCtrl0.permanentsOf p1)[0]!.id
  let mcB2 := (gMultiCtrl0.permanentsOf p2)[0]!.id
  let gMultiCtrl1 :=
    gMultiCtrl0.createEffect
      (.layered (.objects #[mcB1, mcB2]) (.control p0) (.whileSourceOnBattlefield mcSrcId))
      (cause := some testCause)
  let mcPreLogs := gMultiCtrl1.log.size
  let gMultiCtrlAfter := gMultiCtrl1.restoreControlUntilSourceLeaves mcSrcId (some testCause)
  let mcCtrlLogs :=
    (gMultiCtrlAfter.log.extract mcPreLogs gMultiCtrlAfter.log.size).filter (fun s => mentions s "returns to")
  -- Direct `reconcileControl := true` CR 800.4c exile: `p2` owns a bear that entered under `p1`'s control
  -- (`defaultController := some p1`), stolen by `p0` via `.whileSourceOnBattlefield`;
  -- `p1` concedes (`p2` is still alive so the bear stays on battlefield under `p0`'s control);
  -- then `expireWhileSourceEffects c8SrcId (reconcileControl := true)` expires `p0`'s control effect,
  -- leaving `controllerOf == none`, so CR 800.4c exiles the bear!
  let g800c0 := addPermanent (addPermanent g4 relicDef p0 p0) bear p2 p1
  let c8SrcId := (g800c0.permanentsOf p0)[0]!.id
  let c8BearId := (g800c0.permanentsOf p1)[0]!.id
  let g800c1 :=
    g800c0.createEffect
      (.layered (.objects #[c8BearId]) (.control p0) (.whileSourceOnBattlefield c8SrcId))
      (cause := some testCause)
  let g800c2 := mustApply g800c1 p1 .concede
  let g800c3 := g800c2.expireWhileSourceEffects c8SrcId (some testCause) (reconcileControl := true)
  let item2bOk :=
    mustHold "2b_directPlusEmblemCopyCollapse"
      (deCopyLogs.size == 1 && deCopyLogs.any (fun s => mentions s copy2Def.name) &&
       !deCopyLogs.any (fun s => mentions s copy1Def.name)) &&
    mustHold "2b_whileInZonePlusWhileSourceCollapse"
      (wwsCopyLogs.size == 1 && wwsCopyLogs.any (fun s => mentions s copy2Def.name) &&
       !wwsCopyLogs.any (fun s => mentions s copy1Def.name) &&
       wwsCtrlLogs.size == 1) &&
    mustHold "2b_restoreCopiesWhereInactiveGuard"
      (inactCopyLogs.isEmpty) &&
    mustHold "2b_multiTargetControlAndDirect8004cReconcile"
      (mcCtrlLogs.size == 2 &&
       (g800c2.findObject? c8BearId).any (·.zone == .battlefield) &&
       (g800c3.followMovedToZone? c8BearId (· == .exile)).isSome)
  mustHold "2b" item2bOk &&
  mustHold "2.replay"
    (replayOk #[gDirEmbAfter]) &&
  mustHold "2.replay"
    (replayOk #[gWwsAfter]) &&
  mustHold "2.replay"
    (replayOk #[gInactAfter]) &&
  mustHold "2.replay"
    (replayOk #[gMultiCtrlAfter]) &&
  mustHold "2.replay"
    (replayOk #[g800c3])

end Part20G2


end Phase54Item2EventAlignment

section Phase54Item3EventAlignment

namespace Part20G3

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def g3 := miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })

-- 3a(ii). `hasProtChosenStatic` / `Core.protectedFrom` Layer-6 scope & ability-removal parity:
private def protGrantDef : CardDef := {
  name := "P54i3 ProtGrant"
  types := #[.enchantment]
  staticAbilities := #[
    .continuous none
      { zones := { zones := #[.battlefield], owner := .ofPlayer .you }, pred := .hasType .creature }
      (.grantKeywords #[.protection .chosenCardType])
  ]
}

private def artNonCreatDef : CardDef := { name := "P54i3 Cog", types := #[.artifact] }

private def protWatchDef : CardDef := {
  name := "P54i3 ProtWatch", types := #[.enchantment]
  triggeredAbilities := #[
    TriggeredAbility.mkTrigger
      (.zoneChange (.hasKeyword (.param .protection))
        (.inZones { zones := #[.battlefield], owner := .any })
        (.inZones { zones := #[.graveyard], owner := .any }))
      (Effect.gainLife 1)
  ]
}

-- Chosen `chosenCardType := some .instant`: now `protBear` HAS protection, `protCog` (noncreature!) STILL does NOT!
private def _sharedTuple21 := g3.allocObject protGrantDef p0 .battlefield (some p0) { chosenCardType := some .instant }
private def gProtChosen0 := _sharedTuple21.1

private def gProtChosen :=
  addPermanent
    (addPermanent
      (addPermanent
        (addPermanent gProtChosen0 protWatchDef p0 p0)
        bear p0 p0)
      artNonCreatDef p0 p0)
    shock p1 p1

private def protBearId := (gProtChosen.permanentsOf p0).find? (·.name == bear.name) |>.get!.id

#guard
  -- 3a(i). `Core.hasActiveCopy` (and sibling `copy*`) `isLkiSnapshot` guard:
  let gCopy0 := addPermanent g3 bear p0 p0
  let cpBearId := (gCopy0.permanentsOf p0)[0]!.id
  let preCopySnap := gCopy0.snapshot (gCopy0.object! cpBearId)
  let preCopyLki := Game.lkiEventObjectAsGameObject preCopySnap
  let gCopyLive :=
    gCopy0.createEffect (.layered (.objects #[cpBearId]) (.copy hero) .untilEndOfTurn) (cause := some testCause)
  let liveObj := gCopyLive.object! cpBearId
  let lkiResnap := gCopyLive.snapshot preCopyLki
  -- Unchosen `protGrantDef` (`chosenCardType == none`):
  let gProtUnchosen :=
    addPermanent (addPermanent (addPermanent (addPermanent g3 protGrantDef p0 p0) bear p0 p0) artNonCreatDef p0 p0)
      shock p1 p1
  let protBear0 := (gProtUnchosen.permanentsOf p0).find? (·.name == bear.name) |>.get!
  let protCog0 := (gProtUnchosen.permanentsOf p0).find? (·.name == artNonCreatDef.name) |>.get!
  let shockSrc0 := (gProtUnchosen.permanentsOf p1)[0]!
  let protUnchosenBear := gProtUnchosen.protectedFrom protBear0 shockSrc0
  let protUnchosenBearKw :=
    EvalExpr.evalObjectPred gProtUnchosen { controller := p0 } (.live protBear0) (.hasKeyword (.param .protection))
  let protCogKw :=
    EvalExpr.evalObjectPred gProtUnchosen { controller := p0 } (.live protCog0) (.hasKeyword (.param .protection))
  let protCogId := (gProtChosen.permanentsOf p0).find? (·.name == artNonCreatDef.name) |>.get!.id
  let shockSrc := (gProtChosen.permanentsOf p1)[0]!
  let protBearHas := gProtChosen.protectedFrom (gProtChosen.object! protBearId) shockSrc
  let protBearKw :=
    EvalExpr.evalObjectPred gProtChosen { controller := p0 } (.live (gProtChosen.object! protBearId)) (.hasKeyword (.param .protection))
  let protCogHas := gProtChosen.protectedFrom (gProtChosen.object! protCogId) shockSrc
  let protCogChosenKw :=
    EvalExpr.evalObjectPred gProtChosen { controller := p0 } (.live (gProtChosen.object! protCogId)) (.hasKeyword (.param .protection))
  -- Strip abilities from `protBear` at Layer 6 (Humility): `protectedFrom` & `.hasKeyword (.param .protection)` BOTH become FALSE!
  let gProtStripped :=
    gProtChosen.createEffect (.layered (.objects #[protBearId]) (.abilities {} .all) .indefinite)
      (cause := some testCause)
  let protBearStripped := gProtStripped.protectedFrom (gProtStripped.object! protBearId) shockSrc
  let protBearStrippedKw :=
    EvalExpr.evalObjectPred gProtStripped { controller := p0 } (.live (gProtStripped.object! protBearId)) (.hasKeyword (.param .protection))
  -- 3a(iii). Authoritative `EventObject.attackingAlone` on `ceasedToExist`:
  --          `p0` attacks with TWO creatures (`hasteBear`, `hero`); `hasteBear` is owned by `p1` (stolen by `p0`)
  --          so when `p1` concedes, `hasteBear` `ceasedToExist` (`hero` is still attacking) -> `eo.attackingAlone` is FALSE!
  let hasteBearDef : CardDef := { bear with name := "P54i3 HasteBear", keywords := #[Keyword.haste] }
  let gCbt0 := addPermanent (addPermanent g3 hasteBearDef p1 p1) hero p0 p0
  let cbtBearId := (gCbt0.permanentsOf p1)[0]!.id
  let cbtHeroId := (gCbt0.permanentsOf p0)[0]!.id
  let gCbt1 :=
    gCbt0.createEffect (.layered (.objects #[cbtBearId]) (.control p0) .indefinite) (cause := some testCause)
  let gCbtAtk :=
    mustApply (gCbt1.beginStep .declareAttackers) p0 (.declareAttackers #[cbtBearId, cbtHeroId] (some p2) #[] #[])
  let gCbtLeave := mustApply gCbtAtk p1 .concede
  let bearCeasedLki := GameEvent.lastKnownBefore? gCbtLeave.events cbtBearId
  let ceasedNotAlone :=
    bearCeasedLki.any fun eo => !eo.attackingAlone
  -- 3a(iv). Departed-host `.attachedTo` LKI vs live unattached Equipment & `attFilter.zones.owner`:
  let eqDef : CardDef := { name := "P54i3 Sword", types := #[.artifact], subtypes := #[.equipment] }
  let gEq0 := addPermanent (addPermanent g3 bear p0 p0) eqDef p1 p1
  let eqHostId := (gEq0.permanentsOf p0)[0]!.id
  let eqBladeId := (gEq0.permanentsOf p1)[0]!.id
  -- Give the Sword `indestructible` ONLY while host is on battlefield, then destroy host:
  let gEq1 :=
    (gEq0.attachSourceTo (gEq0.object! eqBladeId) (gEq0.object! eqHostId) (cause := some testCause)).createEffect
      (.layered (.objects #[eqBladeId]) (.abilities { keywords := #[Keyword.indestructible] } .none) (.whileSourceOnBattlefield eqHostId))
      (cause := some testCause)
  let (gEqDied, _) := gEq1.move eqHostId (.graveyard p0) none (verb := some .destroy) (cause := some testCause)
  let deadHostSnap := GameEvent.lastKnownBefore? gEqDied.events eqHostId |>.get!
  let deadHostLki := Game.lkiEventObjectAsGameObject deadHostSnap
  -- Sword is now live & unattached (and lost indestructible when host died!), yet pre-unattach LKI HAD indestructible!
  -- Also Sword is controlled by `p1` (NOT `p0`), so `attFilter.zones.owner := .ofPlayer .you` (for `p0`) must NOT match!
  let evalEqPreUnattachInd :=
    EvalExpr.evalCondition gEqDied { controller := p0, sourceId := some eqHostId, sourceSnapshot := some deadHostSnap }
      (.exists (.inZones .battlefield (.all #[.hasSubtype (.literal .equipment), .hasKeyword (.simple .indestructible), .attachedTo .this])))
  let evalEqOwnerMismatch :=
    EvalExpr.evalCondition gEqDied { controller := p0, sourceId := some eqHostId, sourceSnapshot := some deadHostSnap }
      (.exists (.filter .this (.hasAttachment { zones := { zones := #[.battlefield], owner := .ofPlayer .you }, pred := .hasSubtype (.literal .equipment) })))
  let coreEqOwnerMismatch :=
    gEqDied.evalTriggerCond p0 (some deadHostLki) none
      (.exists (.filter .this (.hasAttachment { zones := { zones := #[.battlefield], owner := .ofPlayer .you }, pred := .hasSubtype (.literal .equipment) })))
  let item3aOk :=
    mustHold "3a_hasActiveCopyLkiGuard"
      (gCopyLive.hasActiveCopy liveObj &&
       !gCopyLive.hasActiveCopy preCopyLki &&
       !lkiResnap.isCopy &&
       !gCopyLive.evalTriggerCond p0 none (some preCopyLki) (.exists (.filter .triggerSubject .isCopy))) &&
    mustHold "3a_protChosenStaticLayer6Parity"
      (!protUnchosenBear && !protUnchosenBearKw && !protCogKw &&
       protBearHas && protBearKw && !protCogHas && !protCogChosenKw &&
       !protBearStripped && !protBearStrippedKw) &&
    mustHold "3a_lkiCombatWindowCeasedToExist" ceasedNotAlone &&
    mustHold "3a_departedHostAttachedToLkiAndOwner"
      (evalEqPreUnattachInd && !evalEqOwnerMismatch && !coreEqOwnerMismatch)
  mustHold "3a" item3aOk &&
  mustHold "3.replay"
    (replayOk #[gCopyLive]) &&
  mustHold "3.replay"
    (replayOk #[gProtStripped]) &&
  mustHold "3.replay"
    (replayOk #[gCbtLeave]) &&
  mustHold "3.replay"
    (replayOk #[gEqDied])

#guard
  -- `zoneEndpointMatches` `liveObjectHasExtraKeyword` on Layer-6 granted `.protection .chosenCardType`:
  -- destroying `protBear` inside a batch triggers `protWatchDef` (`zoneChange (.hasKeyword (.param .protection))`)!
  let gProtDied :=
    gProtChosen.withBatch (some testCause) fun g =>
      (g.move protBearId (.graveyard p0) none (verb := some .destroy) (cause := some testCause)).1
  let epMatchesProt := !gProtDied.waitingTriggers.isEmpty
  -- 3b(i). Off-battlefield Layer-4 CDAs (`.allCreatureTypes` & `.setTypes`) in `evalLayer4Full`, `types`, `supertypes`, `hasSubtype`:
  let cdaAllTypesDef : CardDef := {
    creature "P54i3 ChangelingCda" ManaCost.zero #[.shapeshifter] 2 2 with
    staticAbilities := #[.characteristicDefining .allCreatureTypes]
  }
  let cdaSetTypesDef : CardDef := {
    creature "P54i3 SetTypeCda" ManaCost.zero #[] 1 1 with
    staticAbilities := #[.characteristicDefining (.setTypes { mode := .add, types := #[.artifact], supertypes := #[.legendary], subtypes := #[.elf] })]
  }
  let gCda0 := insertObject (insertObject g3 cdaAllTypesDef p0 (.hand p0)) cdaSetTypesDef p0 (.graveyard p0)
  let cdaAllObj := gCda0.object! (gCda0.player p0).hand.back!
  let cdaSetObj := gCda0.object! (gCda0.player p0).graveyard.back!
  let offBfCdaOk :=
    gCda0.hasSubtype cdaAllObj .dragon &&
    gCda0.hasSubtype cdaAllObj .elf &&
    (gCda0.types cdaSetObj).contains .artifact &&
    (gCda0.supertypes cdaSetObj).contains .legendary &&
    gCda0.hasSubtype cdaSetObj .elf
  -- 3b(ii). `.otherSpellsManaValueThisTurn` self-exclusion when stack ObjectId != battlefield ObjectId:
  let mv3BearDef : CardDef := creature "P54i3 ThreeDrop" (ManaCost.ofGeneric 3) #[.bear] 3 3
  let mv2InstDef : CardDef := {
    name := "P54i3 TwoInst", manaCost := ManaCost.ofGeneric 2, types := #[.instant],
    spellAbility := some { effect := Effect.gainLife 1 }
  }
  let gOther0 :=
    (insertObject (insertObject (emptyHand g3 p0) mv3BearDef p0 (.hand p0)) mv2InstDef p0 (.hand p0)).addMana p0 .colorless 5
  let id3 := (gOther0.player p0).hand[0]!
  let id2 := (gOther0.player p0).hand[1]!
  let gOther1 := mustApply (mustApply gOther0 p0 (.cast id3)) p0 .pay
  let gOther2 := mustApply (mustApply (mustApply gOther1 p0 .pass) p1 .pass) p2 .pass
  let gOther3 := mustApply (mustApply gOther2 p0 (.cast id2)) p0 .pay
  let gOther4 := mustApply (mustApply (mustApply gOther3 p0 .pass) p1 .pass) p2 .pass
  let bf3 := (gOther4.permanentsOf p0).find? (·.name == mv3BearDef.name) |>.get!
  -- `bf3` is on battlefield (different `ObjectId` from its stack cast!); `otherSpellsManaValueThisTurn` must be 2 (NOT 5!):
  let evalOtherMv :=
    EvalExpr.evalValue gOther4 { controller := p0, sourceId := some bf3.id } (.playerMetric .otherSpellsManaValueThisTurn .you)
  let coreOtherMvOk :=
    gOther4.evalTriggerCond p0 (some bf3) none
      (.cmp .eq (.playerMetric .otherSpellsManaValueThisTurn .you) (.const 2))
  -- 3b(iii). `Casting.timingAllowsCast` Impending printed MV & `Core.coreSorceryTimingOk` opponent `.anyPlayer` flash:
  let flashMv6Def : CardDef := {
    name := "P54i3 Flash6", types := #[.enchantment]
    staticAbilities := #[
      .ruleModifying none
        (.play (.castAsThoughFlash { relation := .anyPlayer, pred := .any } (.stat .manaValue .ge (.const 5)) false none))
    ]
  }
  let impMv6Def : CardDef := {
    creature "P54i3 ImpOverlord" (ManaCost.ofGeneric 6) #[.avatar] 5 5 with
    types := #[.enchantment, .creature]
    keywords := #[.impending 4 (CostSpec.ofGeneric 2)]
  }
  -- Opponent `p1` controls `flashMv6Def` (`.anyPlayer` flash for spells with MV >= 5); it is `p1`'s turn with priority on `p0`:
  -- `impMv6Def` is exiled with TWO permissions: one plain (`ignoreTiming := false`, `withoutManaCost := true`, higher score)
  -- and one with `ignoreTiming := true` (`withoutManaCost := false`, lower score); `coreSorceryTimingOk` MUST succeed so
  -- `playPermissionFor?` picks the higher-scoring `withoutManaCost := true` permission!
  let gFlashImp0 :=
    ((insertObject (addPermanent g3 flashMv6Def p1 p1) impMv6Def p0 .exile).record
      (GameEvent.turnBegan 2 p1)).change (.priority p0)
  let impExId := (gFlashImp0.objects.filter (·.zone == .exile)).back!.id
  let gFlashImp :=
    (gFlashImp0.createEffect
      (.permission (some p0) (.playFromExile impExId { player := p0, withoutManaCost := true }) .untilEndOfTurn)
      (cause := some testCause)).createEffect
      (.permission (some p0) (.playFromExile impExId { player := p0, ignoreTiming := true }) .untilEndOfTurn)
      (cause := some testCause)
  let impCardObj := gFlashImp.object! impExId
  let impAltFace : CardDef := { impMv6Def with manaCost := ManaCost.ofGeneric 2 }
  -- Printed MV is 6 (>= 5), so BOTH `timingAllowsCast` (even passed `impAltFace`!) AND `coreSorceryTimingOk` allow flash!
  let timingImpOk :=
    gFlashImp.timingAllowsCast p0 impAltFace (card? := some impCardObj) &&
    (gFlashImp.playPermissionFor? p0 impCardObj).any (·.withoutManaCost)
  -- 3b(iv). `.targetsOf` / `.targets` LKI & `evalStaticValL5` `.chosenX` `isLkiSnapshot`:
  let gTgt0 := insertObject (addPermanent (emptyHand g3 p0) bear p1 p1) shock p0 (.hand p0)
  let tgtBearId := (gTgt0.permanentsOf p1)[0]!.id
  let gTgtProp := mustApply (gTgt0.addMana p0 (.colored .red) 1) p0 (.cast (gTgt0.player p0).hand[0]!)
  let gTgtPaid := mustApply (mustApply gTgtProp p0 (.targets #[.permanent tgtBearId])) p0 .pay
  let tgtSpellId := gTgtPaid.stack.back!.objectId
  -- Move the spell off the stack and the bear to graveyard; LKI `CastEvent.targeted` & `damageSourceById?` still recognize the target!
  let (gTgt2, _) := gTgtPaid.move tgtSpellId (.graveyard p0) none (cause := some testCause)
  let (gTgt3, _) := gTgt2.move tgtBearId (.graveyard p1) none (cause := some testCause)
  let tgtSpellLki := Game.lkiEventObjectAsGameObject (GameEvent.lastKnownBefore? gTgt3.events tgtSpellId |>.get!)
  let coreTargetsLkiOk :=
    gTgt3.evalTriggerCond p0 (some tgtSpellLki) none (.exists (.targetsOf .this))
  -- `evalStaticValL5` `.chosenX` `isLkiSnapshot` guard (synthetic LKI with `chosenX := none` reusing an ID with historical `chosenXOf? == some 4`):
  let xCardDef : CardDef := {
    name := "P54i3 XSpell", manaCost := ⟨#[.x]⟩, types := #[.sorcery],
    spellAbility := some { effect := Effect.gainLife 1 }
  }
  let gX0 := (insertObject (emptyHand g3 p0) xCardDef p0 (.hand p0)).addMana p0 .colorless 4
  let gX1 := mustApply (mustApply (mustApply gX0 p0 (.cast (gX0.player p0).hand[0]!)) p0 (.chooseX 4)) p0 .pay
  let xStackId := gX1.stack.back!.objectId
  let (gX2, _) := gX1.move xStackId (.graveyard p0) none (cause := some testCause)
  let xLkiNone := Game.lkiEventObjectAsGameObject {
    id := some xStackId, name := xCardDef.name, owner := p0, controller := some p0,
    zone := .stack, types := #[.sorcery], chosenX := none
  }
  let xLkiGuardOk :=
    gX2.evalTriggerCond p0 (some xLkiNone) none (.cmp .eq .chosenX (.const 0))
  let item3bOk :=
    mustHold "3b_offBattlefieldLayer4Cdas" offBfCdaOk &&
    mustHold "3b_otherSpellsManaValueSelfExclusion" (evalOtherMv == 2 && coreOtherMvOk) &&
    mustHold "3b_timingAllowsCastImpendingAndCoreSorceryAnyPlayer" timingImpOk &&
    mustHold "3b_targetsLkiChosenXLkiAndZoneEndpoint"
      (coreTargetsLkiOk && xLkiGuardOk && epMatchesProt)
  mustHold "3b" item3bOk &&
  mustHold "3.replay"
    (replayOk #[gProtDied]) &&
  mustHold "3.replay"
    (replayOk #[gOther4]) &&
  mustHold "3.replay"
    (replayOk #[gTgt3]) &&
  mustHold "3.replay"
    (replayOk #[gX2])

end Part20G3


end Phase54Item3EventAlignment

section Phase54Item4EventAlignment

namespace Part20G4

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def gBase := emptyHand miniAfterDraw p0

-- 4a(i). Bounced-token `sneakAttacker` non-card discard bug (CR 108.2b / 111.8):
--        A bounced creature token in `.hand p0` is NOT a card and cannot be discarded:
--        - `discardableHandIds` excludes it;
--        - `discardPendingCard` rejects it with `.error`;
--        - `hasUsableNonPlainManaAbility` excludes it;
--        - Casting a Sneak + discard-or-pay-{2} spell with only a token attacker and no mana reverses (no free cast!).
private def tokBearDef : CardDef := { bear with name := "P54i4 TokBear", isToken := true, keywords := #[Keyword.haste] }

private def discSpellDef : CardDef := {
  name := "P54i4 DiscSpell"
  manaCost := ManaCost.zero
  types := #[.instant]
  spellAbility := some {
    effect := Effect.gainLife 3
    additionalCosts := #[AdditionalCostSpec.mandatory (CostSpec.discardCardOrPayGeneric 2)]
  }
  keywords := #[.sneak CostSpec.empty]
}

private def discManaArtDef : CardDef := {
  name := "P54i4 DiscManaArt", types := #[.artifact]
  activatedAbilities := #[{
    cost := CostSpec.ofItems #[.discard (.exact 1) .hand]
    effect := Effect.addMana #[.colored .red]
  }]
}

private def gTokInHand0 := insertObject (addPermanent gBase discManaArtDef p0 p0) tokBearDef p0 (.hand p0)

-- Sneak + discard-or-pay-{2} spell with ONLY a token attacker -> choosing discard reverses under CR 734.1 (no free cast!):
private def gSnkTok0 :=
  let g := addPermanent (insertObject gBase discSpellDef p0 (.hand p0)) tokBearDef p0 p0
  let atkId := (g.permanentsOf p0)[0]!.id
  let g := mustApply (g.beginStep .declareAttackers) p0 (.declareAttackers #[atkId] none #[] #[])
  mustApply g.advanceStep p1 (.declareBlockers #[])

private def snkTokAtkId := (gSnkTok0.permanentsOf p0)[0]!.id

private def snkTokCardId := (gSnkTok0.player p0).hand[0]!

private def gSnkTokPrompt := mustApply gSnkTok0 p0 (.castWithSneak snkTokCardId snkTokAtkId)

-- Even if `needsDiscardCard` is already set on a Sneak proposal, `.finishProposedSpellCosts .sneak`
-- bounces the token and reverses under CR 734.1 (no `.discardForAdditionalCost` prompt, no free cast!):
private def gSnkTokRev :=
  let prop := gSnkTokPrompt.proposedSpell.get!
  let gForced := gSnkTokPrompt.changes #[.pending .none, .proposedSpell (some { prop with needsDiscardCard := true })]
  match gForced.finishProposedSpellCosts .sneak true with
  | .ok g => g
  | .error e => panic! s!"gSnkTokRev failed: {e}"

#guard
  let tokInHandId := (gTokInHand0.player p0).hand[0]!
  let gTokDiscPrompt := gTokInHand0.change (.pending (.resolutionChoice p0 (.payProposalCost ⟨0⟩ .discardCard)))
  let tokDiscRejected :=
    match gTokDiscPrompt.apply p0 (.discard tokInHandId) with
    | .error _ => true
    | .ok _ => false
  let tokNonPlainManaOk := !gTokInHand0.hasUsableNonPlainManaAbility p0
  let tokDiscardIdsEmpty := (gTokInHand0.discardableHandIds p0).isEmpty
  let snkTokDiscardChoiceRejected :=
    match gSnkTokPrompt.apply p0 (.chooseAdditionalCost false) with
    | .error _ => true
    | .ok _ => false
  let snkTokNoFreeCast :=
    snkTokDiscardChoiceRejected &&
    gSnkTokRev.stack.isEmpty && gSnkTokRev.proposedSpell.isNone && gSnkTokRev.pending == .none &&
      (gSnkTokRev.player p0).life == 20 && Game.replayEvents gSnkTokRev.events == gSnkTokRev
  mustHold "4.all" (mustHold "4a_tokDiscardIdsEmpty" tokDiscardIdsEmpty) &&
  mustHold "4.all" (mustHold "4a_tokDiscRejected" tokDiscRejected) &&
  mustHold "4.all" (mustHold "4a_tokNonPlainManaOk" tokNonPlainManaOk) &&
  mustHold "4.all" (mustHold "4a_snkTokNoFreeCast" snkTokNoFreeCast)

#guard
  -- 4a(ii). `Casting.validateFrontFaceCast` Sneak `linkedExile` sacrifice parity:
  --         (a) `p0` attacks with sole creature `atkId` which has a `linkedExile` bear;
  --             casting a Sneak + mandatory-sacrifice-creature spell SUCCEEDS upfront because returning `atkId`
  --             returns the linked exiled bear to battlefield as a legal sacrifice!
  --         (b) `p0` attacks with `atkId` which anchors a `.whileSourceOnBattlefield` control effect on `p1`'s hero
  --             (sole other creature `p0` controls); casting Sneak + mandatory-sacrifice is REJECTED upfront
  --             because bouncing `atkId` returns `p1`'s hero to `p1`!
  let sneakSacSpellDef : CardDef := {
    name := "P54i4 SneakSac"
    manaCost := ManaCost.zero
    types := #[.instant]
    spellAbility := some {
      effect := Effect.gainLife 2
      additionalCosts := #[AdditionalCostSpec.mandatory CostSpec.sacrificeArtifactOrCreature]
    }
    keywords := #[.sneak CostSpec.empty]
  }
  let gSnkLink0 :=
    let g := insertObject (addPermanent (insertObject gBase sneakSacSpellDef p0 (.hand p0)) bear p0 p0) bear p0 .exile
    let atkId := (g.permanentsOf p0)[0]!.id
    let exBearId := (g.objects.filter (·.zone == .exile)).back!.id
    let g := g.changeObject atkId (.linkedExile #[exBearId])
    let g := mustApply (g.beginStep .declareAttackers) p0 (.declareAttackers #[atkId] none #[] #[])
    mustApply g.advanceStep p1 (.declareBlockers #[])
  let snkLinkAtkId := (gSnkLink0.permanentsOf p0)[0]!.id
  let snkLinkSpellId := (gSnkLink0.player p0).hand[0]!
  let gSnkLinkApplied :=
    match gSnkLink0.apply p0 (.castWithSneak snkLinkSpellId snkLinkAtkId) with
    | .ok g1 =>
      some (if g1.pending == .activateManaAbilities p0 then mustApply g1 p0 .pay else g1)
    | .error _ => none
  let gSnkCtrl0 :=
    let g := addPermanent (addPermanent (insertObject gBase sneakSacSpellDef p0 (.hand p0)) bear p0 p0) hero p1 p1
    let atkId := (g.permanentsOf p0)[0]!.id
    let oppHeroId := (g.permanentsOf p1)[0]!.id
    let g := g.createEffect (.layered (.objects #[oppHeroId]) (.control p0) (.whileSourceOnBattlefield atkId)) (cause := some testCause)
    let g := mustApply (g.beginStep .declareAttackers) p0 (.declareAttackers #[atkId] none #[] #[])
    mustApply g.advanceStep p1 (.declareBlockers #[])
  let snkCtrlAtkId := (gSnkCtrl0.permanentsOf p0).find? (·.name == bear.name) |>.get!.id
  let snkCtrlSpellId := (gSnkCtrl0.player p0).hand[0]!
  let snkCtrlRejected :=
    match gSnkCtrl0.apply p0 (.castWithSneak snkCtrlSpellId snkCtrlAtkId) with
    | .error _ => true
    | .ok _ => false
  mustHold "4.all" (mustHold "4a_validateFrontFaceCastSneakLinkedExileAndControlParity"
      (gSnkLinkApplied.any (fun g => g.pending == .resolutionChoice p0 (.payProposalCost (g.proposedSpell.get!.spellId) .sacrificeArtifactOrCreature)) &&
       snkCtrlRejected)) &&
  mustHold "4.replay"
    (replayOk (#[gTokInHand0, gSnkTok0, gSnkTokPrompt, gSnkTokRev, gSnkLink0, gSnkCtrl0] ++
      (match gSnkLinkApplied with | some g => #[g] | none => #[])))

end Part20G4


end Phase54Item4EventAlignment

end Mtg.Engine.EventTests
