import Mtg.Engine.Catalog.RealityFracture
import Mtg.Engine.Catalog.RealityFractureCommander
import Mtg.Engine.Tests.Builders
import Mtg.Engine.Tests.Events.Common
import Mtg.Engine.Agent

-- Consolidated from Part6b.lean
section
-- Merged from Part6c.lean
namespace Mtg.Engine.EventTests.Shard1
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

/-! ### Phase 34 Item 3: `sourceStillPayable` (`removePlusOneX`), `isProposalAbortedByLeave` (`sourceId`), and `redirectPendingAfterLeave` cleanup -/
section Phase34Item3EventAlignment

namespace Part6G25

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def g3 := miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })

private def gBase :=
  addPermanent
    (addPermanent
      (addPermanent (insertObject g3 bear p0 (.hand p0)) bear p0 p0)
      hero p1 p1)
    bear p2 p2

private def p0Bear := (gBase.permanentsOf p0).find? (·.name == bear.name) |>.get!

private def p1Hero := (gBase.permanentsOf p1).find? (·.name == hero.name) |>.get!

private def handBoltId := (gBase.player p0).hand.back!

-- 3a. `Choices.sourceStillPayable` (`removePlusOneX`) & `Leaving.isProposalAbortedByLeave` (`sourceId`):
private def _sharedTuple8 := gBase.putStackAbility p0Bear p0 (abilityEffect := some (Effect.gainLife 1))
private def gAbStack0 := _sharedTuple8.1
private def abObj := _sharedTuple8.2

private def abId := abObj.id

private def gAbX2 := gAbStack0.record (GameEvent.announced gAbStack0.turnNumber abId #[] (some 2) #[])

private def gBear1Counter := gAbX2.addCounters (gAbX2.object! p0Bear.id) .plusOnePlusOne 1 (cause := some testCause)

private def gBear2Counters := gBear1Counter.addCounters (gBear1Counter.object! p0Bear.id) .plusOnePlusOne 1 (cause := some testCause)

private def gBearStolen :=
  gBear2Counters.createEffect (.control p0Bear.id p1) (cause := some testCause)

-- Deferred rewind on a `castAsPartOfResolution` scope (`+2` life below `.proposalScope`)
-- when the departure also paused a departure batch with a post-leave continuation (`+3` life)
-- preserves both the pre-proposal resolution task AND the departure-batch continuation (`Review #3 Comment 1`):
private def gResCastCkpt0 :=
  (gBase.change (.addPlayer { id := ⟨3⟩, name := "Jace" })).changes #[
    .pushContinuationFrame {},
    .pushTask (.work (.gainLife p0 2 (some testCause))),
    .pushProposalScope p0 .activatedAbility ]

private def _sharedTuple44 :=
  gResCastCkpt0.putStackAbility p0Bear p0 (abilityEffect := some (Effect.gainLife 1))
private def gResCastCkpt1 := _sharedTuple44.1
private def resCastAbObj := _sharedTuple44.2

private def resCastProp : ProposedSpell := {
  caster := p0
  cost := ManaCost.empty
  spellId := resCastAbObj.id
  original := resCastAbObj
  originalSnapshot := gResCastCkpt1.snapshot resCastAbObj
  kind := .activatedAbility
  sourceId := some p0Bear.id
  resolutionCast := true
}

private def depBid34 : BatchId := ⟨905⟩

private def gResCastDep :=
  (gResCastCkpt1.change (.proposedSpell (some resCastProp))).record
    (GameEvent.playerLeftGame gResCastCkpt1.turnNumber p1
      (cause := some (.gameRule .playerLeftGame)))

private def depStartIdx34 := gResCastDep.events.size

private def gResCastWithLeaveOuter :=
  gResCastDep.changes #[
    .pauseBatch depBid34 (some (.gameRule .playerLeftGame)) (some depStartIdx34)
      (some { gResCastDep.openBatch with pending := .chooseReplacement p1 #[] }),
    .pushTask (.work (.closeBatch depBid34 depStartIdx34)),
    .pushTask (.work (.gainLife p0 3 (some testCause))) ]

-- A second departure in `leavePlayersWhoLostCore` while `rewindProposalIn == true`
-- preserves both the departure batch continuation and the pre-proposal resolution task (`Review #4`):
private def gMultiLeave0 :=
  (gResCastWithLeaveOuter.createEffect (.control p0Bear.id p2) (cause := some testCause)).record
    (GameEvent.playerLost gResCastWithLeaveOuter.turnNumber p2 .conceded)

private def _sharedTuple65 :=
  gMultiLeave0.withBatchReturn none fun g =>
    let (g', s', dep', rw') :=
      g.leavePlayersWhoLostCore none #[p1] true (flushDismissed := false)
    (g', (s', dep', rw'))
private def gMultiAfter := _sharedTuple65.1
private def sMulti := _sharedTuple65.2.1
private def depMulti := _sharedTuple65.2.2.1
private def rwMulti := _sharedTuple65.2.2.2

#guard
  let removeXProp : ProposedSpell := {
    caster := p0
    cost := ManaCost.empty
    spellId := abId
    original := abObj
    originalSnapshot := gAbX2.snapshot abObj
    kind := .activatedAbility
    sourceId := some p0Bear.id
    removePlusOneX := true
  }
  -- `p0` proposes an activated ability from `p1Hero` (`sourceId == some p1Hero.id`) while at `.chooseX p0`:
  -- when `p1` concedes, `isProposalAbortedByLeave p1 == true` immediately reverses `p0`'s proposal
  -- (rolling back journaled proposal actions and not emitting `.ceasedToExist` for `p0`'s stack ability)!
  let gCpChooseX0 := gBase.change (.pushProposalScope p0 .activatedAbility)
  let (gCpChooseX1, p1SrcAbObj) := gCpChooseX0.putStackAbility p1Hero p0 (abilityEffect := some (Effect.gainLife 1))
  let gCpChooseX2 :=
    gCpChooseX1.withProposalAction .costAction fun g =>
      g.becomeTapped (g.object! p0Bear.id) (cause := some testCause)
  let p1SrcProp : ProposedSpell := {
    caster := p0
    cost := ManaCost.empty
    spellId := p1SrcAbObj.id
    original := p1SrcAbObj
    originalSnapshot := gCpChooseX2.snapshot p1SrcAbObj
    kind := .activatedAbility
    sourceId := some p1Hero.id
  }
  let gChooseXBorrowedSrc :=
    gCpChooseX2.changes #[
      .proposedSpell (some p1SrcProp),
      .pending (.chooseX p0) ]
  let gChooseXAfterP1Leave := gChooseXBorrowedSrc.concede p1
  let p1SrcAbCeasedOnP1Leave :=
    gChooseXAfterP1Leave.events.any fun ev =>
      match ev with
      | .rules _ (.zone (.ceasedToExist snap)) _ _ => snap.id == some p1SrcAbObj.id
      | _ => false
  -- Outer non-proposal task preserved below `.proposalScope` across unpaused leave rewind (`Comment 1`):
  let gWithOuter0 :=
    gBase.changes #[
      .pushContinuationFrame {},
      .pushTask (.work (.gainLife p0 2 (some testCause))),
      .pushProposalScope p0 .activatedAbility ]
  let (gWithOuter1, outerSrcAbObj) :=
    gWithOuter0.putStackAbility p1Hero p0 (abilityEffect := some (Effect.gainLife 1))
  let outerSrcProp : ProposedSpell := {
    caster := p0
    cost := ManaCost.empty
    spellId := outerSrcAbObj.id
    original := outerSrcAbObj
    originalSnapshot := gWithOuter1.snapshot outerSrcAbObj
    kind := .activatedAbility
    sourceId := some p1Hero.id
  }
  let gChooseXWithOuter :=
    gWithOuter1.changes #[
      .proposedSpell (some outerSrcProp),
      .pending (.chooseX p0) ]
  let gChooseXWithOuterAfterLeave := (gChooseXWithOuter.playerLeavesGame p1).runUntilIdleOrPrompt 0
  mustHold "3a.sourceAndLeaveAbortOk" (!gBear1Counter.sourceStillPayable removeXProp) &&
  mustHold "3.replay"
    (replayOk #[gBear1Counter]) &&
  mustHold "3a.sourceAndLeaveAbortOk" (gBear2Counters.sourceStillPayable removeXProp) &&
  mustHold "3.replay"
    (replayOk #[gBear2Counters]) &&
  mustHold "3a.sourceAndLeaveAbortOk" (!gBearStolen.sourceStillPayable removeXProp) &&
  mustHold "3.replay"
    (replayOk #[gBearStolen]) &&
  mustHold "3a.sourceAndLeaveAbortOk" (gChooseXAfterP1Leave.proposedSpell.isNone) &&
  mustHold "3.replay"
    (replayOk #[gChooseXAfterP1Leave]) &&
  mustHold "3a.sourceAndLeaveAbortOk" (gChooseXAfterP1Leave.proposalCheckpoints.isEmpty) &&
  mustHold "3a.sourceAndLeaveAbortOk" (gChooseXAfterP1Leave.pending == .none) &&
  mustHold "3a.sourceAndLeaveAbortOk" ((gChooseXAfterP1Leave.findObject? p1SrcAbObj.id).isNone) &&
  mustHold "3a.sourceAndLeaveAbortOk" (!(gChooseXAfterP1Leave.object! p0Bear.id).status.tapped) &&
  mustHold "3a.sourceAndLeaveAbortOk" (!p1SrcAbCeasedOnP1Leave) &&
  mustHold "3a.sourceAndLeaveAbortOk" (gChooseXAfterP1Leave.log.any (·.contains "the activation is reversed (CR 602.2 / 734.1)")) &&
  mustHold "3a.sourceAndLeaveAbortOk" (gChooseXWithOuterAfterLeave.proposedSpell.isNone) &&
  mustHold "3.replay"
    (replayOk #[gChooseXWithOuterAfterLeave]) &&
  mustHold "3a.sourceAndLeaveAbortOk" (gChooseXWithOuterAfterLeave.proposalCheckpoints.isEmpty) &&
  mustHold "3a.sourceAndLeaveAbortOk" ((gChooseXWithOuterAfterLeave.player p0).life == (gBase.player p0).life + 2)

#guard
  -- Deferred rewind (`rewindProposal := true`) still rewinds when `p1` only controlled `p0Bear`
  -- and control returned to `p0` during `p1`'s departure (`Comment 2`):
  let gStolenSrc0 := gBearStolen.change (.pushProposalScope p0 .activatedAbility)
  let (gStolenSrc1, stolenSrcAbObj) :=
    gStolenSrc0.putStackAbility p0Bear p0 (abilityEffect := some (Effect.gainLife 1))
  let stolenSrcProp : ProposedSpell := {
    caster := p0
    cost := ManaCost.empty
    spellId := stolenSrcAbObj.id
    original := stolenSrcAbObj
    originalSnapshot := gStolenSrc1.snapshot stolenSrcAbObj
    kind := .activatedAbility
    sourceId := some p0Bear.id
  }
  let gStolenSrcChooseX :=
    gStolenSrc1.changes #[
      .proposedSpell (some stolenSrcProp),
      .pending (.chooseX p0) ]
  let (gStolenLeaveCore, savedStolen?, rwStolen) :=
    gStolenSrcChooseX.playerLeavesGameCore p1 (deferRestore := true)
  -- Also test `restorePending .none` with `rewindProposal := true` after `p1` left (when `sourceStillPayable` is true again):
  let gStolenDeferred0 :=
    (gBearStolen.concede p1).change (.pushProposalScope p0 .activatedAbility)
  let (gStolenDeferred1, stolenDefAbObj) :=
    gStolenDeferred0.putStackAbility p0Bear p0 (abilityEffect := some (Effect.gainLife 1))
  let stolenDefProp : ProposedSpell := {
    caster := p0
    cost := ManaCost.empty
    spellId := stolenDefAbObj.id
    original := stolenDefAbObj
    originalSnapshot := gStolenDeferred1.snapshot stolenDefAbObj
    kind := .activatedAbility
    sourceId := some p0Bear.id
  }
  let gStolenDeferred2 :=
    gStolenDeferred1.change (.proposedSpell (some stolenDefProp))
  let gStolenDeferredRewound :=
    gStolenDeferred2.stepWorkStep
      (.restorePending .none none (departed := #[p1]) (rewindProposal := true))
  -- Unrelated `restorePending .none` (`rewindProposal := false`) does NOT reverse a legal `{T}` activation
  -- whose `{T}` cost was already paid (`Comment 2`):
  let gTapPaid0 := gBase.change (.pushProposalScope p0 .activatedAbility)
  let (gTapPaid1, tapPaidAbObj) :=
    gTapPaid0.putStackAbility p0Bear p0 (abilityEffect := some (Effect.gainLife 1))
  let gTapPaid2 :=
    gTapPaid1.withProposalAction .costAction fun g =>
      g.becomeTapped (g.object! p0Bear.id) (cause := some testCause)
  let tapPaidProp : ProposedSpell := {
    caster := p0
    cost := ManaCost.empty
    spellId := tapPaidAbObj.id
    original := tapPaidAbObj
    originalSnapshot := gTapPaid2.snapshot tapPaidAbObj
    kind := .activatedAbility
    sourceId := some p0Bear.id
    tapSource := true
  }
  let gTapPaid3 := gTapPaid2.change (.proposedSpell (some tapPaidProp))
  let gTapPaidAfterUnrelatedRestore :=
    gTapPaid3.stepWorkStep
      (.restorePending .none none (departed := #[p1]) (rewindProposal := false))
  mustHold "3a.sourceAndLeaveAbortOk" (gStolenLeaveCore.proposedSpell.isNone) &&
  mustHold "3.replay"
    (replayOk #[gStolenLeaveCore]) &&
  mustHold "3a.sourceAndLeaveAbortOk" (gStolenLeaveCore.proposalCheckpoints.isEmpty) &&
  mustHold "3a.sourceAndLeaveAbortOk" (savedStolen?.isNone) &&
  mustHold "3a.sourceAndLeaveAbortOk" (!rwStolen) &&
  mustHold "3a.sourceAndLeaveAbortOk" (gStolenLeaveCore.tasks.isEmpty) &&
  mustHold "3a.sourceAndLeaveAbortOk" (gStolenDeferred2.sourceStillPayable stolenDefProp) &&
  mustHold "3a.sourceAndLeaveAbortOk" (gStolenDeferredRewound.proposedSpell.isNone) &&
  mustHold "3.replay"
    (replayOk #[gStolenDeferredRewound]) &&
  mustHold "3a.sourceAndLeaveAbortOk" (gStolenDeferredRewound.proposalCheckpoints.isEmpty) &&
  mustHold "3a.sourceAndLeaveAbortOk" (!gTapPaid3.sourceStillPayable tapPaidProp) &&
  mustHold "3a.sourceAndLeaveAbortOk" (gTapPaidAfterUnrelatedRestore.proposedSpell.isSome) &&
  mustHold "3.replay"
    (replayOk #[gTapPaidAfterUnrelatedRestore]) &&
  mustHold "3a.sourceAndLeaveAbortOk" (gTapPaidAfterUnrelatedRestore.hasProposalScope)

#guard
  let gResCastDeferredRestore :=
    (gResCastWithLeaveOuter.pushTask
      (.work (.restorePending .none none (departed := #[p1]) (rewindProposal := true)))).runUntilIdleOrPrompt 0
  -- Chaining `runPostCastCleanup`'s `.resolveRandom (.orderInto ...)` with an already-saved departure prompt
  -- (`saved? == some (.scry p0 ...)`) keeps both prompts instead of dropping `.orderInto` (`Review #3 Comment 2`):
  let gCasc2 :=
    insertObject
      (insertObject
        (insertObject gBase bear p0 .exile)
        bear p0 .exile)
      bear p0 .exile
  let cascExIds := (gCasc2.objects.filter (fun o => o.zone == .exile && o.owner == p0)).map (·.id)
  let cascCard0 := cascExIds[0]!
  let cascCard1 := cascExIds[1]!
  let cascCard2 := cascExIds[2]!
  let gCascCkpt :=
    gCasc2.changes #[
      .pushContinuationFrame {},
      .postCastCleanup (some (.cascadeBottom p0 cascCard0 #[cascCard1, cascCard2])),
      .pushProposalScope p0 (.spell false) ]
  let (gCascStack0, cascStackId) := gCascCkpt.move cascCard0 .stack (some p0) (cause := some testCause)
  let cascProp : ProposedSpell := {
    caster := p0
    cost := ManaCost.empty
    spellId := cascStackId
    original := gCascCkpt.object! cascCard0
    originalSnapshot := gCascCkpt.snapshot (gCascCkpt.object! cascCard0)
    kind := .spell
    resolutionCast := true
  }
  let savedScryPrompt : Pending := .scry p0 1
  let gCascWithProp := gCascStack0.change (.proposedSpell (some cascProp))
  let gCascRestored :=
    gCascWithProp.stepWorkStep
      (.restorePending savedScryPrompt none (departed := #[p1]) (rewindProposal := true))
  let cascOpenedOrderInto :=
    match gCascRestored.pending with
    | .resolveRandom (.orderInto ids (.library q) _) =>
      q == p0 && ids.size == 3 && ids.contains cascCard0 && ids.contains cascCard1 && ids.contains cascCard2
    | _ => false
  let gCascAfterOrder :=
    match gCascRestored.supplyOrder #[cascCard0, cascCard1, cascCard2] with
    | .ok g' => g'
    | .error _ => gCascRestored
  mustHold "3a.sourceAndLeaveAbortOk" (gResCastDeferredRestore.proposedSpell.isNone) &&
  mustHold "3a.sourceAndLeaveAbortOk" (gResCastDeferredRestore.proposalCheckpoints.isEmpty) &&
  mustHold "3a.sourceAndLeaveAbortOk" ((gResCastDeferredRestore.player p0).life == (gBase.player p0).life + 5) &&
  mustHold "3a.sourceAndLeaveAbortOk" cascOpenedOrderInto &&
  mustHold "3a.sourceAndLeaveAbortOk" (gCascAfterOrder.pending == savedScryPrompt) &&
  mustHold "3a.sourceAndLeaveAbortOk" rwMulti

#guard
  let gMultiRestored :=
    (gMultiAfter.restoreSavedPostLeave sMulti (departed := depMulti) (rewindProposal := rwMulti)).runUntilIdleOrPrompt 0
  -- 3b. `redirectPendingAfterLeave`:
  -- (i) `.payOrLetCounter`:
  --     - `q == p1` with `p0`'s spell on stack counters `p0`'s spell (unless `controlledBy o p1`);
  --     - `q == p0` when `spellId` left `.stack` clears `.payOrLetCounter` & `TaskFrame.interp`;
  --     - `q == p0` with `spellId == none` and `.unlessPays` whose target left (or controller left)
  --       clears `.payOrLetCounter` & `TaskFrame.interp`.
  let (gBoltStack0, stackBoltId) := gBase.move handBoltId .stack (some p0) (cause := some testCause)
  let gBoltOnStack :=
    gBoltStack0.change (.pushStack {
      objectId := stackBoltId
      controller := p0
      targets := #[Target.player p2]
      targetsAnnounced := true
    })
  let gPayOrCounterP1Leaves :=
    (gBoltOnStack.changes #[
      .pushContinuationFrame {},
      .pushTask (.interp { ctx := { controller := p0 }, queue := #[], stack := #[] }),
      .pending (.resolutionChoice p1 (.chooseBool "may pay {2}" (some (CostSpec.ofGeneric 2))
        (kind := .interp (isUnlessPays := true) (counterSpellId? := some stackBoltId)))) ]).concede p1
  let gPayOrCounterSpellGone :=
    (gBase.changes #[
      .pushContinuationFrame {},
      .pushTask (.interp {
        ctx := { controller := p1 }
        queue := #[]
        stack := #[.unlessPays p0 (Instruction.gainLifeFixed 1)]
      }),
      .pending (.resolutionChoice p0 (.chooseBool "may pay {2}" (some (CostSpec.ofGeneric 2))
        (kind := .interp (isUnlessPays := true) (counterSpellId? := some stackBoltId)))) ]).concede p1
  let gPayOrCounterInsteadIllegal :=
    (gBase.changes #[
      .pushContinuationFrame {},
      .pushTask (.interp {
        ctx := { controller := p0, targets := #[Target.permanent p1Hero.id], targetSpec := .creature }
        queue := #[]
        stack := #[.unlessPays p0 (Instruction.tap (.target 0))]
      }),
      .pending (.resolutionChoice p0 (.chooseBool "may pay {2}" (some (CostSpec.ofGeneric 2))
        (kind := .interp (isUnlessPays := true)))) ]).concede p1
  mustHold "3a.sourceAndLeaveAbortOk" (gMultiRestored.proposedSpell.isNone) &&
  mustHold "3a.sourceAndLeaveAbortOk" (gMultiRestored.proposalCheckpoints.isEmpty) &&
  mustHold "3a.sourceAndLeaveAbortOk" ((gMultiRestored.player p0).life == (gBase.player p0).life + 5) &&
  mustHold "3b.redirectCleanupOk" (mustHold "3b.payOrCounterP1" (gPayOrCounterP1Leaves.pending == .none &&
      (gPayOrCounterP1Leaves.player p0).graveyard.size == 1)) &&
  mustHold "3.replay"
    (replayOk #[gPayOrCounterP1Leaves]) &&
  mustHold "3b.redirectCleanupOk" (mustHold "3b.payOrCounterSpellGone" (gPayOrCounterSpellGone.pending == .none &&
      gPayOrCounterSpellGone.continuations.isEmpty)) &&
  mustHold "3.replay"
    (replayOk #[gPayOrCounterSpellGone]) &&
  mustHold "3b.redirectCleanupOk" (mustHold "3b.payOrCounterInsteadIllegal" (gPayOrCounterInsteadIllegal.pending == .none &&
      gPayOrCounterInsteadIllegal.continuations.isEmpty)) &&
  mustHold "3.replay"
    (replayOk #[gPayOrCounterInsteadIllegal])

#guard
  -- (ii) `.freeCopies`, `.ceaseCopy`, and `.bottomExiledRandom`:
  let (gCopy0, exCopyId1) := gBase.move handBoltId .exile none (isCopy := some true) (cause := some testCause)
  let gCopiesFreeP1Leaves :=
    ((gCopy0.change (.pushContinuationFrame {
      pendingFreeCopies := some (p1, #[exCopyId1], 3, 1)
    })).change (.pending (.resolutionChoice p1 (.castDuringResolution (.freeCopies #[exCopyId1] 3 1))))).concede p1
  let gCopiesFreeUnpayable :=
    ((gCopy0.change (.pushContinuationFrame {
      pendingFreeCopies := some (p0, #[exCopyId1], 0, 0)
    })).change (.pending (.resolutionChoice p0 (.castDuringResolution (.freeCopies #[exCopyId1] 0 0))))).concede p1
  let gMayCastCopyP1Leaves :=
    ((gCopy0.change (.pushContinuationFrame {})).change
      (.pending (.resolutionChoice p1 (.castDuringResolution { eligible := #[exCopyId1], cleanup := .ceaseCopy })))).concede p1
  let gMayCastCopyGone :=
    ((gBase.change (.pushContinuationFrame {})).change
      (.pending (.resolutionChoice p0 (.castDuringResolution { eligible := #[handBoltId], cleanup := .ceaseCopy })))).concede p1
  mustHold "3b.redirectCleanupOk" (mustHold "3b.copiesFreeP1" (gCopiesFreeP1Leaves.pending == .none &&
      (gCopiesFreeP1Leaves.findObject? exCopyId1).isNone &&
      gCopiesFreeP1Leaves.continuations.isEmpty)) &&
  mustHold "3.replay"
    (replayOk #[gCopiesFreeP1Leaves]) &&
  mustHold "3b.redirectCleanupOk" (mustHold "3b.copiesFreeUnpayable" (gCopiesFreeUnpayable.pending == .none &&
      (gCopiesFreeUnpayable.findObject? exCopyId1).isNone &&
      gCopiesFreeUnpayable.continuations.isEmpty)) &&
  mustHold "3.replay"
    (replayOk #[gCopiesFreeUnpayable]) &&
  mustHold "3b.redirectCleanupOk" (mustHold "3b.mayCastCopyP1" (gMayCastCopyP1Leaves.pending == .none &&
      (gMayCastCopyP1Leaves.findObject? exCopyId1).isNone &&
      gMayCastCopyP1Leaves.log.any (·.endsWith "ceases to exist"))) &&
  mustHold "3.replay"
    (replayOk #[gMayCastCopyP1Leaves]) &&
  mustHold "3b.redirectCleanupOk" (mustHold "3b.mayCastCopyGone" (gMayCastCopyGone.pending == .none &&
      gMayCastCopyGone.continuations.isEmpty)) &&
  mustHold "3.replay"
    (replayOk #[gMayCastCopyGone])

#guard
  let p0TopLibId := (gBase.player p0).library.back!
  let (gCasc0, exOtherId) := gBase.move p0TopLibId .exile none (cause := some testCause)
  let gCascadeCardGone :=
    ((gCasc0.change (.pushContinuationFrame {})).change
      (.pending (.resolutionChoice p0 (.castDuringResolution {
        eligible := #[handBoltId]
        cleanup := .bottomExiledRandom p0 #[exOtherId, p1Hero.id]
      })))).concede p1
  -- (iii) `.chooseOption (.mode .interp)`, `.chooseObjects` (tap Humans), and `.putFromHand`:
  let gTrigOrP1Leaves :=
    (gBase.changes #[
      .pushContinuationFrame {},
      .pushTask (.interp {
        ctx := { controller := p1, sourceId := some p0Bear.id }
        queue := #[]
        stack := #[.chooseBranch #[Instruction.gainLifeFixed 2] false]
      }),
      .pending (.resolutionChoice p1 (.chooseOption (.mode .interp))) ]).concede p1
  let gTapHumansP1Leaves :=
    ((gBase.change (.pushContinuationFrame {})).change
      (.pending (.resolutionChoice p1 (.chooseObjects {
        candidates := #[]
        prompt := "tap any number of untapped Humans you control"
        policy := .range 0 0 true
        action := .resumeInterp
        liveZone? := some .battlefield
      })))).concede p1
  let gPutArtP1Leaves :=
    ((gBase.change (.pushContinuationFrame {})).change
      (.pending (.resolutionChoice p1 (.chooseObjects {
        candidates := #[]
        prompt := "may put an artifact card from your hand onto the battlefield"
        policy := .range 0 1 true
        action := .putFromHand false true
        liveZone? := some .hand
      })))).concede p1
  mustHold "3b.redirectCleanupOk" (mustHold "3b.cascadeCardGone" (gCascadeCardGone.pending == .none &&
      (gCascadeCardGone.findObject? exOtherId).isNone &&
      (gCascadeCardGone.player p0).library.size == (gCasc0.player p0).library.size + 1 &&
      gCascadeCardGone.continuations.isEmpty)) &&
  mustHold "3.replay"
    (replayOk #[gCascadeCardGone]) &&
  mustHold "3b.redirectCleanupOk" (mustHold "3b.trigOrP1" (gTrigOrP1Leaves.pending == .none && gTrigOrP1Leaves.continuations.isEmpty)) &&
  mustHold "3.replay"
    (replayOk #[gTrigOrP1Leaves]) &&
  mustHold "3b.redirectCleanupOk" (mustHold "3b.tapHumansP1" (gTapHumansP1Leaves.pending == .none && gTapHumansP1Leaves.continuations.isEmpty)) &&
  mustHold "3.replay"
    (replayOk #[gTapHumansP1Leaves]) &&
  mustHold "3b.redirectCleanupOk" (mustHold "3b.putArtP1" (gPutArtP1Leaves.pending == .none && gPutArtP1Leaves.continuations.isEmpty)) &&
  mustHold "3.replay"
    (replayOk #[gPutArtP1Leaves])

end Part6G25


end Phase34Item3EventAlignment

/-! ### Phase 34 Item 4: `stillInGame` guards (`addManaUnits`, `temptWithTheRing`, `createCommandObject`, `.emblemCastSpellDamage`, `.elspethEmblem`, `registerDelayedTrigger`, `setPlayerControl`, `shuffleThen`, `.fblthpSearch`) and Layer 1–6 characteristic queries (`Interpreter`, `Turns`, `SpellResolution`) -/
section Phase34Item4EventAlignment

namespace Part6G26

private def p0 : PlayerId := ⟨0⟩

private def p2 : PlayerId := ⟨2⟩

private def g3 := miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })

private def gBase := addPermanent (addPermanent g3 bear p0 p0) bear p2 p2

private def p0Bear := (gBase.permanentsOf p0)[0]!

#guard
  let p1 : PlayerId := ⟨1⟩
  let gLeftP1 := gBase.concede p1
  -- 4a. `g.stillInGame` guards on departed `p1`:
  let gAddManaDead := gLeftP1.addMana p1 (.colored .green) 2
  let gAddManaUnitsDead := gLeftP1.addManaUnits p1 #[{ mana := .colored .red }]
  let gTemptDead := gLeftP1.temptWithTheRing p1
  let gCmdObjDead := gLeftP1.createCommandObject p1 { name := "Dead Emblem", types := #[] }
  let gChandraEmblemDead :=
    gLeftP1.applyAbilityEffect p1 (Effect.emblemCastSpellDamage 2) #[] none
  let gElspethEmblemDead :=
    gLeftP1.applyAbilityEffect p1 elspethSunsChampion.activatedAbilities[2]!.effect #[] none
  let gDelayTrigDead :=
    gLeftP1.registerDelayedTrigger {
      controller := p1
      source := some p0Bear
      kind := .endStepExile p0Bear.id
      cause := testCause
    }
  let gCtrlTargetDead := gLeftP1.setPlayerControl p1 p0
  let gCtrlByDead := gLeftP1.setPlayerControl p0 p1
  -- `shuffleThen` on departed `p1` skips `shuffleLibrary p1` and runs `PostStep.runAfterRandom`
  -- so surviving `p0` gains 3 life without opening `.resolveRandom (.shuffleLibrary p1)`:
  let p0LifeBeforeShufDead := (gLeftP1.player p0).life
  let gShuffleThenDead := gLeftP1.shuffleThen p1 (.gainLife p0 3)
  let gFblthpDead :=
    gLeftP1.applyAbilityEffect p1 fblthpKnowsTheWay.triggeredAbilities[0]!.effect #[] (some p0Bear.id)
  let stillInGameGuardsOk :=
    mustHold "4a.addMana" (gAddManaDead == gLeftP1) &&
    mustHold "4a.addManaUnits" (gAddManaUnitsDead == gLeftP1) &&
    mustHold "4a.tempt" (gTemptDead == gLeftP1) &&
    mustHold "4a.cmdObj" (gCmdObjDead == gLeftP1) &&
    mustHold "4a.chandra" (gChandraEmblemDead.objects == gLeftP1.objects && gChandraEmblemDead.log == gLeftP1.log && gChandraEmblemDead.pending == .none) &&
    mustHold "4a.elspeth" (gElspethEmblemDead.objects == gLeftP1.objects && gElspethEmblemDead.log == gLeftP1.log) &&
    mustHold "4a.delayTrig" (gDelayTrigDead == gLeftP1) &&
    mustHold "4a.ctrlTarget" (gCtrlTargetDead == gLeftP1) &&
    mustHold "4a.ctrlBy" (gCtrlByDead == gLeftP1) &&
    mustHold "4a.shufflePending" (gShuffleThenDead.pending == .none) &&
    mustHold "4a.shuffleLife" ((gShuffleThenDead.player p0).life == p0LifeBeforeShufDead + 3) &&
    mustHold "4a.fblthp" (gFblthpDead.objects == gLeftP1.objects && gFblthpDead.log == gLeftP1.log && gFblthpDead.pending == .none)
  mustHold "4a.stillInGameGuardsOk" stillInGameGuardsOk &&
  mustHold "4.replay"
    (replayOk #[gLeftP1]) &&
  mustHold "4.replay"
    (replayOk #[gShuffleThenDead])

#guard
  -- 4b. Layer 1–6 characteristic queries in `Interpreter`, `Turns`, and `SpellResolution`:
  -- (i) `Interpreter` Fblthp distinct-name search: checks `g.hasSupertype o .basic && g.isLand o`:
  --     Insert a non-land card (`bear`) into `p0`'s library and apply Layer 1 copy effects so
  --     `targetLibId` becomes a basic land (`mountain`) while all other library cards become `bear`;
  --     Fblthp's trigger with `X = 1` finds `targetLibId` and puts it into `p0`'s hand!
  let gFblthpLib := insertObject gBase bear p0 (.library p0)
  let libIds := (gFblthpLib.player p0).library
  let targetLibId := libIds.back!
  let otherLibIds := libIds.pop
  let gFblthp0 :=
    otherLibIds.foldl
      (fun g id => g.createEffect (ContinuousEffectSpec.copy id bear) (cause := some testCause))
      ((gFblthpLib.record (GameEvent.announced gFblthpLib.turnNumber p0Bear.id #[] (some 1) #[])).createEffect
        (ContinuousEffectSpec.copy targetLibId mountain) (cause := some testCause))
  let gFblthp1 :=
    let g := gFblthp0.applyAbilityEffect p0 fblthpKnowsTheWay.triggeredAbilities[0]!.effect #[] (some p0Bear.id)
    match g.pending with
    | .resolutionChoice p (.chooseObjects { candidates := ids, action := .finishSearch .., .. }) =>
      if ids == #[targetLibId] then mustApply g p (.choosePermanents ids)
      else g
    | _ => g
  let fblthpLayeredOk :=
    mustHold "4b.fblthp" ((gFblthp1.followMovedToZone? targetLibId (· == .hand p0)).isSome)
  -- (ii) `Turns.expireEffectsByDuration`: logs `{acc.name o} is no longer a copy of {printed.name}`
  --      using the remaining Layer 1 name (`"Indefinite Clone"`) after the `.untilEndOfTurn` copy expires:
  let cloneIndefDef : CardDef := { bear with name := "Indefinite Clone" }
  let cloneEotDef : CardDef := { bear with name := "EOT Clone" }
  let gExpire0 :=
    (gBase.createEffect (ContinuousEffectSpec.copy p0Bear.id cloneIndefDef) (cause := some testCause)).createEffect
      (ContinuousEffectSpec.copy p0Bear.id cloneEotDef (untilEot := true))
      (cause := some testCause)
  let gExpired := gExpire0.expireEffectsByDuration (fun _ d => d == .untilEndOfTurn) (some testCause)
  let expireLogOk :=
    mustHold "4b.expire"
      (gExpired.log.any (· == "Indefinite Clone is no longer a copy of EOT Clone"))
  -- (iii) `Turns.discardCleanupIds`: logs `g.name card` (`"Cloned Cleanup Card"`) when discarding:
  let p0HandId := (gBase.player p0).hand.back!
  let cloneCleanupDef : CardDef := { bear with name := "Cloned Cleanup Card" }
  let gCleanup0 := gBase.createEffect (ContinuousEffectSpec.copy p0HandId cloneCleanupDef) (cause := some testCause)
  let gCleanedUp := gCleanup0.discardCleanupIds p0 #[p0HandId]
  let cleanupLogOk :=
    mustHold "4b.cleanup"
      (gCleanedUp.log.any (·.endsWith "discards Cloned Cleanup Card (cleanup)"))
  -- (iv) `SpellResolution.resolveTop`: resolves a cloned stack ability whose Layer 1 name is
  --      `"Cloned Trigger Source's ability"`, pausing on `.resolutionChoice p0 (.chooseBool ..)` with `topInterp?.isSome`:
  let pauseTrigAb : TriggeredAbility :=
    TriggeredAbility.mkTrigger (.gainLife .you) {
      body := Instruction.may .you none (Instruction.drawFixed 1)
    }
  let gTrigStack0 :=
    gBase.putTriggeredAbilityOnStack p0 p0Bear pauseTrigAb "triggers"
      (eventCause := some testCause)
  let stackTrigId := gTrigStack0.stack.back!.objectId
  let cloneAbDef : CardDef := { bear with name := "Cloned Trigger Source's ability" }
  let gTrigCopied :=
    gTrigStack0.createEffect (ContinuousEffectSpec.copy stackTrigId cloneAbDef) (cause := some testCause)
  let gTrigResolving := gTrigCopied.resolveTop
  let resolveTopSrcNameOk :=
    mustHold "4b.resolveTop"
      (gTrigCopied.name (gTrigCopied.object! stackTrigId) == "Cloned Trigger Source's ability" &&
       (match gTrigResolving.pending with | .resolutionChoice q (.chooseBool ..) => q == p0 | _ => false) &&
       gTrigResolving.topInterp?.isSome)
  mustHold "4b.layeredQueriesOk" fblthpLayeredOk &&
  mustHold "4.replay"
    (replayOk #[gFblthp1]) &&
  mustHold "4b.layeredQueriesOk" expireLogOk &&
  mustHold "4.replay"
    (replayOk #[gExpired]) &&
  mustHold "4b.layeredQueriesOk" cleanupLogOk &&
  mustHold "4.replay"
    (replayOk #[gCleanedUp]) &&
  mustHold "4b.layeredQueriesOk" resolveTopSrcNameOk &&
  mustHold "4.replay"
    (replayOk #[gTrigResolving])

end Part6G26


end Phase34Item4EventAlignment

/-! ### Phase 35 Item 1: Preserve pre-proposal resolution tasks below `.proposalScope` across multi-player departures when an earlier non-aborting departure precedes an aborting departure -/
section Phase35Item1EventAlignment

namespace Part6G27

private def p0 : PlayerId := ⟨0⟩

private def p2 : PlayerId := ⟨2⟩

private def p3 : PlayerId := ⟨3⟩

private def g4 :=
  (miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana", teammate := some p3 })).change
    (.addPlayer { id := p3, name := "Jace", teammate := some p2 })

private def gBase := addPermanent (addPermanent g4 bear p0 p0) bear p3 p3

private def p0Bear := (gBase.permanentsOf p0)[0]!

private def baseLife := (gBase.player p0).life

private def leaveCause : EventCause := .gameRule .playerLeftGame

-- Shared `castAsPartOfResolution` setup with pre-proposal resolution tasks (`+2` and `+3` life)
-- stacked below `.proposalScope`:
private def gResCast0 :=
  gBase.changes #[
    .pushContinuationFrame {},
    .pushTask (.work (.gainLife p0 2 (some testCause))),
    .pushTask (.work (.gainLife p0 3 (some testCause))),
    .pushProposalScope p0 .activatedAbility ]

private def _sharedTuple9 :=
  gResCast0.putStackAbility p0Bear p0 (abilityEffect := some (Effect.gainLife 1))
private def gResCast1 := _sharedTuple9.1
private def resCastAbObj := _sharedTuple9.2

private def resCastProp : ProposedSpell := {
  caster := p0
  cost := ManaCost.empty
  spellId := resCastAbObj.id
  original := resCastAbObj
  originalSnapshot := gResCast1.snapshot resCastAbObj
  kind := .activatedAbility
  sourceId := some p0Bear.id
  resolutionCast := true
}

#guard
  -- `p3` controls `p0Bear` (so `p2` leaving first does NOT abort `resCastProp`, while `p3` leaving second DOES abort it):
  let gMultiSetup :=
    (gResCast1.createEffect (.control p0Bear.id p3) (cause := some testCause)).changes #[
      .proposedSpell (some resCastProp),
      .pending (.chooseX p0) ]
  -- 1a. `leavePlayersWhoLostCore` across `#[p2, p3]`:
  --     `p2` leaves without aborting, then `p3` leaves and aborts:
  --     both pre-proposal tasks below `.proposalScope` (`+2` and `+3` life) run (`+5` life total)!
  let gLostBoth :=
    (gMultiSetup.record (GameEvent.playerLost gMultiSetup.turnNumber p2 .conceded (cause := some leaveCause))).record
      (GameEvent.playerLost gMultiSetup.turnNumber p3 .conceded (cause := some leaveCause))
  let (gLpwlAfter, sLpwl, depLpwl, rwLpwl) := gLostBoth.leavePlayersWhoLostCore
  let gLpwlRestored :=
    (gLpwlAfter.restoreSavedPostLeave sLpwl (departed := depLpwl) (rewindProposal := rwLpwl)).runUntilIdleOrPrompt 0
  let gLpwlDirect := gLostBoth.leavePlayersWhoLost.runUntilIdleOrPrompt 0
  -- 1b. Team `concede p2` (`stepConcedeTail` across `#[p2, p3]`) across the same `castAsPartOfResolution` setup:
  let gConcedeBoth := gMultiSetup.concede p2
  mustHold "1a.lpwl"
    ((gLpwlRestored.player p2).leftTheGame &&
      (gLpwlRestored.player p3).leftTheGame &&
      gLpwlRestored.proposedSpell.isNone &&
      gLpwlRestored.proposalCheckpoints.isEmpty &&
      (gLpwlRestored.player p0).life == baseLife + 5 &&
      (gLpwlDirect.player p0).life == baseLife + 5) &&
  mustHold "1.replay"
    (replayOk #[gLpwlAfter]) &&
  mustHold "1.replay"
    (replayOk #[gLpwlRestored]) &&
  mustHold "1.replay"
    (replayOk #[gLpwlDirect]) &&
  mustHold "1b.concedeTail"
    ((gConcedeBoth.player p2).leftTheGame &&
      (gConcedeBoth.player p3).leftTheGame &&
      gConcedeBoth.proposedSpell.isNone &&
      gConcedeBoth.proposalCheckpoints.isEmpty &&
      (gConcedeBoth.player p0).life == baseLife + 5) &&
  mustHold "1.replay"
    (replayOk #[gConcedeBoth])

#guard
  -- 1c. Proposal-internal `.completeActivation` pushed ABOVE `.proposalScope` is discarded on rewind,
  --     while all three pre-proposal tasks below `.proposalScope` (`+2`, `+3`, `+4` life) survive (`+9` life total)!
  let gStripBase0 :=
    gBase.changes #[
      .pushContinuationFrame {},
      .pushTask (.work (.gainLife p0 2 (some testCause))),
      .pushTask (.work (.gainLife p0 3 (some testCause))),
      .pushTask (.work (.gainLife p0 4 (some testCause))),
      .pushProposalScope p0 .activatedAbility ]
  let (gStripBase1, stripAbObj) :=
    gStripBase0.putStackAbility p0Bear p0 (abilityEffect := some (Effect.gainLife 1))
  let stripProp : ProposedSpell := {
    resCastProp with
    spellId := stripAbObj.id
    original := stripAbObj
    originalSnapshot := gStripBase1.snapshot stripAbObj
  }
  let gStripKeeper0 :=
    ((gStripBase1.createEffect (.control p0Bear.id p3) (cause := some testCause)).changes #[
      .proposedSpell (some stripProp),
      .pending (.chooseX p0),
      .pushTask (.work .completeActivation) ]).record
      (GameEvent.playerLost gStripBase1.turnNumber p3 .conceded (cause := some leaveCause))
  let (gStripAfter, sStrip, depStrip, rwStrip) :=
    gStripKeeper0.leavePlayersWhoLostCore none #[p2] false
  let gStripRestored :=
    (gStripAfter.restoreSavedPostLeave sStrip (departed := depStrip) (rewindProposal := rwStrip)).runUntilIdleOrPrompt 0
  -- 1d. Single pre-proposal task below `.proposalScope` is NOT duplicated across either `#[p3, p2]` or `#[p2, p3]` departure:
  let gNonMoved0 :=
    gBase.changes #[
      .pushContinuationFrame {},
      .pushTask (.work (.gainLife p0 2 (some testCause))),
      .pushProposalScope p0 .activatedAbility ]
  let (gNonMoved1, nonMovedAbObj) :=
    gNonMoved0.putStackAbility p0Bear p0 (abilityEffect := some (Effect.gainLife 1))
  let nonMovedProp : ProposedSpell := {
    caster := p0
    cost := ManaCost.empty
    spellId := nonMovedAbObj.id
    original := nonMovedAbObj
    originalSnapshot := gNonMoved1.snapshot nonMovedAbObj
    kind := .activatedAbility
    sourceId := some p0Bear.id
  }
  let gNonMoved2 :=
    (gNonMoved1.createEffect (.control p0Bear.id p3) (cause := some testCause)).changes #[
      .proposedSpell (some nonMovedProp),
      .pending (.chooseX p0) ]
  let gNonMovedAbortFirst := gNonMoved2.concede p3
  let gNonMovedNonAbortFirst := gNonMoved2.concede p2
  mustHold "1c.stripKeeperAndMovedCkpt"
    (gStripRestored.proposedSpell.isNone &&
      gStripRestored.proposalCheckpoints.isEmpty &&
      gStripRestored.stack.isEmpty &&
      (gStripRestored.player p0).life == baseLife + 9) &&
  mustHold "1.replay"
    (replayOk #[gStripAfter]) &&
  mustHold "1.replay"
    (replayOk #[gStripRestored]) &&
  mustHold "1d.nonMovedNotDuplicated"
    (gNonMovedAbortFirst.proposedSpell.isNone &&
      (gNonMovedAbortFirst.player p0).life == baseLife + 2 &&
      gNonMovedNonAbortFirst.proposedSpell.isNone &&
      (gNonMovedNonAbortFirst.player p0).life == baseLife + 2) &&
  mustHold "1.replay"
    (replayOk #[gNonMovedAbortFirst]) &&
  mustHold "1.replay"
    (replayOk #[gNonMovedNonAbortFirst])

end Part6G27


end Phase35Item1EventAlignment

/-! ### Phase 35 Item 2: Preserve live non-proposal `savedPausedBatch?` across `Leaving.playerLeavesGameCore` when `shouldRewindProposal` is true -/
section Phase35Item2EventAlignment

namespace Part6G28

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def p3 : PlayerId := ⟨3⟩

private def g4 :=
  (miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })).change
    (.addPlayer { id := p3, name := "Jace" })

private def b0EtbDef : CardDef := {
  bear with
  name := "P35i2 Returned Bear"
  triggeredAbilities := #[.onEnterDraw 1]
}

private def b1RetDef : CardDef := { bear with name := "P35i2 Trailing Bear" }

private def b3DualAsEnters : CardDef := {
  bear with
  name := "P35i2 Dual Choice Bear"
  staticAbilities := #[.asEntersChooseCreatureType, .asEntersChooseOddEven]
}

private def oringDef : CardDef := { name := "P35i2 O-Ring", types := #[.enchantment] }

private def gSetup0 :=
  insertObject
    (insertObject
      (insertObject
        (addPermanent (addPermanent g4 oringDef p2 p2) bear p3 p3)
        b0EtbDef p0 .exile)
      b3DualAsEnters p3 .exile)
    b1RetDef p1 .exile

private def oringId := (gSetup0.permanentsOf p2).find? (·.name == oringDef.name) |>.get!.id

private def p3PropSrc := (gSetup0.permanentsOf p3).find? (·.name == bear.name) |>.get!

private def b0ExId := (gSetup0.objects.find? (·.name == b0EtbDef.name)).get!.id

private def b3ExId := (gSetup0.objects.find? (·.name == b3DualAsEnters.name)).get!.id

private def b1ExId := (gSetup0.objects.find? (·.name == b1RetDef.name)).get!.id

private def gLinkedP3 := gSetup0.changeObject oringId (.linkedExile #[b0ExId, b3ExId, b1ExId])

-- 2a. Non-proposal `origBid` paused by `p2`'s departure (`p2Oring` returning `#[b0ExId, b3ExId, b1ExId]`
--     and pausing on `.chooseReplacement p3` with `.closeBatch origBid` queued) while `p0` has an active
--     proposal whose source (`p3PropSrc`) is owned by `p3`:
--     - `playerLeavesGameCore p3 (deferRestore := true)` retains `origBid` in `g.currentBatch`
--       and defers `rewindAbortedProposalOnLeave` (`rw == true`);
--     - `restoreSavedPostLeave` and `concede p3` finish returning `b1ExId`, close `origBid`
--       (queuing/stacking `P35i2 Returned Bear`'s `.onEnterDraw 1` trigger), clear `g.currentBatch`,
--       dismiss `p0`'s stale `.chooseX` prompt, and rewind `p0`'s proposal!
private def gCkptP3 := gLinkedP3.change (.pushProposalScope p0 .activatedAbility)

private def _sharedTuple18 :=
  gCkptP3.putStackAbility p3PropSrc p0 (abilityEffect := some (Effect.gainLife 1))
private def gPropStackP3 := _sharedTuple18.1
private def abObjP3 := _sharedTuple18.2

private def propOnP3 : ProposedSpell := {
  caster := p0
  cost := ManaCost.empty
  spellId := abObjP3.id
  original := abObjP3
  originalSnapshot := gPropStackP3.snapshot abObjP3
  kind := .activatedAbility
  sourceId := some p3PropSrc.id
}

private def gPropActiveP3 :=
  gPropStackP3.changes #[.proposedSpell (some propOnP3), .pending (.chooseX p0)]

private def gPausedP3 := gPropActiveP3.concede p2

private def etbTriggered (g : Game) : Bool :=
  (g.permanentsOf p0).any (·.name == b0EtbDef.name) &&
    (g.permanentsOf p1).any (·.name == b1RetDef.name) &&
    (g.waitingTriggers.any (fun wt => wt.source.name == b0EtbDef.name) ||
      g.stack.any (fun se => (g.findObject? se.objectId).any (fun o => (g.name o).contains b0EtbDef.name)))

#guard
  let origBidP3? := gPausedP3.currentBatch.map Prod.fst
  let (gCoreP3, savedCoreP3?, rwCoreP3) :=
    gPausedP3.playerLeavesGameCore p3 (deferRestore := true)
  let gRestoredCoreP3 :=
    (gCoreP3.restoreSavedPostLeave savedCoreP3? (departed := #[p3]) (rewindProposal := rwCoreP3)).runUntilIdleOrPrompt 0
  mustHold "2a.coreRetainsBatchAndDefersRewind"
    (origBidP3?.isSome &&
      gCoreP3.currentBatch.map Prod.fst == origBidP3? &&
      rwCoreP3 &&
      gCoreP3.proposedSpell.isSome) &&
  mustHold "2.replay"
    (replayOk #[gPausedP3]) &&
  mustHold "2.replay"
    (replayOk #[gCoreP3]) &&
  mustHold "2a.restoredClosesBatchAndRewinds"
    (gRestoredCoreP3.currentBatch.isNone &&
      gRestoredCoreP3.pending == .none &&
      gRestoredCoreP3.proposedSpell.isNone &&
      gRestoredCoreP3.proposalCheckpoints.isEmpty &&
      etbTriggered gRestoredCoreP3) &&
  mustHold "2.replay"
    (replayOk #[gRestoredCoreP3])

#guard
  let gConcedeP3 := gPausedP3.concede p3
  mustHold "2a.concedeClosesBatchAndRewinds"
    (gConcedeP3.currentBatch.isNone &&
      gConcedeP3.pending == .none &&
      gConcedeP3.proposedSpell.isNone &&
      gConcedeP3.proposalCheckpoints.isEmpty &&
      etbTriggered gConcedeP3) &&
  mustHold "2.replay"
    (replayOk #[gConcedeP3])

#guard
  let p0DualAsEnters : CardDef := {
    bear with
    name := "P35i2 P0 Dual Choice Bear"
    staticAbilities := #[.asEntersChooseCreatureType, .asEntersChooseOddEven]
  }
  -- 2b. Non-proposal `origBid` paused by `p2`'s departure on `.chooseReplacement p0` (living chooser `p0`)
  --     while `p3` concedes and aborts `p0`'s proposal: `p3` leaving retains `origBid` AND keeps
  --     `.chooseReplacement p0` open; when `p0` finishes choosing replacement options (`"Bear"` + `odd`),
  --     `origBid` closes with `p0DualAsEnters` on the battlefield and `p0`'s proposal is rewound!
  let gSetupP0 :=
    insertObject (addPermanent (addPermanent g4 oringDef p2 p2) bear p3 p3) p0DualAsEnters p0 .exile
  let oringIdP0 := (gSetupP0.permanentsOf p2).find? (·.name == oringDef.name) |>.get!.id
  let p3PropSrcP0 := (gSetupP0.permanentsOf p3).find? (·.name == bear.name) |>.get!
  let p0ExId := (gSetupP0.objects.find? (·.name == p0DualAsEnters.name)).get!.id
  let gLinkedP0 := gSetupP0.changeObject oringIdP0 (.linkedExile #[p0ExId])
  let gCkptP0 := gLinkedP0.change (.pushProposalScope p0 .activatedAbility)
  let (gPropStackP0, abObjP0) :=
    gCkptP0.putStackAbility p3PropSrcP0 p0 (abilityEffect := some (Effect.gainLife 1))
  let propOnP0 : ProposedSpell := {
    caster := p0
    cost := ManaCost.empty
    spellId := abObjP0.id
    original := abObjP0
    originalSnapshot := gPropStackP0.snapshot abObjP0
    kind := .activatedAbility
    sourceId := some p3PropSrcP0.id
  }
  let gPausedP0 :=
    (gPropStackP0.changes #[.proposedSpell (some propOnP0), .pending (.chooseX p0)]).concede p2
  let origBidP0? := gPausedP0.currentBatch.map Prod.fst
  let gAfterP3LeaveOnP0Prompt := gPausedP0.concede p3
  let gAfterP0Type := mustApply gAfterP3LeaveOnP0Prompt p0 (.chooseName "Bear")
  let gAfterP0Done := mustApply gAfterP0Type p0 (.chooseMode 1)
  -- 2c. Checkpoint-only `ckpt.currentBatch` without any queued `.closeBatch` is NOT passed to
  --     `restorePausedBatch` (which would close it via `finishOpenBatchAndLinkedExile`), so
  --     `reverseToProposalCheckpoint?` restores `ckpt.currentBatch` intact:
  let ckptOnlyBid : BatchId := ⟨gSetup0.nextBatchId⟩
  let gCkptBatch0 :=
    (gSetup0.change (.pauseBatch ckptOnlyBid (some testCause) (some gSetup0.events.size) none)).change
      (.pushProposalScope p0 .activatedAbility)
  let (gCkptBatch1, abCkptBatch) :=
    gCkptBatch0.putStackAbility p3PropSrc p0 (abilityEffect := some (Effect.gainLife 1))
  let propCkptBatch : ProposedSpell := {
    caster := p0
    cost := ManaCost.empty
    spellId := abCkptBatch.id
    original := abCkptBatch
    originalSnapshot := gCkptBatch1.snapshot abCkptBatch
    kind := .activatedAbility
    sourceId := some p3PropSrc.id
  }
  let gCkptBatch2 :=
    gCkptBatch1.changes #[.proposedSpell (some propCkptBatch), .pending (.chooseX p0)]
  let gAfterCkptOnlyLeave := gCkptBatch2.playerLeavesGame p3
  mustHold "2b.livingChooserKeepsPromptThenRewinds"
    (origBidP0?.isSome &&
      gAfterP3LeaveOnP0Prompt.currentBatch.map Prod.fst == origBidP0? &&
      gAfterP3LeaveOnP0Prompt.proposedSpell.isSome &&
      gAfterP0Done.currentBatch.isNone &&
      gAfterP0Done.proposedSpell.isNone &&
      gAfterP0Done.proposalCheckpoints.isEmpty &&
      gAfterP0Done.pending == .none &&
      (gAfterP0Done.permanentsOf p0).any (fun o =>
        o.name == p0DualAsEnters.name &&
        o.status.chosenOdd == some true &&
        o.status.chosenCreatureType.isSome)) &&
  mustHold "2.replay"
    (replayOk #[gPausedP0]) &&
  mustHold "2.replay"
    (replayOk #[gAfterP3LeaveOnP0Prompt]) &&
  mustHold "2.replay"
    (replayOk #[gAfterP0Type]) &&
  mustHold "2.replay"
    (replayOk #[gAfterP0Done]) &&
  mustHold "2c.ckptOnlyBatchPreserved"
    (gAfterCkptOnlyLeave.proposedSpell.isNone &&
      gAfterCkptOnlyLeave.proposalCheckpoints.isEmpty &&
      gAfterCkptOnlyLeave.currentBatch.map Prod.fst == some ckptOnlyBid) &&
  mustHold "2.replay"
    (replayOk #[gAfterCkptOnlyLeave])

end Part6G28


end Phase35Item2EventAlignment

/-! ### Phase 35 Item 3: Thread `savedPending`, `departed`, and `rewindProposal` with `deferRestore` across `Concede.runConcedeTail` and `StateBasedActions.runSbaFixpointCore` -/
section Phase35Item3EventAlignment

private def hasSbaFixpointTask (g : Game) : Bool :=
  g.tasks.any fun
    | .sbaFixpoint _ => true
    | _ => false

private def countConcedeTailTasks (g : Game) : Nat :=
  g.tasks.foldl (fun acc f =>
    match f with
    | .driver (.concedeTail _) => acc + 1
    | _ => acc) 0

namespace Part6G29

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def p3 : PlayerId := ⟨3⟩

private def g4 :=
  (miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })).change
    (.addPlayer { id := p3, name := "Jace" })

private def baseLife := (g4.player p0).life

#guard
  -- 3a(i). `runConcedeTail` SBA pass pauses on `.chooseLegend` (both direct with outer task
  --        AND end-to-end `concede p1` with `savedPending` from `midResolutionOrBatch == false`):
  --        chains a SINGLE `.driver (.concedeTail ...)` carrying `savedPending`, `departed`, `rewindProposal`
  --        (with NO `.sbaFixpoint`), restores `savedPending` when `keepLegend` resolves,
  --        and runs the outer task once (`+3` life) when `savedPending` completes!
  let legDef : CardDef := { bear with name := "P35i3 Legend", supertypes := #[.legendary] }
  let gLeg0 := addPermanent (addPermanent g4 legDef p0 p0) legDef p0 p0
  let legIds := (gLeg0.permanentsOf p0).filter (·.name == legDef.name) |>.map (·.id)
  let gLegDirect :=
    (gLeg0.logLookAtTop p0 1 (looked := gLeg0.scryLookedIds p0 1)).changes #[
      .pushContinuationFrame {},
      .pushTask (.work (.gainLife p0 3 (some testCause))) ]
  let gLegDirectPaused :=
    gLegDirect.runConcedeTail {
      savedPriority := some p0
      savedPending := some (.scry p0 1)
      departed := #[p1]
    }
  let gLegDirectResolved := mustApply gLegDirectPaused p0 (.keepLegend legIds[0]!)
  let gLegDirectAfterScry :=
    mustApply gLegDirectResolved p0 (.scry (gLegDirectResolved.scryLookedIds p0 1) #[])
  let gLegE2e0 :=
    (gLeg0.changeControl (gLeg0.object! legIds[1]!) p1 (untilEot := true) (cause := some testCause)).change
      (.pushProposalScope p0 .activatedAbility)
  let (gLegE2e1, legAbObj) :=
    gLegE2e0.putStackAbility (gLegE2e0.object! legIds[0]!) p0 (abilityEffect := some (Effect.gainLife 1))
  let legProp : ProposedSpell := {
    caster := p0, cost := ManaCost.empty, spellId := legAbObj.id, original := legAbObj
    originalSnapshot := gLegE2e1.snapshot legAbObj, kind := .activatedAbility
    sourceId := some legIds[0]!
  }
  let gLegE2e2 := gLegE2e1.changes #[.proposedSpell (some legProp), .pending (.chooseX p0)]
  let gLegE2ePaused := gLegE2e2.concede p1
  let gLegE2eResolved := mustApply gLegE2ePaused p0 (.keepLegend legIds[0]!)
  let legPausedContOk :=
    gLegDirectPaused.legendChoicePending? &&
    !hasSbaFixpointTask gLegDirectPaused &&
    countConcedeTailTasks gLegDirectPaused == 1 &&
    gLegE2ePaused.legendChoicePending? &&
    !hasSbaFixpointTask gLegE2ePaused &&
    countConcedeTailTasks gLegE2ePaused == 1
  mustHold "3a.legendPause" legPausedContOk &&
  mustHold "3.replay"
    (replayOk #[gLegDirectPaused]) &&
  mustHold "3.replay"
    (replayOk #[gLegE2ePaused]) &&
  mustHold "3a.legendResolved"
    (gLegDirectResolved.pending == .scry p0 1 &&
      (gLegDirectAfterScry.player p0).life == baseLife + 3 &&
      gLegE2eResolved.pending == .chooseX p0 &&
      gLegE2eResolved.proposedSpell.isSome) &&
  mustHold "3.replay"
    (replayOk #[gLegDirectResolved]) &&
  mustHold "3.replay"
    (replayOk #[gLegDirectAfterScry]) &&
  mustHold "3.replay"
    (replayOk #[gLegE2eResolved])

#guard
  -- 3a(ii). `runConcedeTail` SBA pass pauses on `.chooseReplacement` (0/0 creature dying with two
  --         replacement choices on `p0` while `savedPending = some (.scry p0 1)` and outer task queued):
  let zeroDef : CardDef := { bear with name := "P35i3 Zero", power := some (.fixed 0), toughness := some (.fixed 0) }
  let leyA3 : CardDef := { name := "P35i3 LeyA", types := #[.enchantment] }
  let leyB3 : CardDef := { name := "P35i3 LeyB", types := #[.enchantment] }
  let gSbaRepl0 :=
    addPermanent (addPermanent (addPermanent g4 zeroDef p0 p0) leyA3 p0 p0) leyB3 p0 p0
  let zeroId := (gSbaRepl0.permanentsOf p0).find? (·.name == zeroDef.name) |>.get!.id
  let leyA3Id := (gSbaRepl0.permanentsOf p0).find? (·.name == leyA3.name) |>.get!.id
  let leyB3Id := (gSbaRepl0.permanentsOf p0).find? (·.name == leyB3.name) |>.get!.id
  let rid3A : ReplacementId := { kind := .exileOppDeath, object := some leyA3Id }
  let rid3B : ReplacementId := { kind := .exileOppDeath, object := some leyB3Id }
  let gSbaRepl1 :=
    (((gSbaRepl0.logLookAtTop p0 1 (looked := gSbaRepl0.scryLookedIds p0 1)).createEffect
      (.replacement { id := rid3A, source := some leyA3Id, controller := some p0, affectedPlayer := p0,
                      kind := .exileInsteadOfGraveyard (some zeroId) false })
      (cause := some testCause)).createEffect
      (.replacement { id := rid3B, source := some leyB3Id, controller := some p0, affectedPlayer := p0,
                      kind := .exileInsteadOfGraveyard (some zeroId) false })
      (cause := some testCause)).changes #[
      .pushContinuationFrame {},
      .pushTask (.work (.gainLife p0 3 (some testCause))) ]
  let gSbaReplPaused :=
    gSbaRepl1.runConcedeTail {
      savedPriority := some p0
      savedPending := some (.scry p0 1)
      departed := #[p1]
    }
  let sbaReplPausedOk :=
    (match gSbaReplPaused.pending with
     | .chooseReplacement q cs => q == p0 && cs == #[rid3A, rid3B]
     | _ => false) &&
    !hasSbaFixpointTask gSbaReplPaused &&
    countConcedeTailTasks gSbaReplPaused == 1
  let gSbaReplResolved := mustApply gSbaReplPaused p0 (.chooseReplacement rid3A)
  let gSbaReplAfterScry :=
    mustApply gSbaReplResolved p0 (.scry (gSbaReplResolved.scryLookedIds p0 1) #[])
  mustHold "3a.sbaReplPause" sbaReplPausedOk &&
  mustHold "3.replay"
    (replayOk #[gSbaReplPaused]) &&
  mustHold "3a.sbaReplResolved"
    (gSbaReplResolved.pending == .scry p0 1 &&
      (gSbaReplAfterScry.player p0).life == baseLife + 3) &&
  mustHold "3.replay"
    (replayOk #[gSbaReplResolved]) &&
  mustHold "3.replay"
    (replayOk #[gSbaReplAfterScry])

#guard
  -- 3b. Secondary loser `p2` loses during `runConcedeTail`'s SBA pass (`p2` is at 0 life):
  --     (i) Direct `runConcedeTail` with `castAsPartOfResolution` (`+2` and `+3` life below `.proposalScope`,
  --         `departed = #[p1]`): `runSbaFixpointCore (deferRestore := true)` threads `departed` into
  --         `leavePlayersWhoLostCore` without premature `restoreSavedPostLeave`, and `runConcedeTail`
  --         drains both `+2` and `+3` life (`baseLife + 5`)!
  --     (ii) End-to-end `concede p1` from `midResolutionOrBatch == false` while `p0` is at `.chooseX p0`
  --          on `secBear` (controlled by `p2` at 0 life): `p1` leaves with `saved? = some (.chooseX p0)`,
  --          `runConcedeTail` runs SBAs, `p2` loses and aborts `p0`'s proposal, clearing `saved?`
  --          and rewinding `proposedSpell` / `proposalCheckpoints` cleanly!
  let gSec0 := addPermanent g4 bear p0 p0
  let secBear := (gSec0.permanentsOf p0)[0]!
  let gSec1 :=
    gSec0.changes #[
      .pushContinuationFrame {},
      .pushTask (.work (.gainLife p0 2 (some testCause))),
      .pushTask (.work (.gainLife p0 3 (some testCause))),
      .pushProposalScope p0 .activatedAbility ]
  let (gSec2, secAbObj) :=
    gSec1.putStackAbility secBear p0 (abilityEffect := some (Effect.gainLife 1))
  let secProp : ProposedSpell := {
    caster := p0
    cost := ManaCost.empty
    spellId := secAbObj.id
    original := secAbObj
    originalSnapshot := gSec2.snapshot secAbObj
    kind := .activatedAbility
    sourceId := some secBear.id
    resolutionCast := true
  }
  let gSec3 :=
    ((gSec2.createEffect (.control secBear.id p2) (cause := some testCause)).loseLife p2 20
      (cause := some testCause)).change (.proposedSpell (some secProp))
  let gSecFcp :=
    gSec3.runConcedeTail {
      savedPriority := some p0
      savedPending := some (.chooseX p0)
      departed := #[p1]
    }
  let gSecE2e0 :=
    ((gSec0.createEffect (.control secBear.id p2) (cause := some testCause)).loseLife p2 20
      (cause := some testCause)).change (.pushProposalScope p0 .activatedAbility)
  let (gSecE2e1, secE2eAbObj) :=
    gSecE2e0.putStackAbility secBear p0 (abilityEffect := some (Effect.gainLife 1))
  let secE2eProp : ProposedSpell := {
    caster := p0, cost := ManaCost.empty, spellId := secE2eAbObj.id, original := secE2eAbObj
    originalSnapshot := gSecE2e1.snapshot secE2eAbObj, kind := .activatedAbility
    sourceId := some secBear.id
  }
  let gSecE2e2 := gSecE2e1.changes #[.proposedSpell (some secE2eProp), .pending (.chooseX p0)]
  let gSecAfterConcedeP1 := gSecE2e2.concede p1
  mustHold "3b.secondaryLoserThreadsAndRewinds"
    ((gSecFcp.player p2).leftTheGame &&
      gSecFcp.proposedSpell.isNone &&
      gSecFcp.proposalCheckpoints.isEmpty &&
      (gSecFcp.player p0).life == baseLife + 5 &&
      (gSecAfterConcedeP1.player p1).leftTheGame &&
      (gSecAfterConcedeP1.player p2).leftTheGame &&
      gSecAfterConcedeP1.proposedSpell.isNone &&
      gSecAfterConcedeP1.proposalCheckpoints.isEmpty &&
      gSecAfterConcedeP1.pending == .none) &&
  mustHold "3.replay"
    (replayOk #[gSecFcp]) &&
  mustHold "3.replay"
    (replayOk #[gSecAfterConcedeP1])

end Part6G29


end Phase35Item3EventAlignment

/-! ### Phase 35 Item 4: Complete `Choices.sourceStillPayable`, `Leaving.isProposalAbortedByLeave` indirect control-loss detection, `Decisions.proposalCostPromptStillPayable`, and `Continuations.stepPostStep` `.resumeChooseModeAfterLeave` / `.resumeChooseTargetsAfterLeave` source-payability checks -/
section Phase35Item4EventAlignment

namespace Part6G30

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def g3 := miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })

private def auraDef : CardDef := { name := "P35i4 Mind Lease", types := #[.enchantment] }

private def vehicleDef : CardDef := {
  name := "P35i4 Skiff", types := #[.artifact], subtypes := #[.vehicle]
  power := some (.fixed 4), toughness := some (.fixed 4)
}

private def pwDef : CardDef := {
  name := "P35i4 Walker", types := #[.planeswalker], loyalty := some 3
}

private def blackMv15 : CardDef := {
  name := "P35i4 Fifteen Black"
  manaCost := { symbols := Array.replicate 15 (.colored .black) }
  types := #[.creature], power := some (.fixed 2), toughness := some (.fixed 2)
}

private def gBase0 :=
  insertObject
    (insertObject
      (addPermanent
        (addPermanent
          (addPermanent
            (addPermanent
              (addPermanent g3 bear p0 p0)
              bear p2 p2)
            auraDef p1 p1)
          vehicleDef p0 p0)
        pwDef p0 p0)
      blackMv15 p0 (.graveyard p0))
    bear p0 (.hand p0)

private def pwInitId := (gBase0.permanentsOf p0).find? (·.name == pwDef.name) |>.get!.id

private def gBase := gBase0.recordPutCounters pwInitId .loyalty 3 (some p0) (cause := some testCause)

private def p0Bear := (gBase.permanentsOf p0).find? (·.name == bear.name) |>.get!

-- 4a. `Choices.sourceStillPayable`: `removeStoryCounter` and `removeIndestructibleCounter`:
private def _sharedTuple16 := gBase.putStackAbility p0Bear p0 (abilityEffect := some (Effect.gainLife 1))
private def gAb0 := _sharedTuple16.1
private def ab0 := _sharedTuple16.2

private def storyAb : ActivatedAbility := { cost := CostSpec.ofItems #[.removeCounters (.exact 1) (some .story) .self], effect := Effect.gainLife 1 }

private def storyProp : ProposedSpell := {
  caster := p0, cost := ManaCost.empty, spellId := ab0.id, original := ab0
  originalSnapshot := gAb0.snapshot ab0, kind := .activatedAbility
  sourceId := some p0Bear.id, activation := some storyAb
}

private def morphDef : CardDef := { creature "P35i4 Morph" ManaCost.empty #[.human] 3 3 with keywords := #[.morph CostSpec.empty] }

private def gMorphAdded := addPermanent gBase morphDef p0 p0

private def gMorph0 := setFaceDown gMorphAdded
  (gMorphAdded.permanentsOf p0 |>.find? (·.name == morphDef.name) |>.get!.id) true

private def morphObj := (gMorph0.permanentsOf p0).find? (·.status.faceDown) |>.get!

private def morphProp : ProposedSpell := {
  caster := p0, cost := ManaCost.empty, spellId := morphObj.id, sourceId := some morphObj.id
  original := morphObj, originalSnapshot := gMorph0.snapshot morphObj
  kind := .turnFaceUp, needsDiscardCard := true
}

#guard
  let indestAb : ActivatedAbility := { cost := CostSpec.ofItems #[.removeCounters (.exact 1) (some .indestructible) .self], effect := Effect.gainLife 1 }
  let indestProp : ProposedSpell := { storyProp with activation := some indestAb }
  let gWithStory := gAb0.recordPutCounters p0Bear.id .story 1 (some p0) (cause := some testCause)
  let gStoryStolen := gWithStory.createEffect (.control p0Bear.id p2) (cause := some testCause)
  let gWithIndest := gAb0.recordPutCounters p0Bear.id .indestructible 1 (some p0) (cause := some testCause)
  let gIndestStolen := gWithIndest.createEffect (.control p0Bear.id p2) (cause := some testCause)
  let sourceCountersPayableOk :=
    !gAb0.sourceStillPayable storyProp &&
    gWithStory.sourceStillPayable storyProp &&
    !gStoryStolen.sourceStillPayable storyProp &&
    !gAb0.sourceStillPayable indestProp &&
    gWithIndest.sourceStillPayable indestProp &&
    !gIndestStolen.sourceStillPayable indestProp
  mustHold "4a.sourceCountersPayable" sourceCountersPayableOk &&
  mustHold "4.replay"
    (replayOk #[gWithStory]) &&
  mustHold "4.replay"
    (replayOk #[gStoryStolen]) &&
  mustHold "4.replay"
    (replayOk #[gWithIndest]) &&
  mustHold "4.replay"
    (replayOk #[gIndestStolen])

#guard
  let p2Bear := (gBase.permanentsOf p2).find? (·.name == bear.name) |>.get!
  let p1Aura := (gBase.permanentsOf p1).find? (·.name == auraDef.name) |>.get!
  -- 4b. `Leaving.isProposalAbortedByLeave` indirect Layer 2 control-loss detection:
  --     (i) `p1`'s `p1Aura` (`.whileSourceOnBattlefield p1Aura.id`) grants `p0` control of `p2Bear`;
  --         `p0` proposes an `{X}` ability of `p2Bear` at `.chooseX p0`; when `p1` concedes OR leaves,
  --         `p0` loses control of `p2Bear` and `p0`'s proposal immediately aborts and rewinds!
  let mkIndirectGame (dur : EffectDuration) : Game :=
    let g0 :=
      (gBase.createEffect (.layered (.objects #[p2Bear.id]) (.control p0) dur)
        (cause := some testCause)).change (.pushProposalScope p0 .activatedAbility)
    let (g1, abObj) := g0.putStackAbility p2Bear p0 (abilityEffect := some (Effect.gainLife 1))
    let prop : ProposedSpell := {
      caster := p0, cost := ManaCost.empty, spellId := abObj.id, original := abObj
      originalSnapshot := g1.snapshot abObj, kind := .activatedAbility, sourceId := some p2Bear.id
    }
    g1.changes #[.proposedSpell (some prop), .pending (.chooseX p0)]
  let gIndWhileBf := mkIndirectGame (.whileSourceOnBattlefield p1Aura.id)
  let gIndUntilLeaves := mkIndirectGame (.untilSourceLeaves p1Aura.id)
  let gIndWhileInZone := mkIndirectGame (.whileInZone p1Aura.id .battlefield)
  let gIndWhileCnt :=
    (gBase.recordPutCounters p1Aura.id .charge 1 (some p1) (cause := some testCause)) |> fun gC =>
      let g0 :=
        (gC.createEffect (.layered (.objects #[p2Bear.id]) (.control p0) (.whileSourceHasCounter p1Aura.id .charge))
          (cause := some testCause)).change (.pushProposalScope p0 .activatedAbility)
      let (g1, abObj) := g0.putStackAbility p2Bear p0 (abilityEffect := some (Effect.gainLife 1))
      let prop : ProposedSpell := {
        caster := p0, cost := ManaCost.empty, spellId := abObj.id, original := abObj
        originalSnapshot := g1.snapshot abObj, kind := .activatedAbility, sourceId := some p2Bear.id
      }
      g1.changes #[.proposedSpell (some prop), .pending (.activateManaAbilities p0)]
  let gIndConceded := gIndWhileBf.concede p1
  let gIndLeftDirect := gIndWhileBf.playerLeavesGame p1
  let gIndCntConceded := gIndWhileCnt.concede p1
  --     (ii) CR 613.8 dependency via `.creaturesControlledBy p1`: `p1` controls `p2Bear` and `p0` has
  --          `.layered (.creaturesControlledBy p1) (.control p0) .indefinite`; when `p1` concedes,
  --          `p1`'s control effect ends, `.creaturesControlledBy p1` stops matching `p2Bear`, and `p0`'s
  --          proposal aborts and rewinds!
  let gDep0 :=
    ((gBase.createEffect (.control p2Bear.id p1) (cause := some testCause)).createEffect
      (.layered (.creaturesControlledBy p1) (.control p0) .indefinite)
      (cause := some testCause)).change (.pushProposalScope p0 .activatedAbility)
  let (gDep1, depAbObj) := gDep0.putStackAbility p2Bear p0 (abilityEffect := some (Effect.gainLife 1))
  let depProp : ProposedSpell := {
    caster := p0, cost := ManaCost.empty, spellId := depAbObj.id, original := depAbObj
    originalSnapshot := gDep1.snapshot depAbObj, kind := .activatedAbility, sourceId := some p2Bear.id
  }
  let gDep2 := gDep1.changes #[.proposedSpell (some depProp), .pending (.activateManaAbilities p0)]
  let gDepConceded := gDep2.concede p1
  --     (iii) Negative check: `p0Bear` (owned by `p0`) was stolen by `p1` and reclaimed by `p0` via `p1Aura`;
  --           when `p1` concedes, `p0` STILL controls `p0Bear`, so `p0`'s proposal is NOT aborted!
  let gReclaimed0 :=
    ((gBase.createEffect (.control p0Bear.id p1) (cause := some testCause)).createEffect
      (.layered (.objects #[p0Bear.id]) (.control p0) (.whileSourceOnBattlefield p1Aura.id))
      (cause := some testCause)).change (.pushProposalScope p0 .activatedAbility)
  let (gReclaimed1, recAbObj) := gReclaimed0.putStackAbility p0Bear p0 (abilityEffect := some (Effect.gainLife 1))
  let recProp : ProposedSpell := {
    caster := p0, cost := ManaCost.empty, spellId := recAbObj.id, original := recAbObj
    originalSnapshot := gReclaimed1.snapshot recAbObj, kind := .activatedAbility, sourceId := some p0Bear.id
  }
  let gReclaimed2 := gReclaimed1.changes #[.proposedSpell (some recProp), .pending (.chooseX p0)]
  let gReclaimedAfterP1 := gReclaimed2.concede p1
  let indirectAbortOk :=
    gIndWhileBf.isProposalAbortedByLeave p1 &&
    gIndUntilLeaves.isProposalAbortedByLeave p1 &&
    gIndWhileInZone.isProposalAbortedByLeave p1 &&
    gIndWhileCnt.isProposalAbortedByLeave p1 &&
    gIndConceded.proposedSpell.isNone &&
    gIndConceded.proposalCheckpoints.isEmpty &&
    gIndConceded.pending == .none &&
    gIndLeftDirect.proposedSpell.isNone &&
    gIndLeftDirect.proposalCheckpoints.isEmpty &&
    gIndCntConceded.proposedSpell.isNone &&
    gDep2.isProposalAbortedByLeave p1 &&
    gDepConceded.proposedSpell.isNone &&
    gDepConceded.proposalCheckpoints.isEmpty &&
    !gReclaimed2.isProposalAbortedByLeave p1 &&
    gReclaimedAfterP1.proposedSpell.isSome &&
    gReclaimedAfterP1.pending == .chooseX p0
  mustHold "4b.indirectAbort" indirectAbortOk &&
  mustHold "4.replay"
    (replayOk #[gIndConceded]) &&
  mustHold "4.replay"
    (replayOk #[gIndLeftDirect]) &&
  mustHold "4.replay"
    (replayOk #[gIndCntConceded]) &&
  mustHold "4.replay"
    (replayOk #[gDepConceded]) &&
  mustHold "4.replay"
    (replayOk #[gReclaimedAfterP1])

#guard
  let p0Veh := (gBase.permanentsOf p0).find? (·.name == vehicleDef.name) |>.get!
  let p0Pw := (gBase.permanentsOf p0).find? (·.name == pwDef.name) |>.get!
  -- 4c. `Decisions.proposalCostPromptStillPayable`:
  --     - `.costPicks`, `.crew`, `.zemoBoastExile` require `g.sourceStillPayable prop`;
  --     - `prop.kind == .turnFaceUp` requires `g.sourceStillPayable prop` (`faceDown` & controlled by `caster`);
  --     - `.sacrificePermanent` on `.activatedAbility` allows an already-tapped non-loyalty source,
  --       while checking loyalty payability (`controlledBy`, `!loyaltyActivatedThisTurn`, counter count / `minusX`).
  let gCostPicksOk := gAb0.change (.proposedSpell (some { storyProp with activation := none, tapSource := true }))
  let gCostPicksTapped := gCostPicksOk.becomeTapped (gCostPicksOk.object! p0Bear.id) (cause := some testCause)
  let costPicksPrompt : Pending := .resolutionChoice p0 (.payProposalCost p0Bear.id (.costPicks #[.discardACard] false))
  let (gCrew0, crewAbObj) := gBase.putStackAbility p0Veh p0 (abilityEffect := some (Effect.gainLife 1))
  let crewProp : ProposedSpell := {
    caster := p0, cost := ManaCost.empty, spellId := crewAbObj.id, original := crewAbObj
    originalSnapshot := gCrew0.snapshot crewAbObj, kind := .activatedAbility, sourceId := some p0Veh.id
  }
  let gCrewOk := gCrew0.change (.proposedSpell (some crewProp))
  let gCrewStolen := gCrewOk.createEffect (.control p0Veh.id p2) (cause := some testCause)
  let crewPrompt : Pending := .resolutionChoice p0 (.payProposalCost p0Veh.id (.crew crewAbObj.id 2))
  let zemoPrompt : Pending := .resolutionChoice p0 (.payProposalCost p0Bear.id (.zemoBoastExile ab0.id))
  let gZemoOk := gAb0.change (.proposedSpell (some { storyProp with activation := none }))
  let gZemoStolen := gZemoOk.createEffect (.control p0Bear.id p2) (cause := some testCause)
  let gMorphOk := gMorph0.change (.proposedSpell (some morphProp))
  let gMorphFaceUp := setFaceDown gMorphOk morphObj.id false
  let gMorphStolen := gMorphOk.createEffect (.control morphObj.id p2) (cause := some testCause)
  let morphDiscardPrompt : Pending := .resolutionChoice p0 (.payProposalCost morphObj.id .discardCard)
  -- `.sacrificeArtifactOrCreature` on `.activatedAbility`:
  let gSacTapPaid :=
    gCostPicksTapped.change
      (.proposedSpell (some { storyProp with activation := none, tapSource := true, needsSacrificeOther := true }))
  let sacNonLoyaltyPrompt : Pending := .resolutionChoice p0 (.payProposalCost p0Bear.id .sacrificeArtifactOrCreature)
  let (gPw0, pwAbObj) := gBase.putStackAbility p0Pw p0 (abilityEffect := some (Effect.gainLife 1))
  let pwMinus3Ab : ActivatedAbility := {
    cost := CostSpec.ofItems #[.loyalty (.minus 3)], effect := Effect.gainLife 1
  }
  let pwMinus4Ab : ActivatedAbility := {
    cost := CostSpec.ofItems #[.loyalty (.minus 4)], effect := Effect.gainLife 1
  }
  let pwMinusXAb : ActivatedAbility := {
    cost := CostSpec.ofItems #[.loyalty .minusX], effect := Effect.gainLife 1
  }
  let mkPwProp (ab : ActivatedAbility) : ProposedSpell := {
    caster := p0, cost := ManaCost.empty, spellId := pwAbObj.id, original := pwAbObj
    originalSnapshot := gPw0.snapshot pwAbObj, kind := .activatedAbility
    sourceId := some p0Pw.id, activation := some ab, needsSacrificeOther := true
  }
  let sacPwPrompt : Pending := .resolutionChoice p0 (.payProposalCost p0Pw.id .sacrificeArtifactOrCreature)
  let gPwOk := gPw0.change (.proposedSpell (some (mkPwProp pwMinus3Ab)))
  let gPwTooLow := gPw0.change (.proposedSpell (some (mkPwProp pwMinus4Ab)))
  let gPwStolen := gPwOk.createEffect (.control p0Pw.id p2) (cause := some testCause)
  let gPwAlreadyUsed :=
    gPwOk.record
      (GameEvent.abilityActivated gPwOk.turnNumber p0Pw.id (gPwOk.snapshot (gPwOk.object! p0Pw.id)) p0
        (.nonMana (some (-1)) false false false none false) (cause := some testCause))
  let gPwMinusX3Ok :=
    (gPw0.record (GameEvent.announced gPw0.turnNumber pwAbObj.id #[] (some 3) #[])).change
      (.proposedSpell (some (mkPwProp pwMinusXAb)))
  let gPwMinusX4Fail :=
    (gPw0.record (GameEvent.announced gPw0.turnNumber pwAbObj.id #[] (some 4) #[])).change
      (.proposedSpell (some (mkPwProp pwMinusXAb)))
  let costPromptPayableOk :=
    gCostPicksOk.proposalCostPromptStillPayable p0 costPicksPrompt &&
    !gCostPicksTapped.proposalCostPromptStillPayable p0 costPicksPrompt &&
    gCrewOk.proposalCostPromptStillPayable p0 crewPrompt &&
    !gCrewStolen.proposalCostPromptStillPayable p0 crewPrompt &&
    gZemoOk.proposalCostPromptStillPayable p0 zemoPrompt &&
    !gZemoStolen.proposalCostPromptStillPayable p0 zemoPrompt &&
    gMorphOk.proposalCostPromptStillPayable p0 morphDiscardPrompt &&
    !gMorphFaceUp.proposalCostPromptStillPayable p0 morphDiscardPrompt &&
    !gMorphStolen.proposalCostPromptStillPayable p0 morphDiscardPrompt &&
    gSacTapPaid.proposalCostPromptStillPayable p0 sacNonLoyaltyPrompt &&
    gPwOk.proposalCostPromptStillPayable p0 sacPwPrompt &&
    !gPwTooLow.proposalCostPromptStillPayable p0 sacPwPrompt &&
    !gPwStolen.proposalCostPromptStillPayable p0 sacPwPrompt &&
    !gPwAlreadyUsed.proposalCostPromptStillPayable p0 sacPwPrompt &&
    gPwMinusX3Ok.proposalCostPromptStillPayable p0 sacPwPrompt &&
    !gPwMinusX4Fail.proposalCostPromptStillPayable p0 sacPwPrompt
  mustHold "4c.costPromptPayable" costPromptPayableOk &&
  mustHold "4.replay"
    (replayOk #[gPwAlreadyUsed])

#guard
  -- 4d. `Continuations.stepPostStep` `.resumeChooseModeAfterLeave` and `.resumeChooseTargetsAfterLeave`:
  let mode1 : Effect := Effect.gainLife 1
  let mode2 : Effect := Effect.gainLife 2
  let gModeCkpt := gBase.change (.pushProposalScope p0 .activatedAbility)
  let (gMode1, modeAbObj) := gModeCkpt.putStackAbility p0Bear p0 (abilityEffect := some mode1)
  let modalAbProp : ProposedSpell := {
    caster := p0, cost := ManaCost.empty, spellId := modeAbObj.id, original := modeAbObj
    originalSnapshot := gMode1.snapshot modeAbObj, kind := .activatedAbility
    sourceId := some p0Bear.id, abilityModes := #[mode1, mode2], tapSource := true
  }
  let gModalAbLegal :=
    (gMode1.change (.proposedSpell (some modalAbProp))).stepPostStep (.resumeChooseModeAfterLeave p0)
  let gModalAbStolen :=
    ((gMode1.createEffect (.control p0Bear.id p2) (cause := some testCause)).change
      (.proposedSpell (some modalAbProp))).stepPostStep (.resumeChooseModeAfterLeave p0)
  let gMorphCkpt := gMorph0.change (.pushProposalScope p0 .turnFaceUp)
  let gMorphModeLegal :=
    (gMorphCkpt.changes #[.proposedSpell (some morphProp), .pending (.chooseMode p0)]).stepPostStep
      (.resumeChooseModeAfterLeave p0)
  let gMorphModeStolen :=
    ((gMorphCkpt.createEffect (.control morphObj.id p2) (cause := some testCause)).changes #[
      .proposedSpell (some morphProp), .pending (.chooseMode p0) ]).stepPostStep
      (.resumeChooseModeAfterLeave p0)
  let targEff : Effect := { targets := .player, body := Instruction.gainLifeFixed 1 }
  let (gTarg1, targAbObj) := gModeCkpt.putStackAbility p0Bear p0 (abilityEffect := some targEff)
  let targAbProp : ProposedSpell := {
    caster := p0, cost := ManaCost.empty, spellId := targAbObj.id, original := targAbObj
    originalSnapshot := gTarg1.snapshot targAbObj, kind := .activatedAbility
    sourceId := some p0Bear.id, tapSource := true
  }
  let gTargLegal :=
    (gTarg1.changes #[.proposedSpell (some targAbProp), .pending (.chooseTargets p0)]).stepPostStep
      (.resumeChooseTargetsAfterLeave p0)
  let gTargStolen :=
    ((gTarg1.createEffect (.control p0Bear.id p2) (cause := some testCause)).changes #[
      .proposedSpell (some targAbProp), .pending (.chooseTargets p0) ]).stepPostStep
      (.resumeChooseTargetsAfterLeave p0)
  let postStepPayabilityOk :=
    gModalAbLegal.proposedSpell.isSome && gModalAbLegal.pending == .chooseMode p0 &&
    gModalAbStolen.proposedSpell.isNone && gModalAbStolen.proposalCheckpoints.isEmpty &&
    gMorphModeLegal.proposedSpell.isSome &&
    gMorphModeStolen.proposedSpell.isNone && gMorphModeStolen.proposalCheckpoints.isEmpty &&
    gTargLegal.proposedSpell.isSome && gTargLegal.pending == .chooseTargets p0 &&
    gTargStolen.proposedSpell.isNone && gTargStolen.proposalCheckpoints.isEmpty
  mustHold "4d.postStepPayability" postStepPayabilityOk &&
  mustHold "4.replay"
    (replayOk #[gModalAbLegal]) &&
  mustHold "4.replay"
    (replayOk #[gModalAbStolen]) &&
  mustHold "4.replay"
    (replayOk #[gMorphModeLegal]) &&
  mustHold "4.replay"
    (replayOk #[gMorphModeStolen]) &&
  mustHold "4.replay"
    (replayOk #[gTargLegal]) &&
  mustHold "4.replay"
    (replayOk #[gTargStolen])

end Part6G30


end Phase35Item4EventAlignment

end Mtg.Engine.EventTests.Shard1

-- Merged from Part6d.lean
namespace Mtg.Engine.EventTests.Shard2
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

/- ### Phase 31 Item 1: `redirectPendingAfterLeave` `q != p` revalidation, `TaskFrame.interp` departure cleanup, and `stepWorkStep` `.restorePending` (`departed`) revalidation -/
section Phase31Item1EventAlignment

namespace Part6G12

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def g3 := miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })

private def gBase := addPermanent (addPermanent g3 bear p0 p0) bear p1 p1

private def p0BearId := (gBase.permanentsOf p0).find? (·.name == bear.name) |>.get!.id

private def p1BearId := (gBase.permanentsOf p1).find? (·.name == bear.name) |>.get!.id

private def gNoP0Bear := addPermanent g3 bear p1 p1

private def eqDef : CardDef := { name := "P31 Spear", manaCost := ManaCost.empty, types := #[.artifact], subtypes := #[.equipment] }

private def gWithEq := addPermanent gBase eqDef p0 p0

private def eqId := (gWithEq.permanentsOf p0).find? (·.name == "P31 Spear") |>.get!.id

-- 1a. `redirectPendingAfterLeave` (`q != p`) on `.sacrificeOne`, `.chooseLegend p0`,
--     `.attachEquipment`, optional creature sacrifice, and library placement:
private def p1BearInNoP0 := (gNoP0Bear.permanentsOf p1)[0]!.id

private def gP0ControlsP1Bear := gNoP0Bear.changeControl (gNoP0Bear.object! p1BearInNoP0) p0 (untilEot := true)

#guard
  let sacCrPrompt : Pending := .resolutionChoice p0 (.chooseObjects {
    candidates := #[p1BearInNoP0]
    prompt := "sacrifice a creature"
    policy := .range 1 1 false
    defaultPick := .first 1
    action := .sacrificeOne ""
    acceptSacrificeAlias := true
    liveZone? := some .battlefield
  })
  let gPendSacCr := gP0ControlsP1Bear.change (.pending sacCrPrompt)
  let gAfterSacCr := gPendSacCr.concede p1
  let gPendLegend :=
    (gBase.changeControl (gBase.object! p1BearId) p0 (untilEot := true)).change
      (.pending (.chooseLegend p0 bear.name #[p0BearId, p1BearId]))
  let gAfterLegend := gPendLegend.concede p1
  let mayAttachEqPrompt : Pending := .resolutionChoice p0 (.chooseObjects {
    candidates := #[eqId]
    prompt := "may attach an Equipment you control"
    policy := .range 0 1 true
    defaultPick := .canAttachTo p1BearId
    action := .attachEquipment p1BearId (some eqId) false
    liveZone? := some .battlefield
  })
  let gPendMayAttachEq := gWithEq.change (.pending mayAttachEqPrompt)
  let gAfterMayAttachEq := gPendMayAttachEq.concede p1
  let mayBolgPrompt : Pending := .resolutionChoice p0 (.chooseObjects {
    candidates := #[p1BearInNoP0]
    prompt := "may sacrifice another creature"
    policy := .range 0 1 true
    action := .resumeInterp
    liveZone? := some .battlefield
  })
  let gPendMayBolg := gP0ControlsP1Bear.change (.pending mayBolgPrompt)
  let gAfterMayBolg := gPendMayBolg.concede p1
  let libPlacePrompt : Pending :=
    .resolutionChoice p0 (.chooseOption (.mode (.interp (isLibrary := true) (cardId? := some p1BearId))))
  let gPendLibPlace :=
    (gBase.changes #[
      .pushContinuationFrame {},
      .pushTask (.interp {
        ctx := { controller := p0 }
        queue := #[]
        stack := #[.chooseBranch #[Instruction.drawFixed 1, Instruction.noop] true]
      }),
      .pending libPlacePrompt ])
  let gAfterLibPlace := gPendLibPlace.concede p1
  let nonFraLeaveRevalOk :=
    gAfterSacCr.pending != sacCrPrompt &&
    gAfterLegend.pending != Pending.chooseLegend p0 bear.name #[p0BearId, p1BearId] &&
    gAfterMayAttachEq.pending != mayAttachEqPrompt &&
    gAfterMayBolg.pending != mayBolgPrompt &&
    gAfterLibPlace.pending != libPlacePrompt
  mustHold "1a.nonFraLeaveRevalOk" nonFraLeaveRevalOk &&
  mustHold "1.replay"
    (replayOk #[gAfterSacCr]) &&
  mustHold "1.replay"
    (replayOk #[gAfterLegend]) &&
  mustHold "1.replay"
    (replayOk #[gAfterMayAttachEq]) &&
  mustHold "1.replay"
    (replayOk #[gAfterMayBolg]) &&
  mustHold "1.replay"
    (replayOk #[gAfterLibPlace])

#guard
  -- 1b. `redirectPendingAfterLeave` (`q != p`) on `.resolutionChoice p0`:
  --     `.amassArmy`, `.attachEquipment`, `requiredLiveObject?`, `liveOnBattlefield`,
  --     `liveTarget?`, and least-power `.sacrificeOne`:
  let armyDef : CardDef := { bear with name := "P31 Army", subtypes := #[.orc, .army] }
  let gTwoArmies :=
    let g := addPermanent (addPermanent g3 armyDef p0 p0) armyDef p1 p1
    let p1Army := (g.permanentsOf p1).find? (·.name == "P31 Army") |>.get!
    g.changeControl p1Army p0 (untilEot := true)
  let p0ArmyId := (gTwoArmies.battlefield.filter (fun o => o.owner == p0 && o.name == "P31 Army"))[0]!.id
  let p1ArmyId := (gTwoArmies.battlefield.filter (fun o => o.owner == p1 && o.name == "P31 Army"))[0]!.id
  let gPendAmass :=
    (gTwoArmies.change (.pushContinuationFrame {})).change
      (.pending (.resolutionChoice p0 (.chooseObjects {
        candidates := #[p0ArmyId, p1ArmyId]
        prompt := "choose an Army to amass Orcs 2"
        policy := .range 1 1 false
        defaultPick := .newest
        action := .amassArmy .orc 2 none
        liveZone? := some .battlefield
        autoResolveOnSingle := true
      })))
  let gAfterAmassLeave := gPendAmass.concede p1
  let attachAnyChoice : ResolutionChoice := .chooseObjects {
    candidates := #[eqId]
    prompt := "choose any number of Equipment to attach"
    policy := .range 0 1 true
    defaultPick := .canAttachTo p1BearId
    action := .attachEquipment p1BearId none true
    liveZone? := some .battlefield
  }
  let gPendAttachAny :=
    (gWithEq.change (.pushContinuationFrame {})).change
      (.pending (.resolutionChoice p0 attachAnyChoice))
  let gAfterAttachAnyLeave := gPendAttachAny.concede p1
  let sacPowChoice : ResolutionChoice := .chooseObjects {
    candidates := #[p1BearInNoP0]
    prompt := "may sacrifice another creature"
    policy := .range 0 1 true
    action := .resumeInterp
    requiredLiveObject? := some p1BearInNoP0
    liveZone? := some .battlefield
  }
  let gPendSacPow :=
    (gP0ControlsP1Bear.change (.pushContinuationFrame {})).change
      (.pending (.resolutionChoice p0 sacPowChoice))
  let gAfterSacPowLeave := gPendSacPow.concede p1
  let sacDrawChoice : ResolutionChoice :=
    .chooseBool "may sacrifice another creature" (guard := { liveOnBattlefield := #[p1BearInNoP0] })
  let gPendSacDraw :=
    (gP0ControlsP1Bear.change (.pushContinuationFrame {})).change
      (.pending (.resolutionChoice p0 sacDrawChoice))
  let gAfterSacDrawLeave := gPendSacDraw.concede p1
  let sheHulkChoice : ResolutionChoice :=
    .chooseBool "may deal 2 damage" (sourceId := some p0BearId)
      (guard := { liveTarget? := some (.permanent p1BearId) })
  let gPendSheHulk :=
    (gBase.change (.pushContinuationFrame {})).change
      (.pending (.resolutionChoice p0 sheHulkChoice))
  let gAfterSheHulkLeave := gPendSheHulk.concede p1
  let widowChoice : ResolutionChoice :=
    .chooseBool "may put a +1/+1 counter on it" (sourceId := some p1BearId)
      (guard := { liveOnBattlefield := #[p1BearId] })
  let gPendWidow :=
    (gBase.change (.pushContinuationFrame {})).change
      (.pending (.resolutionChoice p0 widowChoice))
  let gAfterWidowLeave := gPendWidow.concede p1
  let leastPowChoice : ResolutionChoice := .chooseObjects {
    candidates := #[p0BearId, p1BearId]
    prompt := "choose a least-power creature to sacrifice"
    policy := .range 1 1 false
    defaultPick := .first 1
    action := .sacrificeOne " (least power)"
    acceptSacrificeAlias := true
    liveZone? := some .battlefield
    autoResolveOnSingle := true
  }
  let gPendLeastPow :=
    (gBase.changeControl (gBase.object! p1BearId) p0 (untilEot := true)).change
      (.pending (.resolutionChoice p0 leastPowChoice))
  let gAfterLeastPowLeave := gPendLeastPow.concede p1
  let fraChoiceLeaveRevalOk :=
    (gAfterAmassLeave.object! p0ArmyId).status.plusOnePlusOne == 2 &&
    gAfterAttachAnyLeave.pending != Pending.resolutionChoice p0 attachAnyChoice &&
    gAfterSacPowLeave.pending != Pending.resolutionChoice p0 sacPowChoice &&
    gAfterSacDrawLeave.pending != Pending.resolutionChoice p0 sacDrawChoice &&
    gAfterSheHulkLeave.pending != Pending.resolutionChoice p0 sheHulkChoice &&
    gAfterWidowLeave.pending != Pending.resolutionChoice p0 widowChoice &&
    (gAfterLeastPowLeave.followMovedToZone? p0BearId (· == .graveyard p0)).isSome
  mustHold "1b.fraChoiceLeaveRevalOk" fraChoiceLeaveRevalOk &&
  mustHold "1.replay"
    (replayOk #[gAfterAmassLeave]) &&
  mustHold "1.replay"
    (replayOk #[gAfterAttachAnyLeave]) &&
  mustHold "1.replay"
    (replayOk #[gAfterSacPowLeave]) &&
  mustHold "1.replay"
    (replayOk #[gAfterSacDrawLeave]) &&
  mustHold "1.replay"
    (replayOk #[gAfterSheHulkLeave]) &&
  mustHold "1.replay"
    (replayOk #[gAfterWidowLeave]) &&
  mustHold "1.replay"
    (replayOk #[gAfterLeastPowLeave])

#guard
  -- 1c. `TaskFrame.interp` `.onBoolChoice` in `redirectPendingAfterLeave` declines cleanly
  --     when `p1` concedes during `.putFromHand`:
  let mayLandPrompt : Pending := .resolutionChoice p1 (.chooseObjects {
    candidates := #[]
    prompt := "may put a land card from your hand onto the battlefield"
    policy := .range 0 1 true
    action := .putFromHand
    liveZone? := some .hand
  })
  let gPendMayLand :=
    gBase.changes #[
      .pushContinuationFrame {},
      .pushTask (.interp {
        ctx := { controller := p1 }
        queue := #[]
        stack := #[.onBoolChoice (Instruction.drawFixed 1) .noop]
      }),
      .pending mayLandPrompt ]
  let gAfterMayLandLeave := gPendMayLand.concede p1
  let mayThenDropLeaveOk :=
    gAfterMayLandLeave.topInterp?.isNone
  -- 1d. `Continuations.stepWorkStep` `.restorePending saved promptLog departed`:
  --     revalidates `saved` after post-leave exile / SBA and routes `departed` through
  --     `redirectPendingAfterLeave`:
  let (gP1BearGone, _) := gBase.move p1BearId (.graveyard p1) none (cause := some testCause)
  let gRestoreLegend :=
    gP1BearGone.stepWorkStep
      (.restorePending (.chooseLegend p0 bear.name #[p0BearId, p1BearId]))
  let gLeftP1 := gBase.playerLeavesGame p1
  let gRestoreDeparted :=
    (gLeftP1.changes #[
      .pushContinuationFrame {},
      .pushTask (.interp {
        ctx := { controller := p1 }
        queue := #[]
        stack := #[.onBoolChoice (Instruction.drawFixed 1) .noop]
      }) ]).stepWorkStep
      (.restorePending mayLandPrompt none #[p1])
  let restorePendingRevalOk :=
    gRestoreLegend.pending == .none &&
    gRestoreDeparted.topInterp?.isNone &&
    gRestoreDeparted.pending == .none
  mustHold "1c.mayThenDropLeaveOk" mayThenDropLeaveOk &&
  mustHold "1.replay"
    (replayOk #[gAfterMayLandLeave]) &&
  mustHold "1d.restorePendingRevalOk" restorePendingRevalOk &&
  mustHold "1.replay"
    (replayOk #[gRestoreLegend]) &&
  mustHold "1.replay"
    (replayOk #[gRestoreDeparted])

end Part6G12


end Phase31Item1EventAlignment

/-! ### Phase 31 Item 2: `ContinuationFrame` entry and exit guards across Scry, Surveil, May, ChooseModes, UnlessPays, Saga chapters, `Interpreter`, and `finishAndGrantPriority` -/
section Phase31Item2EventAlignment

#guard
  let p0 : PlayerId := ⟨0⟩
  let gBase := insertObject (insertObject miniAfterDraw bear p0 (.library p0)) bear p0 (.library p0)
  let topId := (gBase.player p0).library.back!

  -- 2a. Direct calls when `gBase.continuations.isEmpty`:
  --     `beginScry`, `scryThenDraw`, `beginSurveil`, unified `.optional`, `.chooseModes`, and `.unlessPays`
  --     each push a `ContinuationFrame` on entry (`continuations.size == 1`) and pop it on exit (`continuations.isEmpty`):
  let gScry0 := gBase.beginScry p0 1
  let gScry1 := mustApply gScry0 p0 (.scry #[topId] #[])
  let gScryDraw0 := gBase.scryThenDraw p0 1 1
  let gScryDraw1 := mustApply gScryDraw0 p0 (.scry #[topId] #[])
  let gSurv0 := gBase.beginSurveil p0 1
  let gSurv1 := mustApply gSurv0 p0 (.surveil #[topId] #[])
  let gMay0 := gBase.applyEffect p0 { body := Instruction.may .you none (Instruction.drawFixed 1) } #[]
  let gMay1 := mustApply gMay0 p0 .decline
  let gOr0 := gBase.applyEffect p0 {
    body := .chooseModes {
      modes := #[{ body := Instruction.drawFixed 1 }, { body := Instruction.gainLifeFixed 2 }]
      chooseAtResolution := true
    }
  } #[]
  let gOr1 :=
    match gOr0.apply p0 (.chooseMode 1) with
    | .ok g => g
    | .error _ => gOr0
  let gUnless0 := gBase.applyEffect p0 {
    targets := .player
    body := .unlessPays (.target 0) (CostSpec.ofGeneric 1) (Instruction.drawFixed 1)
  } #[Target.player p0]
  let gUnless1 := mustApply gUnless0 p0 .decline

  let directFramesOk :=
    gBase.continuations.isEmpty &&
    gScry0.continuations.size == 1 && gScry1.continuations.isEmpty &&
    gScryDraw0.continuations.size == 1 && gScryDraw1.continuations.isEmpty &&
    gSurv0.continuations.size == 1 && gSurv1.continuations.isEmpty &&
    gMay0.continuations.size == 1 && gMay1.continuations.isEmpty &&
    gOr0.continuations.size == 1 && gOr1.continuations.isEmpty &&
    gUnless0.continuations.size == 1 && gUnless1.continuations.isEmpty

  -- 2b. Direct calls to `applyAbilityEffect` (chapter mana, each-player damage, monarch token) when
  --     `gBase.continuations.isEmpty` wrap cleanly and leave no stray `ContinuationFrame` when finished:
  let gChap0 := gBase.applyAbilityEffect p0 (Effect.chapterAddMana (.colored .green)) #[] none
  let gFra0 := gBase.applyAbilityEffect p0 { body := Instruction.dealDamageFixed (.players .eachPlayer) 1 } #[] none
  let gFrc0 :=
    gBase.applyAbilityEffect p0
      { body := Instruction.ifThen (.playerPred .you .isMonarch) (Instruction.createTokensFixed .gingerbrute 1) } #[] none

  let entrypointsFramesOk :=
    gChap0.continuations.isEmpty &&
    gFra0.continuations.isEmpty && (gFra0.player p0).life == 19 &&
    gFrc0.continuations.isEmpty

  mustHold "2a.directFramesOk" directFramesOk &&
  mustHold "2b.entrypointsFramesOk" entrypointsFramesOk &&
  mustHold "2.replay"
    (replayOk #[gScry0, gScry1, gScryDraw0, gScryDraw1, gSurv0, gSurv1,
      gMay0, gMay1, gOr0, gOr1, gUnless0, gUnless1,
      gChap0, gFra0, gFrc0])

end Phase31Item2EventAlignment

/-! ### Phase 31 Item 3: Post-pause arrival logging order and departed-player `stillInGame` guards -/
section Phase31Item3EventAlignment

#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let gBase := addPermanent (addPermanent miniAfterDraw bear p0 p0) bear p1 p1
  let p0Hand0 := (gBase.player p0).hand[0]!
  let p0Hand1 := (gBase.player p0).hand[1]!

  -- 3a. `Library.moveIdsInOrderLoop` with `prevMoved := some (p0Hand0, .library p0)` counts `p0Hand0`
  --     when it arrived in `.library p0` and logs the arrival message after moving `p0Hand1`:
  let (gMoved0, _) := gBase.move p0Hand0 (.library p0) none (libraryPosition := some .bottom) (cause := some testCause)
  let gLoopDone :=
    gMoved0.stepPostStep
      (.moveIdsInOrderLoop #[p0Hand1] (.library p0) "puts cards on bottom" (some testCause) 0 (some (p0Hand0, .library p0)))
  let moveOrderPrevOk :=
    gLoopDone.log.back? == some "puts cards on bottom" &&
    (gLoopDone.followMovedToZone? p0Hand1 (· == .library p0)).isSome

  -- 3b. Departed-player `stillInGame` guards across `Library`, `ResolutionEffects`,
  --     `Tokens`, `Interpreter`, `TriggeredAbilities`, and `Decisions`:
  let gLeft := gBase.playerLeavesGame p1
  let sIdx := gLeft.events.size
  let gReqShuf := gLeft.requestShuffle p1
  let gExTopPlay := gLeft.applyEffect p1
    { body := .moveZone (.topOfLibrary .you (.const 2)) .exile .exile
        { grantPlayPerm? := some { duration := .untilEndOfTurn, landsAllowed := true } } } #[]
  let gEmpJace := gLeft.empowerJace p1 2
  let gHandDisc := gLeft.applyEffect p1
    { body := .moveZone (.inZones (.handOf .you) .anyObject) .graveyard .discard } #[]
  let gSurvLoop := gLeft.surveilMoveLoop p1 #[p0Hand0] none

  let noRulesSince (g : Game) : Bool :=
    g.pending == .none &&
    !(g.events.extract sIdx g.events.size).any (fun e =>
      match e.change with | .rules _ => true | .engine _ => false)
  let departedStillInGameOk :=
    #[gReqShuf, gEmpJace, gSurvLoop].all (fun g => g.events.size == sIdx) &&
    noRulesSince gExTopPlay &&
    noRulesSince gHandDisc

  mustHold "3a.moveOrderPrevOk" moveOrderPrevOk &&
  mustHold "3b.departedStillInGameOk" departedStillInGameOk &&
  mustHold "3.replay"
    (replayOk #[gMoved0, gLoopDone, gLeft])

end Phase31Item3EventAlignment

/-! ### Phase 31 Item 4: CR 608.2h `.equalSourceToughness` LKI propagation and Layer 1–6 characteristic reads -/
section Phase31Item4EventAlignment

#guard
  let p0 : PlayerId := ⟨0⟩
  -- 4a. CR 608.2h `.equalSourceToughness` LKI propagation:
  --     When a creature with toughness 5 leaves the battlefield before its trigger resolves,
  --     `applyGainLife` / `TriggerRead` uses `lastKnownToughness` (`wallSnap.toughness == some 5`)
  --     so `p0` gains 5 life!
  let wallDef : CardDef := {
    bear with
    name := "P31 Wall"
    power := some (.fixed 1)
    toughness := some (.fixed 5)
  }
  let gWall0 := addPermanent miniAfterDraw wallDef p0 p0
  let wallObj := (gWall0.permanentsOf p0).find? (·.name == "P31 Wall") |>.get!
  let wallSnap := gWall0.snapshot wallObj
  let (gWallGone, _) := gWall0.move wallObj.id (.graveyard p0) none (cause := some testCause)
  let lifeBefore := (gWallGone.player p0).life
  let gWallResolved :=
    gWallGone.applyTriggeredAbility p0
      (TriggeredAbility.mkTrigger .thisLeaves { body := Instruction.gainLife (.objectStat .toughness .this) })
      (some wallObj.id) #[] #[] wallSnap.power wallSnap.toughness
  let lkiToughnessOk :=
    wallSnap.toughness == some 5 &&
    (gWallResolved.player p0).life == lifeBefore + 5

  -- 4b. Layer 1–4 graveyard queries (`gyCreatureCards`, `graveyardCardTypeCount`,
  --     `instantSorceryInGraveyard`, and `.fra .powerPerCreatureAndPlaneswalkerCard`):
  --     An artifact card in `p0`'s graveyard with an active Layer 1 `.copy` effect copying a creature
  --     or an instant is counted by `gyCreatureCards`, `graveyardCardTypeCount`,
  --     `instantSorceryInGraveyard`, and `.fra .powerPerCreatureAndPlaneswalkerCard`:
  let relicDef : CardDef := { name := "P31 Relic", manaCost := ManaCost.empty, types := #[.artifact] }
  let boltDef : CardDef := { name := "P31 Bolt", manaCost := ManaCost.empty, types := #[.instant] }
  let goyfDef : CardDef := {
    bear with
    name := "P31 Goyf"
    power := some (.fixed 0)
    toughness := some (.fixed 1)
    staticAbilities := #[.powerPerCreatureAndPlaneswalkerCard]
  }
  let gGy0 := insertObject (addPermanent miniAfterDraw goyfDef p0 p0) relicDef p0 (.graveyard p0)
  let relicGyId := (gGy0.player p0).graveyard.back!
  let goyfId := (gGy0.permanentsOf p0).find? (·.name == "P31 Goyf") |>.get!.id
  let gGyAsCreature :=
    gGy0.createEffect (.layered (.objects #[relicGyId]) (.copy bear) .indefinite)
      (cause := some testCause)
  let gGyAsInstant :=
    gGy0.createEffect (.layered (.objects #[relicGyId]) (.copy boltDef) .indefinite)
      (cause := some testCause)
  let layeredGyReadsOk :=
    gGy0.gyCreatureCards p0 == 0 &&
    gGyAsCreature.gyCreatureCards p0 == 1 &&
    gGyAsCreature.power (gGyAsCreature.object! goyfId) == 1 &&
    gGy0.instantSorceryInGraveyard p0 == 0 &&
    gGyAsInstant.instantSorceryInGraveyard p0 == 1 &&
    gGyAsInstant.graveyardCardTypeCount == 1

  mustHold "4a.lkiToughnessOk" lkiToughnessOk &&
  mustHold "4b.layeredGyReadsOk" layeredGyReadsOk &&
  mustHold "4.replay"
    (replayOk #[gWallGone, gWallResolved, gGy0, gGyAsCreature, gGyAsInstant])

end Phase31Item4EventAlignment

/-! ### Phase 32 Item 1: `ContinuationFrame` exit cleanup and game-over resolution teardown -/
section Phase32Item1EventAlignment

namespace Part6G16

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def gBase := addPermanent (addPermanent miniAfterDraw bear p0 p0) hero p1 p1

#guard
  let p0Bear := (gBase.permanentsOf p0).find? (·.name == bear.name) |>.get!
  -- 1a. `finishResolutionChoice` pops an empty `ContinuationFrame {}` pushed by `beginResolutionChoice`
  --     before `promptTriggerTargetsIfNeeded` opens `Pending.chooseTargets`:
  let gHkStack :=
    gBase.putReflexiveTrigger p0 (some p0Bear.id)
      { body := .chooseModes { minModes := .const 0, maxModes := .eventAmount, modes := Effect.hawkeyeModeEffects } }
      (lastKnownPower := some 1)
  let gHkChoseNet := mustApply gHkStack p0 (.chooseMode 0)
  let emptyFramePoppedBeforeTargetsOk :=
    gBase.continuations.isEmpty &&
    gHkStack.continuations.size == 1 &&
    (match gHkStack.pending with | .resolutionChoice q (.chooseOption (.mode (.stackTrigger _ 0 1 #[]) ..)) => q == p0 | _ => false) &&
    gHkChoseNet.pending == .chooseTargets p0 &&
    gHkChoseNet.continuations.isEmpty
  -- 1b. `finishResolutionChoice` and `finishAndGrantPriority` tear down active resolving stack entries
  --     and pop all `ContinuationFrame`s when `g.over` becomes true during `drainPendingContinuations`:
  let simpleAb : TriggeredAbility := TriggeredAbility.mkTrigger (.gainLife .you) (Effect.gainLife 1)
  let gWithAbOnStack := gBase.putTriggeredAbilityOnStack p0 p0Bear simpleAb "triggers" (eventCause := some testCause)
  let abObjId := gWithAbOnStack.stack.back!.objectId
  let abSnap := gWithAbOnStack.snapshot (gWithAbOnStack.object! abObjId)
  let gResolvingLethal :=
    (((gWithAbOnStack.loseLife p1 20 (cause := some testCause)).change
      (.pushContinuationFrame {
        resolutionFinish := some (.ability abObjId abSnap p0 (some p0Bear.id) none)
      })).change (.pushContinuationFrame {})).change (.pushTask (.sbaFixpoint {}))
  let gFraGameOver := gResolvingLethal.finishResolutionChoice
  let gPrioGameOver := gResolvingLethal.finishAndGrantPriority p0
  let gameOverTeardownOk :=
    gFraGameOver.over &&
    gFraGameOver.continuations.isEmpty &&
    gFraGameOver.stack.isEmpty &&
    (gFraGameOver.findObject? abObjId).isNone &&
    gPrioGameOver.over &&
    gPrioGameOver.continuations.isEmpty &&
    gPrioGameOver.stack.isEmpty &&
    (gPrioGameOver.findObject? abObjId).isNone
  mustHold "1a.emptyFramePoppedBeforeTargetsOk" emptyFramePoppedBeforeTargetsOk &&
  mustHold "1.replay"
    (replayOk #[gHkStack]) &&
  mustHold "1.replay"
    (replayOk #[gHkChoseNet]) &&
  mustHold "1b.gameOverTeardownOk" gameOverTeardownOk &&
  mustHold "1.replay"
    (replayOk #[gResolvingLethal]) &&
  mustHold "1.replay"
    (replayOk #[gFraGameOver]) &&
  mustHold "1.replay"
    (replayOk #[gPrioGameOver])

#guard
  -- 1c. `ResolutionEffects.finishChooseCards` `.landsTappedGainLife` and
  --     `Continuations.stepPostStep` `.shuffleThenGainLife` pop their `ContinuationFrame` when
  --     `(g.player p0).library.size ≤ 1` and `g.continuations.isEmpty`:
  let gOneCardLib := gBase.mill p0 ((gBase.player p0).library.size - 1) (cause := some testCause)
  let gTwoCardWithForest := insertObject gOneCardLib forest p0 (.library p0)
  let forestId := (gTwoCardWithForest.player p0).library.back!
  let lifeBefore := (gTwoCardWithForest.player p0).life
  let gAfterLandsGain :=
    gTwoCardWithForest.finishChooseCards p0 #[forestId] (.landsTappedGainLife 3) (cause := some testCause)
  let gAfterShuffleGain :=
    gOneCardLib.stepPostStep (.shuffleThenGainLife p0 4)
  let smallLibShuffleFrameOk :=
    (gOneCardLib.player p0).library.size == 1 &&
    gOneCardLib.continuations.isEmpty &&
    gAfterLandsGain.pending == .none &&
    gAfterLandsGain.afterRandom == .none &&
    gAfterLandsGain.continuations.isEmpty &&
    (gAfterLandsGain.player p0).life == lifeBefore + 3 &&
    (gAfterLandsGain.permanentsOf p0).any (fun o => o.name == forest.name && o.status.tapped) &&
    gAfterShuffleGain.pending == .none &&
    gAfterShuffleGain.afterRandom == .none &&
    gAfterShuffleGain.continuations.isEmpty &&
    (gAfterShuffleGain.player p0).life == (gOneCardLib.player p0).life + 4
  mustHold "1c.smallLibShuffleFrameOk" smallLibShuffleFrameOk &&
  mustHold "1.replay"
    (replayOk #[gOneCardLib]) &&
  mustHold "1.replay"
    (replayOk #[gTwoCardWithForest]) &&
  mustHold "1.replay"
    (replayOk #[gAfterLandsGain]) &&
  mustHold "1.replay"
    (replayOk #[gAfterShuffleGain])

end Part6G16


end Phase32Item1EventAlignment

/-! ### Phase 32 Item 2: Stack-placed modal trigger prompt revalidation and unified `.restorePending` departed-player revalidation -/
section Phase32Item2EventAlignment

namespace Part6G17

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def g3 := miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })

private def gBase := addPermanent (addPermanent g3 bear p0 p0) hero p1 p1

private def p0Bear := (gBase.permanentsOf p0).find? (·.name == bear.name) |>.get!

#guard
  -- 2a. `.upToTriggerModes` revalidation on `q != p` and `q == p`:
  --     (i) Re-opens `.upToTriggerModes` when remaining choosable modes still exist;
  --     (ii) Finalizes `chosen == #[]` (recording `announced #[]` and `targetsAnnounced := true`)
  --          when no choosable mode remains after `p1` leaves;
  --     (iii) Finalizes non-empty `chosen == #[0]` when no further mode is choosable after `p1` leaves;
  --     (iv) Clears pending when `q == p` (`p0` concedes).
  let upToAb : TriggeredAbility := TriggeredAbility.mkTrigger .thisEnters Effect.enterChooseUpToXModes
  let xTwoSrc : GameObject := { p0Bear with chosenX := some 2 }
  let gUpToReopen0 := gBase.putTriggeredAbilityOnStack p0 xTwoSrc upToAb "enters" (eventCause := some testCause)
  let upToObjId1 := gUpToReopen0.stack.back!.objectId
  let gUpToReopen1 := gUpToReopen0.concede p1
  let gUpToLeaverConcede := gUpToReopen0.concede p0
  let tokenOnlyUpToAb : TriggeredAbility :=
    TriggeredAbility.mkTrigger .thisEnters
      { Effect.enterChooseUpToXModes with
        body := .chooseModes {
          minModes := .const 0
          maxModes := .chosenX
          modes := #[
            { targets := (.ofDomain (.object .battlefield (.isToken true)))
              body := Instruction.destroy (.target 0) }
          ] } }
  let tokenOnlyModesDef : CardDef := {
    bear with
    name := "P32 UpTo Token Modal"
    triggeredAbilities := #[tokenOnlyUpToAb]
  }
  let (gWithP1Tok0, _) := (addPermanent g3 tokenOnlyModesDef p0 p0).createOneToken p1
    { bear with name := "P32 Token", isToken := true } (cause := some testCause)
  let tokModalSrc := { (gWithP1Tok0.permanentsOf p0).find? (·.name == "P32 UpTo Token Modal") |>.get! with chosenX := some 1 }
  let gUpToEmpty0 := gWithP1Tok0.putTriggeredAbilityOnStack p0 tokModalSrc tokenOnlyUpToAb "enters" (eventCause := some testCause)
  let upToEmptyId := gUpToEmpty0.stack.back!.objectId
  let preEmptyLeaveIdx := gUpToEmpty0.events.size
  let gUpToEmptyAfterLeave := gUpToEmpty0.concede p1
  let emptyFinalizedAnnounced :=
    (gUpToEmptyAfterLeave.events.extract preEmptyLeaveIdx gUpToEmptyAfterLeave.events.size).any fun e =>
      match e.change with
      | .rules (.cast (.announced oid #[] _ _)) => oid == upToEmptyId
      | _ => false
  let twoModesUpToAb : TriggeredAbility :=
    TriggeredAbility.mkTrigger .thisEnters
      { Effect.enterChooseUpToXModes with
        body := .chooseModes {
          minModes := .const 0
          maxModes := .chosenX
          modes := #[
            { body := Instruction.gainLifeFixed 2 },
            { targets := (.ofDomain (.object .battlefield (.isToken true)))
              body := Instruction.destroy (.target 0) }
          ] } }
  let twoModesDef : CardDef := {
    bear with
    name := "P32 UpTo Two Modal"
    triggeredAbilities := #[twoModesUpToAb]
  }
  let (gWithTwoModal0, _) := (addPermanent g3 twoModesDef p0 p0).createOneToken p1
    { bear with name := "P32 Token 2", isToken := true } (cause := some testCause)
  let twoModalSrc := { (gWithTwoModal0.permanentsOf p0).find? (·.name == "P32 UpTo Two Modal") |>.get! with chosenX := some 2 }
  let gUpToChosen0 := gWithTwoModal0.putTriggeredAbilityOnStack p0 twoModalSrc twoModesUpToAb "enters" (eventCause := some testCause)
  let upToChosenId := gUpToChosen0.stack.back!.objectId
  let gUpToPicked0 := mustApply gUpToChosen0 p0 (.chooseMode 0)
  let preChosenLeaveIdx := gUpToPicked0.events.size
  let gUpToChosenAfterLeave := gUpToPicked0.concede p1
  let nonEmptyFinalizedAnnounced :=
    (gUpToChosenAfterLeave.events.extract preChosenLeaveIdx gUpToChosenAfterLeave.events.size).any fun e =>
      match e.change with
      | .rules (.cast (.announced oid #[0] _ _)) => oid == upToChosenId
      | _ => false
  let upToModesLeaveOk :=
    (match gUpToReopen1.pending with
     | .resolutionChoice q (.chooseOption (.mode (.stackTrigger oid 0 2 #[]) ..)) =>
       q == p0 && oid == upToObjId1
     | _ => false) &&
    gUpToLeaverConcede.pending == .none &&
    gUpToEmptyAfterLeave.pending == .none &&
    emptyFinalizedAnnounced &&
    (gUpToEmptyAfterLeave.stack.find? (·.objectId == upToEmptyId)).any (·.targetsAnnounced) &&
    gUpToChosenAfterLeave.pending == .none &&
    nonEmptyFinalizedAnnounced &&
    (gUpToChosenAfterLeave.stack.find? (·.objectId == upToChosenId)).any (·.targetsAnnounced)
  mustHold "2a.upToModesLeaveOk" upToModesLeaveOk &&
  mustHold "2.replay"
    (replayOk #[gUpToReopen0]) &&
  mustHold "2.replay"
    (replayOk #[gUpToReopen1]) &&
  mustHold "2.replay"
    (replayOk #[gUpToLeaverConcede]) &&
  mustHold "2.replay"
    (replayOk #[gUpToEmpty0]) &&
  mustHold "2.replay"
    (replayOk #[gUpToEmptyAfterLeave]) &&
  mustHold "2.replay"
    (replayOk #[gUpToChosen0]) &&
  mustHold "2.replay"
    (replayOk #[gUpToPicked0]) &&
  mustHold "2.replay"
    (replayOk #[gUpToChosenAfterLeave])

#guard
  -- 2b. `.stackTrigger` (`0..max`, `.eventAmount` reflexive trigger) revalidation on `q != p`:
  --     (i) Re-opens `.stackTrigger` when modes remain choosable;
  --     (ii) Finalizes `chosen == #[1, 2]` (when `left == 3` and mode 0 `Net — Target creature`
  --          loses the only creature on the battlefield with `p1`), announcing `#[1, 2]` and
  --          transitioning to `Pending.chooseTargets p0` for mode 1 (`Explosive`);
  --     (iii) Clears `.stackTrigger` when `objId` is not on the stack.
  let gHkReopen0 :=
    gBase.putReflexiveTrigger p0 (some p0Bear.id)
      { body := .chooseModes { minModes := .const 0, maxModes := .eventAmount, modes := Effect.hawkeyeModeEffects } }
      (lastKnownPower := some 2)
  let hkObjId1 := gHkReopen0.stack.back!.objectId
  let gHkReopen1 := gHkReopen0.concede p1
  let gNoP0Creature := addPermanent g3 hero p1 p1
  let gHkFin0 :=
    gNoP0Creature.putReflexiveTrigger p0 none
      { body := .chooseModes { minModes := .const 0, maxModes := .eventAmount, modes := Effect.hawkeyeModeEffects } }
      (lastKnownPower := some 3)
  let hkFinObjId := gHkFin0.stack.back!.objectId
  let gHkPicked12 := mustApply (mustApply gHkFin0 p0 (.chooseMode 1)) p0 (.chooseMode 2)
  let preHkLeaveIdx := gHkPicked12.events.size
  let gHkAfterP1Leave := gHkPicked12.concede p1
  let hkFinalizedAnnounced :=
    (gHkAfterP1Leave.events.extract preHkLeaveIdx gHkAfterP1Leave.events.size).any fun e =>
      match e.change with
      | .rules (.cast (.announced oid #[1, 2] _ _)) => oid == hkFinObjId
      | _ => false
  let gHkNoneObj :=
    ((gBase.change (.pushContinuationFrame {})).change
      (.pending (.resolutionChoice p0 (.chooseOption (.mode (.stackTrigger ⟨99999⟩ 0 2 #[])))))).concede p1
  let hawkeyeLeaveOk :=
    (match gHkReopen1.pending with
     | .resolutionChoice q (.chooseOption (.mode (.stackTrigger oid 0 2 #[]) ..)) =>
       q == p0 && oid == hkObjId1
     | _ => false) &&
    hkFinalizedAnnounced &&
    gHkAfterP1Leave.pending == .chooseTargets p0 &&
    gHkAfterP1Leave.continuations.isEmpty &&
    gHkNoneObj.pending == .none
  mustHold "2b.hawkeyeLeaveOk" hawkeyeLeaveOk &&
  mustHold "2.replay"
    (replayOk #[gHkReopen0]) &&
  mustHold "2.replay"
    (replayOk #[gHkReopen1]) &&
  mustHold "2.replay"
    (replayOk #[gHkFin0]) &&
  mustHold "2.replay"
    (replayOk #[gHkPicked12]) &&
  mustHold "2.replay"
    (replayOk #[gHkAfterP1Leave]) &&
  mustHold "2.replay"
    (replayOk #[gHkNoneObj])

#guard
  -- 2c. `.stackTrigger` (off-stack) and `.stackTriggerUnused` on `q != p` (on-stack vs off-stack) and `q == p`:
  let unusedAb : TriggeredAbility := TriggeredAbility.mkTrigger (.gainLife .you) Effect.triggerGollumMode
  let gUnused0 := gBase.putTriggeredAbilityOnStack p0 p0Bear unusedAb "triggers" (eventCause := some testCause)
  let unusedObjId := gUnused0.stack.back!.objectId
  let gUnusedKeep := gUnused0.concede p1
  let gUnusedGone := (gUnused0.ceaseToExist unusedObjId (cause := some testCause)).concede p1
  let gHydeOnStack :=
    ((gBase.change (.pushContinuationFrame {})).change
      (.pending (.resolutionChoice p0 (.chooseOption (.mode (.stackTrigger unusedObjId 1 1 #[]) #[0, 1])))))
  let gHydeGone := gHydeOnStack.concede p1
  let stackHydeAndUnusedOk :=
    (match gUnusedKeep.pending with
     | .resolutionChoice q (.chooseOption (.mode (.stackTriggerUnused oid ..) ..)) => q == p0 && oid == unusedObjId
     | _ => false) &&
    gUnusedGone.pending == .none &&
    gHydeGone.pending == .none
  mustHold "2c.stackHydeAndUnusedOk" stackHydeAndUnusedOk &&
  mustHold "2.replay"
    (replayOk #[gUnused0]) &&
  mustHold "2.replay"
    (replayOk #[gUnusedKeep]) &&
  mustHold "2.replay"
    (replayOk #[gUnusedGone]) &&
  mustHold "2.replay"
    (replayOk #[gHydeGone])

#guard
  -- 2d. `Pending.promptPlayer?` and unified `Continuations.stepWorkStep` `.restorePending`:
  let p1CostPickPrompt : Pending := .resolutionChoice p1 (.chooseObjects {
    prompt := "may discard a card"
    policy := .costPick .discardACard none true
    action := .payPickThen .discardACard (Instruction.drawFixed 1) none
  })
  let promptPlayerHelperOk :=
    Pending.none.promptPlayer? == none &&
    Pending.declareAttackers.promptPlayer? == none &&
    Pending.declareBlockers.promptPlayer? == none &&
    (Pending.resolveRandom (.chooseIndex 2)).promptPlayer? == none &&
    (Pending.chooseMode p0).promptPlayer? == some p0 &&
    (Pending.chooseTargets p0).promptPlayer? == some p0 &&
    p1CostPickPrompt.promptPlayer? == some p1 &&
    (Pending.resolveRandom (.shuffleLibrary p1)).promptPlayer? == some p1 &&
    (Pending.resolveRandom (.orderInto #[] (.library p1) none)).promptPlayer? == some p1 &&
    (Pending.resolveRandom (.orderInto #[] (.hand p1) none)).promptPlayer? == some p1 &&
    (Pending.resolveRandom (.orderInto #[] (.graveyard p1) none)).promptPlayer? == some p1 &&
    (Pending.resolveRandom (.orderInto #[] (.outside p1) none)).promptPlayer? == some p1
  -- When `p0` is still in game and `p1` departed (`departed == #[p1]`), `.restorePending (.chooseTargets p0)`
  -- runs `redirectPendingAfterLeave p1` -> `.resumeChooseTargetsAfterLeave p0`, removing `p0`'s targetless
  -- stack trigger (CR 603.3d) rather than short-circuiting to `openPrompt`:
  let oppCreatureTrig : TriggeredAbility :=
    TriggeredAbility.mkTrigger (.gainLife .you) { targets := .oppCreature, body := Instruction.tap (.target 0) }
  let gTrigOnP1 := gBase.putTriggeredAbilityOnStack p0 p0Bear oppCreatureTrig "triggers" (eventCause := some testCause)
  let trigTargetId := gTrigOnP1.stack.back!.objectId
  let gP1Gone := gTrigOnP1.playerLeavesGame p1
  let gRestoreTargetsAfterDep :=
    (gP1Gone.stepWorkStep (.restorePending (.chooseTargets p0) none #[p1])).runUntilIdleOrPrompt 0
  -- When `p1` ALREADY left the game before `.restorePending` was queued (`departed == #[]`),
  -- `effectiveDeparted` prepends `p1` from `p.promptPlayer?` so `p1CostPickPrompt` is declined:
  let gLeftP1 := gBase.playerLeavesGame p1
  let gRestorePreDeparted :=
    gLeftP1.stepWorkStep (.restorePending p1CostPickPrompt none #[])
  let gLeftP0 := gBase.playerLeavesGame p0
  let gRestorePreDepartedAttackers :=
    gLeftP0.stepWorkStep (.restorePending .declareAttackers none #[])
  let unifiedRestorePendingOk :=
    promptPlayerHelperOk &&
    gRestoreTargetsAfterDep.pending != .chooseTargets p0 &&
    (gRestoreTargetsAfterDep.findObject? trigTargetId).isNone &&
    gRestorePreDeparted.pending == .none &&
    gRestorePreDeparted.log.back? == some s!"{(gLeftP1.player p1).name} declines (CR 800.4f)" &&
    gRestorePreDepartedAttackers.pending != .declareAttackers
  mustHold "2d.unifiedRestorePendingOk" unifiedRestorePendingOk &&
  mustHold "2.replay"
    (replayOk #[gTrigOnP1]) &&
  mustHold "2.replay"
    (replayOk #[gP1Gone]) &&
  mustHold "2.replay"
    (replayOk #[gRestoreTargetsAfterDep]) &&
  mustHold "2.replay"
    (replayOk #[gLeftP1]) &&
  mustHold "2.replay"
    (replayOk #[gRestorePreDeparted]) &&
  mustHold "2.replay"
    (replayOk #[gLeftP0]) &&
  mustHold "2.replay"
    (replayOk #[gRestorePreDepartedAttackers])

end Part6G17


end Phase32Item2EventAlignment

/-! ### Phase 32 Item 3: `redirectPendingAfterLeave` `q != p` `.mayCastExiledElseDamage` & object-referencing `ResolutionChoice` revalidation, and `stillInGame` entry guards -/
section Phase32Item3EventAlignment

namespace Part6G18

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def g3 := miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })

private def dfcDef : CardDef := { bear with name := "P32 DFC", otherFace := some { hero with name := "P32 Back" } }

private def gBase :=
  addPermanent
    (addPermanent (addPermanent g3 bear p0 p0) bear p1 p1)
    dfcDef p1 p1

private def p0BearId := (gBase.permanentsOf p0).find? (·.name == bear.name) |>.get!.id

#guard
  -- 3a. `.mayCastExiledElseDamage`:
  --     (i) `q != p` when `cardId` (owned by `p1` in `.exile`) leaves the game with `p1`:
  --         clears the prompt and deals `n` damage to remaining opponent `p2`;
  --     (ii) `q != p` when `cardId` is owned by `p0` (still in `.exile`): keeps the prompt open;
  --     (iii) `q == p` with `TaskFrame.interp`: declines cleanly, logs
  --         `"declines (CR 800.4f)"`, and deals `n` damage to remaining opponents.
  let gWithP1Exiled := insertObject gBase bear p1 .exile
  let p1ExiledId := (gWithP1Exiled.objects.filter (fun o => o.owner == p1 && o.zone == .exile))[0]!.id
  let p2LifeBefore := (gWithP1Exiled.player p2).life
  let p1ExPrompt : Pending := .resolutionChoice p0 (.castDuringResolution {
    eligible := #[p1ExiledId]
    withoutPaying := false
    acceptSingle := true
    filter := .fromExileNonland
    cleanup := .none
  })
  let gCastExP1Card :=
    (gWithP1Exiled.changes #[
      .pushContinuationFrame {},
      .pushTask (.interp {
        ctx := { controller := p0, sourceId := some p0BearId }
        queue := #[]
        stack := #[.onBoolChoice .noop (Instruction.dealDamageFixed (.players .opponents) 3)]
      }),
      .pending p1ExPrompt ]).concede p1
  let gWithP0Exiled := insertObject gBase bear p0 .exile
  let p0ExiledId := (gWithP0Exiled.objects.filter (fun o => o.owner == p0 && o.zone == .exile))[0]!.id
  let p0ExPrompt : Pending := .resolutionChoice p0 (.castDuringResolution {
    eligible := #[p0ExiledId]
    withoutPaying := false
    acceptSingle := true
    filter := .fromExileNonland
    cleanup := .none
  })
  let gCastExP0Card :=
    ((gWithP0Exiled.change (.pushContinuationFrame {})).change (.pending p0ExPrompt)).concede p1
  let gCastExSelfLeave :=
    (gWithP0Exiled.changes #[
      .pushContinuationFrame {},
      .pushTask (.interp {
        ctx := { controller := p1 }
        queue := #[]
        stack := #[.onBoolChoice (Instruction.drawFixed 1) (Instruction.dealDamageFixed (.players .opponents) 2)]
      }),
      .pending (.resolutionChoice p1 (.chooseBool "may cast or deal 2 damage")) ]).concede p1
  let mayCastExiledLeaveOk :=
    gCastExP1Card.pending != p1ExPrompt &&
    (gCastExP1Card.player p2).life == p2LifeBefore - 3 &&
    gCastExP0Card.pending == p0ExPrompt &&
    gCastExSelfLeave.topInterp?.isNone &&
    gCastExSelfLeave.log.any (·.endsWith "declines (CR 800.4f)") &&
    (gCastExSelfLeave.player p0).life == (gWithP0Exiled.player p0).life - 2 &&
    (gCastExSelfLeave.player p2).life == (gWithP0Exiled.player p2).life - 2
  mustHold "3a.mayCastExiledLeaveOk" mayCastExiledLeaveOk &&
  mustHold "3.replay"
    (replayOk #[gCastExP1Card]) &&
  mustHold "3.replay"
    (replayOk #[gCastExP0Card]) &&
  mustHold "3.replay"
    (replayOk #[gCastExSelfLeave])

#guard
  let p1BearId := (gBase.permanentsOf p1).find? (·.name == bear.name) |>.get!.id
  let p1DfcId := (gBase.permanentsOf p1).find? (·.name == "P32 DFC") |>.get!.id
  -- 3b. Object-referencing `ResolutionChoice` prompts on `q != p` when `p1`'s permanent leaves with `p1`:
  let gTopBot :=
    (gBase.beginResolutionChoice p0 (.chooseOption (.mode (.interp (isLibrary := true) (cardId? := some p1BearId))))).concede p1
  let gChooseKw :=
    (gBase.beginResolutionChoice p0 (.chooseOption (.keyword p1BearId #[Keyword.trample, Keyword.deathtouch]))).concede p1
  let gBecomePT :=
    (gBase.beginResolutionChoice p0 (.chooseBool "may become base 4/4" (guard := { liveOnBattlefield := #[p1BearId] }))).concede p1
  let gPlusOne :=
    ((gBase.addPlusOnePlusOneTo (gBase.object! p1BearId) 1 (cause := some testCause)).beginResolutionChoice
      p0 (.chooseBool "may move a +1/+1 counter" (guard := { counterOnSource? := some (p1BearId, .plusOnePlusOne) }))).concede p1
  let gMoveAll :=
    (gBase.beginResolutionChoice p0 (.chooseBool "may move all counters" (guard := { liveOnBattlefield := #[p0BearId, p1BearId] }))).concede p1
  let gTapSrc :=
    (gBase.beginResolutionChoice p0
      (.chooseBool "may tap it" (cost? := some (CostSpec.ofItems #[.tapSelf])) (sourceId := some p1BearId)
        (guard := { untappedSource? := some p1BearId }))).concede p1
  let gWithRestCard := insertObject gBase hero p0 .exile
  let restCardId := (gWithRestCard.objects.filter (fun o => o.owner == p0 && o.zone == .exile && o.name == hero.name))[0]!.id
  let gNickFury :=
    ((gWithRestCard.beginResolutionChoice p0
      (.chooseBool "may transform it" (guard := { liveOnBattlefield := #[p1DfcId] }))).pushTask
      (.work (.finishPostStep (.putRestOnBottomRandom p0 #[restCardId] none)))).concede p1
  let gWithTwoRestCards := insertObject gWithRestCard forest p0 .exile
  let restCard2Id := (gWithTwoRestCards.objects.filter (fun o => o.owner == p0 && o.zone == .exile && o.name == forest.name))[0]!.id
  let gNickFuryTwoRest :=
    ((gWithTwoRestCards.beginResolutionChoice p0
      (.chooseBool "may transform it" (guard := { liveOnBattlefield := #[p1DfcId] }))).pushTask
      (.work (.finishPostStep (.putRestOnBottomRandom p0 #[restCardId, restCard2Id] none)))).concede p1
  let nickFuryTwoRestRandomOk :=
    match gNickFuryTwoRest.pending with
    | .resolveRandom (.orderInto ids (.library q) _) =>
      q == p0 && ids == #[restCardId, restCard2Id]
    | _ => false
  let objFraChoicesLeaveOk :=
    gTopBot.pending == .none && gTopBot.continuations.isEmpty &&
    gChooseKw.pending == .none && gChooseKw.continuations.isEmpty &&
    gBecomePT.pending == .none && gBecomePT.continuations.isEmpty &&
    gPlusOne.pending == .none && gPlusOne.continuations.isEmpty &&
    gMoveAll.pending == .none && gMoveAll.continuations.isEmpty &&
    gTapSrc.pending == .none && gTapSrc.continuations.isEmpty &&
    gNickFury.pending == .none && gNickFury.continuations.isEmpty &&
    (gNickFury.followMovedToZone? restCardId (· == .library p0)).isSome &&
    (gNickFury.player p0).library[0]? == (gNickFury.followMovedToZone? restCardId (· == .library p0)).map (·.id) &&
    nickFuryTwoRestRandomOk
  mustHold "3b.objFraChoicesLeaveOk" objFraChoicesLeaveOk &&
  mustHold "3.replay"
    (replayOk #[gTopBot]) &&
  mustHold "3.replay"
    (replayOk #[gChooseKw]) &&
  mustHold "3.replay"
    (replayOk #[gBecomePT]) &&
  mustHold "3.replay"
    (replayOk #[gPlusOne]) &&
  mustHold "3.replay"
    (replayOk #[gMoveAll]) &&
  mustHold "3.replay"
    (replayOk #[gTapSrc]) &&
  mustHold "3.replay"
    (replayOk #[gNickFury]) &&
  mustHold "3.replay"
    (replayOk #[gNickFuryTwoRest])

#guard
  -- 3c. Departed-player `stillInGame` guards on `beginMayDiscardDraw`, `beginSacrificeCreature`,
  --     and unified greatest-mana-value sacrifice:
  let gLeft := gBase.playerLeavesGame p1
  let sIdx := gLeft.events.size
  let gMayDisc := gLeft.beginMayDiscardDraw p1 2
  let gSacCr := gLeft.beginSacrificeCreature p1
  let sacGreatestEff : Effect := {
    body := .moveZone
      (.inZones .battlefield (.all #[.any #[.hasType .creature, .hasType .planeswalker], .controlledBy .you]))
      .graveyard .sacrifice
      { choice? := some { chooser := .player .you, count := .exact (.const 1), extremeMetric? := some (true, .stat .manaValue) } }
  }
  let gSacGreatest := gLeft.applyEffect p1 sacGreatestEff #[]
  let noRulesChange (g : Game) : Bool :=
    g.pending == .none &&
    g.continuations.isEmpty &&
    (g.events.extract sIdx g.events.size).all (fun e => match e.change with | .rules _ => false | _ => true)
  let stillInGameGuardsOk :=
    gMayDisc.events.size == sIdx && gMayDisc.pending == .none &&
    gSacCr.events.size == sIdx && gSacCr.pending == .none &&
    noRulesChange gSacGreatest
  mustHold "3c.stillInGameGuardsOk" stillInGameGuardsOk &&
  mustHold "3.replay"
    (replayOk #[gLeft])

end Part6G18


end Phase32Item3EventAlignment

/-! ### Phase 33 Item 1: Game-over active-resolution teardown, ward `outerCont?` ordering, `Core.clearMay`, and `redirectPendingAfterLeave` scratch cleanup -/
section Phase33Item1EventAlignment

private def mustApply33i1 (g : Game) (p : PlayerId) (a : Action) : Game :=
  match g.apply p a with
  | .ok g' => g'
  | .error e => panic! s!"Phase33Item1EventAlignment apply failed: {e}"

namespace Part6G19

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def gBase := addPermanent (addPermanent miniAfterDraw bear p0 p0) hero p1 p1

private def p0Bear := (gBase.permanentsOf p0).find? (·.name == bear.name) |>.get!

-- 1a. Game-over active-resolution & transient prompt/proposal/task teardown across
--     `completeActiveResolutions`, `concede`, `receivePriority`, `Concede.runConcedeTail`,
--     and `finishHostRandom`:
private def simpleAb : TriggeredAbility := TriggeredAbility.mkTrigger (.gainLife .you) (Effect.gainLife 1)

#guard
  let gAbStack := gBase.putTriggeredAbilityOnStack p0 p0Bear simpleAb "triggers" (eventCause := some testCause)
  let abObjId := gAbStack.stack.back!.objectId
  let abSnap := gAbStack.snapshot (gAbStack.object! abObjId)
  let dummyProp : ProposedSpell := {
    caster := p0
    cost := ManaCost.empty
    spellId := abObjId
    original := gAbStack.object! abObjId
    originalSnapshot := abSnap
  }
  let gMidResDirty :=
    (gAbStack.change (.pushContinuationFrame {
      resolutionFinish := some (.ability abObjId abSnap p0 (some p0Bear.id) none)
    })).changes #[
      .pending (.chooseMode p0),
      .afterRandom (.gainLife p0 1),
      .proposedSpell (some dummyProp),
      .pushProposalScope p0 (.spell true),
      .pushTask (.sbaFixpoint {}),
      .pushTask (.sbaFixpoint {}) ]
  let isTornDown (g : Game) : Bool :=
    g.over &&
    g.continuations.isEmpty &&
    g.stack.isEmpty &&
    (g.findObject? abObjId).isNone &&
    g.pending == .none &&
    g.afterRandom == .none &&
    g.proposedSpell.isNone &&
    g.proposalCheckpoints.isEmpty &&
    g.tasks.isEmpty
  let gConcedeOver := gMidResDirty.concede p1
  let gLethalMidRes := gMidResDirty.loseLife p1 20 (cause := some testCause)
  let gLethalOver := gLethalMidRes.checkSBACounted.1
  let gReceivePrioEntryOver := gLethalOver.receivePriority p0
  let gReceivePrioSbaOver :=
    (gLethalMidRes.changes #[
      .pending .none,
      .afterRandom .none,
      .setTasks (gLethalMidRes.tasks.filter TaskFrame.isProposalScope) ]).receivePriority p0
  let gFinishConcedeOver :=
    gLethalOver.runConcedeTail {}
  let gConcedeLoopOver :=
    gLethalOver.runConcedeTail { remaining := #[p1], midResolutionOrBatch := true }
  let gHostRandomOver := gLethalOver.finishHostRandom
  let gameOverTeardownOk :=
    isTornDown gConcedeOver &&
    isTornDown gReceivePrioEntryOver &&
    isTornDown gReceivePrioSbaOver &&
    isTornDown gFinishConcedeOver &&
    isTornDown gConcedeLoopOver &&
    isTornDown gHostRandomOver
  mustHold "1a.gameOverTeardownOk" gameOverTeardownOk &&
  mustHold "1.replay"
    (replayOk #[gConcedeOver]) &&
  mustHold "1.replay"
    (replayOk #[gReceivePrioEntryOver]) &&
  mustHold "1.replay"
    (replayOk #[gReceivePrioSbaOver]) &&
  mustHold "1.replay"
    (replayOk #[gFinishConcedeOver]) &&
  mustHold "1.replay"
    (replayOk #[gConcedeLoopOver]) &&
  mustHold "1.replay"
    (replayOk #[gHostRandomOver])

#guard
  -- 1b. `popEmptyTopContinuationFrames` in `drainPendingContinuations` and `.restorePending`
  --     (and `openPromptWith` frame push for `.resolutionChoice`):
  let gEmptyFrameBeforeTargets :=
    ((gBase.change (.pushContinuationFrame {})).change
      (.pushTask (.work (.restorePending (.chooseTargets p0))))).drainPendingContinuations
  let restoreChoice : ResolutionChoice := .chooseBool "may create a Treasure token"
  let gRestoreFraPushesFrame :=
    ((gBase.change (.pushContinuationFrame {})).change
      (.pushTask (.work (.restorePending (.resolutionChoice p0 restoreChoice))))).drainPendingContinuations
  let emptyTopFrameOk :=
    gBase.continuations.isEmpty &&
    gEmptyFrameBeforeTargets.pending == .chooseTargets p0 &&
    gEmptyFrameBeforeTargets.continuations.isEmpty &&
    gRestoreFraPushesFrame.pending == .resolutionChoice p0 restoreChoice &&
    gRestoreFraPushesFrame.continuations.size == 1
  -- 1c. Ward task ordering (`finishWardAndDrain`, `sacrificeForActivation` `.payWard`,
  --     and `afterWardResolved` guard):
  --     Paying ward with a queued `.work` task runs the `.work` task (which pauses on a
  --     prompt) BEFORE `.driver .afterWard` grants idle priority or pops frames prematurely:
  let gWithForest := addPermanent gBase forest p0 p0
  let fId := (gWithForest.permanentsOf p0).find? (·.name == forest.name) |>.get!.id
  let gWithMana := mustApply33i1 gWithForest p0 (.tapForMana fId (.colored .green))
  let gWardStack1 := gWithMana.putTriggeredAbilityOnStack p0 p0Bear simpleAb "triggers" (eventCause := some testCause)
  let wardAbId1 := gWardStack1.stack.back!.objectId
  let mayDisc1Prompt : Pending := .resolutionChoice p0 (.chooseObjects {
    candidates := gBase.discardableHandIds p0
    prompt := "may discard a card, then draw 1"
    policy := .range 0 1 true
    defaultPick := .agentLast 1
    action := .discardChain #[] (drawAfter := 1)
    acceptDiscardAlias := true
  })
  let gWardSetup :=
    ((gWardStack1.change (.pushContinuationFrame {})).changes #[
      .pending (.payWard p0 wardAbId1 (CostSpec.ofGeneric 1)),
      .pushTask (.work (.restorePending mayDisc1Prompt)) ])
  let gWardPaidMana := mustApply33i1 gWardSetup p0 .payGeneric
  let gWardStack2 := gBase.putTriggeredAbilityOnStack p0 p0Bear simpleAb "triggers" (eventCause := some testCause)
  let wardAbId2 := gWardStack2.stack.back!.objectId
  let gWardSacSetup :=
    ((gWardStack2.change (.pushContinuationFrame {})).changes #[
      .pending (.payWard p0 wardAbId2 (CostSpec.sacrificePermanents 1) #[]),
      .pushTask (.work (.restorePending mayDisc1Prompt)) ])
  let gWardPaidSac := mustApply33i1 gWardSacSetup p0 (.sacrifice p0Bear.id)
  let wardOuterOrderOk :=
    gWardPaidMana.pending == mayDisc1Prompt &&
    gWardPaidMana.tasks == #[.driver .afterWard] &&
    gWardPaidSac.pending == mayDisc1Prompt &&
    gWardPaidSac.tasks == #[.driver .afterWard]
  mustHold "1b.emptyTopFrameOk" emptyTopFrameOk &&
  mustHold "1.replay"
    (replayOk #[gEmptyFrameBeforeTargets]) &&
  mustHold "1.replay"
    (replayOk #[gRestoreFraPushesFrame]) &&
  mustHold "1c.wardOuterOrderOk" wardOuterOrderOk &&
  mustHold "1.replay"
    (replayOk #[gWardPaidMana]) &&
  mustHold "1.replay"
    (replayOk #[gWardPaidSac])

#guard
  let p2 : PlayerId := ⟨2⟩
  let g3 := miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })
  let g3Base := addPermanent (addPermanent (addPermanent g3 bear p0 p0) hero p1 p1) bear p2 p2
  let p1Hero3 := (g3Base.permanentsOf p1).find? (·.name == hero.name) |>.get!
  -- 1d. Unified `.chooseBool` departure handling (`.onBoolChoice` decline & illegal targets),
  --     `.chooseObjects` `.stashedCause none`, `.orderObjects`, and `.finishSearch` / `.maySearch`:
  let tapEff : Effect := {
    targets := .creature
    body := Instruction.may .you none (Instruction.tap (.target 0))
  }
  let gBeginMayAfterStale :=
    g3Base.applyEffect p0 tapEff #[Target.permanent p1Hero3.id]
  -- `q != p` on `.chooseBool` cancels when all targets became illegal:
  let gMayTargetGone := gBeginMayAfterStale.concede p1
  -- `q == p` on `.chooseBool` with `.onBoolChoice` `onNo` resumes `.ifYouDont` branch:
  let gMayIfYouDont :=
    (g3Base.changes #[
      .pushContinuationFrame {},
      .pushTask (.interp {
        ctx := { controller := p1, sourceId := some p1Hero3.id }
        queue := #[]
        stack := #[.onBoolChoice (Instruction.gainLifeFixed 1) (Instruction.loseLifeFixed 3 .opponents)]
      }),
      .pending (.resolutionChoice p1 (.chooseBool "may gain 1 life")) ]).concede p1
  -- `.chooseObjects` (`.toHand`, `q == p`) clears `.stashedCause none`:
  let gChooseCardsLeave :=
    ((g3Base.change (.pushContinuationFrame { stashedCause := some testCause })).change
      (.pending (.resolutionChoice p1 (.chooseObjects {
        candidates := #[]
        prompt := "choose up to 1 card(s) for your hand"
        policy := .range 0 1 true
        action := .toHand
      })))).concede p1
  -- `.orderObjects` (`q != p` with `liveIds.size == 1` moves remaining card to bottom):
  let p0TopId := (g3Base.player p0).library.back!
  let p1TopId := (g3Base.player p1).library.back!
  let gOrderBotSingle :=
    ((g3Base.change (.pushContinuationFrame { stashedCause := some testCause })).change
      (.pending (.resolutionChoice p0 (.orderObjects #[p0TopId, p1TopId] (.library p0) "order bottom" (onTop := false))))).concede p1
  -- `.finishSearch` / `.maySearch` (`q == p` clears pending and frame; and `q != p` filters vanished `candidates`):
  let gSearchTargetLeaves :=
    ((g3Base.change (.pushContinuationFrame {})).change
      (.pending (.resolutionChoice p1 (.chooseObjects {
        candidates := #[p1TopId]
        prompt := "search for a card"
        policy := .range 0 1 true
        action := .finishSearch .hand none "a card"
      })))).concede p1
  let maySearchChoice (cands : Array ObjectId) : ResolutionChoice :=
    .chooseBool "may search for a card"
      (kind := .maySearch {
        candidates := cands
        prompt := "search for a card"
        policy := .range 0 1 true
        action := .finishSearch .hand none "a card"
      } none "a card")
  let gSearchOtherLeaves :=
    ((g3Base.change (.pushContinuationFrame {})).change
      (.pending (.resolutionChoice p0 (maySearchChoice #[p0TopId, p1TopId])))).concede p1
  let mayAndScratchCleanupOk :=
    gMayTargetGone.pending == .none &&
    gMayTargetGone.topInterp?.isNone &&
    gMayTargetGone.continuations.isEmpty &&
    gMayTargetGone.log.any (· == "The target is no longer legal") &&
    gMayIfYouDont.pending == .none &&
    gMayIfYouDont.continuations.isEmpty &&
    gMayIfYouDont.log.any (·.endsWith "declines (CR 800.4f)") &&
    (gMayIfYouDont.player p0).life == (g3Base.player p0).life - 3 &&
    gChooseCardsLeave.stashedCause.isNone &&
    gOrderBotSingle.pending == .none &&
    gOrderBotSingle.continuations.isEmpty &&
    (gOrderBotSingle.player p0).library[0]? == (gOrderBotSingle.followMovedToZone? p0TopId (· == .library p0)).map (·.id) &&
    gSearchTargetLeaves.pending == .none &&
    gSearchTargetLeaves.continuations.isEmpty &&
    gSearchOtherLeaves.pending == .resolutionChoice p0 (maySearchChoice #[p0TopId])
  mustHold "1d.mayAndScratchCleanupOk" mayAndScratchCleanupOk &&
  mustHold "1.replay"
    (replayOk #[gBeginMayAfterStale]) &&
  mustHold "1.replay"
    (replayOk #[gMayTargetGone]) &&
  mustHold "1.replay"
    (replayOk #[gMayIfYouDont]) &&
  mustHold "1.replay"
    (replayOk #[gChooseCardsLeave]) &&
  mustHold "1.replay"
    (replayOk #[gOrderBotSingle]) &&
  mustHold "1.replay"
    (replayOk #[gSearchTargetLeaves]) &&
  mustHold "1.replay"
    (replayOk #[gSearchOtherLeaves])

end Part6G19


end Phase33Item1EventAlignment

end Mtg.Engine.EventTests.Shard2
end

-- Consolidated from Part14.lean
section
-- Merged from Part14.lean
namespace Mtg.Engine.EventTests.Shard1_1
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
     gNullUnpayableLife.spellCanSpendAnyTypeMana { nullExObj with controller := some p0 } rrSorcDef
       (origPerm := some { player := p0, withoutManaCost := true, anyMana := true })
       (useImplicitPermissions := false) &&
     (ManaPool.empty.add (.colored .green) 1).canPay costFreeAnyWithColoredTax { spendAsAnyType := true } &&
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

end Mtg.Engine.EventTests.Shard1_1

-- Merged from Part15.lean
namespace Mtg.Engine.EventTests.Shard1_2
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
  let nullObjWithCtrl := { gRgEx1.object! rgByNullId with controller := some p0 }
  let cageObjWithCtrl := { gRgEx1.object! rgByCageId with controller := some p0 }
  let costByNullWithBlueTax :=
    gRgEx1.playManaCost nullObjWithCtrl rgCreatureDef
      (increase := { symbols := #[.colored .blue] })
  let costByCageWithBlueTax :=
    gRgEx1.playManaCost cageObjWithCtrl rgCreatureDef
      (increase := { symbols := #[.colored .blue] })
  let nullAnyType := gRgEx1.spellCanSpendAnyTypeMana nullObjWithCtrl rgCreatureDef
  let cageAnyType := gRgEx1.spellCanSpendAnyTypeMana cageObjWithCtrl rgCreatureDef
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
    (nullAnyType && !cageAnyType &&
     (ManaPool.empty.add (.colored .green) 1).canPay costByNullWithBlueTax (spend := { spendAsAnyType := nullAnyType }) &&
     !(ManaPool.empty.add (.colored .green) 1).canPay costByCageWithBlueTax (spend := { spendAsAnyType := cageAnyType }) &&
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

end Mtg.Engine.EventTests.Shard1_2

-- Merged from Part15b.lean
namespace Mtg.Engine.EventTests.Shard1_3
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

-- CR 400.3: attempting to move `p1`'s card onto `p0`'s library redirects it to `p1`'s library
-- (`p0`'s library is untouched); `p1` exploring a stolen creature (`p0`-owned, `p1`-controlled)
-- then moves `p1`'s top land/nonland into `p1`'s hand/graveyard without touching `p0`'s zones.
private def gOwnBase := addPermanent g0 bear p0 p1

private def ownExplorer := (gOwnBase.permanentsOf p1).find? (·.name == bear.name) |>.get!

private def gOwnLand0 :=
  let g := addPermanent gOwnBase forest p1 p1
  let topId := g.battlefield.back!.id
  (g.move topId (.library p0) none (libraryPosition := some .top)).1

private def gOwnLand := gOwnLand0.applyEffect p1 exploreSelfEff #[] (sourceId := some ownExplorer.id)

private def gOwnNonland0 :=
  let g := addPermanent gOwnBase bear p1 p1
  let topId := g.battlefield.back!.id
  (g.move topId (.library p0) none (libraryPosition := some .top)).1

private def gOwnNonland := gOwnNonland0.applyEffect p1 exploreSelfEff #[] (sourceId := some ownExplorer.id)

private def gOwnNonlandAccept := mustApply gOwnNonland p1 .accept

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
    (gOwnLand0.player p0).library == (gOwnBase.player p0).library &&
    ((gOwnLand0.player p1).library.back?.map fun id => (gOwnLand0.object! id).name) == some forest.name &&
    (gOwnLand.player p1).hand.size == p1HandBeforeOwn + 1 &&
    (gOwnLand.player p0).hand.size == p0HandBeforeOwn &&
    (gOwnNonland0.player p0).library == (gOwnBase.player p0).library &&
    ((gOwnNonland0.player p1).library.back?.map fun id => (gOwnNonland0.object! id).name) == some bear.name &&
    (gOwnNonlandAccept.player p1).graveyard.size == p1GyBeforeOwn + 1 &&
    (gOwnNonlandAccept.player p0).graveyard.size == p0GyBeforeOwn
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

end Mtg.Engine.EventTests.Shard1_3
end
