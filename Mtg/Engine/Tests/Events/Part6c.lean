import Mtg.Engine.Catalog.RealityFracture
import Mtg.Engine.Catalog.RealityFractureCommander
import Mtg.Engine.Tests.Builders
import Mtg.Engine.Tests.Events.Common

namespace Mtg.Engine.EventTests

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

end Mtg.Engine.EventTests
