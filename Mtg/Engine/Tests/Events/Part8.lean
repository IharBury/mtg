import Mtg.Engine.Agent
import Mtg.Engine.Tests.Builders
import Mtg.Engine.Tests.Events.Common

-- Merged from Part8a.lean
namespace Mtg.Engine.EventTests.Shard1
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

/-! ### Phase 39 Item 1: Two-stage `revMap`/`liveObjMap` + `after.id == before.id` `ZoneEvent.moved` remapping, one-shot `allocDelayedCause` `EffectId` collision remapping, `reconcilePostReplayDepartures` + departed `stepEvent` guards, and quiet `finishOpenBatch` / `wasGameOver` vs `wasSuppressed` invariants -/
section Phase39Item1EventAlignment

namespace Part8G1

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def p3 : PlayerId := ⟨3⟩

private def g4 :=
  (miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })).change
    (.addPlayer { id := p3, name := "Jace" })

private def cageDef : CardDef := { name := "P39i1 Cage", types := #[.enchantment] }

private def altarDef : CardDef := { name := "P39i1 Altar", types := #[.artifact] }

#guard
  let tokDef : CardDef := { bear with name := "P39i1 Token", isToken := true }
  -- 1a & 1b. Two-stage `revMap` / `liveObjMap` + same-id `ZoneEvent.moved` (`after.id == before.id`) remapping,
  --          AND one-shot `allocDelayedCause` `EffectId` collision remapping alongside `max`-clamped `createEffect`
  --          `bumpId?` in `Core.replayKeptStreamCore`:
  let gColBase0 :=
    insertObject
      (insertObject
        (addPermanent
          (addPermanent (addPermanent (addPermanent g4 cageDef p1 p1) altarDef p2 p2) bear p0 p0)
          bear p3 p3)
        bear p0 (.library p0))
      bear p0 (.hand p0)
  let p1Cage := (gColBase0.permanentsOf p1)[0]!
  let p2Altar := (gColBase0.permanentsOf p2)[0]!
  let p0Victim := (gColBase0.permanentsOf p0)[0]!
  let p3CloneTarget := (gColBase0.permanentsOf p3)[0]!
  let p0HandCard := (gColBase0.player p0).hand.back!
  let gCol0 :=
    ((gColBase0.exileUntilSourceLeaves (some p1Cage.id) p0Victim (cause := some testCause)).phaseOut
      (gColBase0.object! p1Cage.id) (cause := some testCause)).createEffect
      (.control p2Altar.id p0) (cause := some testCause)
  let exVictimId := (gCol0.objects.filter (fun o => o.zone == .exile && o.owner == p0))[0]!.id
  let copyExId : ReplacementId := {
    kind := .entersAsCopyCreatureUntilEot p3CloneTarget.id
    object := some exVictimId
  }
  let gColCkpt0 :=
    (gCol0.createEffect
      (.replacement {
        id := copyExId, source := some p3CloneTarget.id, controller := some p0, affectedPlayer := p0,
        kind := .entersAsCopyCreatureUntilEot exVictimId p3CloneTarget.id }) (cause := some testCause)).pushProposalScope
      p0 .activatedAbility
  let (gCol1, colPropAb) := gColCkpt0.putStackAbility p2Altar p0 (abilityEffect := some (Effect.gainLife 1))
  let colProp : ProposedSpell := {
    caster := p0, cost := ManaCost.empty, spellId := colPropAb.id, original := colPropAb
    originalSnapshot := gCol1.snapshot colPropAb, kind := .activatedAbility, sourceId := some p2Altar.id
  }
  let gCol2 := gCol1.changes #[.proposedSpell (some colProp), .pending (.chooseX p0)]
  let depCause := some (EventCause.gameRule .playerLeftGame)
  let gColAfterB1 :=
    gCol2.withBatchCore depCause fun g =>
      let g := g.record (GameEvent.playerLeftGame g.turnNumber p1 (cause := depCause))
      g.objectLeavesTheGame (g.object! p1Cage.id) p1
  let gColPreB2 := gColAfterB1.change .clearQueuedLinkedExile
  let gColAfterB2 :=
    gColPreB2.withBatch (some testCause) fun g =>
      -- Move `p0HandCard` into `.library p0` (receiving the exact `ObjectId` slot `M` that `exVictimId`'s live return
      -- will claim during replay, so `liveObjMap` maps `M -> M'`), then emit a same-id `ZoneEvent.moved`
      -- (`after.id == before.id == M`, `.library p0 -> .library p0`), PLUS a token creation `tokDef` whose raw id
      -- collides with `M'` (so `revMap` maps `M' -> M''`, proving single-stage lookup does NOT transitively chain
      -- `M -> M' -> M''`!).
      let (g, libMovedId) := g.move p0HandCard (.library p0) none (cause := some testCause)
      let libSnap := g.snapshot (g.object! libMovedId)
      let g := g.record (GameEvent.moved g.turnNumber libSnap (.library p0) (.library p0)
        (after := some libSnap) (cause := testCause))
      let (g, createdTok) := g.createOneToken p0 tokDef (cause := some testCause)
      -- Allocate a one-shot `EffectId` via `allocDelayedCause` (which collides with `B_1`'s live `.copy` `EffectId`!),
      -- emit a `RulesEvent` carrying `EventCause.oneShotEffect`, and create a subsequent continuous effect via `createEffect`:
      let (g, oneShotCause) := g.allocDelayedCause (some p0) (some createdTok.id)
      let g := g.gainLife p0 2 (cause := some oneShotCause)
      g.createEffect (.layered (.objects #[createdTok.id]) (.ptModify 2 2) .untilEndOfTurn) (cause := some oneShotCause)
  let gColReversed := mustApply gColAfterB2 p2 .concede
  let allObjIds := gColReversed.objects.map (·.id)
  let allEffIds := gColReversed.activeEffects.map Prod.fst
  let oneShotEids : Array EffectId :=
    gColReversed.events.filterMap fun ev =>
      match ev.change, ev.cause? with
      | .rules (.life (.gained q 2)), some (.oneShotEffect (some eid) _ _) =>
        if q == p0 then some eid else none
      | _, _ => none
  let remappedLibId := gColReversed.followMoved p0HandCard
  let keptTokens :=
    gColReversed.permanentsOf p0 |>.filter (fun o => o.printed.isToken && o.name == tokDef.name)
  let returnedClones :=
    gColReversed.permanentsOf p0 |>.filter (fun o => !o.printed.isToken && o.id != p0Victim.id)
  let twoStageAndOneShotOk :=
    gColReversed.proposedSpell.isNone &&
    allObjIds.toList.eraseDups.length == allObjIds.size &&
    allEffIds.toList.eraseDups.length == allEffIds.size &&
    returnedClones.size == 1 &&
    keptTokens.size == 1 &&
    gColReversed.power keptTokens[0]! == 4 &&
    (gColReversed.findObject? remappedLibId).any (·.zone == .library p0) &&
    remappedLibId != keptTokens[0]!.id &&
    oneShotEids.size == 1 &&
    !allEffIds.contains oneShotEids[0]! &&
    allEffIds.all (fun eid => eid.raw < gColReversed.nextEffectId) &&
    oneShotEids[0]!.raw < gColReversed.nextEffectId
  mustHold "1ab.twoStageAndOneShot" twoStageAndOneShotOk &&
  mustHold "1.replay" (replayOk #[gColReversed])

#guard
  let p4 : PlayerId := ⟨4⟩
  -- 1c. Synchronous `reconcilePostReplayDepartures` (including teammate-aware `.controlsPlayer` expiry vs shared-team
  --     retention and CR 800.4c orphan exile) AND departed-player `stepEvent` guards:
  let g5 :=
    ((miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana", teammate := some p4 })).change
      (.addPlayer { id := p3, name := "Jace" })).change
      (.addPlayer { id := p4, name := "Chandra", teammate := some p2 })
  let gSyncBase := addPermanent (addPermanent g5 altarDef p3 p3) bear p0 p1
  let syncAltar := (gSyncBase.permanentsOf p3)[0]!
  let syncOrphan := (gSyncBase.permanentsOf p1)[0]!
  -- `p1` has a solo `.controlsPlayer p0 false` effect (should expire when `p1` departs), while `p0` has a shared-team
  -- `.controlsPlayer p4 false` effect (living teammate `p4` keeps it active when `p4`'s teammate `p2` departs!):
  let gSyncCkpt :=
    ((((gSyncBase.createEffect (.playerRule p1 (.controlsPlayer p0 false) .indefinite)
      (cause := some testCause)).createEffect
      (.playerRule p0 (.controlsPlayer p4 false) .indefinite)
      (cause := some testCause)).createEffect
      (.control syncAltar.id p0) (cause := some testCause)).createEffect
      (.layered (.objects #[syncOrphan.id]) (.control p3) .indefinite) (cause := some testCause)).pushProposalScope
      p0 .activatedAbility
  -- Proposal-time control effect (`p0` controls `syncOrphan`) keeps `syncOrphan` on `.battlefield` when `p1` concedes live,
  -- and is undone on reversal so `p3`'s departure leaves `syncOrphan` reverting to departed `p1` for `reconcilePostReplayDepartures`!
  let gSyncAct := gSyncCkpt.createEffect (.layered (.objects #[syncOrphan.id]) (.control p0) .indefinite) (cause := some testCause)
  let (gSync1, syncAb) := gSyncAct.putStackAbility syncAltar p0 (abilityEffect := some (Effect.gainLife 1))
  let syncProp : ProposedSpell := {
    caster := p0, cost := ManaCost.empty, spellId := syncAb.id, original := syncAb
    originalSnapshot := gSync1.snapshot syncAb, kind := .activatedAbility, sourceId := some syncAltar.id
  }
  let gSyncReady := gSync1.changes #[.proposedSpell (some syncProp), .pending (.chooseX p0)]
  -- `p1` departs; then in `p2`'s departure batch a stale `PlayerEvent.manaAdded` on already-departed `p1` is recorded
  -- (must be skipped by `stepEvent`!); then `p3` concedes, aborting `syncProp` and running synchronous `reconcilePostReplayDepartures`!
  let gSyncAfterP1 := mustApply gSyncReady p1 .concede
  let gSyncAfterLeaves :=
    gSyncAfterP1.withBatch (some (.gameRule .playerLeftGame)) fun g =>
      let g := g.record (GameEvent.playerLeftGame g.turnNumber p2 (cause := some (.gameRule .playerLeftGame)))
      g.record (GameEvent.manaAdded g.turnNumber p1 #[{ mana := .colorless }] (cause := some (.gameRule .playerLeftGame)))
  let gSyncDone := mustApply gSyncAfterLeaves p3 .concede
  let hasSoloCtrlP1 :=
    gSyncDone.activeEffects.any (fun (_, e) =>
      match e with | .playerRule q (.controlsPlayer _ _) _ => q == p1 | _ => false)
  let hasTeamCtrlP4 :=
    gSyncDone.activeEffects.any (fun (_, e) =>
      match e with | .playerRule q (.controlsPlayer tgt _) _ => q == p0 && tgt == p4 | _ => false)
  let syncReconcileAndGuardsOk :=
    !hasSoloCtrlP1 &&
    hasTeamCtrlP4 &&
    (gSyncDone.player p1).manaPool.total == 0 &&
    (gSyncDone.followMovedToZone? syncOrphan.id (· == .exile)).isSome
  mustHold "1c.syncReconcileAndGuards" syncReconcileAndGuardsOk &&
  mustHold "1.replay" (replayOk #[gSyncDone])

#guard
  let leyADef : CardDef := { name := "P39i1 LeyA", types := #[.enchantment] }
  let leyBDef : CardDef := { name := "P39i1 LeyB", types := #[.enchantment] }
  -- 1d. Quiet `finishOpenBatch` (`suppressInteractive`) AND split `wasGameOver` vs `wasSuppressed`
  --     (`g.suppressInteractiveReplay == true` while `!g.over` suppresses interactive replacement prompts during
  --     replay yet STILL restores `ckpt.pending` and `ckptOrigCont?`!):
  let gSup0 :=
    insertObject
      (addPermanent
        (addPermanent
          (addPermanent (addPermanent (addPermanent g4 cageDef p1 p1) altarDef p2 p2) bear p0 p0)
          leyADef p0 p0)
        leyBDef p0 p0)
      bear p0 .exile
  let supCage := (gSup0.permanentsOf p1)[0]!
  let supAltar := (gSup0.permanentsOf p2)[0]!
  let supBear := (gSup0.permanentsOf p0).find? (·.name == bear.name) |>.get!
  let supLeyA := (gSup0.permanentsOf p0).find? (·.name == leyADef.name) |>.get!.id
  let supLeyB := (gSup0.permanentsOf p0).find? (·.name == leyBDef.name) |>.get!.id
  let supExCard := (gSup0.objects.filter (fun o => o.zone == .exile && o.owner == p0))[0]!
  let supRidA : ReplacementId := { kind := .entersWithExtraCounters, object := some supLeyA, counterKind := some .plusOnePlusOne }
  let supRidB : ReplacementId := { kind := .entersWithExtraCounters, object := some supLeyB, counterKind := some .plusOnePlusOne }
  let supOuterPrompt : Pending := .resolutionChoice p0 (.castDuringResolution {
    eligible := #[supExCard.id]
    withoutPaying := true
    acceptSingle := true
    filter := .fromExileNonland
    prompt := "may cast exiled card without paying its mana cost"
  })
  let supOrigCont : WorkStep := .gainLife p0 5 (some testCause)
  let supLifeBefore := (gSup0.player p0).life
  let gSupCkpt :=
    (((((gSup0.exileUntilSourceLeaves (some supCage.id) supBear (cause := some testCause)).createEffect
      (.control supCage.id p0) (cause := some testCause)).createEffect
      (.control supAltar.id p0) (cause := some testCause)).createEffect
      (.replacement {
        id := supRidA, source := some supLeyA, controller := some p0, affectedPlayer := p0,
        kind := .entersWithExtraCounters none .plusOnePlusOne 1 }) (cause := some testCause)).createEffect
      (.replacement {
        id := supRidB, source := some supLeyB, controller := some p0, affectedPlayer := p0,
        kind := .entersWithExtraCounters none .plusOnePlusOne 2 }) (cause := some testCause)).changes #[
      .pushContinuationFrame {},
      .pending supOuterPrompt,
      .pushTask (.work supOrigCont),
      .pushProposalScope p0 .activatedAbility ]
  let gSupAct0 := gSupCkpt.change (.beginProposalAction .costAction)
  let (gSupAct1, supAb) := gSupAct0.putStackAbility supAltar p0 (abilityEffect := some (Effect.gainLife 1))
  let supSacCause := some (EventCause.costPayment .sacrifice p0 (some supAb.id))
  let gSupSac :=
    gSupAct1.withBatch supSacCause fun g =>
      g.sacrificeToGraveyard (g.object! supCage.id) "sac" (cause := supSacCause)
  let gSupRet := mustApply gSupSac p0 (.chooseReplacement supRidA)
  let supProp : ProposedSpell := {
    caster := p0, cost := ManaCost.ofGeneric 1, spellId := supAb.id, original := supAb
    originalSnapshot := gSupRet.snapshot supAb, kind := .activatedAbility
    sourceId := some supAltar.id, resolutionCast := true
  }
  let gSupReady :=
    (gSupRet.changes #[.proposedSpell (some supProp), .pending (.activateManaAbilities p0)]).change .endProposalAction
  let gSupAfterP1 :=
    (mustApply gSupReady p1 .concede).pushTask
      (.work (.continueCheckpointReplay { suppressInteractive := true }))
  -- Reversing under `suppressInteractiveReplay == true` (while `!g.over`) suppresses `supRidA`/`supRidB` on `supBear`'s
  -- CR 610.3 return, clears `suppressInteractiveReplay` back to checkpoint's `false`, AND restores `supOuterPrompt` + `supOrigCont`!
  let gSupReversed := mustApply gSupAfterP1 p0 .pay
  let gSupDrained := (mustApply gSupReversed p0 .decline).drainPendingContinuations
  -- Queued `.runPostCastCleanup` continuation is also skipped when `g.suppressInteractiveReplay` holds (`!g.over`):
  let gSupCleanupQuiet :=
    (gSup0.pushTask (.work (.continueCheckpointReplay { suppressInteractive := true }))).stepWorkStep
      (.runPostCastCleanup (.cascadeBottom p0 supExCard.id #[]))
  let wasSuppressedSplitOk :=
    gSupAfterP1.suppressInteractiveReplay &&
    !gSupReversed.over &&
    !gSupReversed.suppressInteractiveReplay &&
    (gSupReversed.permanentsOf p0).any (·.name == bear.name) &&
    gSupReversed.pending == supOuterPrompt &&
    (gSupDrained.player p0).life == supLifeBefore + 5 &&
    gSupCleanupQuiet.suppressInteractiveReplay &&
    gSupCleanupQuiet.afterRandom == .none &&
    (gSupCleanupQuiet.findObject? supExCard.id).any (·.zone == .exile)
  mustHold "1d.wasSuppressedSplit" wasSuppressedSplitOk &&
  mustHold "1.replay" (replayOk #[gSupReversed]) &&
  mustHold "1.replay" (replayOk #[gSupDrained]) &&
  mustHold "1.replay" (replayOk #[gSupCleanupQuiet])

end Part8G1

end Phase39Item1EventAlignment

/-! ### Phase 39 Item 2: Delimited `.proposalScope` unwind vs pre-proposal outer tasks, `.resolveRandom` checkpoint restore ordering & `resumeContinuation == false` draining, and cross-batch `preBatchLegendSnapshotValid` / `validLegendChoiceIds` -/
section Phase39Item2EventAlignment

namespace Part8G2

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def p3 : PlayerId := ⟨3⟩

private def g4 :=
  (miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })).change
    (.addPlayer { id := p3, name := "Jace" })

private def auraDef : CardDef := { name := "P39i2 Aura", types := #[.enchantment] }

private def morphDef : CardDef := {
  creature "P39i2 Morph" ManaCost.empty #[.human] 2 2 with keywords := #[.morph (CostSpec.ofGeneric 1)]
}

-- 2a. Delimited `.proposalScope` unwind vs pre-proposal outer tasks:
--     When a proposal-internal `+6` life task above `.proposalScope` was ALREADY consumed
--     before `p2` left the game, reversing across:
--     (i) `Leaving.rewindAbortedProposalOnLeave`,
--     (ii) `WorkStep.restorePending` reversal, and
--     (iii) standalone `Casting.reverseProposedSpellCore?`
--     must NOT re-run that consumed proposal-internal task!
private def gBase :=
  addPermanent (addPermanent (addPermanent g4 bear p3 p3) auraDef p2 p2) morphDef p0 p0

private def p3Bear := (gBase.permanentsOf p3)[0]!

private def p2Aura := (gBase.permanentsOf p2)[0]!

private def morphId := (gBase.permanentsOf p0).find? (·.name == morphDef.name) |>.get!.id

private def gBaseFd := setFaceDown gBase morphId true

private def morphObj := gBaseFd.object! morphId

private def baseLife := (gBaseFd.player p0).life

private def origGain6 : WorkStep := .gainLife p0 6 (some testCause)

-- `origGain6` runs INSIDE `.proposalScope` (pushed above `.proposalScope`, then popped and executed) BEFORE any player leaves!
private def gConsumedCkpt :=
  ((gBaseFd.createEffect
    (.layered (.objects #[p3Bear.id]) (.control p0) (.whileSourceOnBattlefield p2Aura.id))
    (cause := some testCause)).changes #[
    .pushContinuationFrame {},
    .pushProposalScope p0 .activatedAbility,
    .pushTask (.work origGain6),
    .popTask,
    .popContinuationFrame ]).gainLife p0 6 (cause := some testCause)

-- Path (ii): `WorkStep.restorePending` reversal:
private def prop2 : ProposedSpell := {
  caster := p0, cost := ManaCost.ofGeneric 1, spellId := morphObj.id, original := morphObj
  originalSnapshot := gConsumedCkpt.snapshot morphObj, kind := .turnFaceUp, sourceId := some morphObj.id
}

#guard
  -- Path (i): `Leaving.rewindAbortedProposalOnLeave` (`p2` concedes in a batch, aborting `ab1`):
  let (gC1, ab1) := gConsumedCkpt.putStackAbility p3Bear p0 (abilityEffect := some (Effect.gainLife 1))
  let prop1 : ProposedSpell := {
    caster := p0, cost := ManaCost.empty, spellId := ab1.id, original := ab1
    originalSnapshot := gC1.snapshot ab1, kind := .activatedAbility, sourceId := some p3Bear.id
  }
  let gLeaveConsumed := mustApply (gC1.changes #[.proposedSpell (some prop1), .pending (.chooseX p0)]) p2 .concede
  let gPopConsumed :=
    (((gConsumedCkpt.record (GameEvent.playerLeftGame gConsumedCkpt.turnNumber p1 (cause := some (.gameRule .playerLeftGame)))).createEffect
      (.control morphObj.id p2) (cause := some testCause)).change
      (.proposedSpell (some prop2))).stepWorkStep
      (.restorePending (.activateManaAbilities p0) none #[p1])
      |>.drainPendingContinuations
  -- Path (iii): Standalone `Casting.reverseProposedSpellCore?`:
  let gStandAfterP1 :=
    mustApply (gConsumedCkpt.changes #[.proposedSpell (some prop2), .pending (.activateManaAbilities p0)]) p1 .concede
  let gStandConsumed := mustApply gStandAfterP1 p0 .pay
  -- Conversely, when `origGain6` sits BELOW `.proposalScope` as an enclosing pre-proposal outer task,
  -- it remains untouched across mid-proposal departures and executes once after reversal:
  let gUntouchedCkpt :=
    (gBaseFd.createEffect
      (.layered (.objects #[p3Bear.id]) (.control p0) (.whileSourceOnBattlefield p2Aura.id))
      (cause := some testCause)).changes #[
      .pushContinuationFrame {},
      .pushTask (.work origGain6),
      .pushProposalScope p0 .activatedAbility ]
  let (gU1, uAb1) := gUntouchedCkpt.putStackAbility p3Bear p0 (abilityEffect := some (Effect.gainLife 1))
  let uProp1 : ProposedSpell := {
    caster := p0, cost := ManaCost.empty, spellId := uAb1.id, original := uAb1
    originalSnapshot := gU1.snapshot uAb1, kind := .activatedAbility, sourceId := some p3Bear.id, resolutionCast := true
  }
  let gLeaveUntouched :=
    (mustApply (gU1.changes #[.proposedSpell (some uProp1), .pending (.chooseX p0)]) p2 .concede).drainPendingContinuations
  let uProp2 : ProposedSpell := {
    caster := p0, cost := ManaCost.ofGeneric 1, spellId := morphObj.id, original := morphObj
    originalSnapshot := gUntouchedCkpt.snapshot morphObj, kind := .turnFaceUp, sourceId := some morphObj.id, resolutionCast := true
  }
  let gStandUntouchedAfterP1 :=
    mustApply (gUntouchedCkpt.changes #[.proposedSpell (some uProp2), .pending (.activateManaAbilities p0)]) p1 .concede
  let gStandUntouched := (mustApply gStandUntouchedAfterP1 p0 .pay).drainPendingContinuations
  let consumedNotRerunOk :=
    (gLeaveConsumed.player p0).life == baseLife &&
    (gPopConsumed.player p0).life == baseLife &&
    (gStandConsumed.player p0).life == baseLife &&
    (gLeaveUntouched.player p0).life == baseLife + 6 &&
    (gStandUntouched.player p0).life == baseLife + 6
  mustHold "2a.consumedNotRerun" consumedNotRerunOk &&
  mustHold "2.replay" (replayOk #[gLeaveConsumed]) &&
  mustHold "2.replay" (replayOk #[gPopConsumed]) &&
  mustHold "2.replay" (replayOk #[gStandConsumed]) &&
  mustHold "2.replay" (replayOk #[gLeaveUntouched]) &&
  mustHold "2.replay" (replayOk #[gStandUntouched])

#guard
  -- 2b. (i) `WorkStep.restorePending` `.resolveRandom` checkpoint-pending-before-outer-task ordering, and
  --     (ii) `Casting.reverseProposedSpellCore?` `resumeContinuation := false` draining reconciled `.endControlExileLoop`:
  let origGain5 : WorkStep := .gainLife p0 5 (some testCause)
  let gRndCkpt :=
    gBaseFd.changes #[
      .pushContinuationFrame {},
      .pending (.resolveRandom (.shuffleLibrary p1)),
      .pushTask (.work origGain5),
      .pushProposalScope p0 .turnFaceUp ]
  let gRndPostLeave :=
    (((gRndCkpt.record (GameEvent.playerLeftGame gRndCkpt.turnNumber p1 (cause := some (.gameRule .playerLeftGame)))).createEffect
      (.control morphObj.id p2) (cause := some testCause)).change
      (.proposedSpell (some prop2))).stepWorkStep
      (.restorePending (.activateManaAbilities p0) none #[p1])
      |>.drainPendingContinuations
  -- (ii) `resumeContinuation := false` with `reconcilePostReplayDepartures` queuing `.endControlExileLoop`:
  let gDrainBase := addPermanent gBaseFd bear p0 p1
  let p1Orph := (gDrainBase.permanentsOf p1)[0]!
  let gDrainCkpt :=
    (gDrainBase.createEffect (.layered (.objects #[p1Orph.id]) (.control p1) .indefinite)
      (cause := some testCause)).pushProposalScope p0 .turnFaceUp
  let gDrainPostLeave :=
    (gDrainCkpt.record (GameEvent.playerLeftGame gDrainCkpt.turnNumber p1 (cause := some (.gameRule .playerLeftGame)))).changes #[
      .proposedSpell (some prop2),
      .pending (.activateManaAbilities p0) ]
  let gDrainRev := gDrainPostLeave.reverseProposedSpell (resumeContinuation := false)
  let randomOrderAndDrainOk :=
    gRndPostLeave.pending == Pending.none &&
    (gRndPostLeave.player p0).life == baseLife + 5 &&
    gDrainRev.tasks.isEmpty &&
    (gDrainRev.followMovedToZone? p1Orph.id (· == .exile)).isSome
  mustHold "2b.randomOrderAndDrain" randomOrderAndDrainOk &&
  mustHold "2.replay" (replayOk #[gRndPostLeave]) &&
  mustHold "2.replay" (replayOk #[gDrainRev])

#guard
  -- 2c. Cross-batch `preBatchLegendSnapshotValid` / `validLegendChoiceIds` re-validation when a `.rules` change
  --     occurs AFTER `.pending (.chooseLegend ..)` while `g.currentBatch.isSome` is STILL `true`:
  let gLeg0 := addPermanent (addPermanent g4 bear p0 p0) bear p0 p0
  let legIds := (gLeg0.permanentsOf p0).map (·.id)
  let gLegWithEff :=
    gLeg0.createEffect (.layered (.objects legIds) (.types .add #[] #[] #[.legendary]) .indefinite)
      (cause := some testCause)
  let legEid := gLegWithEff.activeEffects.back!.1
  -- Open a paused batch (`openBatchEffects` captures `legEid`!) and open `.chooseLegend p0 bear.name legIds`:
  let pauseBid__s44 : BatchId := ⟨gLegWithEff.nextBatchId⟩
  let pauseStartIdx := gLegWithEff.events.size
  let gInBatch0 :=
    gLegWithEff.change (.pauseBatch pauseBid__s44 (some testCause) (some pauseStartIdx) none)
  let gInBatchPrompt := gInBatch0.change (.pending (.chooseLegend p0 bear.name legIds))
  let validBeforeExpiry :=
    gInBatchPrompt.preBatchLegendSnapshotValid &&
    (gInBatchPrompt.validLegendChoiceIds p0 bear.name legIds).size == 2
  -- Now expire `legEid` INSIDE the open batch (`currentBatch.isSome == true`, `openBatchEffects` still has `legEid`!):
  let gInBatchExpired := gInBatchPrompt.expireEffectById legEid (cause := some testCause)
  let invalidAfterExpiry :=
    !gInBatchExpired.preBatchLegendSnapshotValid &&
    (gInBatchExpired.validLegendChoiceIds p0 bear.name legIds).isEmpty &&
    !gInBatchExpired.batchPausePromptValid gInBatchExpired.pending
  let (_, redirInBatch) := gInBatchExpired.redirectPendingAfterLeave p3 (pending := gInBatchExpired.pending)
  let (gSbaInBatch, _) := gInBatchExpired.checkSBACounted
  let gKeepInBatch :=
    (match gInBatchExpired.keepLegend p0 legIds[0]! with | .ok g => g | .error e => panic! e)
  -- Close the open batch on `gSbaInBatch` / `gKeepInBatch` for clean end-of-test state:
  let gSbaClosed :=
    match gSbaInBatch.currentBatch with
    | some (b, _) => gSbaInBatch.finishOpenBatch b pauseStartIdx
    | none => gSbaInBatch
  let gKeepClosed :=
    match gKeepInBatch.currentBatch with
    | some (b, _) => gKeepInBatch.finishOpenBatch b pauseStartIdx
    | none => gKeepInBatch
  -- Trampoline execution through `.closeBatch` + invalidated `.chooseLegend` + `.finishTurnFaceUp`
  -- respects an enclosing `.driver (.receivePriority p2)` vs granting priority to `p0`:
  let pauseBid := (gInBatchExpired.currentBatch.get!).1
  let gPred0 :=
    gInBatchExpired.changes #[
      .pending .none,
      .priority p1,
      .pushContinuationFrame {},
      .pushTask (.work (.restorePending (.chooseMode p2) none #[p3])),
      .pushTask (.work (.finishTurnFaceUp p2 ⟨999998⟩)),
      .pushTask (.work (.restorePending (.chooseLegend p0 bear.name legIds))),
      .pushTask (.work (.closeBatch pauseBid pauseStartIdx)) ]
  let gPredDone := gPred0.finishAndGrantPriority p0
  let gPredOuterP2 :=
    (gInBatchExpired.changes #[
      .pending .none,
      .priority p1,
      .pushContinuationFrame {},
      .pushTask (.driver (.receivePriority p2)),
      .pushTask (.work (.finishTurnFaceUp p2 ⟨999998⟩)),
      .pushTask (.work (.restorePending (.chooseLegend p0 bear.name legIds))),
      .pushTask (.work (.closeBatch pauseBid pauseStartIdx)) ]).finishAndGrantPriority p0
  let crossBatchLegendOk :=
    validBeforeExpiry &&
    invalidAfterExpiry &&
    redirInBatch == Pending.none &&
    gSbaClosed.pending == Pending.none &&
    gKeepClosed.pending == Pending.none &&
    (gKeepClosed.permanentsOf p0).size == 2 &&
    gPredDone.currentBatch.isNone &&
    gPredDone.tasks.isEmpty &&
    gPredDone.priority == p0 &&
    gPredOuterP2.currentBatch.isNone &&
    gPredOuterP2.priority == p2
  mustHold "2c.crossBatchLegend" crossBatchLegendOk &&
  mustHold "2.replay" (replayOk #[gSbaClosed]) &&
  mustHold "2.replay" (replayOk #[gKeepClosed]) &&
  mustHold "2.replay" (replayOk #[gPredDone])

end Part8G2

end Phase39Item2EventAlignment

/-! ### Phase 39 Item 3: Counter-put control reconciliation, simultaneous `endControlEffectsSimultaneously`, CR 610.3 `linkedExile` flushes, post-phase-out Layer 1/2 scopes (CR 611.2c / 702.26b), CR 702.26n departed-controller phase-in, and pause-safe `.untap` `untapStepAfterPhaseIn` -/
section Phase39Item3EventAlignment

namespace Part8G3

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def p3 : PlayerId := ⟨3⟩

private def g4 :=
  (miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })).change
    (.addPlayer { id := p3, name := "Jace" })

private def hostDef : CardDef := { name := "P39i3 Host", types := #[.artifact] }

-- (iii) Single-spec `Core.createEffects #[spec]` (`else applyAll g`) flushes `queuedLinkedExile`:
private def flyerCopy : CardDef := { bear with name := "P39i3 FlyCage", keywords := #[Keyword.flying] }

#guard
  let sagaDef : CardDef := {
    name := "P39i3 Saga", types := #[.enchantment], subtypes := #[.saga]
    triggeredAbilities := #[TriggeredAbility.sagaChapter 2 (Effect.gainLife 1)]
  }
  -- 3a(i). `0 -> n'` `.whileSourceHasCounter` control reconciliation & `Interpreter` `.copyFromLki`:
  let gCntBase := addPermanent (addPermanent (addPermanent g4 bear p2 p2) hostDef p0 p0) sagaDef p0 p0
  let cntAtk := (gCntBase.permanentsOf p2)[0]!
  let cntHost := (gCntBase.permanentsOf p0).find? (·.name == hostDef.name) |>.get!
  let cntSaga := (gCntBase.permanentsOf p0).find? (·.name == sagaDef.name) |>.get!
  let prepCounterSteal (srcId : ObjectId) (k : CounterKind) : Game :=
    (gCntBase.createEffect
      (.layered (.objects #[cntAtk.id]) (.control p0) (.whileSourceHasCounter srcId k))
      (cause := some testCause)).record
      (GameEvent.becameAttacking gCntBase.turnNumber (gCntBase.snapshot cntAtk) (.player p0) (cause := testCause))
  let gFin := (prepCounterSteal cntHost.id .finality).addCounters cntHost .finality 1 (cause := some testCause)
  let gInd := (prepCounterSteal cntHost.id .indestructible).addCounters cntHost .indestructible 1 (cause := some testCause)
  let gLife := (prepCounterSteal cntHost.id .lifelink).addCounters cntHost .lifelink 1 (cause := some testCause)
  let gBur := (prepCounterSteal cntHost.id .burden).addCounters cntHost .burden 1 (cause := some testCause)
  let gShield := (prepCounterSteal cntHost.id .shield).addCounters cntHost .shield 1 (cause := some testCause)
  let gLore := (prepCounterSteal cntSaga.id .lore).addLoreCounters cntSaga 1 (cause := some testCause)
  let stoleAndRemoved (g : Game) : Bool :=
    g.controllerOf (g.object! cntAtk.id) == some p0 && !(g.object! cntAtk.id).status.attacking
  let flyerCopyEarly : CardDef := { bear with name := "P39i3 FraFlyer", keywords := #[Keyword.flying] }
  let gFra0 := addPermanent g4 bear p3 p1
  let fraSrc := (gFra0.permanentsOf p1)[0]!
  let gFra1 :=
    (((gFra0.createEffect (.layered (.creaturesWithout #[Keyword.flying]) (.control p0) .indefinite)
      (cause := some testCause)).concede p1).createEffect
      (.layered (.objects #[fraSrc.id]) (.copy flyerCopyEarly) (.whileSourceHasCounter fraSrc.id .charge))
      (cause := some testCause))
  let fraAbId : ObjectId := ⟨gFra1.nextObjectId⟩
  let gFra2 :=
    (gFra1.record (GameEvent.triggerPutOnStack gFra1.turnNumber fraAbId (gFra1.snapshot (gFra1.object! fraSrc.id)) p0
      (spec := {
        sourceId := some fraSrc.id
        triggerCauseId := some cntHost.id
        triggerCauseStatus := some { counters := #[(.charge, 1), (.plusOnePlusOne, 2)] } }))).changes
      #[.pushContinuationFrame {}, .resolvingAbility (some fraAbId)]
  let gFraPostExile :=
    gFra2.applyUnifiedAbility p0 { body := .permanent (.modifyCounters (.copyFromLki .triggerSubject) .this) } #[] (some fraSrc.id)
  mustHold "3a.counterReconcile"
    (stoleAndRemoved gFin && stoleAndRemoved gInd && stoleAndRemoved gLife &&
     stoleAndRemoved gBur && stoleAndRemoved gShield && stoleAndRemoved gLore &&
     (gFraPostExile.findObject? fraSrc.id).isNone &&
     (gFraPostExile.followMovedToZone? fraSrc.id (· == .exile)).any (·.status.plusOnePlusOne == 0)) &&
  mustHold "3.replay" (replayOk #[gFin, gInd, gLife, gBur, gShield, gLore, gFraPostExile])

#guard
  -- 3a(ii). Simultaneous outer-`pre` `endControlEffectsSimultaneously` in `Turns.clearEOT`:
  let gSim0 := addPermanent (addPermanent g4 bear p2 p2) bear p0 p0
  let simBear := (gSim0.permanentsOf p2)[0]!
  let keepBear := (gSim0.permanentsOf p0)[0]!
  let gSim1 :=
    (((((gSim0.createEffect (.layered (.objects #[simBear.id]) (.control p1) .untilEndOfTurn)
      (cause := some testCause)).createEffect
      (.layered (.objects #[simBear.id]) (.control p0) .untilEndOfTurn)
      (cause := some testCause)).concede p1).createEffect
      (.layered (.objects #[keepBear.id]) (.control p2) .untilEndOfTurn)
      (cause := some testCause)).createEffect
      (.layered (.objects #[keepBear.id]) (.control p0) .untilEndOfTurn)
      (cause := some testCause)).record
      (GameEvent.designation gSim0.turnNumber (gSim0.snapshot keepBear) .ringBearer true (cause := testCause))
  let gSimCleaned := gSim1.clearEOT
  mustHold "3a.simultaneousExpiry"
    ((gSimCleaned.findObject? simBear.id).any (fun o => o.isOnBattlefield && gSimCleaned.controlledBy o p2) &&
     (gSimCleaned.findObject? keepBear.id).any (fun o =>
       o.isOnBattlefield && gSimCleaned.controlledBy o p0 && (gSimCleaned.player p0).ringBearerId == some keepBear.id)) &&
  mustHold "3.replay" (replayOk #[gSimCleaned])

#guard
  let cageDef : CardDef := { name := "P39i3 Cage", types := #[.enchantment] }
  -- 3b. CR 610.3 `linkedExile` flushes across unbatched `Movement.move`, batched `objectLeavesTheGame`,
  --     single-spec `Core.createEffects`, and outer `Core.putCountersExceptPlusOne`:
  let gLink0 := addPermanent (addPermanent g4 cageDef p1 p1) bear p0 p0
  let lkCage := (gLink0.permanentsOf p1)[0]!
  let lkBear := (gLink0.permanentsOf p0)[0]!
  let gLinked := gLink0.exileUntilSourceLeaves (some lkCage.id) lkBear (cause := some testCause)
  -- (i) Unbatched `Movement.move` out of `.battlefield` flushes `queuedLinkedExile` immediately:
  let (gMoveReturned, _) := gLinked.move lkCage.id .exile (cause := some testCause)
  -- (ii) `objectLeavesTheGame` inside an open `withBatch` returns `lkBear` to `p0`:
  let gBatchLeaveReturned :=
    gLinked.withBatch (some (.gameRule .playerLeftGame)) fun g =>
      let g := g.record (GameEvent.playerLeftGame g.turnNumber p1 (cause := some (.gameRule .playerLeftGame)))
      g.objectLeavesTheGame (g.object! lkCage.id) p1
  let gSingleEff0 :=
    ((gLinked.createEffect (.layered (.creaturesWithout #[Keyword.flying]) (.control p0) .indefinite)
      (cause := some testCause)).createEffect
      (.layered (.objects #[lkCage.id]) (.types .add #[.creature] #[] #[]) .indefinite)
      (cause := some testCause)).concede p1
  let gSingleEffReturned :=
    gSingleEff0.createEffects #[.layered (.objects #[lkCage.id]) (.copy flyerCopy) .untilEndOfTurn]
      (cause := some testCause)
  -- (iv) Outer unbatched `putCountersExceptPlusOne` flushes `queuedLinkedExile`:
  let gPutExHost := addPermanent gSingleEff0 hostDef p0 p0
  let putHostId := (gPutExHost.permanentsOf p0).find? (·.name == hostDef.name) |>.get!.id
  let gPutEx0 :=
    gPutExHost.createEffect
      (.layered (.objects #[lkCage.id]) (.copy flyerCopy) (.whileSourceHasCounter putHostId .charge))
      (cause := some testCause)
  let gPutExReturned := gPutEx0.putCountersExceptPlusOne putHostId { counters := #[(.charge, 1)] } (byPlayer := some p0)
  let linkedExileFlushesOk :=
    (gMoveReturned.permanentsOf p0).any (·.name == bear.name) &&
    (gBatchLeaveReturned.permanentsOf p0).any (·.name == bear.name) &&
    (gSingleEffReturned.permanentsOf p0).any (·.name == bear.name) &&
    (gPutExReturned.permanentsOf p0).any (·.name == bear.name)
  -- 3c. (i) CR 611.2c / CR 702.26b post-phase-out Layer 1/2 scope exclusion vs pre-phase-out retention:
  let gPhBase := addPermanent (addPermanent g4 bear p0 p0) bear p0 p0
  let phTargets := gPhBase.permanentsOf p0
  let phOutBear := phTargets[0]!
  let liveBear := phTargets[1]!
  let preCopyDef : CardDef := { bear with name := "PrePhaseClone", power := some (.fixed 4), toughness := some (.fixed 4) }
  let postCopyDef : CardDef := { bear with name := "PostPhaseClone", power := some (.fixed 7), toughness := some (.fixed 7) }
  -- Pre-phase-out Layer 1 effect (`eid < phEid`) applies to `phOutBear`, then `phOutBear` phases out, then
  -- post-phase-out Layer 1 (`.creaturesControlledBy p0` copy) and Layer 2 (`.creaturesControlledBy p0` `.control p2`) effects (`eid > phEid`) are created:
  let gPreScoped :=
    (gPhBase.createEffect (.layered (.creaturesControlledBy p0) (.copy preCopyDef) .indefinite) (cause := some testCause)).phaseOut
      phOutBear (cause := some testCause)
  let gPostScoped :=
    (gPreScoped.createEffect (.layered (.creaturesControlledBy p0) (.copy postCopyDef) .indefinite)
      (cause := some (.gameRule .staticAbility))).createEffect
      (.layered (.creaturesControlledBy p0) (.control p2) .indefinite)
      (cause := some (.gameRule .staticAbility))
  let gPhasedBackIn := gPostScoped.phaseInControlled p0
  let phaseScopeExclusionOk :=
    -- `liveBear` gets the post-phase-out `PostPhaseClone` copy AND `p2` control:
    gPostScoped.name (gPostScoped.object! liveBear.id) == "PostPhaseClone" &&
    gPostScoped.controllerOf (gPostScoped.object! liveBear.id) == some p2 &&
    -- `phOutBear` keeps `PrePhaseClone` + `p0` control while phased out (CR 611.2c / 702.26b,e),
    -- and dynamically picks up active `.indefinite` board scopes once phased back in (CR 611.3a)!
    gPostScoped.name (gPostScoped.object! phOutBear.id) == "PrePhaseClone" &&
    gPostScoped.controllerOf (gPostScoped.object! phOutBear.id) == some p0 &&
    !(gPhasedBackIn.object! phOutBear.id).status.phasedOut &&
    gPhasedBackIn.name (gPhasedBackIn.object! phOutBear.id) == "PostPhaseClone" &&
    gPhasedBackIn.controllerOf (gPhasedBackIn.object! phOutBear.id) == some p2
  mustHold "3b.linkedExileFlushes" linkedExileFlushesOk &&
  mustHold "3.replay" (replayOk #[gMoveReturned]) &&
  mustHold "3.replay" (replayOk #[gBatchLeaveReturned]) &&
  mustHold "3.replay" (replayOk #[gSingleEffReturned]) &&
  mustHold "3.replay" (replayOk #[gPutExReturned]) &&
  mustHold "3c.phaseScopeExclusion" phaseScopeExclusionOk &&
  mustHold "3.replay" (replayOk #[gPostScoped]) &&
  mustHold "3.replay" (replayOk #[gPhasedBackIn])

#guard
  let leyADef : CardDef := { name := "P39i3 LeyA", types := #[.enchantment] }
  let leyBDef : CardDef := { name := "P39i3 LeyB", types := #[.enchantment] }
  -- 3c. (ii) CR 702.26n departed-controller multiplayer phase-in:
  --          Turn order `p0 -> p1 -> p2 -> p3`, active turn `p0`: `p2` controls `p1`-owned `borrowedId`, phases it out,
  --          and `p2` concedes during `p0`'s turn. At `p1`'s turn (`p0 -> p1`), `p2`'s turn has NOT yet come around, so
  --          `borrowedId` stays phased out; at `p3`'s turn (`p1 -> [departed p2] -> p3`), `p2`'s turn WOULD have begun,
  --          so `borrowedId` phases in under `p1`'s control!
  let gDepPh0 := addPermanent g4 bear p1 p1
  let borrowedId := (gDepPh0.permanentsOf p1)[0]!.id
  let gDepPh1 :=
    (((gDepPh0.createEffect (.layered (.objects #[borrowedId]) (.control p2) .indefinite)
      (cause := some testCause)).phaseOut (gDepPh0.object! borrowedId) (cause := some testCause)).concede p2)
  let gTurnP1 := gDepPh1.startNextTurnAndBegin
  let stillPhasedOutOnP1 := (gTurnP1.object! borrowedId).status.phasedOut
  let gTurnP3 := gTurnP1.startNextTurnAndBegin
  let phasedInOnP3 :=
    !(gTurnP3.object! borrowedId).status.phasedOut &&
    gTurnP3.controllerOf (gTurnP3.object! borrowedId) == some p1
  let cr70226nOk := stillPhasedOutOnP1 && phasedInOnP3
  -- 3c. (iii) Pause-safe CR 502.1,3 `.untap` `untapStepAfterPhaseIn`:
  let gUntapBase :=
    addPermanent
      (addPermanent
        (addPermanent
          (addPermanent (addPermanent g4 bear p3 p1) bear p0 p0)
          hostDef p0 p0)
        leyADef p0 p0)
      leyBDef p0 p0
  let uJail := (gUntapBase.permanentsOf p1)[0]!
  let uVic := (gUntapBase.permanentsOf p0).find? (·.name == bear.name) |>.get!
  let uPhHost := (gUntapBase.permanentsOf p0).find? (·.name == hostDef.name) |>.get!
  let uLeyA := (gUntapBase.permanentsOf p0).find? (·.name == leyADef.name) |>.get!.id
  let uLeyB := (gUntapBase.permanentsOf p0).find? (·.name == leyBDef.name) |>.get!.id
  let uRidA : ReplacementId := { kind := .entersWithExtraCounters, object := some uLeyA, counterKind := some .plusOnePlusOne }
  let uRidB : ReplacementId := { kind := .entersWithExtraCounters, object := some uLeyB, counterKind := some .plusOnePlusOne }
  let gUntap0 :=
    ((((((((addPermanent gUntapBase hostDef p0 p0).exileUntilSourceLeaves (some uJail.id) uVic (cause := some testCause)).createEffect
      (.layered (.creaturesWithout #[Keyword.flying]) (.control p0) .indefinite)
      (cause := some testCause)).concede p1).phaseOut uPhHost (cause := some testCause)).createEffect
      (.layered (.objects #[uJail.id]) (.copy flyerCopy) (.whileSourceOnBattlefield uPhHost.id))
      (cause := some testCause)).createEffect
      (.replacement {
        id := uRidA, source := some uLeyA, controller := some p0, affectedPlayer := p0,
        kind := .entersWithExtraCounters none .plusOnePlusOne 1 }) (cause := some testCause)).createEffect
      (.replacement {
        id := uRidB, source := some uLeyB, controller := some p0, affectedPlayer := p0,
        kind := .entersWithExtraCounters none .plusOnePlusOne 2 }) (cause := some testCause))
  let tappedKeepHost :=
    ((gUntap0.permanentsOf p0).filter (fun o => o.name == hostDef.name && o.id != uPhHost.id))[0]!
  let gUntapPre := gUntap0.becomeTapped tappedKeepHost (cause := some testCause)
  let gUntapPaused := gUntapPre.runTurnStep .beginTurnAfterStartExpiry
  let pausedBeforeUntap :=
    gUntapPaused.step == .untap &&
    (gUntapPaused.object! tappedKeepHost.id).status.tapped &&
    match gUntapPaused.pending with | .chooseReplacement .. => true | _ => false
  let gUntapResumed := mustApply gUntapPaused p0 (.chooseReplacement uRidA)
  let resumedIntoUpkeep :=
    gUntapResumed.step == .upkeep &&
    !(gUntapResumed.object! tappedKeepHost.id).status.tapped &&
    gUntapResumed.priority == p0
  let untapAfterPhaseInOk := pausedBeforeUntap && resumedIntoUpkeep
  mustHold "3c.cr70226n" cr70226nOk &&
  mustHold "3.replay" (replayOk #[gTurnP1]) &&
  mustHold "3.replay" (replayOk #[gTurnP3]) &&
  mustHold "3c.untapAfterPhaseIn" untapAfterPhaseInOk &&
  mustHold "3.replay" (replayOk #[gUntapPaused]) &&
  mustHold "3.replay" (replayOk #[gUntapResumed])

end Part8G3

end Phase39Item3EventAlignment

/-! ### Phase 39 Item 4: End-to-end `[+X]` `LoyaltySymbol.plusX` & `Agent.choose`, `payCostPick` loyalty-to-stun pauses, resumed `ActivationCosts`/`ManaAbilities` re-validation & nested mana checkpoint reversal, continuation-safe `abortDepartedManaAbilityCont`, and `completeTurnFaceUp` hardening -/
section Phase39Item4EventAlignment

namespace Part8G4

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def g3 := miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })

private def leyADef : CardDef := { name := "P39i4 LeyA", types := #[.enchantment] }

private def leyBDef : CardDef := { name := "P39i4 LeyB", types := #[.enchantment] }

private def baubleDef : CardDef := { name := "P39i4 Bauble", types := #[.artifact] }

-- 4b. (i) `ActivationCosts.payCostPick` loyalty-to-stun replacement pauses:
private def loyStunPwDef : CardDef := {
  name := "P39i4 StunWalker", types := #[.artifact, .planeswalker], supertypes := #[.legendary]
  loyalty := some 3
  activatedAbilities := #[{
    cost := CostSpec.ofItems #[.loyalty (.plus 1), .putCounters (.const 1) .stun .self, .sacrifice (.exact 1) (.filter (.hasType .artifact))]
    effect := Effect.gainLife 1
  }]
}

private def gLs00 := addPermanent g3 loyStunPwDef p0 p0

private def lsPwId := (gLs00.permanentsOf p0).find? (·.name == loyStunPwDef.name) |>.get!.id

private def gLs0 := gLs00.recordPutCounters lsPwId .loyalty 3 (some p0) (cause := some testCause)

private def cntAddSpec : ReplacementSpec := {
  id := { kind := .extraCounterOnPermanents, object := some lsPwId }
  source := some lsPwId, controller := some p0, affectedPlayer := p0
  kind := .modifyCountersPut none none 1 1
}

private def cntMulSpec : ReplacementSpec := {
  id := { kind := .multiplyCountersPut, object := none }
  source := none, controller := some p0, affectedPlayer := p0
  kind := .modifyCountersPut none none 0 2
}

private def gLs1 :=
  (gLs0.createEffect (.replacement cntAddSpec) (cause := some testCause)).createEffect
    (.replacement cntMulSpec) (cause := some testCause)

private def gLsPickPrompt := mustApply gLs1 p0 (.activate lsPwId 0)

-- Choosing `lsPwId` as the sacrificed artifact runs `payLoyaltyCost` FIRST, pausing on `.chooseReplacement`
-- BEFORE stun counter placement or sacrificing `lsPwId`!
private def gLsPausedLoyalty := mustApply gLsPickPrompt p0 (.choosePermanents #[lsPwId])

-- 4b. (ii) Resumed `ActivationCosts` (`finishActivationExtraCosts`) & nested/standalone `ManaAbilities`
--          cost-item re-validation + checkpoint reversal:
private def sacManaAltarDef : CardDef := {
  name := "P39i4 SacManaAltar", types := #[.artifact]
  activatedAbilities := #[{
    cost := CostSpec.ofItems #[.sacrifice (.exact 1) (.filter (.hasType .artifact)), .tapObjects (.exact 1) (.all #[.hasType .creature, .tapped false, .controlledBy .you])]
    effect := Effect.addMana #[.colored .green]
  }]
}

private def greenSpellDef : CardDef := {
  name := "P39i4 GreenGrowth", manaCost := { symbols := #[.colored .green] }, types := #[.sorcery]
  spellAbility := some { effect := Effect.gainLife 3 }
}

private def gMaNest0 :=
  insertObject
    (addPermanent
      (addPermanent
        (addPermanent (addPermanent (addPermanent g3 sacManaAltarDef p0 p0) baubleDef p0 p0) bear p0 p0)
        leyADef p0 p0)
      leyBDef p0 p0)
    greenSpellDef p0 (.hand p0)

private def maAltarId := (gMaNest0.permanentsOf p0).find? (·.name == sacManaAltarDef.name) |>.get!.id

private def maBaubleId := (gMaNest0.permanentsOf p0).find? (·.name == baubleDef.name) |>.get!.id

private def maBearId := (gMaNest0.permanentsOf p0).find? (·.name == bear.name) |>.get!.id

private def maLeyA := (gMaNest0.permanentsOf p0).find? (·.name == leyADef.name) |>.get!.id

private def maLeyB := (gMaNest0.permanentsOf p0).find? (·.name == leyBDef.name) |>.get!.id

private def sacRidA : ReplacementId := { kind := .exileOppDeath, object := some maLeyA }

private def sacRidB : ReplacementId := { kind := .exileOppDeath, object := some maLeyB }

private def gMaNest1 :=
  (gMaNest0.createEffect
    (.replacement {
      id := sacRidA, source := some maLeyA, controller := some p0, affectedPlayer := p0,
      kind := .exileInsteadOfGraveyard (some maBaubleId) false }) (cause := some testCause)).createEffect
    (.replacement {
      id := sacRidB, source := some maLeyB, controller := some p0, affectedPlayer := p0,
      kind := .exileInsteadOfGraveyard (some maBaubleId) false }) (cause := some testCause)

#guard
  -- 4a. End-to-end `[+X]` (`LoyaltySymbol.plusX`) activation & `Agent.choose`:
  let plusXPwDef : CardDef := {
    name := "P39i4 PlusXWalker", types := #[.planeswalker], supertypes := #[.legendary]
    loyalty := some 2
    activatedAbilities := #[
      { cost := CostSpec.ofItems #[.loyalty .plusX], effect := Effect.gainLife 2 },
      { cost := CostSpec.ofItems #[.mana { symbols := #[.x] }, .loyalty .plusX], effect := Effect.gainLife 2 },
      { cost := CostSpec.ofItems #[.loyalty .minusX], effect := Effect.gainLife 2 }
    ]
  }
  let gPw00 := addPermanent g3 plusXPwDef p0 p0
  let pwId := (gPw00.permanentsOf p0)[0]!.id
  let gPw0 := gPw00.recordPutCounters pwId .loyalty 2 (some p0) (cause := some testCause)
  -- Ability 0 (`[+X]` with empty mana cost): `Agent.choose` picks `.chooseX 1`, AND `announceX` accepts `x = 5 > loyalty (2)`!
  let gPlusXStarted := mustApply gPw0 p0 (.activate pwId 0)
  let agentFreeChoice := Agent.choose gPlusXStarted p0
  let gPlusXFive := mustApply gPlusXStarted p0 (.chooseX 5)
  -- Ability 1 (`{X}, [+X]` with 3 green mana in pool): `Agent.choose` picks `.chooseX 3` (`maxAffordableX`)!
  let gPwPool := gPw0.addMana p0 (.colored .green) 3
  let gPlusXManaStarted := mustApply gPwPool p0 (.activate pwId 1)
  let agentManaChoice := Agent.choose gPlusXManaStarted p0
  -- Ability 2 (`[-X]`): `announceX` STILL rejects `x = 5 > loyalty (2)`!
  let gMinusXStarted := mustApply gPw0 p0 (.activate pwId 2)
  let minusXOverRejected :=
    match gMinusXStarted.announceX p0 5 with
    | .error _ => true
    | .ok _ => false
  let plusXSupportOk :=
    gPw0.canActivate p0 (gPw0.object! pwId) plusXPwDef.activatedAbilities[0]! &&
    gPlusXStarted.pending == .chooseX p0 &&
    (match agentFreeChoice with | some (.chooseX 1) => true | _ => false) &&
    (match agentManaChoice with | some (.chooseX 3) => true | _ => false) &&
    (gPlusXFive.object! pwId).status.loyaltyCounters == 7 &&
    gPlusXFive.stack.size == 1 &&
    minusXOverRejected
  mustHold "4a.plusXSupport" plusXSupportOk &&
  mustHold "4.replay" (replayOk #[gPlusXStarted]) &&
  mustHold "4.replay" (replayOk #[gPlusXFive]) &&
  mustHold "4.replay" (replayOk #[gPlusXManaStarted]) &&
  mustHold "4.replay" (replayOk #[gMinusXStarted])

#guard
  let pausedBeforeStunAndSac :=
    (gLsPausedLoyalty.findObject? lsPwId).any (·.isOnBattlefield) &&
    (gLsPausedLoyalty.object! lsPwId).status.loyaltyCounters == 3 &&
    (gLsPausedLoyalty.object! lsPwId).status.counterCount .stun == 0 &&
    match gLsPausedLoyalty.pending with | .chooseReplacement _ cs => cs.size == 2 | _ => false
  -- Answering loyalty replacement (`(1 + 1) * 2 = 4` -> loyalty `3 + 4 = 7`) pauses on the stun counter
  -- replacement next (still BEFORE sacrificing `lsPwId`!):
  let gLsPausedStun := mustApply gLsPausedLoyalty p0 (.chooseReplacement cntAddSpec.id)
  let pausedAtStunBeforeSac :=
    (gLsPausedStun.findObject? lsPwId).any (·.isOnBattlefield) &&
    (gLsPausedStun.object! lsPwId).status.loyaltyCounters == 7 &&
    (gLsPausedStun.object! lsPwId).status.counterCount .stun == 0 &&
    match gLsPausedStun.pending with | .chooseReplacement _ cs => cs.size == 2 | _ => false
  -- Answering stun replacement (`(1 + 1) * 2 = 4` stun counters) finishes stun placement, sacrifices `lsPwId`
  -- to `.graveyard p0`, and puts the ability on `.stack`!
  let gLsCompleted := mustApply gLsPausedStun p0 (.chooseReplacement cntAddSpec.id)
  let stunPlaced4 :=
    gLsCompleted.events.any fun ev =>
      match ev.change with
      | .rules (.permanent (.counters (.object eo) .stun (.put 4) _)) => eo.id == some lsPwId
      | _ => false
  let loyaltyToStunPauseOk :=
    pausedBeforeStunAndSac &&
    pausedAtStunBeforeSac &&
    stunPlaced4 &&
    (gLsCompleted.findObject? lsPwId).isNone &&
    (gLsCompleted.followMovedToZone? lsPwId (· == .graveyard p0)).isSome &&
    gLsCompleted.stack.size == 1
  mustHold "4b.loyaltyToStunPause" loyaltyToStunPauseOk &&
  mustHold "4.replay" (replayOk #[gLsPausedStun]) &&
  mustHold "4.replay" (replayOk #[gLsCompleted])

#guard
  let greenCardId := (gMaNest0.player p0).hand.back!
  -- Cast `greenCardId` (saves outer spell checkpoint, opens `.activateManaAbilities p0`), then activate `maAltarId`'s
  -- mana ability with `#[maBaubleId, maBearId]` (saves nested mana checkpoint, pauses on `maBaubleId`'s sacrifice!):
  let gSpellWaitingMana := mustApply gMaNest1 p0 (.cast greenCardId)
  let gNestedMaPaused :=
    match gSpellWaitingMana.activateManaAbility p0 maAltarId 0 #[.colored .green] #[maBaubleId, maBearId] with
    | .ok g => g
    | .error e => panic! e
  let nestedCkptSaved :=
    gNestedMaPaused.proposalCheckpoints.size == 2 &&
    gNestedMaPaused.isNestedManaProposalScope &&
    gNestedMaPaused.hasActiveManaProposalScope
  -- Steal `maBearId` (`p2` gains control) during the replacement pause, then answer `sacRidA`:
  -- `finishActivateManaAbilityPicks` sees `maBearId` is no longer controlled by `p0`, reverses ONLY the nested mana
  -- checkpoint (`maBaubleId` returns to `.battlefield`, `maBearId` stays untapped, NO mana added), and restores
  -- the enclosing spell proposal at `.activateManaAbilities p0`!
  let gNestedMaStolen := gNestedMaPaused.createEffect (.control maBearId p2) (cause := some testCause)
  let gNestedMaReversed := mustApply gNestedMaStolen p0 (.chooseReplacement sacRidA)
  -- Also test `ActivationCosts.finishActivationExtraCosts`: if `lsPwId` is stolen during `gLsPausedLoyalty`, answering
  -- `cntAddSpec.id` reverses the planeswalker activation via `reverseProposedSpellFwd`!
  let gLsStolenMidPause := gLsPausedLoyalty.createEffect (.control lsPwId p2) (cause := some testCause)
  let gLsReversedOnSteal := mustApply gLsStolenMidPause p0 (.chooseReplacement cntAddSpec.id)
  let resumedCostRevalidationOk :=
    nestedCkptSaved &&
    gNestedMaReversed.proposedSpell.isSome &&
    gNestedMaReversed.proposalCheckpoints.size == 1 &&
    gNestedMaReversed.hasProposalScope &&
    !gNestedMaReversed.hasActiveManaProposalScope &&
    gNestedMaReversed.pending == .activateManaAbilities p0 &&
    (gNestedMaReversed.permanentsOf p0).any (·.id == maBaubleId) &&
    !(gNestedMaReversed.object! maBearId).status.tapped &&
    (gNestedMaReversed.player p0).manaPool.total == 0 &&
    gLsReversedOnSteal.proposedSpell.isNone &&
    gLsReversedOnSteal.stack.isEmpty &&
    (gLsReversedOnSteal.object! lsPwId).status.loyaltyCounters == 3
  mustHold "4b.resumedCostRevalidation" resumedCostRevalidationOk &&
  mustHold "4.replay" (replayOk #[gLsPausedLoyalty]) &&
  mustHold "4.replay" (replayOk #[gSpellWaitingMana]) &&
  mustHold "4.replay" (replayOk #[gNestedMaPaused]) &&
  mustHold "4.replay" (replayOk #[gNestedMaReversed]) &&
  mustHold "4.replay" (replayOk #[gLsReversedOnSteal])

#guard
  -- 4c. Continuation-safe `ManaAbilities.abortDepartedManaAbilityCont`:
  --     When an enclosing task (`.work (.gainLife p1 4 ...)`) is active while `p0`
  --     pauses a standalone sacrifice mana ability on `.chooseReplacement` and concedes, `abortDepartedManaAbilityCont`
  --     reverses the standalone mana checkpoint AND drains `.gainLife p1 4` before granting priority to `p1`!
  let p1LifeBefore := (gMaNest1.player p1).life
  let gContMa0 :=
    gMaNest1.changes #[
      .pushContinuationFrame {},
      .pushTask (.work (.gainLife p1 4 (some testCause))),
      .pending (.resolutionChoice p0 (.chooseBool "may pay" (some (CostSpec.ofGeneric 1)))) ]
  let gContMaPaused :=
    match gContMa0.activateManaAbility p0 maAltarId 0 #[.colored .green] #[maBaubleId, maBearId] with
    | .ok g => g
    | .error e => panic! e
  let gContMaConceded := mustApply gContMaPaused p0 .concede
  let abortContSafeOk :=
    (gContMaConceded.player p0).leftTheGame &&
    (gContMaConceded.player p1).life == p1LifeBefore + 4 &&
    gContMaConceded.pending == Pending.none &&
    gContMaConceded.priority == p1
  mustHold "4c.abortContSafe" abortContSafeOk &&
  mustHold "4.replay" (replayOk #[gContMaPaused]) &&
  mustHold "4.replay" (replayOk #[gContMaConceded])

private def flyerMorphDef : CardDef := {
  creature "P39i4 SkyMorph" ManaCost.empty #[.bird] 2 2 with
  keywords := #[Keyword.flying, .morph (CostSpec.ofGeneric 1)]
}

private def gTfBase :=
  addPermanent
    (addPermanent
      (addPermanent
        (addPermanent (addPermanent g3 bear p0 p0) bear p0 p0)
        flyerMorphDef p0 p0)
      leyADef p0 p0)
    leyBDef p0 p0

#guard
  -- 4d(i)-(ii),(iv). `Casting.completeTurnFaceUp` `g.over` guard, `.chooseLegend` preservation, & `.finishTurnFaceUp` resume:
  let tfBears := (gTfBase.permanentsOf p0).filter (·.name == bear.name)
  let tfMorphId := (gTfBase.permanentsOf p0).find? (·.name == flyerMorphDef.name) |>.get!.id
  let gTfFd := setFaceDown gTfBase tfMorphId true
  let gTfOver := gTfFd.record (GameEvent.gameEnded gTfFd.turnNumber (.won p0) (cause := some testCause))
  let gTfOverAfter := gTfOver.completeTurnFaceUp p0 tfMorphId
  let gTfLegend0 :=
    (gTfFd.createEffect
      (.layered (.objects (tfBears.map (·.id))) (.types .add #[] #[] #[.legendary]) .indefinite)
      (cause := some testCause)).checkSBA
  let gTfLegendAfter := gTfLegend0.completeTurnFaceUp p0 tfMorphId
  let tfResumeBaseLife := (gTfFd.player p0).life
  let (gTfGone0, _) := gTfFd.move tfMorphId .exile (cause := some testCause)
  let gTfGone1 :=
    (gTfGone0.changes #[
      .pushContinuationFrame {},
      .pushTask (.work (.gainLife p0 3 (some testCause))),
      .pushTask (.work (.finishTurnFaceUp p0 tfMorphId)) ]).runUntilIdleOrPrompt 0
  mustHold "4d.completeTurnFaceUpGuards"
    (gTfOverAfter == gTfOver &&
     (gTfOverAfter.object! tfMorphId).status.faceDown &&
     !(gTfLegendAfter.object! tfMorphId).status.faceDown &&
     gTfLegendAfter.pending == gTfLegend0.pending &&
     (gTfGone1.player p0).life == tfResumeBaseLife + 3 &&
     gTfGone1.priority == p0) &&
  mustHold "4.replay" (replayOk #[gTfOverAfter, gTfLegendAfter, gTfGone1])

#guard
  -- 4d(iii). Post-reconcile `flushQueuedLinkedExile` + `.chooseReplacement` pause ordering:
  let tfBears := (gTfBase.permanentsOf p0).filter (·.name == bear.name)
  let tfLeyA := (gTfBase.permanentsOf p0).find? (·.name == leyADef.name) |>.get!.id
  let tfLeyB := (gTfBase.permanentsOf p0).find? (·.name == leyBDef.name) |>.get!.id
  let gTfPause0 := addPermanent gTfBase flyerMorphDef p0 p1
  let depMorphId := (gTfPause0.permanentsOf p1)[0]!.id
  let tfRidA : ReplacementId := { kind := .entersWithExtraCounters, object := some tfLeyA, counterKind := some .plusOnePlusOne }
  let tfRidB : ReplacementId := { kind := .entersWithExtraCounters, object := some tfLeyB, counterKind := some .plusOnePlusOne }
  let gTfPause1 :=
    ((((((setFaceDown gTfPause0 depMorphId true).exileUntilSourceLeaves (some depMorphId) tfBears[0]!
      (cause := some testCause)).createEffect
      (.layered (.creaturesWithout #[Keyword.flying]) (.control p0) .indefinite)
      (cause := some testCause)).concede p1).createEffect
      (.replacement {
        id := tfRidA, source := some tfLeyA, controller := some p0, affectedPlayer := p0,
        kind := .entersWithExtraCounters none .plusOnePlusOne 1 }) (cause := some testCause)).createEffect
      (.replacement {
        id := tfRidB, source := some tfLeyB, controller := some p0, affectedPlayer := p0,
        kind := .entersWithExtraCounters none .plusOnePlusOne 2 }) (cause := some testCause))
  let gTfPausedOnReturn := gTfPause1.completeTurnFaceUp p0 depMorphId
  let gTfPauseResolved := mustApply gTfPausedOnReturn p0 (.chooseReplacement tfRidA)
  mustHold "4d.completeTurnFaceUpLinkedExilePause"
    (gTfPausedOnReturn.hasControlOwner &&
     (gTfPausedOnReturn.followMovedToZone? depMorphId (· == .exile)).isSome &&
     (match gTfPausedOnReturn.pending with | .chooseReplacement .. => true | _ => false) &&
     ((gTfPauseResolved.permanentsOf p0).filter (·.name == bear.name)).size == 2 &&
     gTfPauseResolved.priority == p0) &&
  mustHold "4.replay" (replayOk #[gTfPausedOnReturn, gTfPauseResolved])

end Part8G4

end Phase39Item4EventAlignment

end Mtg.Engine.EventTests.Shard1

-- Merged from Part8b.lean
namespace Mtg.Engine.EventTests.Shard2
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

section Phase40Item1EventAlignment

namespace Part8G5

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def p3 : PlayerId := ⟨3⟩

private def g4 :=
  (miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })).change
    (.addPlayer { id := p3, name := "Jace" })

private def altarDef : CardDef := { name := "P40i1 Altar", types := #[.artifact] }

private def morphDef : CardDef := {
  creature "P40i1 Morph" ManaCost.empty #[.human] 2 2 with keywords := #[.morph (CostSpec.ofGeneric 1)]
}

-- 1b. Delimited `.proposalScope` isolation across cost actions + multi-leave & checkpoint prompt-before-outer-task ordering:
private def gMorph0 := addPermanent (addPermanent g4 altarDef p2 p2) morphDef p0 p0

private def mId := (gMorph0.permanentsOf p0).find? (·.name == morphDef.name) |>.get!.id

private def gMorphFd := setFaceDown gMorph0 mId true

private def mObj := gMorphFd.object! mId

private def mBaseLife := (gMorphFd.player p0).life

private def origGain6 : WorkStep := .gainLife p0 6 (some testCause)

#guard
  let cageDef : CardDef := { name := "P40i1 Cage", types := #[.artifact] }
  let leyADef : CardDef := { name := "P40i1 LeyA", types := #[.enchantment] }
  let leyBDef : CardDef := { name := "P40i1 LeyB", types := #[.enchantment] }
  -- 1a(i). Quiet `reconcilePostReplayDepartures` & `wasSuppressed` preservation across reversal/leave:
  let gQ0 :=
    insertObject
      (insertObject
        (addPermanent
          (addPermanent
            (addPermanent
              (addPermanent (addPermanent g4 cageDef p0 p1) altarDef p3 p3)
              bear p0 p0)
            leyADef p0 p0)
          leyBDef p0 p0)
        hero p0 .exile)
      hero p0 .exile
  let qCage := (gQ0.permanentsOf p1)[0]!
  let qAltar := (gQ0.permanentsOf p3)[0]!
  let qBear := (gQ0.permanentsOf p0).find? (·.name == bear.name) |>.get!
  let qLeyA := (gQ0.permanentsOf p0).find? (·.name == leyADef.name) |>.get!.id
  let qLeyB := (gQ0.permanentsOf p0).find? (·.name == leyBDef.name) |>.get!.id
  let qExHeroes := gQ0.objects.filter (fun o => o.zone == .exile && o.owner == p0)
  let qExHero := qExHeroes[0]!
  let qExHero2 := qExHeroes[1]!
  let qRidA : ReplacementId := { kind := .entersWithExtraCounters, object := some qLeyA, counterKind := some .plusOnePlusOne }
  let qRidB : ReplacementId := { kind := .entersWithExtraCounters, object := some qLeyB, counterKind := some .plusOnePlusOne }
  let gQCkpt :=
    (((((gQ0.exileUntilSourceLeaves (some qCage.id) qBear (cause := some testCause)).createEffect
      (.layered (.objects #[qCage.id]) (.control p3) .indefinite) (cause := some testCause)).createEffect
      (.control qAltar.id p0) (cause := some testCause)).createEffect
      (.replacement {
        id := qRidA, source := some qLeyA, controller := some p0, affectedPlayer := p0,
        kind := .entersWithExtraCounters none .plusOnePlusOne 1 }) (cause := some testCause)).createEffect
      (.replacement {
        id := qRidB, source := some qLeyB, controller := some p0, affectedPlayer := p0,
        kind := .entersWithExtraCounters none .plusOnePlusOne 2 }) (cause := some testCause)).changes #[
      .pushContinuationFrame { postCastCleanup := some (.cascadeBottom p0 qExHero.id #[qExHero.id, qExHero2.id]) },
      .pushProposalScope p0 .activatedAbility ]
  let gQReplayReady :=
    (((match gQCkpt.reverseToProposalCheckpoint? with | .ok g => g | .error e => panic! e)).record
      (GameEvent.playerLeftGame gQCkpt.turnNumber p1 (cause := some (.gameRule .playerLeftGame)))).record
      (GameEvent.playerLeftGame gQCkpt.turnNumber p3 (cause := some (.gameRule .playerLeftGame)))
  let gQAfterQuietCont :=
    (gQReplayReady.changes #[
      .pushContinuationFrame {},
      .pushTask (.work (.continueCheckpointReplay { suppressInteractive := true })) ]).runUntilIdleOrPrompt 0
  let (gQCast1, qAb) :=
    (gQCkpt.createEffect (.layered (.objects #[qCage.id]) (.control p0) .indefinite) (cause := some testCause)).putStackAbility
      qAltar p0 (abilityEffect := some (Effect.gainLife 1))
  let qProp : ProposedSpell := {
    caster := p0, cost := ManaCost.ofGeneric 1, spellId := qAb.id, original := qAb
    originalSnapshot := gQCast1.snapshot qAb, kind := .activatedAbility, sourceId := some qAltar.id
  }
  let gQCastSup :=
    (mustApply (gQCast1.changes #[.proposedSpell (some qProp), .pending (.activateManaAbilities p0)]) p1 .concede).pushTask
      (.work (.continueCheckpointReplay { suppressInteractive := true }))
  let gQCastRev := mustApply gQCastSup p0 .pay
  let qPropLeave : ProposedSpell := { qProp with cost := ManaCost.empty }
  let gQLeaveSup :=
    (mustApply (gQCast1.changes #[.proposedSpell (some qPropLeave), .pending (.chooseX p0)]) p1 .concede).pushTask
      (.work (.continueCheckpointReplay { suppressInteractive := true }))
  let gQLeaveRev := mustApply gQLeaveSup p3 .concede
  mustHold "1a.quietReconcileAndWasSuppressed"
    (gQAfterQuietCont.pending == .none &&
     (gQAfterQuietCont.permanentsOf p0).any (·.name == bear.name) &&
     gQCastRev.afterRandom == .none &&
     (gQCastRev.findObject? qExHero.id).any (·.zone == .exile) &&
     gQLeaveRev.afterRandom == .none &&
     (gQLeaveRev.findObject? qExHero.id).any (·.zone == .exile)) &&
  mustHold "1.replay" (replayOk #[gQAfterQuietCont, gQCastRev, gQLeaveRev])

#guard
  -- 1a(ii). Simultaneous departed `.control` expiry & departed `ckptPending` routing:
  let gSimBase := addPermanent g4 bear p0 p0
  let simBear := (gSimBase.permanentsOf p0)[0]!
  let gSimCtrl0 :=
    ((gSimBase.createEffect (.layered (.objects #[simBear.id]) (.control p1) .indefinite) (cause := some testCause)).createEffect
      (.layered (.objects #[simBear.id]) (.control p1) .indefinite) (cause := some testCause))
  let preSimLogs := gSimCtrl0.log.size
  let gSimCtrlAfter := mustApply gSimCtrl0 p1 .concede
  let newSimLogs := gSimCtrlAfter.log.extract preSimLogs gSimCtrlAfter.log.size
  let p1Name := (gSimCtrl0.player p1).name
  let noFalseDepartedCtrlLog :=
    !newSimLogs.any (fun s => (s.splitOn s!"{p1Name} regains control").length > 1 || (s.splitOn s!"returns to {p1Name}").length > 1)
  let gDepPendCkpt :=
    (g4.changes #[.pending (.resolutionChoice p1 (.chooseBool "may pay" (some (CostSpec.ofGeneric 1)))), .pushProposalScope p0 (.spell true)]).concede p1
  let gDepPendRev :=
    match gDepPendCkpt.reverseToProposalCheckpoint? with
    | .ok g => g
    | .error e => panic! e
  mustHold "1a.departedCtrlAndCkptPending"
    (noFalseDepartedCtrlLog &&
     gSimCtrlAfter.controlledBy (gSimCtrlAfter.object! simBear.id) p0 &&
     gDepPendRev.pending == .none) &&
  mustHold "1.replay" (replayOk #[gSimCtrlAfter, gDepPendRev])

#guard
  let mAltar := (gMorph0.permanentsOf p2)[0]!
  let pay1Prompt : Pending := .resolutionChoice p0 (.chooseBool "may pay" (some (CostSpec.ofGeneric 1)))
  -- 1b(i). Outer `origGain6` below `.proposalScope` vs proposal-internal `origGain6` consumed after bystander departure:
  let gCostStash0 :=
    (gMorphFd.createEffect (.control mAltar.id p0) (cause := some testCause)).changes #[
      .pushContinuationFrame {},
      .pushTask (.work origGain6),
      .pushProposalScope p0 .activatedAbility,
      .beginProposalAction .costAction ]
  let gCostStash1 :=
    (gCostStash0.gainLife p0 1 (cause := some testCause)).change .endProposalAction
  let gMultiStart :=
    (gMorphFd.createEffect (.control mAltar.id p0) (cause := some testCause)).changes #[
      .pushContinuationFrame {},
      .pushProposalScope p0 .activatedAbility,
      .pushTask (.work origGain6),
      .pending pay1Prompt ]
  let gMultiAfterP1 := mustApply gMultiStart p1 .concede
  let gMultiConsumed :=
    (gMultiAfterP1.changes #[.pending .none, .popTask, .popContinuationFrame]).gainLife p0 6 (cause := some testCause)
  let (gMultiAb0, abMulti) := gMultiConsumed.putStackAbility mAltar p0 (abilityEffect := some (Effect.gainLife 1))
  let multiProp : ProposedSpell := {
    caster := p0, cost := ManaCost.empty, spellId := abMulti.id, original := abMulti
    originalSnapshot := gMultiAb0.snapshot abMulti, kind := .activatedAbility, sourceId := some mAltar.id, resolutionCast := true
  }
  let gMultiAfterP2 :=
    (mustApply (gMultiAb0.changes #[.proposedSpell (some multiProp), .pending (.chooseX p0)]) p2 .concede).drainPendingContinuations
  mustHold "1b.costStashAndConsumedProposalInternal"
    (gCostStash1.tasks[0]? == some (.work origGain6) &&
     gCostStash1.tasks.back?.any TaskFrame.isProposalScope &&
     !gMultiConsumed.tasks.contains (.work origGain6) &&
     (gMultiAfterP2.player p0).life == mBaseLife) &&
  mustHold "1.replay" (replayOk #[gMultiAfterP2])

#guard
  let mAltar := (gMorph0.permanentsOf p2)[0]!
  let pay1Prompt : Pending := .resolutionChoice p0 (.chooseBool "may pay" (some (CostSpec.ofGeneric 1)))
  -- 1b(ii). Checkpoint-pending-before-outer-task ordering across `restorePending` and `rewindAbortedProposalOnLeave`:
  let gOrderCkpt :=
    ((gMorphFd.record (GameEvent.playerLeftGame gMorphFd.turnNumber p1 (cause := some (.gameRule .playerLeftGame)))).createEffect
      (.control mAltar.id p0) (cause := some testCause)).changes #[
      .pushContinuationFrame {},
      .pending pay1Prompt,
      .pushTask (.work origGain6),
      .pushProposalScope p0 .turnFaceUp ]
  let depPlus2 : WorkStep := .gainLife p0 2 (some testCause)
  let gOrderDualCkpt :=
    ((gMorphFd.record (GameEvent.playerLeftGame gMorphFd.turnNumber p1 (cause := some (.gameRule .playerLeftGame)))).createEffect
      (.control mAltar.id p0) (cause := some testCause)).changes #[
      .pushContinuationFrame {},
      .pending pay1Prompt,
      .pushTask (.work origGain6),
      .pushTask (.work depPlus2),
      .pushProposalScope p0 .turnFaceUp ]
  let orderProp : ProposedSpell := {
    caster := p0, cost := ManaCost.ofGeneric 1, spellId := mObj.id, original := mObj
    originalSnapshot := gOrderDualCkpt.snapshot mObj, kind := .turnFaceUp, sourceId := some mObj.id, resolutionCast := true
  }
  let gOrderPopped :=
    (((gOrderDualCkpt.createEffect (.control mObj.id p3) (cause := some testCause)).changes #[
      .pending .none,
      .proposedSpell (some orderProp) ])).stepWorkStep
      (.restorePending (.activateManaAbilities p0) none #[p1])
  let gOrderAfterDecline := (mustApply gOrderPopped p0 .decline).drainPendingContinuations
  let (gOrdL0, abOrd) := gOrderCkpt.putStackAbility mAltar p0 (abilityEffect := some (Effect.gainLife 1))
  let ordLeaveProp : ProposedSpell := {
    caster := p0, cost := ManaCost.empty, spellId := abOrd.id, original := abOrd
    originalSnapshot := gOrdL0.snapshot abOrd, kind := .activatedAbility, sourceId := some mAltar.id, resolutionCast := true
  }
  let gOrdLeavePaused := mustApply (gOrdL0.changes #[.proposedSpell (some ordLeaveProp), .pending (.chooseX p0)]) p2 .concede
  let gOrdLeaveDrained := (mustApply gOrdLeavePaused p0 .decline).drainPendingContinuations
  mustHold "1b.checkpointPendingBeforeOuterTaskOrder"
    (gOrderPopped.pending == pay1Prompt &&
     (gOrderPopped.player p0).life == mBaseLife &&
     (gOrderAfterDecline.player p0).life == mBaseLife + 8 &&
     gOrdLeavePaused.pending == pay1Prompt &&
     (gOrdLeavePaused.player p0).life == mBaseLife &&
     (gOrdLeaveDrained.player p0).life == mBaseLife + 6) &&
  mustHold "1.replay" (replayOk #[gOrderPopped, gOrderAfterDecline, gOrdLeavePaused, gOrdLeaveDrained])

#guard
  -- 1c. Trampoline `afterRandom` pause ordering, LIFO task execution, and `.finishTurnFaceUp` proposal reversal discarding speculative tasks above `.proposalScope`:
  let gSeqRnd0 :=
    g4.changes #[
      .pushContinuationFrame { afterRandom := .gainLife p0 1 },
      .pushContinuationFrame {},
      .pushTask (.work (.gainLife p0 4 (some testCause))),
      .pushTask (.work (.restorePending .none)) ]
  let gSeqRnd1 := gSeqRnd0.runUntilIdleOrPrompt 0
  let seqAfterRandomOk :=
    gSeqRnd1.afterRandom != .none &&
    (gSeqRnd1.player p0).life == (gSeqRnd0.player p0).life &&
    gSeqRnd1.tasks == #[.work (.gainLife p0 4 (some testCause))]
  let gInner0 :=
    g4.changes #[
      .pushContinuationFrame {},
      .pushTask (.work (.gainLife p2 7 (some testCause))),
      .pushTask (.work (.gainLife p1 5 (some testCause))),
      .pushTask (.work (.gainLife p0 3 (some testCause))),
      .pushTask (.work (.restorePending .none)) ]
  let gInnerPreIdx := gInner0.events.size
  let gInnerDone := gInner0.runUntilIdleOrPrompt 0
  let innerGains : Array PlayerId :=
    (gInnerDone.events.extract gInnerPreIdx gInnerDone.events.size).filterMap fun ev =>
      match ev with
      | .rules _ (.life (.gained q _)) _ _ => some q
      | _ => none
  let gStepRevCkpt :=
    gMorphFd.changes #[
      .pushContinuationFrame {},
      .pushTask (.work origGain6),
      .pushProposalScope p0 .turnFaceUp ]
  let stepRevProp : ProposedSpell := {
    caster := p0, cost := ManaCost.ofGeneric 1, spellId := mObj.id, original := mObj
    originalSnapshot := gStepRevCkpt.snapshot mObj, kind := .turnFaceUp, sourceId := some mObj.id, resolutionCast := true
  }
  let gStepRevDone :=
    (((gStepRevCkpt.createEffect (.control mObj.id p2) (cause := some testCause)).changes #[
      .proposedSpell (some stepRevProp),
      .pushTask (.work (.gainLife p0 9 (some testCause))),
      .pushTask (.work (.finishTurnFaceUp p0 mObj.id)) ]).runUntilIdleOrPrompt 0)
      |>.drainPendingContinuations
  let seqAndStepRevOk :=
    seqAfterRandomOk &&
    innerGains == #[p0, p1, p2] &&
    (gStepRevDone.player p0).life == mBaseLife + 6
  -- 1d. `Pending.chooseLegend` spectator-departure preservation (including snapshot-only choices when `p2` owns
  --     non-prompted battlefield permanents / attachments / cards / mana / monarch vs prompted-legend or
  --     legend-source departure invalidation), `finishSbaSweep` live filtering + `leftTheGame` skip,
  --     shared `keepLegend`, and `Agent.choose` / `Game.applyIdle` live filtering:
  let legDef : CardDef := { bear with name := "P40i1 Legend", supertypes := #[.legendary] }
  let gLeg0 :=
    (addPermanent (addPermanent (addPermanent g4 legDef p0 p0) legDef p0 p0) legDef p0 p0).checkSBA
  let legIds := match gLeg0.pending with | .chooseLegend _ _ ids => ids | _ => #[]
  let (gLegExiledOne, _) := gLeg0.move legIds[0]! .exile (cause := some testCause) (suppressInteractive := true)
  let gLegAfterSpec := mustApply gLegExiledOne p2 .concede
  let specFilteredIds := match gLegAfterSpec.pending with | .chooseLegend _ _ ids => ids | _ => #[]
  let agentStalePickOk :=
    match Agent.choose gLegExiledOne p0 with
    | some (.keepLegend id) => id != legIds[0]! && specFilteredIds.contains id
    | _ => false
  let gIdleRes := applyIdle gLegExiledOne
  mustHold "1c.seqAndStepRev" seqAndStepRevOk &&
  mustHold "1.replay" (replayOk #[gSeqRnd1]) &&
  mustHold "1.replay" (replayOk #[gInnerDone]) &&
  mustHold "1.replay" (replayOk #[gStepRevDone]) &&
  mustHold "1d.legendAlign" (legIds.size == 3) &&
  mustHold "1d.legendAlign" (specFilteredIds == #[legIds[1]!, legIds[2]!]) &&
  mustHold "1d.legendAlign" agentStalePickOk &&
  mustHold "1.replay" (replayOk #[gLegAfterSpec]) &&
  mustHold "1d.legendAlign" (((gIdleRes.permanentsOf p0).filter (·.name == legDef.name)).size == 1) &&
  mustHold "1.replay" (replayOk #[gIdleRes])

private def fragileLordDef : CardDef := creature "P40i1 FragileLord" ManaCost.empty #[.wizard] 1 0

private def p2LandDef : CardDef := { name := "P40i1 Forest", types := #[.land] }

private def eqDef : CardDef := { name := "P40i1 Spear", types := #[.artifact], subtypes := #[.equipment] }

#guard
  let gSnapSetup0 :=
    insertObject
      (insertObject
        (insertObject
          (insertObject
            (addPermanent
              (addPermanent
                (addPermanent
                  (addPermanent
                    (addPermanent
                      (addPermanent
                        (addPermanent (addPermanent (addPermanent g4 bear p0 p0) bear p0 p0) fragileLordDef p0 p0)
                        p2LandDef p2 p2)
                      hero p2 p2)
                    eqDef p2 p2)
                  eqDef p1 p1)
                altarDef p1 p1)
              hero p1 p2)
            hero p2 (.library p2))
          hero p2 (.hand p2))
        hero p2 (.graveyard p2))
      hero p2 .exile
  let snapBears := (gSnapSetup0.permanentsOf p0).filter (·.name == bear.name)
  let sb1 := snapBears[0]!
  let sb2 := snapBears[1]!
  let sLord := (gSnapSetup0.permanentsOf p0).find? (·.name == fragileLordDef.name) |>.get!
  let p2Host := (gSnapSetup0.permanentsOf p2).find? (fun o => o.name == hero.name && o.owner == p2) |>.get!
  let p2Eq := (gSnapSetup0.permanentsOf p2).find? (fun o => o.name == eqDef.name && o.owner == p2) |>.get!
  let p1Eq := (gSnapSetup0.permanentsOf p1).find? (·.name == eqDef.name) |>.get!
  let p1Altar := (gSnapSetup0.permanentsOf p1).find? (·.name == altarDef.name) |>.get!
  let p1Orph := (gSnapSetup0.permanentsOf p2).find? (fun o => o.name == hero.name && o.owner == p1) |>.get!
  let p2Ex := (gSnapSetup0.objects.filter (fun o => o.zone == .exile && o.owner == p2))[0]!
  let gSnap0 :=
    (((((((gSnapSetup0.record (GameEvent.attached gSnapSetup0.turnNumber (gSnapSetup0.snapshot p1Eq) p2Host.id (cause := testCause))).record
      (GameEvent.attached gSnapSetup0.turnNumber (gSnapSetup0.snapshot p2Eq) sb1.id (cause := testCause))).createEffect
      (.control p1Altar.id p2) (cause := some testCause)).record
      (GameEvent.manaAdded gSnapSetup0.turnNumber p2 #[{ mana := .colorless }] (cause := some testCause))).record
      (GameEvent.becameMonarch gSnapSetup0.turnNumber p2 none (cause := some testCause))).createEffect
      (.playPermission p2Ex.id { player := p2, whileExiled := true }) (cause := some testCause)).createEffect
      (.layered (.objects #[sb1.id, sb2.id]) (.types .add #[] #[] #[.legendary]) (.whileSourceOnBattlefield sLord.id))
      (cause := some testCause)).checkSBA
  let preSpecEvIdx := gSnap0.events.size
  let gSnapAfterP2 := mustApply gSnap0 p2 .concede
  let bfCeasedCount :=
    (gSnapAfterP2.events.extract preSpecEvIdx gSnapAfterP2.events.size).foldl (fun acc ev =>
      match ev with
      | .rules _ (.zone (.ceasedToExist before)) _ _ =>
        if before.zone == .battlefield then acc + 1 else acc
      | _ => acc) 0
  let snapAgentPickOk :=
    match Agent.choose gSnapAfterP2 p0 with
    | some (.keepLegend id) => id == sb1.id || id == sb2.id
    | _ => false
  let gSnapKept := mustApply gSnapAfterP2 p0 (.keepLegend sb1.id)
  mustHold "1d.legendAlignSpectator"
    (!gSnap0.treatedAsLegendary (gSnap0.object! sb1.id) &&
     gSnap0.pending == .chooseLegend p0 bear.name #[sb1.id, sb2.id] &&
     bfCeasedCount == 3 &&
     (gSnapAfterP2.findObject? p2Eq.id).isNone &&
     (gSnapAfterP2.followMovedToZone? p1Orph.id (· == .exile)).isSome &&
     gSnapAfterP2.pending == .chooseLegend p0 bear.name #[sb1.id, sb2.id] &&
     snapAgentPickOk &&
     gSnapKept.pending == .none &&
     gSnapKept.currentBatch.isNone &&
     (gSnapKept.permanentsOf p0).map (·.id) == #[sb1.id] &&
     (gSnapKept.followMovedToZone? sb2.id (· == .graveyard p0)).isSome) &&
  mustHold "1.replay" (replayOk #[gSnapAfterP2, gSnapKept])

#guard
  let gEqPromptSetup0 :=
    addPermanent
      (addPermanent (addPermanent (addPermanent g4 eqDef p0 p0) eqDef p0 p0) fragileLordDef p0 p0)
      hero p2 p2
  let snapEqs := (gEqPromptSetup0.permanentsOf p0).filter (·.name == eqDef.name)
  let se1 := snapEqs[0]!
  let se2 := snapEqs[1]!
  let eLord := (gEqPromptSetup0.permanentsOf p0).find? (·.name == fragileLordDef.name) |>.get!
  let eP2Host := (gEqPromptSetup0.permanentsOf p2)[0]!
  let gEqPrompt0 :=
    ((gEqPromptSetup0.record
      (GameEvent.attached gEqPromptSetup0.turnNumber (gEqPromptSetup0.snapshot se1) eP2Host.id (cause := testCause))).createEffect
      (.layered (.objects #[se1.id, se2.id]) (.types .add #[] #[] #[.legendary]) (.whileSourceOnBattlefield eLord.id))
      (cause := some testCause)).checkSBA
  let gEqPromptAfterP2 := mustApply gEqPrompt0 p2 .concede
  let gEqPromptKept := mustApply gEqPromptAfterP2 p0 (.keepLegend se1.id)
  let gPermSetup0 :=
    addPermanent (addPermanent (addPermanent g4 bear p2 p0) bear p0 p0) fragileLordDef p0 p0
  let permBears := (gPermSetup0.permanentsOf p0).filter (·.name == bear.name)
  let pbIds := permBears.map (·.id)
  let pLord := (gPermSetup0.permanentsOf p0).find? (·.name == fragileLordDef.name) |>.get!
  let gPermSnap0 :=
    (gPermSetup0.createEffect
      (.layered (.objects pbIds) (.types .add #[] #[] #[.legendary]) (.whileSourceOnBattlefield pLord.id))
      (cause := some testCause)).checkSBA
  let gPermLeft := mustApply gPermSnap0 p2 .concede
  let gLandSrcSetup0 :=
    addPermanent (addPermanent (addPermanent g4 bear p0 p0) bear p0 p0) p2LandDef p2 p2
  let lbIds := ((gLandSrcSetup0.permanentsOf p0).filter (·.name == bear.name)).map (·.id)
  let p2SrcLand := (gLandSrcSetup0.permanentsOf p2)[0]!
  let gLandSrc0 :=
    (gLandSrcSetup0.createEffect
      (.layered (.objects lbIds) (.types .add #[] #[] #[.legendary]) (.whileSourceOnBattlefield p2SrcLand.id))
      (cause := some testCause)).checkSBA
  let gLandSrcLeft := mustApply gLandSrc0 p2 .concede
  mustHold "1d.legendAlignEqAndInvalidation"
    (!gEqPrompt0.treatedAsLegendary (gEqPrompt0.object! se1.id) &&
     (gEqPrompt0.object! se1.id).attachedTo == some eP2Host.id &&
     gEqPrompt0.pending == .chooseLegend p0 eqDef.name #[se1.id, se2.id] &&
     (gEqPromptAfterP2.object! se1.id).attachedTo == none &&
     gEqPromptAfterP2.pending == .chooseLegend p0 eqDef.name #[se1.id, se2.id] &&
     gEqPromptKept.pending == .none &&
     gEqPromptKept.currentBatch.isNone &&
     (gEqPromptKept.permanentsOf p0).map (·.id) == #[se1.id] &&
     (gEqPromptKept.followMovedToZone? se2.id (· == .graveyard p0)).isSome &&
     gPermSnap0.pending == .chooseLegend p0 bear.name pbIds &&
     gPermLeft.pending == .none &&
     gPermLeft.currentBatch.isNone &&
     (gPermLeft.permanentsOf p0).size == 1 &&
     gLandSrc0.pending == .chooseLegend p0 bear.name lbIds &&
     gLandSrcLeft.pending == .none &&
     gLandSrcLeft.currentBatch.isNone &&
     (gLandSrcLeft.permanentsOf p0).size == 2) &&
  mustHold "1.replay" (replayOk #[gEqPromptAfterP2, gEqPromptKept, gPermLeft, gLandSrcLeft])

end Part8G5

end Phase40Item1EventAlignment

section Phase40Item2EventAlignment

namespace Part8G6

private def p0 : PlayerId := ⟨0⟩

private def p2 : PlayerId := ⟨2⟩

private def g3 := miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })

private def srcDef : CardDef := creature "P40i2 Src" ManaCost.empty #[.construct] 4 4

-- 2a. Simultaneous outer-`pre` control snapshots across `removeAllCountersFrom`, CR 704.5q (`+1/+1`/`-1/-1` SBA),
--     `expireWhileSourceEffects` (via `move` & `ceaseToExist`), and `expireUntilTurnCommandEffects`:
private def gBase := addPermanent (addPermanent g3 bear p0 p0) srcDef p0 p0

private def rbBear := (gBase.permanentsOf p0).find? (·.name == bear.name) |>.get!

#guard
  let srcPerm := (gBase.permanentsOf p0).find? (·.name == srcDef.name) |>.get!
  let gRem0a :=
    ((((gBase.record (GameEvent.counters gBase.turnNumber (some p0) (gBase.snapshot srcPerm) .lore 1 (cause := testCause))).record
      (GameEvent.counters gBase.turnNumber (some p0) (gBase.snapshot srcPerm) .charge 1 (cause := testCause))).createEffect
      (.layered (.objects #[rbBear.id]) (.control p2) (.whileSourceHasCounter srcPerm.id .lore)) (cause := some testCause)).createEffect
      (.layered (.objects #[rbBear.id]) (.control p0) (.whileSourceHasCounter srcPerm.id .charge)) (cause := some testCause))
  let gRem0 := gRem0a.record (GameEvent.designation gRem0a.turnNumber (gRem0a.snapshot (gRem0a.object! rbBear.id)) .ringBearer true (cause := testCause))
  let preRemLog := gRem0.log.size
  let gRemAfter := gRem0.recordRemoveCountersMulti srcPerm.id (gRem0.object! srcPerm.id).status.toCounterBag (cause := some testCause)
  let remLogs := gRemAfter.log.extract preRemLog gRemAfter.log.size
  let p2Name := (g3.player p2).name
  let remOk :=
    (gRemAfter.player p0).ringBearerId == some rbBear.id &&
    gRemAfter.controlledBy (gRemAfter.object! rbBear.id) p0 &&
    !remLogs.any (fun s => (s.splitOn p2Name).length > 1)
  let g704q0a :=
    ((((gBase.record (GameEvent.counters gBase.turnNumber (some p0) (gBase.snapshot srcPerm) .minusOneMinusOne 1 (cause := testCause))).record
      (GameEvent.counters gBase.turnNumber (some p0) (gBase.snapshot srcPerm) .plusOnePlusOne 1 (cause := testCause))).createEffect
      (.layered (.objects #[rbBear.id]) (.control p2) (.whileSourceHasCounter srcPerm.id .minusOneMinusOne)) (cause := some testCause)).createEffect
      (.layered (.objects #[rbBear.id]) (.control p0) (.whileSourceHasCounter srcPerm.id .plusOnePlusOne)) (cause := some testCause))
  let g704q0 := g704q0a.record (GameEvent.designation g704q0a.turnNumber (g704q0a.snapshot (g704q0a.object! rbBear.id)) .ringBearer true (cause := testCause))
  let g704qAfter := g704q0.checkSBA
  let q704Ok :=
    (g704qAfter.player p0).ringBearerId == some rbBear.id &&
    g704qAfter.controlledBy (g704qAfter.object! rbBear.id) p0
  let gSrcEffa :=
    ((gBase.createEffect
      (.layered (.objects #[rbBear.id]) (.control p2) (.whileSourceOnBattlefield srcPerm.id)) (cause := some testCause)).createEffect
      (.layered (.objects #[rbBear.id]) (.control p0) (.whileSourceOnBattlefield srcPerm.id)) (cause := some testCause))
  let gSrcEff := gSrcEffa.record (GameEvent.designation gSrcEffa.turnNumber (gSrcEffa.snapshot (gSrcEffa.object! rbBear.id)) .ringBearer true (cause := testCause))
  let preMoveLog := gSrcEff.log.size
  let (gSrcMoved, _) := gSrcEff.move srcPerm.id .exile (cause := some testCause)
  let moveLogs := gSrcMoved.log.extract preMoveLog gSrcEff.log.size
  let gSrcCeased := gSrcEff.ceaseToExist srcPerm.id (cause := some testCause)
  let srcLeaveOk :=
    (gSrcMoved.player p0).ringBearerId == some rbBear.id &&
    !moveLogs.any (fun s => (s.splitOn p2Name).length > 1) &&
    (gSrcCeased.player p0).ringBearerId == some rbBear.id
  let gFraTurn0a :=
    ((gBase.createEffect
      (.layered (.objects #[rbBear.id]) (.control p2) (.untilNextTurnOf p0)) (cause := some testCause)).createEffect
      (.layered (.objects #[rbBear.id]) (.control p0) (.untilNextTurnOf p0)) (cause := some testCause))
  let gFraTurn0 := gFraTurn0a.record (GameEvent.designation gFraTurn0a.turnNumber (gFraTurn0a.snapshot (gFraTurn0a.object! rbBear.id)) .ringBearer true (cause := testCause))
  let gFraSkip := gFraTurn0.expireUntilTurnCommandEffects p0 (skipControl := true)
  let gFraFull := gFraTurn0.expireUntilTurnCommandEffects p0 (skipControl := false)
  let fraTurnOk :=
    gFraSkip.activeEffects.size == 2 &&
    gFraFull.activeEffects.isEmpty &&
    (gFraFull.player p0).ringBearerId == some rbBear.id
  let simSnapshotsOk := remOk && q704Ok && srcLeaveOk && fraTurnOk
  mustHold "2a.simSnapshots" simSnapshotsOk &&
  mustHold "2.replay" (replayOk #[gRemAfter]) &&
  mustHold "2.replay" (replayOk #[g704qAfter]) &&
  mustHold "2.replay" (replayOk #[gSrcMoved]) &&
  mustHold "2.replay" (replayOk #[gSrcCeased]) &&
  mustHold "2.replay" (replayOk #[gFraFull])

#guard
  let p1 : PlayerId := ⟨1⟩
  let leyADef : CardDef := { name := "P40i2 LeyA", types := #[.enchantment] }
  let leyBDef : CardDef := { name := "P40i2 LeyB", types := #[.enchantment] }
  -- 2b. Pause- & batch-safe `endControlEffectsSimultaneously` (empty `eids` with `preState?`, combined `candExileQueue ++ secondaryExileQueue`
  --     deferred across `.chooseReplacement` pause, and `hadOpenBatch` `queuedLinkedExile` preservation vs outermost flush):
  let gOrph0 :=
    insertObject
      (addPermanent
        (addPermanent
          (addPermanent (addPermanent g3 hero p0 p1) bear p0 p1)
          leyADef p0 p0)
        leyBDef p0 p0)
      srcDef p0 .exile
  let p1Perms := gOrph0.permanentsOf p1
  let orphCand := p1Perms[0]!
  let orphSec := p1Perms[1]!
  let pLeyA := (gOrph0.permanentsOf p0).find? (·.name == leyADef.name) |>.get!.id
  let pLeyB := (gOrph0.permanentsOf p0).find? (·.name == leyBDef.name) |>.get!.id
  let exSrc := (gOrph0.objects.filter (fun o => o.zone == .exile && o.owner == p0))[0]!
  let pRidA : ReplacementId := { kind := .entersWithExtraCounters, object := some pLeyA, counterKind := some .plusOnePlusOne }
  let pRidB : ReplacementId := { kind := .entersWithExtraCounters, object := some pLeyB, counterKind := some .plusOnePlusOne }
  let gOrph1 :=
    ((((gOrph0.record (GameEvent.counters gOrph0.turnNumber (some p0) (gOrph0.snapshot orphSec) .charge 1 (cause := testCause))).createEffect
      (.layered (.objects #[orphCand.id]) (.control p0) .indefinite) (cause := some testCause)).createEffect
      (.layered (.objects #[orphSec.id]) (.control p0) (.whileSourceHasCounter orphSec.id .charge)) (cause := some testCause)).concede p1)
  let candEid := gOrph1.activeEffects[0]!.1
  -- (i) Empty `eids` with `preState?` + no open batch flushes `queuedLinkedExile` AND exiles `orphSec`:
  let gOrphRemoved :=
    (gOrph1.record (GameEvent.counters gOrph1.turnNumber (some p0) (gOrph1.snapshot (gOrph1.object! orphSec.id)) .charge 1
      (removed := true) (cause := testCause))).change (.queueLinkedExile #[exSrc.id])
  let gEmptySim := gOrphRemoved.endControlEffectsSimultaneously #[] (cause := some testCause) (preState? := some gOrph1)
  -- Inside an open batch (`hadOpenBatch == true`), `queuedLinkedExile` is NOT flushed prematurely inside the batch:
  let gInBatchHold :=
    gOrphRemoved.withBatchCore (some testCause) fun g =>
      let g' := g.endControlEffectsSimultaneously #[] (cause := some testCause) (preState? := some gOrph1)
      if g'.queuedLinkedExile.isEmpty then panic! "flushed inside open batch" else g'
  -- (ii) Non-empty `eids` (`#[candEid]`) + `orphSec` secondary orphan while `.chooseReplacement` is open queues BOTH into `.endControlExileLoop`
  --      until `.chooseReplacement` resolves:
  let gOrphWithRepl :=
    ((gOrphRemoved.createEffect
      (.replacement {
        id := pRidA, source := some pLeyA, controller := some p0, affectedPlayer := p0,
        kind := .entersWithExtraCounters none .plusOnePlusOne 1 }) (cause := some testCause)).createEffect
      (.replacement {
        id := pRidB, source := some pLeyB, controller := some p0, affectedPlayer := p0,
        kind := .entersWithExtraCounters none .plusOnePlusOne 2 }) (cause := some testCause))
  let (gPauseOpen, _) := gOrphWithRepl.createOneToken p0 hero (cause := some testCause)
  let gPauseDeferred :=
    gPauseOpen.endControlEffectsSimultaneously #[candEid] (cause := some testCause) (preState? := some gOrph1)
  let bothStillOnBfWhilePaused :=
    (gPauseDeferred.findObject? orphCand.id).any (·.zone == .battlefield) &&
    (gPauseDeferred.findObject? orphSec.id).any (·.zone == .battlefield)
  let gPauseResolved := mustApply (mustApply gPauseDeferred p0 (.chooseReplacement pRidA)) p0 (.chooseReplacement pRidA)
  let endControlPauseBatchOk :=
    (gEmptySim.followMovedToZone? orphSec.id (· == .exile)).isSome &&
    gEmptySim.queuedLinkedExile.isEmpty &&
    (gEmptySim.permanentsOf p0).any (·.name == srcDef.name) &&
    (gInBatchHold.followMovedToZone? orphSec.id (· == .exile)).isSome &&
    bothStillOnBfWhilePaused &&
    (gPauseResolved.followMovedToZone? orphCand.id (· == .exile)).isSome &&
    (gPauseResolved.followMovedToZone? orphSec.id (· == .exile)).isSome
  mustHold "2b.endControlPauseBatch" endControlPauseBatchOk &&
  mustHold "2.replay" (replayOk #[gEmptySim]) &&
  mustHold "2.replay" (replayOk #[gInBatchHold]) &&
  mustHold "2.replay" (replayOk #[gPauseDeferred]) &&
  mustHold "2.replay" (replayOk #[gPauseResolved])

#guard
  let prepSpellFace : SubFace := { kind := .prepare, name := "P40i2 PrepSpell" }
  let prepCreatureDef : CardDef := {
    creature "P40i2 PrepMage" ManaCost.empty #[.wizard] 2 2 with
    subFaces := #[prepSpellFace]
  }
  -- 2c. `Tokens` (`createOneToken`, `createTokenBatches`) & `Movement.becomePrepared` `linkedExile` flushes +
  --     `Leaving.addPlusOnePlusOneTo` `findObject?` guard:
  let gLink0 :=
    insertObject (addPermanent g3 prepCreatureDef p0 p0) bear p0 .exile
  let prepMage := (gLink0.permanentsOf p0)[0]!
  let exBear := (gLink0.objects.filter (fun o => o.zone == .exile && o.owner == p0))[0]!
  let gQueued := gLink0.change (.queueLinkedExile #[exBear.id])
  let (gTokFlush1, _) := gQueued.createOneToken p0 hero (cause := some testCause)
  let batchItem : ProposedTokenBatch := { controller := p0, printed := hero, count := 1 }
  let (gTokFlushBatch, _) := gQueued.createTokenBatches #[batchItem] (cause := some testCause)
  let gPrepFlush := gQueued.becomePrepared prepMage (cause := some testCause)
  let (gStale0, _) := gBase.move rbBear.id .exile (cause := some testCause)
  let preStaleEvs := gStale0.events.size
  let gStaleAfter := gStale0.addPlusOnePlusOneTo rbBear 2 (cause := some testCause)
  let noPhantomCounterEv :=
    !(gStaleAfter.events.extract preStaleEvs gStaleAfter.events.size).any (fun e =>
      match e with | .rules _ (.permanent (.counters ..)) _ _ => true | _ => false)
  let linkedFlushAndGuardsOk :=
    gTokFlush1.queuedLinkedExile.isEmpty &&
    (gTokFlush1.permanentsOf p0).any (·.name == bear.name) &&
    gTokFlushBatch.queuedLinkedExile.isEmpty &&
    (gTokFlushBatch.permanentsOf p0).any (·.name == bear.name) &&
    gPrepFlush.queuedLinkedExile.isEmpty &&
    (gPrepFlush.permanentsOf p0).any (·.name == bear.name) &&
    (gPrepFlush.object! prepMage.id).status.prepared &&
    noPhantomCounterEv
  mustHold "2c.linkedFlushAndGuards" linkedFlushAndGuardsOk &&
  mustHold "2.replay" (replayOk #[gTokFlush1]) &&
  mustHold "2.replay" (replayOk #[gTokFlushBatch]) &&
  mustHold "2.replay" (replayOk #[gPrepFlush]) &&
  mustHold "2.replay" (replayOk #[gStaleAfter])

end Part8G6

end Phase40Item2EventAlignment

section Phase40Item3EventAlignment

namespace Part8G7

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def g3 := miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })

private def srcDef : CardDef := creature "P40i3 Src" ManaCost.empty #[.construct] 3 3

private def noTrampleScope : ObjectScope := .creaturesWithout #[Keyword.trample]

#guard
  -- 3a. CR 611.2b–c resolving-effect (`oneShotEffect` & `isTimedResolvingDuration`) Layers 1–7 phase-out scope lock-in
  --     across phase-in vs CR 611.3a `.staticAbility` dynamic scopes & inactive-at-phase-out `.whileSourceHasCounter` exclusion:
  let gPh0 := addPermanent (addPermanent g3 bear p0 p0) srcDef p0 p0
  let phBear := (gPh0.permanentsOf p0).find? (·.name == bear.name) |>.get!
  let phSrc := (gPh0.permanentsOf p0).find? (·.name == srcDef.name) |>.get!
  let gPhPre :=
    ((gPh0.createEffect (.layered noTrampleScope (.ptModify 2 2) .untilEndOfTurn) (cause := some testCause)).createEffect
      (.layered (.objects #[phBear.id]) (.control p2) (.whileSourceHasCounter phSrc.id .charge))
      (cause := some (.gameRule .staticAbility)))
  let gPhOut := gPhPre.phaseOut (gPhPre.object! phBear.id) (cause := some testCause)
  let gWhileOut :=
    ((((((((gPhOut.record (GameEvent.counters gPhOut.turnNumber (some p0) (gPhOut.snapshot (gPhOut.object! phSrc.id)) .charge 1
      (cause := testCause))).createEffect
      (.layered noTrampleScope (.types .add #[.artifact] #[] #[]) .untilEndOfTurn) (cause := some testCause)).createEffect
      (.layered noTrampleScope (.colors .add { red := true }) .untilEndOfTurn) (cause := some testCause)).createEffect
      (.layered noTrampleScope (.abilities { keywords := #[Keyword.flying] } .none) .untilEndOfTurn) (cause := some testCause)).createEffect
      (.layered noTrampleScope (.ptModify 3 3) .untilEndOfTurn) (cause := some testCause)).createEffect
      (.layered noTrampleScope (.control p1) .untilEndOfTurn) (cause := some testCause)).createEffect
      (.layered noTrampleScope (.abilities { keywords := #[Keyword.vigilance] } .none) .indefinite)
      (cause := some (.gameRule .staticAbility))).createEffect
      (.layered noTrampleScope (.ptModify 1 1) .indefinite)
      (cause := some (.gameRule .staticAbility)))
  let inactiveAtPhaseOutExcludedWhileOut :=
    gWhileOut.controllerOf (gWhileOut.object! phBear.id) == some p0
  let gPhIn := gWhileOut.phaseIn (gWhileOut.object! phBear.id) (cause := some testCause)
  let phBearIn := gPhIn.object! phBear.id
  let phScopeLockOk :=
    inactiveAtPhaseOutExcludedWhileOut &&
    !phBearIn.status.phasedOut &&
    gPhIn.controllerOf phBearIn == some p2 &&
    !gPhIn.hasType phBearIn .artifact &&
    !(gPhIn.colors phBearIn).red &&
    !KeywordAbility.hasFlying (gPhIn.effectiveKeywords phBearIn) &&
    KeywordAbility.hasVigilance (gPhIn.effectiveKeywords phBearIn) &&
    gPhIn.power phBearIn == 5 &&
    gPhIn.toughness phBearIn == 5
  mustHold "3a.phScopeLock" phScopeLockOk &&
  mustHold "3.replay" (replayOk #[gWhileOut]) &&
  mustHold "3.replay" (replayOk #[gPhIn])

#guard
  -- 3b. 2HG CR 702.26n / CR 805.4a `departedNextTurnWouldHaveBegunSince`:
  let cfg3Teams : StartConfig := {
    seats := #[
      { name := "A0", deck := testRedDeck, teammate := some ⟨1⟩ },
      { name := "A1", deck := testGreenDeck, teammate := some ⟨0⟩ },
      { name := "B0", deck := testRedDeck, teammate := some ⟨3⟩ },
      { name := "B1", deck := testGreenDeck, teammate := some ⟨2⟩ },
      { name := "C0", deck := testRedDeck, teammate := some ⟨5⟩ },
      { name := "C1", deck := testGreenDeck, teammate := some ⟨4⟩ }
    ]
    format := .constructed
    seed := 403
    startingPlayer := some 0
  }
  let gTeams0 : Game :=
    match Start.start cfg3Teams with
    | .ok g => (keepOpeningHands g 30).advanceStep
    | .error e => panic! e
  let gTeams1 := addPermanent gTeams0 bear ⟨2⟩ ⟨2⟩
  let tBear := (gTeams1.permanentsOf ⟨2⟩)[0]!
  let gTeamsSteal :=
    (gTeams1.createEffect (.layered (.objects #[tBear.id]) (.control ⟨1⟩) .indefinite) (cause := some testCause))
  let gTeamsPhOut := gTeamsSteal.phaseOut (gTeamsSteal.object! tBear.id) (cause := some testCause)
  -- When `⟨1⟩` leaves during Team A's turn (`activePlayer == ⟨0⟩`) while teammate `⟨0⟩` remains alive,
  -- `tBear` does NOT falsely phase in on Team B (`⟨2⟩, ⟨3⟩`) or Team C (`⟨4⟩, ⟨5⟩`), and phases in on `⟨0⟩`'s next shared turn:
  let gMate1Left :=
    (gTeamsPhOut.record (GameEvent.playerLost gTeamsPhOut.turnNumber ⟨1⟩ .conceded (cause := some testCause))).record
      (GameEvent.playerLeftGame gTeamsPhOut.turnNumber ⟨1⟩ (cause := some testCause))
  let gTeamAliveMateB0 := gMate1Left.startNextTurnAndBegin
  let gTeamAliveMateB1 := gTeamAliveMateB0.startNextTurnAndBegin
  let gTeamAliveMateC0 := gTeamAliveMateB1.startNextTurnAndBegin
  let gTeamAliveMateC1 := gTeamAliveMateC0.startNextTurnAndBegin
  let gTeamAliveMateBack := gTeamAliveMateC1.startNextTurnAndBegin
  let phasedInOnLivingMateTurn :=
    gTeamAliveMateB0.activePlayer == ⟨2⟩ && (gTeamAliveMateB0.object! tBear.id).status.phasedOut &&
    gTeamAliveMateB1.activePlayer == ⟨3⟩ && (gTeamAliveMateB1.object! tBear.id).status.phasedOut &&
    gTeamAliveMateC0.activePlayer == ⟨4⟩ && (gTeamAliveMateC0.object! tBear.id).status.phasedOut &&
    gTeamAliveMateC1.activePlayer == ⟨5⟩ && (gTeamAliveMateC1.object! tBear.id).status.phasedOut &&
    gTeamAliveMateBack.activePlayer == ⟨0⟩ && !(gTeamAliveMateBack.object! tBear.id).status.phasedOut
  -- When BOTH `⟨0⟩` and `⟨1⟩` leave on Team A's turn (`concede ⟨0⟩` concedes the team per CR 810.8a),
  -- `endingCurrentShared` keeps `tBear` phased out through Team B (`⟨2⟩, ⟨3⟩`) and Team C (`⟨4⟩, ⟨5⟩`)
  -- and phases it in when departed Team A's next turn would have begun (before Team B's second turn):
  let gBothGone := mustApply gTeamsPhOut ⟨0⟩ .concede
  let gAfterTurnB0 := gBothGone.startNextTurnAndBegin
  let gAfterTurnB1 := gAfterTurnB0.startNextTurnAndBegin
  let outAcrossTeamB :=
    (gAfterTurnB0.object! tBear.id).status.phasedOut && gAfterTurnB0.activePlayer == ⟨2⟩ &&
    (gAfterTurnB1.object! tBear.id).status.phasedOut && gAfterTurnB1.activePlayer == ⟨3⟩
  let gAfterTurnC0 := gAfterTurnB1.startNextTurnAndBegin
  let gAfterTurnC1 := gAfterTurnC0.startNextTurnAndBegin
  let outAcrossTeamC :=
    (gAfterTurnC0.object! tBear.id).status.phasedOut && gAfterTurnC0.activePlayer == ⟨4⟩ &&
    (gAfterTurnC1.object! tBear.id).status.phasedOut && gAfterTurnC1.activePlayer == ⟨5⟩
  let gAfterWrapPastA := gAfterTurnC1.startNextTurnAndBegin
  let inAfterSkipTeamA :=
    !(gAfterWrapPastA.object! tBear.id).status.phasedOut && gAfterWrapPastA.activePlayer == ⟨2⟩
  let twoHgPhaseInOk :=
    phasedInOnLivingMateTurn &&
    outAcrossTeamB &&
    outAcrossTeamC &&
    inAfterSkipTeamA
  mustHold "3b.twoHgPhaseIn" twoHgPhaseInOk &&
  mustHold "3.replay" (replayOk #[gTeamAliveMateBack]) &&
  mustHold "3.replay" (replayOk #[gAfterTurnB1]) &&
  mustHold "3.replay" (replayOk #[gAfterTurnC1]) &&
  mustHold "3.replay" (replayOk #[gAfterWrapPastA])

#guard
  -- 3c(i). Mid-pause `nextP` departure in `continueStartNextTurn`, `g.over` entry guards, & queued `.beginTurnAfterStartExpiry`:
  let gMid0 :=
    (g3.createEffect (.layered noTrampleScope (.ptModify 2 2) (.untilNextTurnOf p1)) (cause := some testCause)).concede p1
  let gMidNext := gMid0.runTurnStep (.continueStartNextTurn p1 #[] true #[])
  let gOver := g3.record (GameEvent.gameEnded g3.turnNumber (.won p0) (cause := some testCause))
  let turnsOverGuardsOk :=
    gOver.expireUntilNextTurnEffects p0 == gOver &&
    gOver.runTurnStep (.continueStartNextTurn p1 #[] true #[]) == gOver &&
    gOver.runTurnStep .untapStepAfterPhaseIn == gOver &&
    gOver.beginStep .upkeep == gOver &&
    gOver.runTurnStep .beginTurnAfterStartExpiry == gOver &&
    gOver.beginTurn == gOver
  let gBtContOnly :=
    (g3.createEffect (.protectionFromEverything p0) (cause := some testCause)).changes #[
      .pushTask (.driver (.turnStep .beginTurnAfterStartExpiry)),
      .pushTask (.work (.logMessage "pre-beginTurn-cont")) ]
  let gBtContResumed := gBtContOnly.runUntilIdleOrPrompt 0
  mustHold "3c.turnsGuardsAndContOnly"
    (gMidNext.activePlayer == p2 &&
     gMidNext.activeEffects.isEmpty &&
     turnsOverGuardsOk &&
     gBtContOnly.activeEffects.any (fun (_, e) => e == .protectionFromEverything p0) &&
     gBtContOnly.tasks.size == 2 &&
     !gBtContResumed.activeEffects.any (fun (_, e) => e == .protectionFromEverything p0) &&
     gBtContResumed.log.any (·.endsWith "pre-beginTurn-cont") &&
     gBtContResumed.step == .upkeep) &&
  mustHold "3.replay" (replayOk #[gMidNext, gOver, gBtContOnly, gBtContResumed])

#guard
  let leyADef : CardDef := { name := "P40i3 LeyA", types := #[.enchantment] }
  let leyBDef : CardDef := { name := "P40i3 LeyB", types := #[.enchantment] }
  -- 3c(ii). `Turns.beginTurn` deferred protection/life-lock expiry across control-end pause:
  let gBt0 :=
    addPermanent
      (addPermanent
        (addPermanent (addPermanent g3 srcDef p0 p1) bear p0 p0)
        leyADef p0 p0)
      leyBDef p0 p0
  let btCage := (gBt0.permanentsOf p1)[0]!
  let btBear := (gBt0.permanentsOf p0).find? (·.name == bear.name) |>.get!
  let btLeyA := (gBt0.permanentsOf p0).find? (·.name == leyADef.name) |>.get!.id
  let btLeyB := (gBt0.permanentsOf p0).find? (·.name == leyBDef.name) |>.get!.id
  let btRidA : ReplacementId := { kind := .entersWithExtraCounters, object := some btLeyA, counterKind := some .plusOnePlusOne }
  let btRidB : ReplacementId := { kind := .entersWithExtraCounters, object := some btLeyB, counterKind := some .plusOnePlusOne }
  let gBtSetup :=
    (((((gBt0.createEffect
      (.layered (.objects #[btCage.id]) (.control p0) (.untilNextTurnOf p0)) (cause := some testCause)).createEffect
      (.protectionFromEverything p0) (cause := some testCause)).concede p1).createEffect
      (.replacement {
        id := btRidA, source := some btLeyA, controller := some p0, affectedPlayer := p0,
        kind := .entersWithExtraCounters none .plusOnePlusOne 1 }) (cause := some testCause)).createEffect
      (.replacement {
        id := btRidB, source := some btLeyB, controller := some p0, affectedPlayer := p0,
        kind := .entersWithExtraCounters none .plusOnePlusOne 2 }) (cause := some testCause))
  let (gBtPrePaused, _) :=
    (gBtSetup.move btBear.id .exile none (cause := some testCause)).1.move
      (gBtSetup.move btBear.id .exile none (cause := some testCause)).2 .battlefield (some p0) (cause := some testCause)
  let gBtPaused := gBtPrePaused.beginTurn
  let gBtResumed := mustApply gBtPaused p0 (.chooseReplacement btRidA)
  mustHold "3c.beginTurnDeferredProtExpiry"
    ((match gBtPaused.pending with | .chooseReplacement .. => true | _ => false) &&
     gBtPaused.activeEffects.any (fun (_, e) => e == .protectionFromEverything p0) &&
     !gBtResumed.activeEffects.any (fun (_, e) => e == .protectionFromEverything p0) &&
     (gBtResumed.permanentsOf p0).all (·.id != btCage.id) &&
     gBtResumed.step == .upkeep) &&
  mustHold "3.replay" (replayOk #[gBtPaused, gBtResumed])

end Part8G7

end Phase40Item3EventAlignment

section Phase40Item4EventAlignment

namespace Part8G8

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def g3 := miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })

-- 4a. `fid == sid` `source*ForCost` detection, `.tapTwoUntappedArtifacts` mid-batch unpayability,
--     and mid-cost `findObject?` + `.proposalScope` synchronous reversal in `ActivationCosts` / `Casting`:
private def artDefA : CardDef := { name := "P40i4 ArtA", types := #[.artifact] }

-- `.tapTwoUntappedArtifacts` mid-batch failure closes batch cleanly and reverses proposal once:
private def gMarker0 := addPermanent g3 bear p2 p2

private def markerFromId := (gMarker0.permanentsOf p2)[0]!.id

private def _h18 := gMarker0.move markerFromId .exile none (cause := some testCause)
private def gMarkerEx := _h18.1

-- 4c. Zero-mana `.turnFaceUp`, `sacrificeForActivation` `needsDiscardCard`,
--     and CR 116.2b `caster` priority across post-turn-face-up `linkedExile` `.chooseReplacement` pause:
private def morphZero : CardDef :=
  { creature "P40i4 ZeroMorph" ManaCost.empty #[.human] 3 3 with keywords := #[.morph CostSpec.empty] }

private def gSacDisc0 := insertObject (addPermanent (addPermanent g3 morphZero p0 p0) bear p0 p0) hero p0 (.hand p0)

private def sdMorphId := (gSacDisc0.permanentsOf p0).find? (·.name == morphZero.name) |>.get!.id

private def gSacDiscDown := setFaceDown gSacDisc0 sdMorphId true

private def sdMorphObj := gSacDiscDown.object! sdMorphId

#guard
  let storyAb : ActivatedAbility := {
    cost := CostSpec.ofItems #[.tapSelf, .removeCounters (.exact 1) (some .story) .self]
    effect := Effect.gainLife 2
  }
  let storyRelicDef : CardDef := {
    name := "P40i4 StoryRelic"
    types := #[.artifact]
    activatedAbilities := #[storyAb]
  }
  let gFid0 := addPermanent (insertObject g3 bear p0 (.hand p0)) artDefA p0 p0
  let fidArt := (gFid0.permanentsOf p0)[0]!
  let fidHandId := (gFid0.player p0).hand.back!
  let fidHandObj := gFid0.object! fidHandId
  let gTappedSelf := gFid0.becomeTapped fidArt (cause := some (.costPayment .tap p0 (some fidArt.id)))
  let gCntSelf :=
    gTappedSelf.recordPutCounters fidArt.id .charge 1 (some p0)
      (cause := some (.costPayment .removeCounters p0 (some fidArt.id)))
  let gSacSelf :=
    gCntSelf.sacrificeToGraveyard (gCntSelf.object! fidArt.id) "sac"
      (cause := some (.costPayment .sacrifice p0 (some fidArt.id)))
  let gDiscSelf :=
    (gSacSelf.move fidHandObj.id (.graveyard p0) none (verb := some .discard) (actor := some p0)
      (cause := some (.costPayment .discard p0 (some fidHandObj.id)))).1
  let fidEqSidOk :=
    gDiscSelf.sourceTappedForCost fidArt.id (some fidArt.id) &&
    gDiscSelf.sourceCounterCostPaidFor fidArt.id (some fidArt.id) .removeCounters &&
    gDiscSelf.sourceSacrificedForCost fidArt.id (some fidArt.id) &&
    gDiscSelf.sourceDiscardedFromHandForCost fidHandObj.id (some fidHandObj.id)
  let gTap2Base := addPermanent gMarkerEx artDefA p0 p0
  let tap2Art := (gTap2Base.permanentsOf p0)[0]!
  let propTap2 : ProposedSpell := {
    caster := p0
    cost := ManaCost.empty
    spellId := tap2Art.id
    sourceId := some tap2Art.id
    original := tap2Art
    originalSnapshot := gTap2Base.snapshot tap2Art
    kind := .activatedAbility
  }
  let outerTap2 : WorkStep := .finishPostStep (.logExiledIfInExile markerFromId "outer-tap2")
  let gTap2Pre :=
    (gTap2Base.chainWork outerTap2).changes
      #[.pushProposalScope p0 .activatedAbility, .proposedSpell (some propTap2)]
  let (gTap2Abort, tap2PaidOk) :=
    gTap2Pre.payCostPickItemsChecked p0 (some tap2Art.id) (some tap2Art.id)
      .tapTwoUntappedArtifacts #[tap2Art.id, tap2Art.id]
  let tap2MidBatchAbortOk :=
    !tap2PaidOk &&
    gTap2Abort.currentBatch.isNone &&
    gTap2Abort.proposedSpell.isNone &&
    gTap2Abort.proposalCheckpoints.isEmpty &&
    !(gTap2Abort.object! tap2Art.id).status.tapped &&
    (gTap2Abort.log.filter (·.endsWith "outer-tap2")).size == 1
  -- Mid-cost counter removal exiling stolen source reverses cleanly via `requireLiveSource` without orphan `.endProposalAction`:
  let gStory0 := addPermanent gMarkerEx storyRelicDef p0 p1
  let storySrc := (gStory0.permanentsOf p1)[0]!
  let gStoryReady :=
    (((gStory0.recordPutCounters storySrc.id .story 1 (some p1) (cause := some testCause)).createEffect
      (.layered (.objects #[storySrc.id]) (.control p0) (.whileSourceHasCounter storySrc.id .story))
      (cause := some (.gameRule .staticAbility))).concede p1)
  let gStoryWithOuter :=
    gStoryReady.chainWork (.finishPostStep (.logExiledIfInExile markerFromId "outer-story"))
  let gStoryAfterAct := mustApply gStoryWithOuter p0 (.activate storySrc.id 0)
  let midCostStoryAbortOk :=
    gStoryAfterAct.proposedSpell.isNone &&
    gStoryAfterAct.proposalCheckpoints.isEmpty &&
    (gStoryAfterAct.findObject? storySrc.id).isNone &&
    (gStoryAfterAct.log.filter (·.endsWith "outer-story")).size == 1 &&
    !gStoryAfterAct.events.back?.any (fun e => e.change == .engine .endProposalAction)
  let item4aOk :=
    mustHold "4a.fidEqSid" fidEqSidOk &&
    mustHold "4a.tap2MidBatch" tap2MidBatchAbortOk &&
    mustHold "4a.midCostStory" midCostStoryAbortOk
  mustHold "4a.fidAndMidCost" item4aOk &&
  mustHold "4.replay" (replayOk #[gDiscSelf]) &&
  mustHold "4.replay" (replayOk #[gTap2Abort]) &&
  mustHold "4.replay" (replayOk #[gStoryAfterAct])

#guard
  -- 4b. `ManaAbilities`: synchronous unpayable second pick returns `.error`, and `abortDepartedManaAbilityCont`
  --     respects enclosing control owner & dead-player priority fallback:
  let comboManaAb : ActivatedAbility := {
    cost := CostSpec.ofItems #[.sacrifice (.exact 1) (.filter (.hasType .artifact)), .tapObjects (.exact 1) (.all #[.hasType .creature, .tapped false, .controlledBy .you])]
    effect := Effect.addMana #[.colorless]
  }
  let comboManaDef : CardDef := {
    name := "P40i4 ManaAltar"
    types := #[.enchantment]
    activatedAbilities := #[comboManaAb]
  }
  let gMana0 :=
    addPermanent (addPermanent (addPermanent gMarkerEx comboManaDef p0 p0) artDefA p0 p0) bear p1 p1
  let altarObj := (gMana0.permanentsOf p0).find? (·.name == comboManaDef.name) |>.get!
  let fodderArt := (gMana0.permanentsOf p0).find? (·.name == artDefA.name) |>.get!
  let stolenBear := (gMana0.permanentsOf p1)[0]!
  let gManaSteal :=
    gMana0.createEffect
      (.layered (.objects #[stolenBear.id]) (.control p0) (.whileSourceOnBattlefield fodderArt.id))
      (cause := some (.gameRule .staticAbility))
  let syncManaErrOk :=
    match gManaSteal.activateManaAbility p0 altarObj.id 0 #[.colorless] #[fodderArt.id, stolenBear.id] with
    | .error _ => true
    | .ok _ => false
  -- Enclosing `.driver (.receivePriority p2)` prevents premature priority grant before outer work runs,
  -- and dead-player fallback grants priority to living `priorityInstead` (`p1`) instead of departed `p0`:
  let gSeqAbort0 := (gMana0.concede p0).change (.priority p2)
  let gSeqAborted :=
    (gSeqAbort0.changes #[
      .pushTask (.driver (.receivePriority p2)),
      .pushTask (.work (.finishPostStep (.logExiledIfInExile markerFromId "after-mana-abort-seq"))),
      .pushTask (.work (.gainLife p2 1 (some testCause))),
      .pushTask (.work (.finishActivateManaAbilityPostSac p0 altarObj.id altarObj.printed.name
        (gMana0.snapshot altarObj) #[.colorless] false (some 0) .none 0 false .none)) ]).runUntilIdleOrPrompt 0
  let hasFollowingSeqOk :=
    gSeqAborted.priority == p2 &&
    (gSeqAborted.player p2).life == (gSeqAbort0.player p2).life + 1 &&
    (gSeqAborted.log.filter (·.endsWith "after-mana-abort-seq")).size == 1
  let gDeadFallback :=
    (((g3.concede p0).change (.priority p0)).finishActivateManaAbilityPostSac
      p0 ⟨9999⟩ "GoneSrc" (gMana0.snapshot altarObj)
      #[.colorless] false none .none 0 false .none).runUntilIdleOrPrompt 0
  let deadPlayerFallbackOk :=
    gDeadFallback.priority == p1 &&
    gDeadFallback.stillInGame p1
  let item4bOk := syncManaErrOk && hasFollowingSeqOk && deadPlayerFallbackOk
  let gMfZero0 := (addPermanent g3 morphZero p1 p1).change (.priority p1)
  let mfZeroId := (gMfZero0.permanentsOf p1)[0]!.id
  let gMfZeroDown := setFaceDown gMfZero0 mfZeroId true
  let gMfZeroActIdx :=
    ((gMfZeroDown.activatedAbilitiesOf (gMfZeroDown.object! mfZeroId)).findIdx?
      (fun ab => ab.effect.body == .permanent (.turnFaceUp .this))).getD 0
  let gMfZeroUp := mustApply gMfZeroDown p1 (.activate mfZeroId gMfZeroActIdx)
  let zeroMorphPrioOk :=
    !(gMfZeroUp.object! mfZeroId).status.faceDown &&
    gMfZeroUp.priority == p1 &&
    gMfZeroUp.proposalCheckpoints.isEmpty
  mustHold "4b.manaAbortAndSyncErr" item4bOk &&
  mustHold "4.replay" (replayOk #[gManaSteal]) &&
  mustHold "4.replay" (replayOk #[gSeqAborted]) &&
  mustHold "4.replay" (replayOk #[gDeadFallback]) &&
  mustHold "4c.turnFaceUpAndSacDiscard" zeroMorphPrioOk &&
  mustHold "4.replay" (replayOk #[gMfZeroUp])

#guard
  let leyADef4 : CardDef := { name := "P40i4 LeyA", types := #[.enchantment] }
  let leyBDef4 : CardDef := { name := "P40i4 LeyB", types := #[.enchantment] }
  let gMfPause0 :=
    addPermanent (addPermanent (addPermanent (addPermanent g3 morphZero p1 p1) bear p1 p1) leyADef4 p1 p1) leyBDef4 p1 p1
  let mfPId := (gMfPause0.permanentsOf p1).find? (·.name == morphZero.name) |>.get!.id
  let mfPBear := (gMfPause0.permanentsOf p1).find? (·.name == bear.name) |>.get!
  let mfLeyA := (gMfPause0.permanentsOf p1).find? (·.name == leyADef4.name) |>.get!.id
  let mfLeyB := (gMfPause0.permanentsOf p1).find? (·.name == leyBDef4.name) |>.get!.id
  let mfRidA : ReplacementId := { kind := .entersWithExtraCounters, object := some mfLeyA, counterKind := some .plusOnePlusOne }
  let mfRidB : ReplacementId := { kind := .entersWithExtraCounters, object := some mfLeyB, counterKind := some .plusOnePlusOne }
  let (gMfExiled, exiledBearId) := gMfPause0.move mfPBear.id .exile none (cause := some testCause)
  let gMfPauseReady :=
    ((((setFaceDown gMfExiled mfPId true).createEffect
      (.replacement {
        id := mfRidA, source := some mfLeyA, controller := some p1, affectedPlayer := p1,
        kind := .entersWithExtraCounters none .plusOnePlusOne 1 }) (cause := some testCause)).createEffect
      (.replacement {
        id := mfRidB, source := some mfLeyB, controller := some p1, affectedPlayer := p1,
        kind := .entersWithExtraCounters none .plusOnePlusOne 2 }) (cause := some testCause)).changes
      #[.priority p1, .queueLinkedExile #[exiledBearId]])
  let gMfTurnPaused := gMfPauseReady.completeTurnFaceUp p1 mfPId
  let gMfTurnResumed := mustApply gMfTurnPaused p1 (.chooseReplacement mfRidA)
  let morphReconcileCasterPrioOk :=
    (match gMfTurnPaused.pending with | .chooseReplacement chooser _ => chooser == p1 | _ => false) &&
    !(gMfTurnResumed.object! mfPId).status.faceDown &&
    gMfTurnResumed.activePlayer == p0 &&
    gMfTurnResumed.priority == p1
  let sdFodderId := (gSacDisc0.permanentsOf p0).find? (·.name == bear.name) |>.get!.id
  let sdHandCardId := (gSacDisc0.player p0).hand.back!
  let propSacDisc : ProposedSpell := {
    caster := p0
    cost := ManaCost.empty
    spellId := sdMorphId
    sourceId := some sdMorphId
    original := sdMorphObj
    originalSnapshot := gSacDiscDown.snapshot sdMorphObj
    kind := .turnFaceUp
    needsSacrificeOther := true
    needsDiscardCard := true
  }
  let gSacDiscPrompt :=
    gSacDiscDown.changes #[.pushProposalScope p0 .turnFaceUp, .proposedSpell (some propSacDisc), .pending (.resolutionChoice p0 (.payProposalCost sdMorphId .sacrificeArtifactOrCreature))]
  let gAfterSac := mustApply gSacDiscPrompt p0 (.sacrifice sdFodderId)
  let gAfterDisc := mustApply gAfterSac p0 (.discard sdHandCardId)
  let sacThenDiscardMorphOk :=
    gAfterSac.pending == .resolutionChoice p0 (.payProposalCost sdMorphId .discardCard) &&
    (gAfterSac.object! sdMorphId).status.faceDown &&
    gAfterDisc.pending == .none &&
    !(gAfterDisc.object! sdMorphId).status.faceDown &&
    gAfterDisc.proposalCheckpoints.isEmpty
  mustHold "4c.turnFaceUpAndSacDiscard" morphReconcileCasterPrioOk &&
  mustHold "4.replay" (replayOk #[gMfTurnPaused]) &&
  mustHold "4.replay" (replayOk #[gMfTurnResumed]) &&
  mustHold "4c.turnFaceUpAndSacDiscard" sacThenDiscardMorphOk &&
  mustHold "4.replay" (replayOk #[gAfterSac]) &&
  mustHold "4.replay" (replayOk #[gAfterDisc])

#guard
  let propTurnCp : ProposedSpell := {
    caster := p0
    cost := ManaCost.empty
    spellId := sdMorphId
    sourceId := some sdMorphId
    original := sdMorphObj
    originalSnapshot := gSacDiscDown.snapshot sdMorphObj
    kind := .turnFaceUp
  }
  let gTurnCp0 := gSacDiscDown.changes #[.pushProposalScope p0 .turnFaceUp, .proposedSpell (some propTurnCp)]
  let gTurnCpDone : Game :=
    match gTurnCp0.continueCostPicks propTurnCp #[] false with
    | .ok g' => g'
    | .error e => panic! e
  let gTurnFinDone : Game :=
    match gTurnCp0.finishProposedSpellCosts .finalize true with
    | .ok g' => g'
    | .error e => panic! e
  let turnCpAndFinOk :=
    !(gTurnCpDone.object! sdMorphId).status.faceDown &&
    gTurnCpDone.proposalCheckpoints.isEmpty &&
    !(gTurnFinDone.object! sdMorphId).status.faceDown &&
    gTurnFinDone.proposalCheckpoints.isEmpty
  mustHold "4c.turnFaceUpAndSacDiscard" turnCpAndFinOk &&
  mustHold "4.replay" (replayOk #[gTurnCpDone]) &&
  mustHold "4.replay" (replayOk #[gTurnFinDone])

#guard
  -- 4d. Combined `loyaltyX` + `removePlusOneX` in `CastSpell.announceX` and `Agent.choose` / `Agent.maxAffordableX` `exclude`:
  let pwXAb : ActivatedAbility := {
    cost := CostSpec.ofItems #[.loyalty .minusX, .removeCounters .anyNumber (some .plusOnePlusOne) .self]
    effect := Effect.gainLife 1
  }
  let pwXDef : CardDef := {
    name := "P40i4 HybridPW"
    types := #[.planeswalker, .creature]
    subtypes := #[.construct]
    power := some (.fixed 2)
    toughness := some (.fixed 2)
    loyalty := some 5
    activatedAbilities := #[pwXAb]
  }
  let gPw0 := addPermanent g3 pwXDef p0 p0
  let pwObj := (gPw0.permanentsOf p0)[0]!
  let gPwCounters :=
    (gPw0.recordPutCounters pwObj.id .loyalty 5 (some p0) (cause := some testCause)).recordPutCounters
      pwObj.id .plusOnePlusOne 2 (some p0) (cause := some testCause)
  let gPwChooseX := mustApply gPwCounters p0 (.activate pwObj.id 0)
  -- `loyaltyCounters >= 5`, `plusOnePlusOne == 2`: `announceX` rejects `x = 3` (`plusOnePlusOne < 3`),
  -- and `Agent.choose` clamps `min (loyalty - 1) 2 == 2`:
  let announceRejectsOverPlusOne :=
    match gPwChooseX.announceX p0 3 with
    | .error _ => true
    | .ok _ => false
  let agentClampsCombinedX :=
    match Agent.choose gPwChooseX p0 with
    | some (.chooseX 2) => true
    | _ => false
  -- `Agent.maxAffordableX` `exclude` excludes a `{T}` mana dork when tapping that dork for its own `{X}, {T}` ability:
  let tapXAb : ActivatedAbility := {
    cost := CostSpec.ofItems #[.mana { symbols := #[.x] }, .tapSelf]
    effect := Effect.plusOneX
  }
  let manaAb : ActivatedAbility := {
    cost := CostSpec.ofItems #[.tapSelf]
    effect := Effect.addMana #[.colored .green]
  }
  let dorkXDef : CardDef := {
    creature "P40i4 DorkX" ManaCost.empty #[.elf, .druid] 1 1 with
    keywords := #[Keyword.haste]
    activatedAbilities := #[manaAb, tapXAb]
  }
  let gDorkOnly := addPermanent g3 dorkXDef p0 p0
  let dorkObj := (gDorkOnly.permanentsOf p0)[0]!
  let gDorkChooseXTap := mustApply gDorkOnly p0 (.activate dorkObj.id 1)
  let gDorkChooseXNoTap :=
    gDorkChooseXTap.change (.proposedSpell (gDorkChooseXTap.proposedSpell.map (fun pr => { pr with tapSource := false })))
  let maxExclZero :=
    (match Agent.choose gDorkChooseXTap p0 with | some (.chooseX 0) => true | _ => false) &&
    (match Agent.choose gDorkChooseXNoTap p0 with | some (.chooseX 1) => true | _ => false)
  let dorkNoZeroPlusOneAct :=
    match Agent.choose gDorkOnly p0 with
    | some (.activate oid 1) => oid != dorkObj.id
    | _ => true
  let item4dOk :=
    announceRejectsOverPlusOne &&
    agentClampsCombinedX &&
    maxExclZero &&
    dorkNoZeroPlusOneAct
  mustHold "4d.combinedXAndExclude" item4dOk &&
  mustHold "4.replay" (replayOk #[gPwChooseX]) &&
  mustHold "4.replay" (replayOk #[gDorkOnly])

end Part8G8

end Phase40Item4EventAlignment

end Mtg.Engine.EventTests.Shard2

-- Merged from Part9.lean
namespace Mtg.Engine.EventTests.Shard3
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

section Phase41Item1EventAlignment

namespace Part9G1

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def p3 : PlayerId := ⟨3⟩

private def g4 :=
  (miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })).change
    (.addPlayer { id := p3, name := "Jace" })

private def legBearDef : CardDef := { bear with supertypes := #[.legendary] }

private def p2LandDef : CardDef := { name := "P41i1 Forest", types := #[.land] }

private def legAuraDef : CardDef := {
  name := "P41i1 LegendAura"
  types := #[.enchantment]
  subtypes := #[.aura]
  staticAbilities := #[.enchantedCreatureGetsHasAndTypes 1 1 {} #[.hero]]
}

-- 1b. Pass-1-before-Pass-2 SBA batch draining (`tokensOutsideBf` & `.closeBatch origBid` before Pass 2 batch),
--     `savedIn` preservation, `wasPaused` / `.leavePlayersWhoLost`, `g.over`, and mid-flush second-group pause:
private def tokDef : CardDef := { bear with name := "P41i1 GyToken", isToken := true }

#guard
  -- 1a. Legend-affecting attachment departure (`ceasedToExist` & CR 800.4a `moved`) and
  --     expired `.copy` / `.text` / `.types` / `.abilities` on prompt attachments invalidate
  --     `Leaving.preBatchLegendSnapshotValid`, while non-legendary subtype/Construct Auras and
  --     Layer 7 attachment effects remain allowlisted:
  let gAuraCease0 :=
    addPermanent (addPermanent (addPermanent g4 bear p0 p0) legBearDef p0 p0) legAuraDef p2 p2
  let acB1 := (gAuraCease0.permanentsOf p0).find? (fun o => o.printed.supertypes.isEmpty) |>.get!
  let acB2 := (gAuraCease0.permanentsOf p0).find? (fun o => !o.printed.supertypes.isEmpty) |>.get!
  let acAura := (gAuraCease0.permanentsOf p2)[0]!
  let gAuraCeasePaused :=
    (gAuraCease0.record
      (GameEvent.attached gAuraCease0.turnNumber (gAuraCease0.snapshot acAura) acB1.id (cause := testCause))).checkSBA
  let gAuraCeaseAfter := mustApply gAuraCeasePaused p2 .concede
  let auraCeaseInvalidatedOk :=
    gAuraCeasePaused.pending == .chooseLegend p0 bear.name #[acB1.id, acB2.id] &&
    gAuraCeaseAfter.pending == .none &&
    gAuraCeaseAfter.currentBatch.isNone &&
    (gAuraCeaseAfter.permanentsOf p0).size == 2
  -- Legend-granting Aura leaving via CR 800.4a `.moved` to `.exile`:
  let gAuraMove0 :=
    addPermanent (addPermanent (addPermanent g4 bear p0 p0) legBearDef p0 p0) legAuraDef p0 p2
  let amB1 := (gAuraMove0.permanentsOf p0).find? (fun o => o.printed.supertypes.isEmpty) |>.get!
  let amB2 := (gAuraMove0.permanentsOf p0).find? (fun o => !o.printed.supertypes.isEmpty) |>.get!
  let amAura := (gAuraMove0.permanentsOf p2)[0]!
  let gAuraMovePaused :=
    (gAuraMove0.record
      (GameEvent.attached gAuraMove0.turnNumber (gAuraMove0.snapshot amAura) amB1.id (cause := testCause))).checkSBA
  let gAuraMoveAfter := mustApply gAuraMovePaused p2 .concede
  let auraMoveInvalidatedOk :=
    gAuraMovePaused.pending == .chooseLegend p0 bear.name #[amB1.id, amB2.id] &&
    (gAuraMoveAfter.followMovedToZone? amAura.id (· == .exile)).isSome &&
    gAuraMoveAfter.pending == .none &&
    gAuraMoveAfter.currentBatch.isNone &&
    (gAuraMoveAfter.permanentsOf p0).size == 2
  mustHold "1a.legendAttSnapshot" auraCeaseInvalidatedOk &&
  mustHold "1.replay" (replayOk #[gAuraCeaseAfter]) &&
  mustHold "1a.legendAttSnapshot" auraMoveInvalidatedOk &&
  mustHold "1.replay" (replayOk #[gAuraMoveAfter])

private def fragileLordDef : CardDef := creature "P41i1 FragileLord" ManaCost.empty #[.wizard] 1 0

#guard
  let auraBaseDef : CardDef := {
    name := "P41i1 PlainAura"
    types := #[.enchantment]
    subtypes := #[.aura]
  }
  let mkAttSnapGame (attEff : ObjectId → ObjectId → ContinuousEffect) : Game × ObjectId × ObjectId :=
    let g0 :=
      addPermanent
        (addPermanent
          (addPermanent
            (addPermanent (addPermanent g4 bear p0 p0) bear p0 p0)
            fragileLordDef p0 p0)
          auraBaseDef p0 p0)
        p2LandDef p2 p2
    let bs := (g0.permanentsOf p0).filter (·.name == bear.name)
    let b1 := bs[0]!
    let b2 := bs[1]!
    let lord := (g0.permanentsOf p0).find? (·.name == fragileLordDef.name) |>.get!
    let att := (g0.permanentsOf p0).find? (·.name == auraBaseDef.name) |>.get!
    let src := (g0.permanentsOf p2)[0]!
    let gReady :=
      (((g0.record (GameEvent.attached g0.turnNumber (g0.snapshot att) b1.id (cause := testCause))).createEffect
        (attEff att.id src.id) (cause := some testCause)).createEffect
        (.layered (.objects #[b1.id, b2.id]) (.types .add #[] #[] #[.legendary]) (.whileSourceOnBattlefield lord.id))
        (cause := some testCause)).checkSBA
    (gReady, b1.id, b2.id)
  let (gAttCopy0, acp1, acp2) :=
    mkAttSnapGame (fun attId srcId =>
      .layered (.objects #[attId]) (.copy legAuraDef) (.whileSourceOnBattlefield srcId))
  let gAttCopyAfter := mustApply gAttCopy0 p2 .concede
  let (gAttText0, atx1, atx2) :=
    mkAttSnapGame (fun attId srcId =>
      .layered (.objects #[attId]) (.text (.replaceCreatureType .bear .goblin)) (.whileSourceOnBattlefield srcId))
  let gAttTextAfter := mustApply gAttText0 p2 .concede
  let (gAttTypes0, aty1, aty2) :=
    mkAttSnapGame (fun attId srcId =>
      .layered (.objects #[attId]) (.types .add #[.artifact] #[] #[]) (.whileSourceOnBattlefield srcId))
  let gAttTypesAfter := mustApply gAttTypes0 p2 .concede
  let (gAttAbil0, aab1, aab2) :=
    mkAttSnapGame (fun attId srcId =>
      .layered (.objects #[attId])
        (.abilities { staticAbilities := #[.enchantedCreatureGetsHasAndTypes 1 1 {} #[.hero]] } .none)
        (.whileSourceOnBattlefield srcId))
  let gAttAbilAfter := mustApply gAttAbil0 p2 .concede
  mustHold "1a.legendAttSnapshotLayers1to6"
    (gAttCopy0.pending == .chooseLegend p0 bear.name #[acp1, acp2] &&
     gAttCopyAfter.pending == .none &&
     gAttText0.pending == .chooseLegend p0 bear.name #[atx1, atx2] &&
     gAttTextAfter.pending == .none &&
     gAttTypes0.pending == .chooseLegend p0 bear.name #[aty1, aty2] &&
     gAttTypesAfter.pending == .none &&
     gAttAbil0.pending == .chooseLegend p0 bear.name #[aab1, aab2] &&
     gAttAbilAfter.pending == .none) &&
  mustHold "1.replay" (replayOk #[gAttCopyAfter, gAttTextAfter, gAttTypesAfter, gAttAbilAfter])

#guard
  let auraBaseDef : CardDef := {
    name := "P41i1 PlainAura"
    types := #[.enchantment]
    subtypes := #[.aura]
  }
  let nonLegSubAuraDef : CardDef := {
    name := "P41i1 SpiritAura"
    types := #[.enchantment]
    subtypes := #[.aura]
    staticAbilities := #[.enchantedIsOnlySubtypeCantAttackOrBlock .spirit]
  }
  let constructAuraDef : CardDef := {
    name := "P41i1 ConstructAura"
    types := #[.enchantment]
    subtypes := #[.aura]
    staticAbilities := #[.enchantedIsConstruct55]
  }
  let gAttL7WithCol :=
    let g0 :=
      addPermanent
        (addPermanent
          (addPermanent
            (addPermanent (addPermanent g4 bear p0 p0) bear p0 p0)
            fragileLordDef p0 p0)
          auraBaseDef p0 p0)
        p2LandDef p2 p2
    let bs := (g0.permanentsOf p0).filter (·.name == bear.name)
    let b1 := bs[0]!; let b2 := bs[1]!
    let lord := (g0.permanentsOf p0).find? (·.name == fragileLordDef.name) |>.get!
    let att0 := (g0.permanentsOf p0).find? (·.name == auraBaseDef.name) |>.get!
    let src0 := (g0.permanentsOf p2)[0]!
    ((((g0.record (GameEvent.attached g0.turnNumber (g0.snapshot att0) b1.id (cause := testCause))).createEffect
      (.layered (.objects #[att0.id]) (.ptModify 2 2) (.whileSourceOnBattlefield src0.id))
      (cause := some testCause)).createEffect
      (.layered (.objects #[att0.id]) (.colors .add { red := true }) (.whileSourceOnBattlefield src0.id))
      (cause := some testCause)).createEffect
      (.layered (.objects #[b1.id, b2.id]) (.types .add #[] #[] #[.legendary]) (.whileSourceOnBattlefield lord.id))
      (cause := some testCause)).checkSBA
  let l7Ids := match gAttL7WithCol.pending with | .chooseLegend _ _ ids => ids | _ => #[]
  let gAttL7After := mustApply gAttL7WithCol p2 .concede
  let mkP2AuraSnap (aDef : CardDef) : Game × Array ObjectId :=
    let g0 :=
      addPermanent
        (addPermanent
          (addPermanent (addPermanent g4 bear p0 p0) bear p0 p0)
          fragileLordDef p0 p0)
        aDef p2 p2
    let bs := (g0.permanentsOf p0).filter (·.name == bear.name)
    let b1 := bs[0]!; let b2 := bs[1]!
    let lord := (g0.permanentsOf p0).find? (·.name == fragileLordDef.name) |>.get!
    let p2Aura := (g0.permanentsOf p2)[0]!
    let gPaused :=
      ((g0.record (GameEvent.attached g0.turnNumber (g0.snapshot p2Aura) b1.id (cause := testCause))).createEffect
        (.layered (.objects #[b1.id, b2.id]) (.types .add #[] #[] #[.legendary]) (.whileSourceOnBattlefield lord.id))
        (cause := some testCause)).checkSBA
    (gPaused, #[b1.id, b2.id])
  let (gSubAura0, subIds) := mkP2AuraSnap nonLegSubAuraDef
  let gSubAuraAfter := mustApply gSubAura0 p2 .concede
  let (gConAura0, conIds) := mkP2AuraSnap constructAuraDef
  let gConAuraAfter := mustApply gConAura0 p2 .concede
  mustHold "1a.legendAttSnapshotAllowlist"
    (l7Ids.size == 2 &&
     gAttL7After.pending == .chooseLegend p0 bear.name l7Ids &&
     gSubAura0.pending == .chooseLegend p0 bear.name subIds &&
     gSubAuraAfter.pending == .chooseLegend p0 bear.name subIds &&
     gConAura0.pending == .chooseLegend p0 bear.name conIds &&
     gConAuraAfter.pending == .chooseLegend p0 bear.name conIds) &&
  mustHold "1.replay" (replayOk #[gAttL7After, gSubAuraAfter, gConAuraAfter])

#guard
  let zeroToughDef : CardDef := creature "P41i1 ZeroTough" ManaCost.empty #[.human] 1 0
  let gDrain0 :=
    insertObject
      (addPermanent
        (addPermanent
          (addPermanent
            (addPermanent g4 bear p0 p0)
            legBearDef p0 p0)
          zeroToughDef p0 p0)
        p2LandDef p2 p2)
      tokDef p0 (.graveyard p0)
  let drB1 := (gDrain0.permanentsOf p0).find? (fun o => o.name == bear.name && o.printed.supertypes.isEmpty) |>.get!
  let drB2 := (gDrain0.permanentsOf p0).find? (fun o => o.name == bear.name && !o.printed.supertypes.isEmpty) |>.get!
  let drZero := (gDrain0.permanentsOf p0).find? (·.name == zeroToughDef.name) |>.get!
  let drP2Src := (gDrain0.permanentsOf p2)[0]!
  let drTokId := (gDrain0.player p0).graveyard.back!
  let gDrain1 :=
    addPermanent gDrain0 legAuraDef p2 p2
  let drAura := (gDrain1.permanentsOf p2).find? (·.name == legAuraDef.name) |>.get!
  let gDrainPaused :=
    (((gDrain1.record (GameEvent.attached gDrain1.turnNumber (gDrain1.snapshot drAura) drB1.id (cause := testCause))).createEffect
      (.layered (.objects #[drZero.id]) (.ptModify 0 1) (.whileSourceOnBattlefield drP2Src.id))
      (cause := some testCause))).checkSBA
  let origBid := gDrainPaused.currentBatch.get!.1
  -- Token is still in graveyard while Pass 1 paused at `legendGroups`:
  let tokStillInGyAtPause := (gDrainPaused.findObject? drTokId).any (·.zone == .graveyard p0)
  let preConcedeEvIdx := gDrainPaused.events.size
  let gDrainAfterConcede := mustApply gDrainPaused p2 .concede
  let drainSlice := gDrainAfterConcede.events.extract preConcedeEvIdx gDrainAfterConcede.events.size
  let tokCeaseIdx? := drainSlice.findIdx? fun ev =>
    match ev with
    | .rules _ (.zone (.ceasedToExist eo)) _ b => eo.id == some drTokId && b == some origBid
    | _ => false
  let closeOrigIdx? :=
    tokCeaseIdx?.bind fun ti =>
      (drainSlice.extract ti drainSlice.size).findIdx? (fun ev =>
        match ev with
        | .engine _ .clearPausedBatch _ => true
        | _ => false) |>.map (· + ti)
  let zeroDeathIdxAndBatch? := Id.run do
    for idx in [0:drainSlice.size] do
      if let .rules _ (.zone (.moved before _ .battlefield (.graveyard _) ..)) _ (some b) := drainSlice[idx]! then
        if before.id == some drZero.id then return some (idx, b)
    return none
  let pass1BeforePass2Ok :=
    tokStillInGyAtPause &&
    (match tokCeaseIdx?, closeOrigIdx?, zeroDeathIdxAndBatch? with
     | some ti, some ci, some (zi, pass2Bid) => ti < ci && ci < zi && pass2Bid != origBid
     | _, _, _ => false) &&
    gDrainAfterConcede.currentBatch.isNone &&
    gDrainAfterConcede.pending == .none
  -- Direct `checkSBACounted` AND `checkSBACountedWithLeaves` with `savedIn := some savedPending` + `p1` at 0 life:
  let savedPending : Pending := .resolutionChoice p0 (.chooseBool "may pay" (some (CostSpec.ofGeneric 1)))
  let (gDirInv0, _) := gDrainPaused.move drB2.id .exile none (cause := some testCause) (suppressInteractive := true)
  let (gDirCounted, dirDid) := gDirInv0.checkSBACounted
  let gSavedInv0 := gDirInv0.setLifeTotal p1 0
  let (gSavedLeaves, savedDid, depOut) :=
    gSavedInv0.checkSBACountedWithLeaves (savedIn := some savedPending)
  let savedAndLeavesOk :=
    dirDid &&
    (gDirCounted.findObject? drTokId).isNone &&
    gDirCounted.currentBatch.isNone &&
    savedDid &&
    depOut == #[p1] &&
    (gSavedLeaves.player p1).leftTheGame &&
    (gSavedLeaves.findObject? drTokId).isNone &&
    gSavedLeaves.pending == savedPending &&
    gSavedLeaves.tasks.isEmpty
  mustHold "1b.sbaBatchDrain" pass1BeforePass2Ok &&
  mustHold "1.replay" (replayOk #[gDrainAfterConcede]) &&
  mustHold "1b.sbaBatchDrain" savedAndLeavesOk &&
  mustHold "1.replay" (replayOk #[gDirCounted]) &&
  mustHold "1.replay" (replayOk #[gSavedLeaves])

#guard
  let legHeroDef : CardDef := { hero with supertypes := #[.legendary] }
  -- `g.over` during flush in a 2-player game returns `(g, true)` without opening a post-game Pass 2 batch:
  let g2p0 :=
    insertObject
      (addPermanent (addPermanent miniAfterDraw legBearDef p0 p0) legBearDef p0 p0)
      tokDef p0 (.graveyard p0)
  let g2pPaused := g2p0.checkSBA
  let g2pOrigBid := g2pPaused.currentBatch.get!.1
  let g2pIds := match g2pPaused.pending with | .chooseLegend _ _ ids => ids | _ => #[]
  let (g2pExiled, _) := g2pPaused.move g2pIds[0]! .exile none (cause := some testCause) (suppressInteractive := true)
  let g2pOppLost :=
    (g2pExiled.record (GameEvent.playerLost g2pExiled.turnNumber p1 .conceded (cause := some testCause))).record
      (GameEvent.playerLeftGame g2pExiled.turnNumber p1 (cause := some testCause))
  let preOverEvIdx := g2pOppLost.events.size
  let (g2pFlushedOver, overDid) := g2pOppLost.checkSBACounted
  let noPostOverOpenBatch :=
    !(g2pFlushedOver.events.extract preOverEvIdx g2pFlushedOver.events.size).any fun ev =>
      (ev.batch.isSome && ev.batch != some g2pOrigBid) ||
        match ev with | .engine _ (.pauseBatch ..) _ => true | _ => false
  -- Mid-flush pause on a second legend group (`restGroups`) stays in `origBid` without opening a new batch:
  let gTwoGrp0 :=
    addPermanent
      (addPermanent
        (addPermanent (addPermanent g4 legBearDef p0 p0) legBearDef p0 p0)
        legHeroDef p0 p0)
      legHeroDef p0 p0
  let gTwoGrpPaused := gTwoGrp0.checkSBA
  let twoGrpOrigBid := gTwoGrpPaused.currentBatch.get!.1
  let (firstGrpName, firstGrpIds) :=
    match gTwoGrpPaused.pending with | .chooseLegend _ nm ids => (nm, ids) | _ => ("", #[])
  let secondGrpName := if firstGrpName == bear.name then hero.name else bear.name
  let (gTwoGrpInv, _) := gTwoGrpPaused.move firstGrpIds[0]! .exile none (cause := some testCause) (suppressInteractive := true)
  let (gTwoGrpMid, midDid) := gTwoGrpInv.checkSBACounted
  let midFlushPauseOk :=
    midDid &&
    gTwoGrpMid.currentBatch.map Prod.fst == some twoGrpOrigBid &&
    (match gTwoGrpMid.pending with | .chooseLegend q nm ids => q == p0 && nm == secondGrpName && ids.size == 2 | _ => false) &&
    g2pFlushedOver.over && overDid && noPostOverOpenBatch
  mustHold "1b.sbaBatchDrain" midFlushPauseOk &&
  mustHold "1.replay" (replayOk #[g2pFlushedOver]) &&
  mustHold "1.replay" (replayOk #[gTwoGrpMid])

private def gManaSeqBase := (addPermanent g4 p2LandDef p0 p0).change (.priority p2)

private def seqLand := (gManaSeqBase.permanentsOf p0)[0]!

private def manaPostSac : WorkStep :=
  .finishActivateManaAbilityPostSac p0 seqLand.id seqLand.printed.name
    (gManaSeqBase.snapshot seqLand) #[.colorless] false (some 0) .none 0 false .none

#guard
  -- 1c(i)-(iii). Enclosing control-owner preservation across LIFO `Game.tasks` and `WorkStep.restorePending`:
  let gSeqWithPending0 :=
    gManaSeqBase.changes #[
      .pushContinuationFrame {},
      .pushTask (.driver (.receivePriority p2)),
      .pushTask (.work (.gainLife p1 2 (some testCause))),
      .pushTask (.work (.gainLife p0 4 (some testCause))),
      .pushTask (.work manaPostSac) ]
  let gSeqWithPendingDone := gSeqWithPending0.runUntilIdleOrPrompt 0
  let gRpNoPrompt0 :=
    gManaSeqBase.changes #[
      .pushContinuationFrame {},
      .pushTask (.driver (.receivePriority p2)),
      .pushTask (.work (.gainLife p0 5 (some testCause))),
      .pushTask (.work manaPostSac),
      .pushTask (.work (.restorePending .none)) ]
  let gRpNoPromptDone := gRpNoPrompt0.runUntilIdleOrPrompt 0
  let splitBid : BatchId := ⟨gManaSeqBase.nextBatchId⟩
  let gRpSplit0 :=
    gManaSeqBase.changes #[
      .pauseBatch splitBid (some testCause) none (some {
        objects := gManaSeqBase.objects, players := gManaSeqBase.players,
        effects := gManaSeqBase.activeEffects, pending := .chooseLegend p0 bear.name #[], stack := gManaSeqBase.stack }),
      .pushContinuationFrame {},
      .pushTask (.driver (.receivePriority p2)),
      .pushTask (.work (.gainLife p0 6 (some testCause))),
      .pushTask (.work manaPostSac),
      .pushTask (.work (.closeBatch splitBid gManaSeqBase.events.size)),
      .pushTask (.work (.restorePending .none)) ]
  let gRpSplitDone := gRpSplit0.runUntilIdleOrPrompt 0
  let baseP0Life := (gManaSeqBase.player p0).life
  mustHold "1c.hasFollowingSeqBasic"
    (gSeqWithPendingDone.priority == p2 &&
     (gSeqWithPendingDone.player p0).life == baseP0Life + 4 &&
     (gSeqWithPendingDone.player p1).life == (gManaSeqBase.player p1).life + 2 &&
     gRpNoPromptDone.priority == p2 &&
     (gRpNoPromptDone.player p0).life == baseP0Life + 5 &&
     gRpSplitDone.priority == p2 &&
     gRpSplitDone.currentBatch.isNone &&
     (gRpSplitDone.player p0).life == baseP0Life + 6) &&
  mustHold "1.replay" (replayOk #[gSeqWithPendingDone, gRpNoPromptDone, gRpSplitDone])

#guard
  -- 1c(iv)-(v). `.restorePending` proposal reversal unwinding `.proposalScope` & `.resolveRandom` checkpoint:
  let (gRpTail0, rpAb) := gManaSeqBase.putStackAbility seqLand p0 (abilityEffect := some (Effect.gainLife 1))
  let rpProp : ProposedSpell := {
    caster := p0, cost := ManaCost.ofGeneric 1, spellId := rpAb.id, original := rpAb
    originalSnapshot := gRpTail0.snapshot rpAb, kind := .activatedAbility, sourceId := some seqLand.id
  }
  let gRpTailReady :=
    gRpTail0.changes #[
      .pushContinuationFrame {},
      .pushTask (.driver (.receivePriority p2)),
      .pushTask (.work (.gainLife p0 7 (some testCause))),
      .pushTask (.work manaPostSac),
      .pushProposalScope p0 .activatedAbility,
      .proposedSpell (some rpProp),
      .pushTask (.work (.restorePending (.activateManaAbilities p1) none #[p1])) ]
  let gRpTailDone := gRpTailReady.runUntilIdleOrPrompt 0
  let gRpRnd0 :=
    gManaSeqBase.changes #[
      .pushContinuationFrame { afterRandom := .gainLife p0 1 },
      .pending (.resolveRandom (.shuffleLibrary p0)),
      .pushTask (.work (.gainLife p0 8 (some testCause))),
      .pushProposalScope p0 .activatedAbility ]
  let (gRpRnd1, rndAb) := gRpRnd0.putStackAbility seqLand p0 (abilityEffect := some (Effect.gainLife 1))
  let rndProp : ProposedSpell := {
    caster := p0, cost := ManaCost.ofGeneric 1, spellId := rndAb.id, original := rndAb
    originalSnapshot := gRpRnd1.snapshot rndAb, kind := .activatedAbility, sourceId := some seqLand.id
  }
  let gRpRndDone :=
    (gRpRnd1.changes #[.pending .none, .proposedSpell (some rndProp)]).stepWorkStep
      (.restorePending (.activateManaAbilities p1) none #[p1])
  let baseP0Life := (gManaSeqBase.player p0).life
  mustHold "1c.hasFollowingSeqProposalRewind"
    (gRpTailDone.priority == p2 &&
     gRpTailDone.proposedSpell.isNone &&
     (gRpTailDone.player p0).life == baseP0Life + 7 &&
     gRpRndDone.pending == .resolveRandom (.shuffleLibrary p0) &&
     gRpRndDone.tasks.back? == some (.work (.gainLife p0 8 (some testCause))) &&
     (gRpRndDone.player p0).life == baseP0Life) &&
  mustHold "1.replay" (replayOk #[gRpTailDone, gRpRndDone])

end Part9G1

end Phase41Item1EventAlignment

section Phase41Item2EventAlignment

namespace Part9G2

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def p3 : PlayerId := ⟨3⟩

private def g4 :=
  (miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })).change
    (.addPlayer { id := p3, name := "Jace" })

private def p2Name := (g4.player p2).name

#guard
  let stealerDef : CardDef := { name := "P41i2 Stealer", types := #[.artifact] }
  -- 2a(i)-(ii). Simultaneous outer-`pre` `playerLeavesGameCore` owned-object + `.control` reconciliation:
  let gSim0 :=
    addPermanent
      (addPermanent (addPermanent g4 bear p0 p0) hero p0 p0)
      stealerDef p2 p2
  let rbBear := (gSim0.permanentsOf p0).find? (·.name == bear.name) |>.get!
  let revHero := (gSim0.permanentsOf p0).find? (·.name == hero.name) |>.get!
  let p2Stealer := (gSim0.permanentsOf p2)[0]!
  let gSim1 :=
    ((((((gSim0.createEffect
      (.layered (.objects #[rbBear.id]) (.control p2) (.untilSourceLeaves p2Stealer.id))
      (cause := some testCause)).createEffect
      (.layered (.objects #[rbBear.id]) (.control p0) .indefinite)
      (cause := some testCause)).createEffect
      (.layered (.objects #[revHero.id]) (.control p2) (.untilSourceLeaves p2Stealer.id))
      (cause := some testCause)).record
      (GameEvent.designation gSim0.turnNumber (gSim0.snapshot rbBear) .ringBearer true (cause := testCause))).record
      (GameEvent.attacked gSim0.turnNumber p0 (gSim0.snapshot rbBear) p1 (cause := testCause))))
  let preSimLogIdx := gSim1.log.size
  let gSimAfter := mustApply gSim1 p2 .concede
  let simLogs := gSimAfter.log.extract preSimLogIdx gSimAfter.log.size
  let p0Name := (g4.player p0).name
  let simSurvivorOk :=
    (gSimAfter.player p0).ringBearerId == some rbBear.id &&
    (gSimAfter.object! rbBear.id).status.attacking &&
    !simLogs.any (fun s => (s.splitOn s!"returns to {p2Name}'s control").length > 1) &&
    !simLogs.any (fun s => (s.splitOn rbBear.name).length > 1) &&
    simLogs.any (fun s => s == s!"{revHero.name} reverts to {p0Name}'s control")
  let gEmptyCtrl0 :=
    addPermanent (addPermanent g4 bear p0 p1) stealerDef p2 p2
  let p1Orph := (gEmptyCtrl0.permanentsOf p1)[0]!
  let p2Src := (gEmptyCtrl0.permanentsOf p2)[0]!
  let gEmptyCtrl1 :=
    (gEmptyCtrl0.createEffect
      (.layered (.objects #[p1Orph.id]) (.control p0) (.untilSourceLeaves p2Src.id))
      (cause := some testCause)).concede p1
  let gEmptyCtrlAfterP2 := mustApply gEmptyCtrl1 p2 .concede
  let emptyCtrlOrphExiledOk :=
    (gEmptyCtrl1.permanentsOf p0).any (·.id == p1Orph.id) &&
    (gEmptyCtrlAfterP2.followMovedToZone? p1Orph.id (· == .exile)).isSome
  mustHold "2a.simLeaveSurvivorAndOrphan" (simSurvivorOk && emptyCtrlOrphExiledOk) &&
  mustHold "2.replay" (replayOk #[gSimAfter, gEmptyCtrlAfterP2])

#guard
  let stealerDef : CardDef := { name := "P41i2 Stealer", types := #[.artifact] }
  let leyADef : CardDef := { name := "P41i2 LeyA", types := #[.enchantment] }
  let leyBDef : CardDef := { name := "P41i2 LeyB", types := #[.enchantment] }
  -- 2a(iii). Deduplicated `linkedExile` & `bodyExileCont?` CR 800.4c exile queues when replacement choice is open:
  let gDedup0 :=
    addPermanent
      (addPermanent
        (addPermanent
          (addPermanent (addPermanent g4 bear p0 p0) hero p0 p1)
          stealerDef p2 p2)
        leyADef p0 p0)
      leyBDef p0 p0
  let cagedBear := (gDedup0.permanentsOf p0).find? (·.name == bear.name) |>.get!
  let bodyOrph := (gDedup0.permanentsOf p1)[0]!
  let p2Cage := (gDedup0.permanentsOf p2)[0]!
  let dLeyA := (gDedup0.permanentsOf p0).find? (·.name == leyADef.name) |>.get!.id
  let dLeyB := (gDedup0.permanentsOf p0).find? (·.name == leyBDef.name) |>.get!.id
  let dRidA : ReplacementId := { kind := .entersWithExtraCounters, object := some dLeyA, counterKind := some .plusOnePlusOne }
  let dRidB : ReplacementId := { kind := .entersWithExtraCounters, object := some dLeyB, counterKind := some .plusOnePlusOne }
  let gDedup1 :=
    (((((gDedup0.exileUntilSourceLeaves (some p2Cage.id) cagedBear (cause := some testCause)).createEffect
      (.layered (.objects #[bodyOrph.id]) (.control p2) .indefinite) (cause := some testCause)).concede p1).createEffect
      (.replacement {
        id := dRidA, source := some dLeyA, controller := some p0, affectedPlayer := p0,
        kind := .entersWithExtraCounters none .plusOnePlusOne 1 }) (cause := some testCause)).createEffect
      (.replacement {
        id := dRidB, source := some dLeyB, controller := some p0, affectedPlayer := p0,
        kind := .entersWithExtraCounters none .plusOnePlusOne 2 }) (cause := some testCause))
  let (gDedupOpen, _) := gDedup1.createOneToken p0 hero (cause := some testCause)
  let preDedupLogIdx := gDedupOpen.log.size
  let gDedupAfterP2 := mustApply gDedupOpen p2 .concede
  let gDedupRes1 := mustApply gDedupAfterP2 p0 (.chooseReplacement dRidA)
  let gDedupRes2 := mustApply gDedupRes1 p0 (.chooseReplacement dRidA)
  let dedupLogs := gDedupRes2.log.extract preDedupLogIdx gDedupRes2.log.size
  let bearReturnLogs := dedupLogs.filter (· == s!"{bear.name} returns to the battlefield")
  let orphExileLogs := dedupLogs.filter (fun s => (s.splitOn bodyOrph.name).length > 1 && (s.splitOn "is exiled").length > 1)
  mustHold "2a.dedupQueues"
    (gDedupRes2.pending == .none &&
     gDedupRes2.queuedLinkedExile.isEmpty &&
     ((gDedupRes2.permanentsOf p0).filter (·.name == bear.name)).size == 1 &&
     (gDedupRes2.followMovedToZone? bodyOrph.id (· == .exile)).isSome &&
     bearReturnLogs.size == 1 &&
     orphExileLogs.size == 1) &&
  mustHold "2.replay" (replayOk #[gDedupAfterP2, gDedupRes2])

#guard
  let embDef : CardDef := { name := "P41i2 FraEmblem", types := #[] }
  -- 2b. Unified outer-`pre` `Turns.expireUntilTurnCommandEffects` (`skipControl := false`) with command-zone FRA emblem:
  let gFra0 :=
    insertObject (addPermanent g4 bear p0 p0) embDef p2 .command (some p2)
  let fraBear := (gFra0.permanentsOf p0)[0]!
  let fraEmb := (gFra0.objects.filter (·.zone == .command))[0]!
  let gFra1 :=
    (((((gFra0.createEffect (.gameRule (.commandEmblem fraEmb.id) (.untilNextTurnOf p0))
      (cause := some testCause)).createEffect
      (.layered (.objects #[fraBear.id]) (.control p2) (.whileInZone fraEmb.id .command))
      (cause := some testCause)).createEffect
      (.layered (.objects #[fraBear.id]) (.control p0) (.untilNextTurnOf p0))
      (cause := some testCause)).record
      (GameEvent.designation gFra0.turnNumber (gFra0.snapshot fraBear) .ringBearer true (cause := testCause))).record
      (GameEvent.attacked gFra0.turnNumber p0 (gFra0.snapshot fraBear) p1 (cause := testCause)))
  let preFraLogIdx := gFra1.log.size
  let gFraAfter := gFra1.expireUntilTurnCommandEffects p0 (skipControl := false)
  let fraLogs := gFraAfter.log.extract preFraLogIdx gFraAfter.log.size
  let item2bOk :=
    (gFraAfter.findObject? fraEmb.id).isNone &&
    gFraAfter.activeEffects.isEmpty &&
    (gFraAfter.player p0).ringBearerId == some fraBear.id &&
    (gFraAfter.object! fraBear.id).status.attacking &&
    !fraLogs.any (fun s => (s.splitOn p2Name).length > 1)
  mustHold "2b.unifiedFraUntilTurn" item2bOk &&
  mustHold "2.replay" (replayOk #[gFraAfter])

end Part9G2

end Phase41Item2EventAlignment

section Phase41Item3EventAlignment

namespace Part9G3

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def p3 : PlayerId := ⟨3⟩

private def g4 :=
  (miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })).change
    (.addPlayer { id := p3, name := "Jace" })

private def srcDefA : CardDef := creature "P41i3 SrcA" ManaCost.empty #[.construct] 3 3

private def srcDefB : CardDef := creature "P41i3 SrcB" ManaCost.empty #[.construct] 3 3

private def noTrampleScope : ObjectScope := .creaturesWithout #[Keyword.trample]

#guard
  -- 3a. `Core.effectPhasingAllows` enforces `durationActiveAt` for `EventCause.oneShotEffect` dynamic durations
  --     (`.whileSourceOnBattlefield`, `.whileSourceHasCounter`) while preserving `.untilSourceLeaves`/clock durations & `lockOk`:
  let gDur0 :=
    addPermanent
      (addPermanent
        (addPermanent (addPermanent g4 bear p0 p0) hero p0 p0)
        srcDefA p0 p0)
      srcDefB p0 p0
  let phBear := (gDur0.permanentsOf p0).find? (·.name == bear.name) |>.get!
  let phHero := (gDur0.permanentsOf p0).find? (·.name == hero.name) |>.get!
  let srcA := (gDur0.permanentsOf p0).find? (·.name == srcDefA.name) |>.get!
  let srcB := (gDur0.permanentsOf p0).find? (·.name == srcDefB.name) |>.get!
  let gSrcAOut := gDur0.phaseOut srcA (cause := some testCause)
  let gDurCreated :=
    (((gSrcAOut.createEffect
      (.layered (.objects #[phBear.id]) (.control p2) (.whileSourceOnBattlefield srcA.id))
      (cause := some testCause)).createEffect
      (.layered (.objects #[phBear.id]) (.copy srcDefB) (.whileSourceHasCounter srcB.id .charge))
      (cause := some testCause)).createEffect
      (.layered (.objects #[phHero.id]) (.control p1) (.untilSourceLeaves srcA.id))
      (cause := some testCause))
  let gBothPhOut :=
    (gDurCreated.phaseOut (gDurCreated.object! phBear.id) (cause := some testCause)).phaseOut
      (gDurCreated.object! phHero.id) (cause := some testCause)
  let gActivatedWhileOut :=
    (((gBothPhOut.phaseIn (gBothPhOut.object! srcA.id) (cause := some testCause)).recordPutCounters
      srcB.id .charge 1 (some p0) (cause := some testCause)).createEffect
      (.layered noTrampleScope (.ptModify 4 4) .untilEndOfTurn) (cause := some testCause))
  let excludedWhilePhasedOut :=
    gActivatedWhileOut.controllerOf (gActivatedWhileOut.object! phBear.id) == some p0 &&
    gActivatedWhileOut.name (gActivatedWhileOut.object! phBear.id) == bear.name &&
    gActivatedWhileOut.controllerOf (gActivatedWhileOut.object! phHero.id) == some p1
  let gBearPhIn := gActivatedWhileOut.phaseIn (gActivatedWhileOut.object! phBear.id) (cause := some testCause)
  let bearIn := gBearPhIn.object! phBear.id
  mustHold "3a.phasingDurationActiveAt"
    (excludedWhilePhasedOut &&
     gBearPhIn.controllerOf bearIn == some p2 &&
     gBearPhIn.name bearIn == srcDefB.name &&
     gBearPhIn.power bearIn == 3 &&
     gBearPhIn.toughness bearIn == 3) &&
  mustHold "3.replay" (replayOk #[gActivatedWhileOut, gBearPhIn])

#guard
  -- 3b. Phasing-aware `Core.hasSummoningSickness` across initial (`o0At.status.phasedOut`) & forward (`oAt.status.phasedOut`) checks:
  let gSick0 := addPermanent (addPermanent g4 bear p1 p1) srcDefA p0 p0
  let stBear := (gSick0.permanentsOf p1)[0]!
  let stSrc := (gSick0.permanentsOf p0)[0]!
  let gSick1 :=
    readyControlledForTurn
      (gSick0.createEffect (.layered (.objects #[stBear.id]) (.control p0) (.whileSourceOnBattlefield stSrc.id))
        (cause := some testCause)) p0
  let readyBeforePhaseToggle := !gSick1.hasSummoningSickness (gSick1.object! stBear.id)
  let gSrcPhOut := gSick1.phaseOut (gSick1.object! stSrc.id) (cause := some testCause)
  let gSrcPhBackIn := gSrcPhOut.phaseIn (gSrcPhOut.object! stSrc.id) (cause := some testCause)
  let sickAfterSrcToggle := gSrcPhBackIn.hasSummoningSickness (gSrcPhBackIn.object! stBear.id)
  let gFwdPh0 := readyControlledForTurn (addPermanent g4 bear p0 p0) p0
  let fwdBear := (gFwdPh0.permanentsOf p0)[0]!
  let gFwdOut := gFwdPh0.phaseOut fwdBear (cause := some testCause)
  let gFwdCtrlCreated :=
    gFwdOut.createEffect (.layered (.objects #[fwdBear.id]) (.control p1) .untilEndOfTurn) (cause := some testCause)
  let fwdCtrlEid := gFwdCtrlCreated.activeEffects.back!.1
  let gFwdCtrlExpired := gFwdCtrlCreated.expireEffectById fwdCtrlEid (cause := some testCause)
  let gFwdBackIn := gFwdCtrlExpired.phaseIn (gFwdCtrlExpired.object! fwdBear.id) (cause := some testCause)
  let notSickAcrossPhasedOutCtrl := !gFwdBackIn.hasSummoningSickness (gFwdBackIn.object! fwdBear.id)
  let gInitPhQuiet := quiet (gSick1.phaseOut (gSick1.object! stBear.id) (cause := some testCause))
  let gInitPhIn := gInitPhQuiet.phaseIn (gInitPhQuiet.object! stBear.id) (cause := some testCause)
  let initPhasedSkipOk := !gInitPhIn.hasSummoningSickness (gInitPhIn.object! stBear.id)
  mustHold "3b.phasingSummoningSick"
    (readyBeforePhaseToggle &&
     sickAfterSrcToggle &&
     notSickAcrossPhasedOutCtrl &&
     initPhasedSkipOk) &&
  mustHold "3.replay" (replayOk #[gSrcPhBackIn, gFwdBackIn])

#guard
  -- 3c. `inProgressExtraSeats` queued-extra-turn phase-in in `Phasing.departedNextTurnWouldHaveBegunSince`
  --     and materialized / entered / token-created phased-out controller lookup in `Phasing.phaseInControlled`:
  let cfg3Teams : StartConfig := {
    seats := #[
      { name := "A0", deck := testRedDeck, teammate := some ⟨1⟩ },
      { name := "A1", deck := testGreenDeck, teammate := some ⟨0⟩ },
      { name := "B0", deck := testRedDeck, teammate := some ⟨3⟩ },
      { name := "B1", deck := testGreenDeck, teammate := some ⟨2⟩ },
      { name := "C0", deck := testRedDeck, teammate := some ⟨5⟩ },
      { name := "C1", deck := testGreenDeck, teammate := some ⟨4⟩ }
    ]
    format := .constructed
    seed := 413
    startingPlayer := some 0
  }
  let gTeams0 : Game :=
    match Start.start cfg3Teams with
    | .ok g => (keepOpeningHands g 30).advanceStep
    | .error e => panic! e
  -- Finish `⟨0⟩`'s seat into `⟨1⟩`'s seat, add a first extra turn for Team A, and advance into BOTH seats (`⟨0⟩` then `⟨1⟩`) of that extra turn:
  let gRegA1 := gTeams0.startNextTurnAndBegin
  let gWithEx1 := gRegA1.record (GameEvent.extraTurnAdded gRegA1.turnNumber ⟨0⟩ (cause := testCause))
  let gExSeat0 := gWithEx1.startNextTurnAndBegin
  let gExSeat1 := gExSeat0.startNextTurnAndBegin
  -- Now on `⟨1⟩` (final seat of current extra turn, `inProgressExtraSeats == 0`), Team A earns a SECOND queued extra turn,
  -- steals Team B's `qBear` and phases it out, then concedes:
  let gExSeat1WithBear := addPermanent gExSeat1 bear ⟨2⟩ ⟨2⟩
  let qBear := (gExSeat1WithBear.permanentsOf ⟨2⟩)[0]!
  let gQueuedEx :=
    ((gExSeat1WithBear.record (GameEvent.extraTurnAdded gExSeat1WithBear.turnNumber ⟨0⟩ (cause := testCause))).createEffect
      (.layered (.objects #[qBear.id]) (.control ⟨1⟩) .indefinite) (cause := some testCause))
  let gQueuedPhOut := gQueuedEx.phaseOut (gQueuedEx.object! qBear.id) (cause := some testCause)
  let gTeamAConceded := mustApply gQueuedPhOut ⟨0⟩ .concede
  let gNextAfterQueuedSkip := gTeamAConceded.startNextTurnAndBegin
  let queuedExtraPhaseInOk :=
    gNextAfterQueuedSkip.activePlayer == ⟨2⟩ &&
    !(gNextAfterQueuedSkip.object! qBear.id).status.phasedOut
  mustHold "3c.queuedExtraAndMatPhaseIn" queuedExtraPhaseInOk &&
  mustHold "3.replay" (replayOk #[gNextAfterQueuedSkip])

#guard
  -- Materialized, `.moved`, and `.created` phased-out permanents phase in when departed phase-out controller `p1`'s turn would have begun:
  let gMat0 :=
    insertObject
      (insertObject g4 hero p0 .exile)
      bear p0 .battlefield (some p0) { summoningSick := false, phasedOut := false }
  let exHero := (gMat0.objects.filter (·.zone == .exile))[0]!
  -- Create `.control p1` on all permanents of `p0`? Use `.creaturesWithout { trample := true }` `.control p1` (static) so newly materialized/entered/created creatures are controlled by `p1` when they arrive phased out!
  let gMatCtrl :=
    gMat0.createEffect (.layered noTrampleScope (.control p1) .indefinite)
      (cause := some (.gameRule .staticAbility))
  let gMat1 :=
    insertObject gMatCtrl bear p0 .battlefield (some p1) { summoningSick := false, phasedOut := true }
  let matPhId := gMat1.objects.back!.id
  let exSnap := gMat1.snapshot exHero
  let gMat2 :=
    gMat1.record (GameEvent.moved gMat1.turnNumber exSnap .exile .battlefield
      (after := some { exSnap with zone := .battlefield, controller := some p1, phasedOut := true, summoningSick := true })
      (cause := testCause))
  let movedPhId := exHero.id
  let (_, sampleTok) := gMat2.createOneToken p1 srcDefA (cause := some testCause)
  let tokSnap : EventObject := {
    id := some sampleTok.id
    name := srcDefA.name
    types := srcDefA.types
    subtypes := srcDefA.subtypes
    power := srcDefA.powerValue
    toughness := srcDefA.toughnessValue
    printed := some { srcDefA with isToken := true }
    owner := p1
    controller := some p1
    zone := .battlefield
    token := true
    phasedOut := true
    summoningSick := true
  }
  let gMat3 := gMat2.record (GameEvent.created gMat2.turnNumber p1 tokSnap (cause := testCause))
  let createdPhId := sampleTok.id
  -- Also materialize a `p1`-defaultController phased-out permanent and drop `p1` via `playerLost`+`playerLeftGame` so `g.controllerOf` is `none` (testing `fallbackCtrlOf`):
  let gMat4 :=
    insertObject gMat3 srcDefB p0 .battlefield (some p1) { summoningSick := false, phasedOut := true }
  let fallbackPhId := gMat4.objects.back!.id
  let gP1DepartedRaw :=
    ((gMat4.expireMatching (fun _ => true) (cause := some testCause)).record
      (GameEvent.playerLost gMat4.turnNumber p1 .conceded (cause := some testCause))).record
      (GameEvent.playerLeftGame gMat4.turnNumber p1 (cause := some testCause))
  let preSkipP1Idx := gP1DepartedRaw.events.size
  let gAfterSkipP1 := gP1DepartedRaw.startNextTurnAndBegin
  let skipP1Events := gAfterSkipP1.events.extract preSkipP1Idx gAfterSkipP1.events.size
  let phasedInAndExiled8004c (oid : ObjectId) : Bool :=
    skipP1Events.any (fun ev =>
      match ev.change with
      | .rules (.permanent (.phasedIn eo _)) => eo.id == some oid
      | _ => false) &&
    skipP1Events.any (fun ev =>
      match ev.change with
      | .rules (.zone (.moved before _ .battlefield .exile ..)) =>
        before.id == some oid && !before.phasedOut
      | _ => false)
  let matMovedCreatedPhaseInOk :=
    gAfterSkipP1.activePlayer == p2 &&
    phasedInAndExiled8004c matPhId &&
    (gAfterSkipP1.followMovedToZone? matPhId (· == .exile)).isSome &&
    phasedInAndExiled8004c movedPhId &&
    (gAfterSkipP1.followMovedToZone? movedPhId (· == .exile)).isSome &&
    phasedInAndExiled8004c createdPhId &&
    (gAfterSkipP1.findObject? createdPhId).isNone &&
    phasedInAndExiled8004c fallbackPhId &&
    (gAfterSkipP1.followMovedToZone? fallbackPhId (· == .exile)).isSome
  mustHold "3c.queuedExtraAndMatPhaseIn" matMovedCreatedPhaseInOk &&
  mustHold "3.replay" (replayOk #[gAfterSkipP1])

#guard
  let cageDef : CardDef := { name := "P41i3 Cage", types := #[.artifact] }
  let leyADef : CardDef := { name := "P41i3 LeyA", types := #[.enchantment] }
  let leyBDef : CardDef := { name := "P41i3 LeyB", types := #[.enchantment] }
  -- 3d. Multi-extra-turn mid-pause departure expiry in `Turns.continueStartNextTurn`
  --     (both `nextExtra?.isSome` and `nextExtra?.isNone` with multiple dead extra turns):
  let mkPausedTurnStart (extraSeats : Array PlayerId) : Game × ReplacementId :=
    let g0 :=
      addPermanent
        (addPermanent
          (addPermanent (addPermanent g4 cageDef p0 p1) bear p0 p0)
          leyADef p0 p0)
        leyBDef p0 p0
    let p1Cage := (g0.permanentsOf p1)[0]!
    let cBear := (g0.permanentsOf p0).find? (·.name == bear.name) |>.get!
    let tLeyA := (g0.permanentsOf p0).find? (·.name == leyADef.name) |>.get!.id
    let tLeyB := (g0.permanentsOf p0).find? (·.name == leyBDef.name) |>.get!.id
    let tRidA : ReplacementId := { kind := .entersWithExtraCounters, object := some tLeyA, counterKind := some .plusOnePlusOne }
    let tRidB : ReplacementId := { kind := .entersWithExtraCounters, object := some tLeyB, counterKind := some .plusOnePlusOne }
    let g1 :=
      extraSeats.foldr (fun ep acc => acc.record (GameEvent.extraTurnAdded acc.turnNumber ep (cause := testCause))) g0
    let g2 :=
      (((((((g1.exileUntilSourceLeaves (some p1Cage.id) cBear (cause := some testCause)).createEffect
        (.layered (.objects #[p1Cage.id]) (.control p0) (.untilNextTurnOf p1))
        (cause := some testCause)).createEffect
        (.layered noTrampleScope (.ptModify 1 1) (.untilNextTurnOf p2))
        (cause := some testCause)).createEffect
        (.layered noTrampleScope (.ptModify 2 2) (.untilNextTurnOf p3))
        (cause := some testCause)).concede p1).createEffect
        (.replacement {
          id := tRidA, source := some tLeyA, controller := some p0, affectedPlayer := p0,
          kind := .entersWithExtraCounters none .plusOnePlusOne 1 }) (cause := some testCause)).createEffect
        (.replacement {
          id := tRidB, source := some tLeyB, controller := some p0, affectedPlayer := p0,
          kind := .entersWithExtraCounters none .plusOnePlusOne 2 }) (cause := some testCause))
    (g2, tRidA)
  -- Branch (i) `nextExtra?.isSome`: `extraTurns == #[p2, p3]`, `continueStartNextTurn p2 #[p1] true #[]` pauses on `p1`'s CR 800.4c `linkedExile` return;
  -- while paused, `p2` concedes (`!g.stillInGame p2`, `nextExtra? == some p3`), then `p0` resolves replacement -> `p2`'s effect expires AND `p3`'s extra turn begins!
  let (gExSome0, ridSome) := mkPausedTurnStart #[p2, p3]
  let gExSomePaused := gExSome0.runTurnStep (.continueStartNextTurn p2 #[p1] true #[])
  let gExSomeP2Gone := mustApply gExSomePaused p2 .concede
  let gExSomeResumed := mustApply gExSomeP2Gone p0 (.chooseReplacement ridSome)
  let nextExtraSomeOk :=
    gExSomeResumed.activePlayer == p3 &&
    !gExSomeResumed.activeEffects.any (fun (_, e) => e.duration == .untilNextTurnOf p2) &&
    -- `p3`'s `.untilNextTurnOf p3` also expired as `p3`'s turn began (`beginTurn`), or verify `p2`'s expired before `p3` began:
    gExSomeResumed.events.any (fun ev =>
      match ev.change with
      | .rules (.continuousEffect (.expired ..)) => true
      | _ => false)
  -- Also verify with `runBeginTurn := false` so `p3`'s `.untilNextTurnOf p3` stays active while `p2`'s `.untilNextTurnOf p2` expires!
  let gExSomeNoBeginPaused := gExSome0.runTurnStep (.continueStartNextTurn p2 #[p1] false #[])
  let gExSomeNoBeginResumed :=
    mustApply (mustApply gExSomeNoBeginPaused p2 .concede) p0 (.chooseReplacement ridSome)
  let nextExtraSomeExactOk :=
    gExSomeNoBeginResumed.activePlayer == p3 &&
    !gExSomeNoBeginResumed.activeEffects.any (fun (_, e) => e.duration == .untilNextTurnOf p2) &&
    gExSomeNoBeginResumed.activeEffects.any (fun (_, e) => e.duration == .untilNextTurnOf p3)
  -- Branch (ii) `nextExtra?.isNone` with MULTIPLE dead extra turns (`extraTurns == #[p2, p3]`):
  -- Add a 5th player `p4` so the game doesn't end when `p1, p2, p3` all concede!
  let p4 : PlayerId := ⟨4⟩
  let (gExNone0a, ridNone) := mkPausedTurnStart #[p2, p3]
  let gExNone0 := gExNone0a.change (.addPlayer { id := p4, name := "Ajani" })
  let gExNonePaused := gExNone0.runTurnStep (.continueStartNextTurn p2 #[p1] false #[])
  let gExNoneBothGone := mustApply (mustApply gExNonePaused p2 .concede) p3 .concede
  let gExNoneResumed := mustApply gExNoneBothGone p0 (.chooseReplacement ridNone)
  let nextExtraNoneMultiOk :=
    gExNoneResumed.activePlayer == p4 &&
    !gExNoneResumed.activeEffects.any (fun (_, e) => e.duration == .untilNextTurnOf p2) &&
    !gExNoneResumed.activeEffects.any (fun (_, e) => e.duration == .untilNextTurnOf p3)
  let item3dOk := nextExtraSomeOk && nextExtraSomeExactOk && nextExtraNoneMultiOk
  mustHold "3d.multiExtraMidPause" item3dOk &&
  mustHold "3.replay" (replayOk #[gExSomeResumed]) &&
  mustHold "3.replay" (replayOk #[gExSomeNoBeginResumed]) &&
  mustHold "3.replay" (replayOk #[gExNoneResumed])

end Part9G3

end Phase41Item3EventAlignment

section Phase41Item4EventAlignment

namespace Part9G4

private def p0 : PlayerId := ⟨0⟩

private def p2 : PlayerId := ⟨2⟩

private def g3 := miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })

#guard
  -- 4a. Proposal/activation `sinceIdx` + `CounterKind`-accurate `ActivationCosts.source*ForCost`
  --     and `resolvingForObj <|> sourceId` in `ResolutionChoices.mayPayPickThen`:
  let multiCntAb : ActivatedAbility := {
    cost := CostSpec.ofItems #[
      .removeCounters (.exact 1) (some .story) .self,
      .removeCounters (.exact 1) (some .indestructible) .self,
      .removeCounters .anyNumber (some .plusOnePlusOne) .self
    ]
    effect := Effect.plusOneX
  }
  let multiCntDef : CardDef := {
    creature "P41i4 MultiCounter" ManaCost.empty #[.construct] 2 2 with
    types := #[.artifact, .creature]
    activatedAbilities := #[multiCntAb]
  }
  let gMc0 := addPermanent g3 multiCntDef p0 p0
  let mcObj := (gMc0.permanentsOf p0)[0]!
  let gMcReady :=
    (((gMc0.recordPutCounters mcObj.id .story 1 (some p0) (cause := some testCause)).recordPutCounters
      mcObj.id .indestructible 1 (some p0) (cause := some testCause)).recordPutCounters
      mcObj.id .plusOnePlusOne 2 (some p0) (cause := some testCause))
  -- Direct `payActivationExtraCosts` pays `.story`, `.indestructible`, AND `.plusOnePlusOne` (none skipped after `.story`!):
  let gMcPaidDirect : Game :=
    match gMcReady.payActivationExtraCosts p0 mcObj.id false false 0 false (some multiCntAb) (removePlusOnes := 2) with
    | .ok g => g
    | .error e => panic! e
  let mcDirectObj := gMcPaidDirect.object! mcObj.id
  let multiCounterDirectOk :=
    mcDirectObj.status.counters.count .story == 0 &&
    mcDirectObj.status.counters.count .indestructible == 0 &&
    mcDirectObj.status.counters.count .plusOnePlusOne == 0 &&
    gMcPaidDirect.sourceCounterCostPaidFor mcObj.id (some mcObj.id) .removeCounters (some .story) &&
    gMcPaidDirect.sourceCounterCostPaidFor mcObj.id (some mcObj.id) .removeCounters (some .indestructible) &&
    gMcPaidDirect.sourceCounterCostPaidFor mcObj.id (some mcObj.id) .removeCounters (some .plusOnePlusOne) &&
    !gMcPaidDirect.sourceCounterCostPaidFor mcObj.id (some mcObj.id) .removeCounters (some .loyalty) &&
    !gMcPaidDirect.sourceCounterCostPaidFor mcObj.id (some mcObj.id) .removeCounters (some .stun)
  -- Full proposal activation (`activate` -> `chooseX 2`) through `Choices` / `Casting` / `ActivationCosts`:
  let gMcAct := mustApply (mustApply gMcReady p0 (.activate mcObj.id 0)) p0 (.chooseX 2)
  let mcActObj := gMcAct.object! mcObj.id
  let multiCounterProposalOk :=
    mcActObj.status.counters.count .story == 0 &&
    mcActObj.status.counters.count .indestructible == 0 &&
    mcActObj.status.counters.count .plusOnePlusOne == 0 &&
    gMcAct.stack.size == 1
  mustHold "4a.sinceIdxAndCounterKind" multiCounterDirectOk &&
  mustHold "4.replay" (replayOk #[gMcPaidDirect]) &&
  mustHold "4a.sinceIdxAndCounterKind" multiCounterProposalOk &&
  mustHold "4.replay" (replayOk #[gMcAct])

#guard
  -- Prior-turn `{T}` mana ability / cost payment on `sid` (`sinceIdx` bound across standalone `payActivationExtraCosts`,
  -- standalone `payCostPick`, `.turnFaceUp`, and `ResolutionChoices.mayPayPickThen` `resolvingForObj <|> sourceId`):
  let dorkManaAb : ActivatedAbility := {
    cost := CostSpec.ofItems #[.tapSelf]
    effect := Effect.addMana #[.colored .green]
  }
  let morphDorkDef : CardDef := {
    creature "P41i4 MorphDork" ManaCost.empty #[.elf, .druid] 2 2 with
    keywords := #[Keyword.haste, .morph CostSpec.empty]
    activatedAbilities := #[dorkManaAb]
  }
  let gPrior0 := addPermanent g3 morphDorkDef p0 p0
  let dorkObj := (gPrior0.permanentsOf p0)[0]!
  -- Record a real `{T}` cost-payment event with `forObject == some dorkObj.id` on Turn 1, then advance/untap:
  let prePriorTapIdx := gPrior0.events.size
  let gTappedTurn1 :=
    gPrior0.becomeTapped dorkObj (cause := some (.costPayment .tap p0 (some dorkObj.id)))
  let gUntappedLater :=
    setTapped (readyControlledForTurn gTappedTurn1 p0) dorkObj.id false
  let sinceIdxHelperOk :=
    gUntappedLater.sourceTappedForCost dorkObj.id (some dorkObj.id) 0 &&
    !gUntappedLater.sourceTappedForCost dorkObj.id (some dorkObj.id) gUntappedLater.events.size &&
    gUntappedLater.sourceTappedForCost dorkObj.id (some dorkObj.id) prePriorTapIdx
  -- (i) Standalone `payActivationExtraCosts` (`forObject? == none`, `proposedSpell == none`) taps `dorkObj`:
  let gStandaloneExtra : Game :=
    match gUntappedLater.payActivationExtraCosts p0 dorkObj.id true false with
    | .ok g => g
    | .error e => panic! e
  -- (ii) Standalone `payCostPick` (`abilityId == none`) with `.tapUntappedCreature` taps `dorkObj`:
  let tapCrPick : CostPick := .custom CostSpec.tapUntappedCreature.items[0]!
  let gStandalonePick : Game :=
    match gUntappedLater.payCostPick p0 none (some dorkObj.id) tapCrPick #[dorkObj.id] with
    | .ok g => g
    | .error e => panic! e
  -- (iii) `ResolutionChoice.chooseObjects` (`.payPickThen`) with `resolvingAbility := some trigAb.id` AND an outer `.proposalScope` from before the tap (`eventsSize == prePriorTapIdx`):
  let gWithOldCkpt :=
    setTapped
      (readyControlledForTurn
        ((gPrior0.pushProposalScope p0 .activatedAbility).becomeTapped dorkObj
          (cause := some (.costPayment .tap p0 (some dorkObj.id)))) p0)
      dorkObj.id false
  let (gFraTrig0, trigAb) := gWithOldCkpt.allocStackAbility (gWithOldCkpt.object! dorkObj.id) p0
  let gFraPrompt :=
    gFraTrig0.changes #[
      .pushContinuationFrame { resolvingAbility := some trigAb.id },
      .pending (.resolutionChoice p0 (.chooseObjects {
        prompt := s!"may {tapCrPick.phrase}, or decline"
        policy := .costPick tapCrPick (some dorkObj.id)
        action := .payPickThen tapCrPick (Instruction.gainLifeFixed 2) (some dorkObj.id)
      })) ]
  let gFraPaid := mustApply gFraPrompt p0 (.choosePermanents #[dorkObj.id])
  let priorTapAndFraOk :=
    sinceIdxHelperOk &&
    (gStandaloneExtra.object! dorkObj.id).status.tapped &&
    (gStandalonePick.object! dorkObj.id).status.tapped &&
    (gFraPaid.object! dorkObj.id).status.tapped &&
    gFraPaid.pending == .none
  mustHold "4a.sinceIdxAndCounterKind" priorTapAndFraOk &&
  mustHold "4.replay" (replayOk #[gStandaloneExtra]) &&
  mustHold "4.replay" (replayOk #[gStandalonePick]) &&
  mustHold "4.replay" (replayOk #[gFraPaid])

#guard
  let p1 : PlayerId := ⟨1⟩
  -- 4b. Enclosing control-owner & task-order preservation on replacement-paused pain-mana abilities in `ManaAbilities.finishActivateManaAbilityPostSac`:
  let painLandDef : CardDef := {
    name := "P41i4 PainForge"
    types := #[.land]
    activatedAbilities := #[ActivatedAbility.manaAbility
      (.oneOf (.explicit #[.colored .red, .colored .green]) (.const 1)) (damageYou := 1)]
  }
  let leyADef : CardDef := { name := "P41i4 LeyA", types := #[.enchantment] }
  let leyBDef : CardDef := { name := "P41i4 LeyB", types := #[.enchantment] }
  let gPm0 :=
    addPermanent
      (addPermanent
        (addPermanent (addPermanent g3 painLandDef p0 p0) bear p2 p2)
        leyADef p0 p0)
      leyBDef p0 p0
  let pmObj := (gPm0.permanentsOf p0).find? (·.name == painLandDef.name) |>.get!
  let markerBear := (gPm0.permanentsOf p2)[0]!
  let (gPm1, _) := gPm0.move markerBear.id .exile none (cause := some testCause)
  let pmLeyA := (gPm1.permanentsOf p0).find? (·.name == leyADef.name) |>.get!.id
  let pmLeyB := (gPm1.permanentsOf p0).find? (·.name == leyBDef.name) |>.get!.id
  let dRidA : ReplacementId := { kind := .addNoncombatDamage, object := some pmLeyA }
  let dRidB : ReplacementId := { kind := .multiplyDamage, object := some pmLeyB }
  let gPmReady :=
    (((gPm1.createEffect
      (.replacement {
        id := dRidA, source := some pmLeyA, controller := some p0, affectedPlayer := p0,
        kind := .addNoncombatDamage none 1 }) (cause := some testCause)).createEffect
      (.replacement {
        id := dRidB, source := some pmLeyB, controller := some p0, affectedPlayer := p0,
        kind := .multiplyDamage none 2 }) (cause := some testCause)).change (.priority p2))
  -- With enclosing `.driver (.receivePriority p2)` and outer `.gainLife p1 5` + `.logExiledIfInExile` below
  -- `finishActivateManaAbilityPostSac`, pausing on `Pending.chooseReplacement` does NOT run SBAs or grant priority
  -- ahead of the outer tasks (saving `p1` from 0 life to 5 life before priority reaches `p2`!):
  let gPmSeq0 := gPmReady.setLifeTotal p1 0
  let gPmSeqPaused :=
    (gPmSeq0.changes #[
      .pushTask (.driver (.receivePriority p2)),
      .pushTask (.work (.finishPostStep (.logExiledIfInExile markerBear.id "after-pain-mana-seq"))),
      .pushTask (.work (.gainLife p1 5 (some testCause))),
      .pushTask (.work (.finishActivateManaAbilityPostSac p0 pmObj.id pmObj.printed.name
        (gPmSeq0.snapshot pmObj) #[.colored .red] true (some 0) .none 1 false .none)) ]).runUntilIdleOrPrompt 0
  let gPmSeqResumed := mustApply gPmSeqPaused p0 (.chooseReplacement dRidA)
  -- Standalone pain-mana activation DOES schedule `.driver (.receivePriority p0)` at the bottom of `g.tasks`:
  let pmIdx := (gPmReady.manaAbilityDefs (gPmReady.object! pmObj.id)).findIdx? (fun d => d.damageYou > 0) |>.get!
  let gPmStandalonePaused : Game :=
    match (gPmReady.change (.priority p0)).activateManaAbility p0 pmObj.id pmIdx #[.colored .red] with
    | .ok g => g
    | .error e => panic! e
  let gPmStandaloneResumed := mustApply gPmStandalonePaused p0 (.chooseReplacement dRidA)
  let item4bOk :=
    (match gPmSeqPaused.pending with | .chooseReplacement chooser _ => chooser == p0 | _ => false) &&
    gPmSeqPaused.queuedPriorityRecipient? == some p2 &&
    gPmSeqResumed.priority == p2 &&
    !(gPmSeqResumed.player p1).lost &&
    (gPmSeqResumed.player p1).life == 5 &&
    (gPmSeqResumed.log.filter (·.endsWith "after-pain-mana-seq")).size == 1 &&
    gPmStandaloneResumed.priority == p0
  mustHold "4b.painManaFollowingSeq" item4bOk &&
  mustHold "4.replay" (replayOk #[gPmSeqPaused]) &&
  mustHold "4.replay" (replayOk #[gPmSeqResumed]) &&
  mustHold "4.replay" (replayOk #[gPmStandalonePaused]) &&
  mustHold "4.replay" (replayOk #[gPmStandaloneResumed])

end Part9G4

end Phase41Item4EventAlignment

end Mtg.Engine.EventTests.Shard3
