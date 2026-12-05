import Mtg.Engine.Agent
import Mtg.Engine.Tests.Builders
import Mtg.Engine.Tests.Events.Common

namespace Mtg.Engine.EventTests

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

end Mtg.Engine.EventTests
