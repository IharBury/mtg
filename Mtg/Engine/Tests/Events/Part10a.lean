import Mtg.Engine.Tests.Builders
import Mtg.Engine.Tests.Events.Common

namespace Mtg.Engine.EventTests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

section Phase42Item1EventAlignment

namespace Part10G1

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def p3 : PlayerId := ⟨3⟩

private def g4 :=
  (miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })).change
    (.addPlayer { id := p3, name := "Jace" })

private def legBearDef : CardDef := { bear with supertypes := #[.legendary] }

private def legHeroDef : CardDef := { hero with supertypes := #[.legendary] }

private def p2LandDef : CardDef := { name := "P42i1 Forest", types := #[.land] }

private def painLandDef : CardDef := {
  name := "P42i1 PainForge"
  types := #[.land]
  activatedAbilities := #[ActivatedAbility.manaAbility
    (.oneOf (.explicit #[.colored .red, .colored .green]) (.const 1)) (damageYou := 1)]
}

-- 1b. Mid-flush SBA re-pause post-`.closeBatch` slot rewriting (`flushedFromPending` & `!flushedFromPending`,
--     with `deferRestore == false` and `deferRestore == true`), `mergeLeaveArgs`, and recursive leftmost `.seq` peeling:
private def gTwoGrpBase :=
  addPermanent
    (addPermanent
      (addPermanent (addPermanent g4 legBearDef p0 p0) legBearDef p0 p0)
      legHeroDef p0 p0)
    legHeroDef p0 p0

private def gTwoGrpPaused0 := gTwoGrpBase.checkSBA

private def _h30 :=
  match gTwoGrpPaused0.pending with | .chooseLegend _ nm ids => (nm, ids) | _ => ("", #[])
private def firstGrpName := _h30.1
private def firstGrpIds := _h30.2

-- Append an outer `.gainLife p1 5` right below `.closeBatch origTwoBid _` (above `.sbaFixpoint`), exile one member of group 1 to invalidate it,
-- and set `p1` at 0 life: `checkSBACountedWithLeaves` chains `.sbaFixpoint` above `.gainLife p1 5` (so after Group 2 `keepLegend`,
-- `.sbaFixpoint` runs ahead of `.gainLife p1 5`, eliminating `p1` and restoring `Pending.mayPayGeneric p0 1`);
-- `runSbaFixpointCore` with `deferRestore := true` does NOT push `.sbaFixpoint` above `.gainLife p1 5`, so after Group 2 `keepLegend`,
-- `.gainLife p1 5` runs right after `.closeBatch` and saves `p1` at 5 life!
private def payGen1 (q : PlayerId) : Pending :=
  .resolutionChoice q (.chooseBool "may pay {1}"
    (cost? := some (CostSpec.ofGeneric 1))
    (defaultAns := .payManaForAgent) (kind := .interp true none))

-- 1c. `ManaAbilities` priority deferral on the unified `TaskFrame` stack (`ensureControlOwner`, `.interp`, `.driver`):
--     Set `p1` at 0 life and non-active `p2` holding priority so any premature `receivePriority` eliminates `p1` before queued work!
private def gMana0 := ((addPermanent (addPermanent g4 p2LandDef p2 p2) painLandDef p2 p2).change (.priority p2)).setLifeTotal p1 0

private def p2Forest := (gMana0.permanentsOf p2).find? (·.name == p2LandDef.name) |>.get!

#guard
  let legAuraDef : CardDef := {
    name := "P42i1 LegendAura"
    types := #[.enchantment]
    subtypes := #[.aura]
    staticAbilities := #[.enchantedCreatureGetsHasAndTypes 1 1 {} #[.hero]]
  }
  let nonLegSubAuraDef : CardDef := {
    name := "P42i1 SpiritAura"
    types := #[.enchantment]
    subtypes := #[.aura]
    staticAbilities := #[.enchantedIsOnlySubtypeCantAttackOrBlock .spirit]
  }
  let constructAuraDef : CardDef := {
    name := "P42i1 ConstructAura"
    types := #[.enchantment]
    subtypes := #[.aura]
    staticAbilities := #[.enchantedIsConstruct55]
  }
  -- 1a. Cumulative multi-attachment departure invalidation in `Leaving.preBatchLegendSnapshotValid`:
  --     Two legend-granting Auras (`auraA`, `auraB`) departing together from non-legendary `b2`
  --     (via `ceasedToExist` when owned by `p2`, or via CR 800.4a `moved` when owned by `p0` under `p2`'s control)
  --     narrow the 3-copy `#[b1, b2, b3]` prompt to `#[b1, b3]`, while a surviving 3rd legend Aura or
  --     two non-legendary Spirit/Construct Auras keep the snapshot valid.
  let mkMultiAuraLegend (auraOwner : PlayerId) (addSurvivingLegendAura : Bool) :
      Game × ObjectId × ObjectId × ObjectId :=
    let g0 :=
      addPermanent
        (addPermanent
          (addPermanent
            (addPermanent (addPermanent g4 legBearDef p0 p0) bear p0 p0)
            legBearDef p0 p0)
          legAuraDef auraOwner p2)
        legAuraDef auraOwner p2
    let g0 := if addSurvivingLegendAura then addPermanent g0 legAuraDef p0 p0 else g0
    let p0Bears := (g0.permanentsOf p0).filter (·.name == bear.name)
    let b1 := p0Bears[0]!
    let b2 := p0Bears[1]!
    let b3 := p0Bears[2]!
    let p2Auras := (g0.permanentsOf p2).filter (·.name == legAuraDef.name)
    let g1 :=
      (g0.record (GameEvent.attached g0.turnNumber (g0.snapshot p2Auras[0]!) b2.id (cause := testCause))).record
        (GameEvent.attached g0.turnNumber (g0.snapshot p2Auras[1]!) b2.id (cause := testCause))
    let g2 :=
      if addSurvivingLegendAura then
        let p0Aura := (g1.permanentsOf p0).find? (·.name == legAuraDef.name) |>.get!
        g1.record (GameEvent.attached g1.turnNumber (g1.snapshot p0Aura) b2.id (cause := testCause))
      else g1
    (g2.checkSBA, b1.id, b2.id, b3.id)
  let (gTwoCease0, cb1, cb2, cb3) := mkMultiAuraLegend p2 false
  let gTwoCeaseAfter := mustApply gTwoCease0 p2 .concede
  let (gTwoMove0, mb1, mb2, mb3) := mkMultiAuraLegend p0 false
  let gTwoMoveAfter := mustApply gTwoMove0 p2 .concede
  let (gThreeKeep0, kb1, kb2, kb3) := mkMultiAuraLegend p2 true
  let gThreeKeepAfter := mustApply gThreeKeep0 p2 .concede
  let gNonLegTwo0 :=
    addPermanent
      (addPermanent
        (addPermanent (addPermanent g4 legBearDef p0 p0) legBearDef p0 p0)
        nonLegSubAuraDef p2 p2)
      constructAuraDef p2 p2
  let nlBears := (gNonLegTwo0.permanentsOf p0).filter (·.name == bear.name)
  let nlAuras := gNonLegTwo0.permanentsOf p2
  let gNonLegTwoPaused :=
    ((gNonLegTwo0.record
      (GameEvent.attached gNonLegTwo0.turnNumber (gNonLegTwo0.snapshot nlAuras[0]!) nlBears[0]!.id (cause := testCause))).record
      (GameEvent.attached gNonLegTwo0.turnNumber (gNonLegTwo0.snapshot nlAuras[1]!) nlBears[0]!.id (cause := testCause))).checkSBA
  let gNonLegTwoAfter := mustApply gNonLegTwoPaused p2 .concede
  let item1aOk :=
    gTwoCease0.pending == .chooseLegend p0 bear.name #[cb1, cb2, cb3] &&
    gTwoCeaseAfter.pending == .chooseLegend p0 bear.name #[cb1, cb3] &&
    (gTwoCeaseAfter.permanentsOf p0).any (·.id == cb2) &&
    gTwoMove0.pending == .chooseLegend p0 bear.name #[mb1, mb2, mb3] &&
    gTwoMoveAfter.pending == .chooseLegend p0 bear.name #[mb1, mb3] &&
    gThreeKeep0.pending == .chooseLegend p0 bear.name #[kb1, kb2, kb3] &&
    gThreeKeepAfter.pending == .chooseLegend p0 bear.name #[kb1, kb2, kb3] &&
    gNonLegTwoPaused.pending == .chooseLegend p0 bear.name #[nlBears[0]!.id, nlBears[1]!.id] &&
    gNonLegTwoAfter.pending == .chooseLegend p0 bear.name #[nlBears[0]!.id, nlBears[1]!.id]
  mustHold "1a.cumulativeLegendAtt" item1aOk &&
  mustHold "1.replay" (replayOk #[gTwoCeaseAfter]) &&
  mustHold "1.replay" (replayOk #[gTwoMoveAfter]) &&
  mustHold "1.replay" (replayOk #[gThreeKeepAfter]) &&
  mustHold "1.replay" (replayOk #[gNonLegTwoAfter])

#guard
  let origTwoBid := gTwoGrpPaused0.currentBatch.get!.1
  let secondGrpName := if firstGrpName == bear.name then hero.name else bear.name
  let gRepausePend0 :=
    ((gTwoGrpPaused0.chainWork (.gainLife p1 5 (some testCause))).setLifeTotal p1 0)
  let (gRepausePendInv, _) := gRepausePend0.move firstGrpIds[0]! .exile none (cause := some testCause) (suppressInteractive := true)
  -- (i-a) `checkSBACountedWithLeaves` (chains `.sbaFixpoint` on pause):
  let (gRepPendMid, repPendDid, repPendDep) :=
    gRepausePendInv.checkSBACountedWithLeaves
      (savedIn := some (payGen1 p0)) (departedIn := #[p2])
  let secondKeepId := match gRepPendMid.pending with | .chooseLegend _ _ ids => ids[0]! | _ => ⟨999999⟩
  let gRepPendDone := mustApply gRepPendMid p0 (.keepLegend secondKeepId)
  -- (i-b) `runSbaFixpointCore` (`deferRestore := true`, does not push `.sbaFixpoint`):
  let (gRepPendDeferMid, stPendDefer, donePendDefer) :=
    gRepausePendInv.runSbaFixpointCore
      { savedPending := some (payGen1 p0), departed := #[p2], deferRestore := true }
  let gRepPendDeferDone := mustApply gRepPendDeferMid p0 (.keepLegend secondKeepId)
  -- (i-c) Same with an additional outer task at index 0 below `.sbaFixpoint`:
  let gRepauseOuterInv :=
    gRepausePendInv.change (.insertTask 0 (.work (.gainLife p0 2 (some testCause))))
  let (gRepOuterMid, repOuterDid, _) :=
    gRepauseOuterInv.checkSBACountedWithLeaves
      (savedIn := some (payGen1 p0)) (departedIn := #[p2])
  let gRepOuterDone := mustApply gRepOuterMid p0 (.keepLegend secondKeepId)
  let (gRepOuterDeferMid, stOuterDefer, doneOuterDefer) :=
    gRepauseOuterInv.runSbaFixpointCore
      { savedPending := some (payGen1 p0), departed := #[p2], deferRestore := true }
  let gRepOuterDeferDone := mustApply gRepOuterDeferMid p0 (.keepLegend secondKeepId)
  let repauseRewriteOk :=
    repPendDid && repPendDep == #[p2] &&
    gRepPendMid.currentBatch.map Prod.fst == some origTwoBid &&
    (match gRepPendMid.pending with | .chooseLegend q nm ids => q == p0 && nm == secondGrpName && ids.size == 2 | _ => false) &&
    (gRepPendDone.player p1).leftTheGame &&
    gRepPendDone.pending == payGen1 p0 &&
    -- With `runSbaFixpointCore` (`deferRestore := true`), `.gainLife p1 5` ran right after `.closeBatch` and saved `p1` at 5 life:
    !donePendDefer && stPendDefer.savedPending == some (payGen1 p0) &&
    !(gRepPendDeferDone.player p1).leftTheGame &&
    (gRepPendDeferDone.player p1).life == 5 &&
    repOuterDid &&
    gRepOuterMid.currentBatch.map Prod.fst == some origTwoBid &&
    (gRepOuterDone.player p1).leftTheGame &&
    gRepOuterDone.pending == payGen1 p0 &&
    !doneOuterDefer && stOuterDefer.savedPending == some (payGen1 p0) &&
    !(gRepOuterDeferDone.player p1).leftTheGame &&
    (gRepOuterDeferDone.player p1).life == 5 &&
    (gRepOuterDeferDone.player p0).life == (gTwoGrpBase.player p0).life + 2
  mustHold "1b.repauseMergePeel" repauseRewriteOk &&
  mustHold "1.replay" (replayOk #[gRepPendMid]) &&
  mustHold "1.replay" (replayOk #[gRepPendDone]) &&
  mustHold "1.replay" (replayOk #[gRepPendDeferDone]) &&
  mustHold "1.replay" (replayOk #[gRepOuterMid]) &&
  mustHold "1.replay" (replayOk #[gRepOuterDone]) &&
  mustHold "1.replay" (replayOk #[gRepOuterDeferDone])

#guard
  -- (ii) `runSbaFixpointCore`, prompt-collision stashing in `leavePlayersWhoLostCore`, and `checkSBACounted`:
  let gMerge0 :=
    g4.changes #[
      .pending (.chooseLegend p0 "Stale" #[⟨999999⟩]),
      .pushContinuationFrame {},
      .pushTask (.work (.gainLife p0 3 (some testCause))),
      .pushTask (.sbaFixpoint { savedPending := some (.scry p0 1), departed := #[p2] }) ]
  let (gMerged1, stMerged1, doneMerged1) :=
    gMerge0.runSbaFixpointCore
      { savedPending := none, departed := #[p3], rewindProposal := false, deferRestore := true }
  -- Prompt collision where BOTH `savedIn` (`some (payGen1 p0)`) and open `g.pending` (`some (.scry p0 1)`) are non-`.none`:
  let gCollide0 :=
    (g4.record (GameEvent.playerLost g4.turnNumber p1 .conceded (cause := some testCause))).changes #[
      .pushContinuationFrame {},
      .pending (.scry p0 1) ]
  let (gMergedBoth, mSavedBoth, mDepBoth, _) :=
    gCollide0.leavePlayersWhoLostCore
      (savedIn := some (payGen1 p0)) (departedIn := #[p3])
  -- Mid-flush re-pause preserving `SbaFixpointState` fields (`savedPending`, `departed`, `rewindProposal := false`):
  let (gRepMergeInv, _) := gTwoGrpPaused0.move firstGrpIds[0]! .exile none (cause := some testCause) (suppressInteractive := true)
  let (_, stRepMerge, doneRepMerge) :=
    gRepMergeInv.runSbaFixpointCore
      { savedPending := some (.scry p0 1), departed := #[p2, p3], rewindProposal := false, deferRestore := true }
  -- `checkSBACounted` running SBA + leave for `p1` at 0 life while preserving queued `.sbaFixpoint` ahead of `.gainLife p0 3`:
  let gCountedLeave0 := (gMerge0.setLifeTotal p1 0)
  let (gCountedLeave1, countedLeaveDid) := gCountedLeave0.checkSBACounted
  let gCountedLeaveDone := gCountedLeave1.drainPendingContinuations
  -- (iii) Deep LIFO `Game.tasks` stack draining after stale `.chooseLegend` normalization:
  let deepTasks : Array TaskFrame := #[
    .work (.gainLife p0 4 (some testCause)),
    .work (.gainLife p0 3 (some testCause)),
    .work (.gainLife p0 2 (some testCause)),
    .sbaFixpoint {} ]
  let gDeepPend0 :=
    g4.changes #[
      .pending (.chooseLegend p0 "Stale" #[⟨999999⟩]),
      .pushContinuationFrame {},
      .setTasks deepTasks ]
  let (gDeepPend1, _) := gDeepPend0.checkSBACounted
  let gDeepPendDone := gDeepPend1.drainPendingContinuations
  let (gDeepOuterMid, _, _) := gDeepPend0.checkSBACountedWithLeaves
  let gDeepOuterDone := gDeepOuterMid.drainPendingContinuations
  let mergeAndPeelOk :=
    doneMerged1 && stMerged1.didSba && stMerged1.departed == #[p3] && !stMerged1.rewindProposal &&
    gMerged1.currentBatch.isNone && gMerged1.pending == .none &&
    gMerged1.tasks == #[.work (.gainLife p0 3 (some testCause)), .sbaFixpoint { savedPending := some (.scry p0 1), departed := #[p2] }] &&
    gMergedBoth.currentBatch.isNone &&
    mSavedBoth == some (.scry p0 1) && mDepBoth == #[p3, p1] &&
    gMergedBoth.tasks == #[.work (.restorePending (payGen1 p0) none #[p3, p1])] &&
    !doneRepMerge && stRepMerge.savedPending == some (.scry p0 1) && stRepMerge.departed == #[p2, p3] && !stRepMerge.rewindProposal &&
    countedLeaveDid && (gCountedLeave1.player p1).lost &&
    (gCountedLeaveDone.player p1).leftTheGame &&
    gCountedLeaveDone.pending == .scry p0 1 &&
    gDeepPend1.pending == .none &&
    (gDeepPendDone.player p0).life == (g4.player p0).life + 9 &&
    gDeepPendDone.tasks.isEmpty &&
    (gDeepOuterDone.player p0).life == (g4.player p0).life + 9 &&
    gDeepOuterDone.tasks.isEmpty
  -- (i) Unpaused mana ability with outer `.work (.gainLife p1 5)` drains outer work BEFORE `.driver (.receivePriority p2)`:
  let gManaOuter0 :=
    gMana0.changes #[.pushContinuationFrame {}, .pushTask (.work (.gainLife p1 5 (some testCause)))]
  let gManaOuterDone :=
    (gManaOuter0.finishActivateManaAbilityPostSac p2 p2Forest.id p2Forest.printed.name
      (gManaOuter0.snapshot p2Forest) #[.colorless] true (some 0) .none 0 false .none (wasPaused := false)).runUntilIdleOrPrompt 0
  mustHold "1b.repauseMergePeel" mergeAndPeelOk &&
  mustHold "1.replay" (replayOk #[gCountedLeaveDone]) &&
  mustHold "1.replay" (replayOk #[gDeepPendDone]) &&
  mustHold "1.replay" (replayOk #[gDeepOuterDone]) &&
  mustHold "1c.manaOuterPriorityDeferral" (!(gManaOuterDone.player p1).lost) &&
  mustHold "1c.manaOuterPriorityDeferral" ((gManaOuterDone.player p1).life == 5) &&
  mustHold "1c.manaOuterPriorityDeferral" (gManaOuterDone.priority == p2) &&
  mustHold "1.replay" (replayOk #[gManaOuterDone])

#guard
  let leyADef : CardDef := { name := "P42i1 LeyA", types := #[.enchantment] }
  let leyBDef : CardDef := { name := "P42i1 LeyB", types := #[.enchantment] }
  let p2Pain := (gMana0.permanentsOf p2).find? (·.name == painLandDef.name) |>.get!
  -- (ii) Unpaused mana ability when `g.tasks` already has an explicit control owner (`.driver (.receivePriority p3)`):
  let gManaOuterPrio0 :=
    (gMana0.setLifeTotal p1 20).changes #[.pushContinuationFrame {}, .pushTask (.driver (.receivePriority p3))]
  let gManaOuterPrioDone :=
    (gManaOuterPrio0.finishActivateManaAbilityPostSac p2 p2Forest.id p2Forest.printed.name
      (gManaOuterPrio0.snapshot p2Forest) #[.colorless] true (some 0) .none 0 false .none (wasPaused := false)).runUntilIdleOrPrompt 0
  -- (iii) Unpaused mana ability with suspended `.interp` (`gainLifeFixed 5` for `p1`):
  let interpWaitP1 : InterpState := {
    ctx := { controller := p1, sourceId := some p2Forest.id }
    queue := #[Instruction.gainLifeFixed 5]
    stack := #[]
  }
  let gManaTrigSeq0 :=
    gMana0.changes #[.pushContinuationFrame {}, .pushTask (.interp interpWaitP1)]
  let gManaTrigSeqDone :=
    (gManaTrigSeq0.finishActivateManaAbilityPostSac p2 p2Forest.id p2Forest.printed.name
      (gManaTrigSeq0.snapshot p2Forest) #[.colorless] true (some 0) .none 0 false .none (wasPaused := false)).runUntilIdleOrPrompt 0
  let gManaMayRes0 :=
    gMana0.changes #[
      .pushContinuationFrame { stepEnv := #[(⟨999⟩, { succeeded := true })] },
      .pushTask (.interp { interpWaitP1 with stack := #[.onBoolChoice (Instruction.gainLifeFixed 5) .noop (answer? := some true)], queue := #[] }) ]
  let gManaMayResDone :=
    (gManaMayRes0.finishActivateManaAbilityPostSac p2 p2Forest.id p2Forest.printed.name
      (gManaMayRes0.snapshot p2Forest) #[.colorless] true (some 0) .none 0 false .none (wasPaused := false)).runUntilIdleOrPrompt 0
  -- (iv) Unpaused mana ability inside an active non-empty resolution frame (`resolvingAbility := some ab.id`) during a mana prompt:
  let (gManaResFrame0, activeAb) := gMana0.allocStackAbility p2Forest p2
  let gManaResFrame1 :=
    gManaResFrame0.changes #[
      .pushContinuationFrame { resolvingAbility := some activeAb.id },
      .pending (payGen1 p2) ]
  let gManaResFrameDone :=
    gManaResFrame1.finishActivateManaAbilityPostSac p2 p2Forest.id p2Forest.printed.name
      (gManaResFrame1.snapshot p2Forest) #[.colorless] true (some 0) .none 0 false (payGen1 p2) (wasPaused := false)
  -- (v) Pain-land `Pending.chooseReplacement` pause with outer `.work (.gainLife p1 5)` on non-active `p2`:
  let gPain0 := addPermanent (addPermanent gMana0 leyADef p2 p2) leyBDef p2 p2
  let pLeyA := (gPain0.permanentsOf p2).find? (·.name == leyADef.name) |>.get!.id
  let pLeyB := (gPain0.permanentsOf p2).find? (·.name == leyBDef.name) |>.get!.id
  let pRidA : ReplacementId := { kind := .addNoncombatDamage, object := some pLeyA }
  let pRidB : ReplacementId := { kind := .multiplyDamage, object := some pLeyB }
  let gPainReady :=
    (((gPain0.createEffect
      (.replacement { id := pRidA, source := some pLeyA, controller := some p2, affectedPlayer := p2, kind := .addNoncombatDamage none 1 })
      (cause := some testCause)).createEffect
      (.replacement { id := pRidB, source := some pLeyB, controller := some p2, affectedPlayer := p2, kind := .multiplyDamage none 2 })
      (cause := some testCause)).changes #[
        .pushContinuationFrame {},
        .pushTask (.work (.gainLife p1 5 (some testCause))) ])
  let painIdx := (gPainReady.manaAbilityDefs (gPainReady.object! p2Pain.id)).findIdx? (fun d => d.damageYou > 0) |>.get!
  let gPainPaused : Game :=
    match gPainReady.activateManaAbility p2 p2Pain.id painIdx #[.colored .red] with
    | .ok g => g
    | .error e => panic! e
  let gPainResumed := mustApply gPainPaused p2 (.chooseReplacement pRidA)
  -- Pain-land inside an active `resolvingAbility` frame during `payGen1 p2` restores `payGen1 p2` without running SBAs:
  let gPainInRes0 :=
    (((gPain0.createEffect
      (.replacement { id := pRidA, source := some pLeyA, controller := some p2, affectedPlayer := p2, kind := .addNoncombatDamage none 1 })
      (cause := some testCause)).createEffect
      (.replacement { id := pRidB, source := some pLeyB, controller := some p2, affectedPlayer := p2, kind := .multiplyDamage none 2 })
      (cause := some testCause)).changes #[
        .pushContinuationFrame { resolvingAbility := some activeAb.id },
        .pending (payGen1 p2) ])
  let gPainInResPaused :=
    gPainInRes0.finishActivateManaAbilityPostSac p2 p2Pain.id p2Pain.printed.name
      (gPainInRes0.snapshot p2Pain) #[.colored .red] true (some painIdx) .none 1 false (payGen1 p2) (wasPaused := false)
  let gPainInResResumed := mustApply gPainInResPaused p2 (.chooseReplacement pRidA)
  -- (vi) `abortDepartedManaAbilityCont` when `p2` already departed while `g.tasks` holds `.work (.gainLife p1 5)`:
  let gAbortDep0 :=
    ((gMana0.record (GameEvent.playerLost gMana0.turnNumber p2 .conceded (cause := some testCause))).record
      (GameEvent.playerLeftGame gMana0.turnNumber p2 (cause := some testCause))).changes #[
        .pushContinuationFrame {},
        .pushTask (.work (.gainLife p1 5 (some testCause))) ]
  let gAbortDepDone :=
    (gAbortDep0.finishActivateManaAbilityPostSac p2 p2Forest.id p2Forest.printed.name
      (gAbortDep0.snapshot p2Forest) #[.colorless] true (some 0) .none 0 false .none (wasPaused := true)).runUntilIdleOrPrompt 0
  mustHold "1c.manaOuterPriorityDeferral" (gManaOuterPrioDone.priority == p3) &&
  mustHold "1.replay" (replayOk #[gManaOuterPrioDone]) &&
  mustHold "1c.manaOuterPriorityDeferral" (!(gManaTrigSeqDone.player p1).lost) &&
  mustHold "1c.manaOuterPriorityDeferral" ((gManaTrigSeqDone.player p1).life == 5) &&
  mustHold "1c.manaOuterPriorityDeferral" (gManaTrigSeqDone.priority == p2) &&
  mustHold "1.replay" (replayOk #[gManaTrigSeqDone]) &&
  mustHold "1c.manaOuterPriorityDeferral" (!(gManaMayResDone.player p1).lost) &&
  mustHold "1c.manaOuterPriorityDeferral" ((gManaMayResDone.player p1).life == 5) &&
  mustHold "1c.manaOuterPriorityDeferral" (gManaMayResDone.priority == p2) &&
  mustHold "1.replay" (replayOk #[gManaMayResDone]) &&
  mustHold "1c.manaOuterPriorityDeferral" (!(gManaResFrameDone.player p1).lost) &&
  mustHold "1c.manaOuterPriorityDeferral" (gManaResFrameDone.pending == payGen1 p2) &&
  mustHold "1c.manaOuterPriorityDeferral" (gManaResFrameDone.continuations.size == 1) &&
  mustHold "1c.manaOuterPriorityDeferral" (gPainPaused.queuedPriorityRecipient? == some p2) &&
  mustHold "1c.manaOuterPriorityDeferral" (!(gPainResumed.player p1).lost) &&
  mustHold "1c.manaOuterPriorityDeferral" ((gPainResumed.player p1).life == 5) &&
  mustHold "1c.manaOuterPriorityDeferral" (gPainResumed.priority == p2) &&
  mustHold "1.replay" (replayOk #[gPainPaused]) &&
  mustHold "1.replay" (replayOk #[gPainResumed]) &&
  mustHold "1c.manaOuterPriorityDeferral" (!(gPainInResResumed.player p1).lost) &&
  mustHold "1c.manaOuterPriorityDeferral" (gPainInResResumed.pending == payGen1 p2) &&
  mustHold "1c.manaOuterPriorityDeferral" (!(gAbortDepDone.player p1).lost) &&
  mustHold "1c.manaOuterPriorityDeferral" ((gAbortDepDone.player p1).life == 5) &&
  mustHold "1c.manaOuterPriorityDeferral" (gAbortDepDone.priority == p0) &&
  mustHold "1.replay" (replayOk #[gAbortDepDone])

end Part10G1

end Phase42Item1EventAlignment

section Phase42Item2EventAlignment

namespace Part10G2

private def p0 : PlayerId := ⟨0⟩

private def p2 : PlayerId := ⟨2⟩

private def p3 : PlayerId := ⟨3⟩

private def g4 :=
  (miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })).change
    (.addPlayer { id := p3, name := "Jace" })

#guard
  let p1 : PlayerId := ⟨1⟩
  let stealerDef : CardDef := { name := "P42i2 Stealer", types := #[.artifact] }
  let relicDef : CardDef := { name := "P42i2 Relic", types := #[.artifact] }
  let auraDef : CardDef := { name := "P42i2 Aura", types := #[.enchantment], subtypes := #[.aura] }
  let ltbWatcherDef : CardDef := {
    creature "P42i2 LTBWatcher" ManaCost.empty #[.cleric] 2 2 with
    triggeredAbilities := #[
      TriggeredAbility.mkTrigger (.permanentLeaves (.all #[.hasType .creature, .controlledBy .you]))
        { body := Instruction.gainLifeFixed 3 }
    ]
  }
  -- 2a. Pre-`playerLeftGame` `preLeave` `ceasedToExist` LKI + CR 603.10a trigger, departing-attachment
  --     `unattachFrom` suppression, and pre-leave dynamic `.control` combat/`.ringBearer` reconciliation
  --     without mislabeling zero-control-effect CR 800.4a exiles as CR 800.4c:
  -- (i) `o1` (`p2Stealer`, owned by `p2`) precedes `o2` (`p2Relic`, owned by `p2`, animated & controlled by `p0`
  --     via `.whileSourceOnBattlefield o1.id`), plus `o3` (`p2Bear`, owned & default-controlled by `p2`):
  let gLki0 :=
    addPermanent
      (addPermanent
        (addPermanent (addPermanent g4 ltbWatcherDef p0 p0) stealerDef p2 p2)
        relicDef p2 p2)
      bear p2 p2
  let p2Stealer := (gLki0.permanentsOf p2).find? (·.name == stealerDef.name) |>.get!
  let p2Relic := (gLki0.permanentsOf p2).find? (·.name == relicDef.name) |>.get!
  let p2PlainBear := (gLki0.permanentsOf p2).find? (·.name == bear.name) |>.get!
  let gLki1 :=
    (((gLki0.recordPutCounters p2Relic.id .charge 1 (some p0) (cause := some testCause)).createEffect
      (.layered (.objects #[p2Relic.id]) (.control p0) (.whileSourceOnBattlefield p2Stealer.id))
      (cause := some testCause)).createEffect
      (.layered (.objects #[p2Relic.id]) (.types .add #[.creature] #[.construct] #[]) (.whileSourceOnBattlefield p2Stealer.id))
      (cause := some testCause)).createEffect
      (.layered (.objects #[p2Relic.id]) (.ptSet 3 3) (.whileSourceOnBattlefield p2Stealer.id))
      (cause := some testCause)
  let preLkiEvIdx := gLki1.events.size
  let gLkiAfter := mustApply gLki1 p2 .concede
  let lkiSlice := gLkiAfter.events.extract preLkiEvIdx gLkiAfter.events.size
  let ceasedSnap? (oid : ObjectId) : Option EventObject :=
    lkiSlice.findSome? fun ev =>
      match ev.change with
      | .rules (.zone (.ceasedToExist eo)) => if eo.id == some oid then some eo else none
      | _ => none
  let relicCeased? := ceasedSnap? p2Relic.id
  let bearCeased? := ceasedSnap? p2PlainBear.id
  let preLeaveLkiOk :=
    relicCeased?.any (fun eo => eo.controller == some p0 && eo.creature && eo.power == some 3) &&
    bearCeased?.any (fun eo => eo.controller == some p2) &&
    -- Surviving `p0`'s CR 603.10a `.creatureYouControlLeaves` trigger fired and went onto the stack!
    gLkiAfter.stack.size == 1
  -- (ii) Departing-attachment `unattachFrom` suppression (`skipIds`):
  --      `hostP2` (owned by `p2`) has `auraP2` (owned by `p2`, added AFTER `hostP2`) and `auraP0` (owned by `p0`):
  let gUnatt0 :=
    addPermanent (addPermanent (addPermanent g4 bear p2 p2) auraDef p2 p2) auraDef p0 p0
  let hostP2 := (gUnatt0.permanentsOf p2).find? (·.name == bear.name) |>.get!
  let auraP2 := (gUnatt0.permanentsOf p2).find? (·.name == auraDef.name) |>.get!
  let auraP0 := (gUnatt0.permanentsOf p0).find? (·.name == auraDef.name) |>.get!
  let gUnatt1 :=
    (gUnatt0.record (GameEvent.attached gUnatt0.turnNumber (gUnatt0.snapshot auraP2) hostP2.id (cause := testCause))).record
      (GameEvent.attached gUnatt0.turnNumber (gUnatt0.snapshot auraP0) hostP2.id (cause := testCause))
  let preUnattEvIdx := gUnatt1.events.size
  let preUnattLogIdx := gUnatt1.log.size
  let gUnattAfter := mustApply gUnatt1 p2 .concede
  let unattEvents :=
    (gUnattAfter.events.extract preUnattEvIdx gUnattAfter.events.size).filterMap fun ev =>
      match ev.change with
      | .rules (.permanent (.unattached eo hostId)) => some (eo.id, hostId)
      | _ => none
  let unattLogs :=
    (gUnattAfter.log.extract preUnattLogIdx gUnattAfter.log.size).filter (·.contains "becomes unattached")
  let skipUnattachOk :=
    unattEvents == #[(some auraP0.id, hostP2.id)] &&
    unattLogs.size == 1
  -- (iii) Dynamic `.creaturesControlledBy p2` `.control p0` clears combat & `.ringBearer` on `cDyn` (`owner := p0, defaultController := p2`),
  --       while `cPlain` (`relicDef` artifact, `owner := p0, defaultController := p2`, zero control effects in Layer 2) is exiled under CR 800.4a (NOT CR 800.4c):
  let gDyn0 := addPermanent (addPermanent g4 bear p0 p2) relicDef p0 p2
  let cDyn := (gDyn0.permanentsOf p2).find? (·.name == bear.name) |>.get!
  let cPlain := (gDyn0.permanentsOf p2).find? (·.name == relicDef.name) |>.get!
  let gDyn1 :=
    (((gDyn0.createEffect (.layered (.creaturesControlledBy p2) (.control p0) .indefinite)
      (cause := some testCause)).record
      (GameEvent.designation gDyn0.turnNumber (gDyn0.snapshot cDyn) .ringBearer true (cause := testCause))).record
      (GameEvent.attacked gDyn0.turnNumber p0 (gDyn0.snapshot cDyn) p1 (cause := testCause)))
  let preDynEvIdx := gDyn1.events.size
  let preDynLogIdx := gDyn1.log.size
  let gDynAfter := mustApply gDyn1 p2 .concede
  let dynEvSlice := gDynAfter.events.extract preDynEvIdx gDynAfter.events.size
  let dynLogs := gDynAfter.log.extract preDynLogIdx gDynAfter.log.size
  let dynControlAnd8004aOk :=
    (gDynAfter.player p0).ringBearerId.isNone &&
    dynEvSlice.any (fun ev => match ev.change with | .rules (.combat (.removedFromCombat eo)) => eo.id == some cDyn.id | _ => false) &&
    (gDynAfter.followMovedToZone? cDyn.id (· == .exile)).isSome &&
    (gDynAfter.followMovedToZone? cPlain.id (· == .exile)).isSome &&
    dynLogs.any (fun s => s.contains relicDef.name && s.contains "(CR 800.4a)") &&
    !dynLogs.any (fun s => s.contains relicDef.name && s.contains "(CR 800.4c)")
  let item2aOk := preLeaveLkiOk && skipUnattachOk && dynControlAnd8004aOk
  mustHold "2a.preLeaveLkiAndUnattach" item2aOk &&
  mustHold "2.replay" (replayOk #[gLkiAfter]) &&
  mustHold "2.replay" (replayOk #[gUnattAfter]) &&
  mustHold "2.replay" (replayOk #[gDynAfter])

#guard
  let embDef : CardDef := { name := "P42i2 FraEmblem", types := #[] }
  -- 2b. Reachable `"<emblem> ends"` logging and `.commandEmblem` / `.whileInZone` expiry in `Turns.expireUntilTurnCommandEffects`:
  let gEmb0 := insertObject (addPermanent g4 bear p0 p0) embDef p2 .command (some p2)
  let embBear := (gEmb0.permanentsOf p0).find? (·.name == bear.name) |>.get!
  let embObj := (gEmb0.objects.filter (·.zone == .command))[0]!
  let gEmb1 :=
    (gEmb0.createEffect (.gameRule (.commandEmblem embObj.id) (.untilNextTurnOf p0)) (cause := some testCause)).createEffect
      (.layered (.objects #[embBear.id]) (.ptModify 2 2) (.whileInZone embObj.id .command)) (cause := some testCause)
  let gEmbAfter := gEmb1.expireUntilTurnCommandEffects p0
  let item2bOk :=
    (gEmbAfter.findObject? embObj.id).isNone &&
    gEmbAfter.activeEffects.isEmpty &&
    gEmbAfter.log.any (· == s!"{embDef.name} ends")
  mustHold "2b.reachableFraEmblemEnds" item2bOk &&
  mustHold "2.replay" (replayOk #[gEmbAfter])

#guard
  -- 2c. 2HG ending-shared-turn guard (regular & extra shared turns when `seats == #[⟨0⟩]`) and
  --     simultaneous dead-team single-batch expiry (including `.untilNextTurnOf` & `.untilEndOfNextTurnOf` copies):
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
    seed := 422
    startingPlayer := some 0
  }
  let gTeams0 : Game :=
    match Start.start cfg3Teams with
    | .ok g => (keepOpeningHands g 30).advanceStep
    | .error e => panic! e
  let gTeamsBears := addPermanent (addPermanent gTeams0 bear ⟨2⟩ ⟨2⟩) bear ⟨2⟩ ⟨2⟩
  let tbBears := (gTeamsBears.permanentsOf ⟨2⟩).filter (·.name == bear.name)
  let tb1 := tbBears[0]!
  let tb2 := tbBears[1]!
  -- (i) Regular shared turn (`activePlayer == ⟨0⟩`, `seats == #[⟨0⟩]`): Team A concedes on `⟨0⟩`:
  let gRegEffs :=
    ((((gTeamsBears.createEffect (.layered (.objects #[tb1.id]) (.copy hero) (.untilNextTurnOf ⟨1⟩))
      (cause := some testCause)).createEffect
      (.layered (.objects #[tb2.id]) (.copy hero) (.untilEndOfNextTurnOf ⟨0⟩))
      (cause := some testCause)).createEffect
      (.layered (.objects #[tb1.id]) (.ptModify 1 1) (.untilNextTurnOf ⟨0⟩))
      (cause := some testCause)).createEffect
      (.layered (.objects #[tb2.id]) (.ptModify 2 2) (.untilEndOfNextTurnOf ⟨1⟩))
      (cause := some testCause))
  let gRegConceded := mustApply gRegEffs ⟨0⟩ .concede
  -- Advance to Team B (`⟨2⟩`): Team A's current shared turn just ended, so NO `.untilNextTurnOf` / `.untilEndOfNextTurnOf` of `⟨0⟩` or `⟨1⟩` expires yet!
  let gTeamBBegan := gRegConceded.startNextTurnAndBegin
  let stillActiveOnTeamB :=
    gTeamBBegan.activePlayer == ⟨2⟩ &&
    gTeamBBegan.name (gTeamBBegan.object! tb1.id) == hero.name &&
    gTeamBBegan.name (gTeamBBegan.object! tb2.id) == hero.name &&
    gTeamBBegan.activeEffects.size == 4
  -- Finish Team B (`⟨2⟩` -> `⟨3⟩`) and Team C (`⟨4⟩` -> `⟨5⟩`), then skip dead Team A (`⟨0⟩, ⟨1⟩`) as `⟨5⟩` -> `⟨2⟩`:
  let gTeamCC1 := ((gTeamBBegan.startNextTurnAndBegin).startNextTurnAndBegin).startNextTurnAndBegin
  let preSkipEvIdx := gTeamCC1.events.size
  let gAfterDeadTeamSkip := gTeamCC1.startNextTurnAndBegin
  let skipSlice := gAfterDeadTeamSkip.events.extract preSkipEvIdx gAfterDeadTeamSkip.events.size
  let expiredBatches :=
    skipSlice.filterMap fun ev =>
      match ev.change with
      | .rules (.continuousEffect (.expired ..)) => ev.batch
      | _ => none
  let singleBatchDeadTeamOk :=
    stillActiveOnTeamB &&
    gTeamCC1.activePlayer == ⟨5⟩ &&
    gTeamCC1.activeEffects.size == 4 &&
    gAfterDeadTeamSkip.activePlayer == ⟨2⟩ &&
    gAfterDeadTeamSkip.activeEffects.isEmpty &&
    gAfterDeadTeamSkip.name (gAfterDeadTeamSkip.object! tb1.id) == bear.name &&
    gAfterDeadTeamSkip.name (gAfterDeadTeamSkip.object! tb2.id) == bear.name &&
    expiredBatches.size == 4 &&
    expiredBatches.all (· == expiredBatches[0]!)
  -- (ii) Shared EXTRA turn (`seats == #[⟨0⟩]`, `seatsExtra == true`, `extraTurns == #[⟨1⟩]`): Team A concedes on `⟨0⟩`:
  let gExPrep :=
    ((gTeamsBears.startNextTurnAndBegin).record
      (GameEvent.extraTurnAdded gTeamsBears.turnNumber ⟨0⟩ (cause := testCause))).startNextTurnAndBegin
  let gExEffs :=
    (gExPrep.createEffect (.layered (.objects #[tb1.id]) (.ptModify 1 1) (.untilNextTurnOf ⟨1⟩))
      (cause := some testCause)).createEffect
      (.layered (.objects #[tb2.id]) (.copy hero) (.untilEndOfNextTurnOf ⟨1⟩))
      (cause := some testCause)
  let gExTeamB := (mustApply gExEffs ⟨0⟩ .concede).startNextTurnAndBegin
  let extraSharedGuardOk :=
    gExPrep.activePlayer == ⟨0⟩ &&
    gExPrep.currentSharedTurnIsExtra &&
    gExPrep.extraTurnPlayers == #[⟨1⟩] &&
    gExTeamB.activePlayer == ⟨2⟩ &&
    gExTeamB.activeEffects.any (fun (_, e) => e.duration == .untilNextTurnOf ⟨1⟩) &&
    gExTeamB.name (gExTeamB.object! tb2.id) == hero.name
  -- (iii) Living teammate (`!departed` on `beginTurn`): `.untilNextTurnOf ⟨5⟩` copy ends when `⟨4⟩`'s shared turn begins,
  --       while `.untilEndOfNextTurnOf ⟨5⟩` copy stays active during that turn!
  let gLiv0 :=
    ((gTeamsBears.startNextTurnAndBegin).startNextTurnAndBegin) -- now on `⟨2⟩`
  let gLivEffs :=
    (gLiv0.createEffect (.layered (.objects #[tb1.id]) (.copy hero) (.untilNextTurnOf ⟨5⟩))
      (cause := some testCause)).createEffect
      (.layered (.objects #[tb2.id]) (.copy hero) (.untilEndOfNextTurnOf ⟨5⟩))
      (cause := some testCause)
  let gLivTeamCBegan := (gLivEffs.startNextTurnAndBegin).startNextTurnAndBegin -- `⟨2⟩` -> `⟨3⟩` -> `⟨4⟩` (teammate of `⟨5⟩`)
  let livingTeammateCopyOk :=
    gLivTeamCBegan.activePlayer == ⟨4⟩ &&
    gLivTeamCBegan.name (gLivTeamCBegan.object! tb1.id) == bear.name &&
    gLivTeamCBegan.name (gLivTeamCBegan.object! tb2.id) == hero.name
  let item2cOk := singleBatchDeadTeamOk && extraSharedGuardOk && livingTeammateCopyOk
  mustHold "2c.twoHgSharedTurnExpiry" item2cOk &&
  mustHold "2.replay" (replayOk #[gTeamBBegan]) &&
  mustHold "2.replay" (replayOk #[gAfterDeadTeamSkip]) &&
  mustHold "2.replay" (replayOk #[gExTeamB]) &&
  mustHold "2.replay" (replayOk #[gLivTeamCBegan])

end Part10G2

end Phase42Item2EventAlignment

section Phase42Item3EventAlignment

namespace Part10G3

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def p3 : PlayerId := ⟨3⟩

private def g4 :=
  (miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })).change
    (.addPlayer { id := p3, name := "Jace" })

private def srcDefA : CardDef := creature "P42i3 SrcA" ManaCost.empty #[.construct] 3 3

private def srcDefB : CardDef := creature "P42i3 SrcB" ManaCost.empty #[.construct] 3 3

private def noTrampleScope : ObjectScope := .creaturesWithout #[Keyword.trample]

#guard
  -- 3a. `durationActiveContinuouslySince`, `ZoneEvent.created` `eo.zone`, in-place `.materializeObject` guard,
  --     and pre-`events[0]` phasing helpers in `Core.lean`:
  let gCont0 :=
    addPermanent (addPermanent (addPermanent g4 bear p0 p0) srcDefA p0 p0) srcDefB p0 p0
  let phBear := (gCont0.permanentsOf p0).find? (·.name == bear.name) |>.get!
  let srcA := (gCont0.permanentsOf p0).find? (·.name == srcDefA.name) |>.get!
  let srcB := (gCont0.permanentsOf p0).find? (·.name == srcDefB.name) |>.get!
  -- Both `srcA` (on battlefield, phased in) and `srcB` (1 `.charge` counter) ARE active when `phBear` phases out at `pIdx`:
  let gCont1 :=
    (((gCont0.recordPutCounters srcB.id .charge 1 (some p0) (cause := some testCause)).createEffect
      (.layered (.objects #[phBear.id]) (.control p2) (.whileSourceOnBattlefield srcA.id))
      (cause := some testCause)).createEffect
      (.layered (.objects #[phBear.id]) (.copy srcDefB) (.whileSourceHasCounter srcB.id .charge))
      (cause := some testCause))
  let pIdx := gCont1.events.size
  let gContOut := gCont1.phaseOut (gCont1.object! phBear.id) (cause := some testCause)
  -- Toggle `srcA` out & back in, and drop `srcB` to 0 `.charge` counters & back to 1 (via `PermanentEvent.counters`
  -- so `.whileSourceHasCounter srcB.id .charge` remains in `activeEffects`) while `phBear` stays phased out:
  let gContAOut := gContOut.phaseOut (gContOut.object! srcA.id) (cause := some testCause)
  let gContAIn := gContAOut.phaseIn (gContAOut.object! srcA.id) (cause := some testCause)
  let gContBZero :=
    gContAIn.record (GameEvent.rules gContAIn.turnNumber
      (.permanent (.counters (.object (gContAIn.snapshot (gContAIn.object! srcB.id))) .charge (.removed 1) (some p0)))
      testCause)
  let gContToggled := gContBZero.recordPutCounters srcB.id .charge 1 (some p0) (cause := some testCause)
  let gContBearIn := gContToggled.phaseIn (gContToggled.object! phBear.id) (cause := some testCause)
  let contDurOk :=
    !gContToggled.durationActiveContinuouslySince (.whileSourceOnBattlefield srcA.id) (pIdx + 1) &&
    !gContToggled.durationActiveContinuouslySince (.whileSourceHasCounter srcB.id .charge) (pIdx + 1) &&
    -- While phased out, CR 702.26f ended both effects on `phBear` and CR 702.26b prevented re-application:
    gContToggled.controllerOf (gContToggled.object! phBear.id) == some p0 &&
    gContToggled.name (gContToggled.object! phBear.id) == bear.name &&
    -- Once `phBear` phases back in, both active dynamic effects apply again:
    gContBearIn.controllerOf (gContBearIn.object! phBear.id) == some p2 &&
    gContBearIn.name (gContBearIn.object! phBear.id) == srcDefB.name
  -- `ZoneEvent.created` in `.exile` (even with `phasedOut := true` on snapshot) is NOT treated as battlefield phased-out:
  let gExCr0 := insertObject g4 bear p0 .exile
  let exObj := (gExCr0.objects.filter (·.zone == .exile))[0]!
  let exSnap : EventObject := { (gExCr0.snapshot exObj) with zone := .exile, phasedOut := true }
  let gExCr1 := gExCr0.record (GameEvent.created gExCr0.turnNumber p0 exSnap (cause := testCause))
  let exileCreatedOk :=
    gExCr1.objectZoneAndPhasedOutAt? exObj.id gExCr1.events.size == some (Zone.exile, false) &&
    !gExCr1.objectWasPhasedOutAt exObj gExCr1.events.size &&
    (gExCr1.latestPhaseOutIdxOf? (gExCr1.object! exObj.id)).isNone
  -- In-place `.materializeObject` while `mBear` is already phased out does NOT advance `latestPhaseOutIdxOf?`:
  let gInPlace0 := addPermanent g4 bear p0 p0
  let mBear := (gInPlace0.permanentsOf p0).find? (·.name == bear.name) |>.get!
  let pIdxMat := gInPlace0.events.size
  let gInPlaceOut := gInPlace0.phaseOut mBear (cause := some testCause)
  let gInPlaceEff :=
    gInPlaceOut.createEffect (.layered noTrampleScope (.ptModify 4 4) .untilEndOfTurn) (cause := some testCause)
  let curMBear := gInPlaceEff.object! mBear.id
  let gInPlaceRemat := gInPlaceEff.change (.materializeObject curMBear)
  let inPlaceMatOk :=
    gInPlaceRemat.latestPhaseOutIdxOf? (gInPlaceRemat.object! mBear.id) == some pIdxMat &&
    gInPlaceRemat.power (gInPlaceRemat.object! mBear.id) == 2
  -- Pre-`events[0]` (`quiet`) phasing helpers & `phaseOutIdx? == some 0`:
  let gPreQuiet0 :=
    quiet
      ((gCont0.recordPutCounters srcB.id .charge 2 (some p0) (cause := some testCause)).phaseOut
        phBear (cause := some testCause))
  let gPreQuietPostEff :=
    gPreQuiet0.createEffect (.layered noTrampleScope (.ptModify 5 5) .untilEndOfTurn) (cause := some testCause)
  let preQuietHelpersOk :=
    gPreQuietPostEff.objectZoneAndPhasedOutAt? phBear.id 0 == some (Zone.battlefield, true) &&
    gPreQuietPostEff.objectWasPhasedOutAt (gPreQuietPostEff.object! phBear.id) 0 &&
    gPreQuietPostEff.objectCounterCountAt srcB.id .charge 0 == 2 &&
    -- Post-`events[0]` non-explicit `oneShotEffect` does NOT affect pre-`events[0]` phased-out `phBear`:
    gPreQuietPostEff.power (gPreQuietPostEff.object! phBear.id) == 2
  let item3aOk := contDurOk && exileCreatedOk && inPlaceMatOk && preQuietHelpersOk
  mustHold "3a.continuousPhasingHelpers" item3aOk &&
  mustHold "3.replay" (replayOk #[gContToggled]) &&
  mustHold "3.replay" (replayOk #[gContBearIn]) &&
  mustHold "3.replay" (replayOk #[gExCr1]) &&
  mustHold "3.replay" (replayOk #[gInPlaceRemat])

#guard
  -- 3b. `Core.hasSummoningSickness`: phased-out controller check, `leftTheGame` vs `lost`,
  --     `.whileSourceHasCounter`, and DFC `PermanentEvent.transformed`:
  -- (i) Creature phased out under `p1`'s control at start of `p0`'s turn (including `quiet` `effStartIdx? == none`),
  --     then phased in under `p0`'s static `.control p0` -> HAS summoning sickness!
  --     And creature controlled by `p0` since turn start that phases out, briefly reverts to `p1` while phased out
  --     (when `stSrc` phases out & back in), and phases in -> HAS summoning sickness!
  let gPhCtrl0 := readyControlledForTurn (addPermanent g4 bear p1 p1) p0
  let p1PhBear := (gPhCtrl0.permanentsOf p1)[0]!
  let gPhUnderP1 := gPhCtrl0.phaseOut p1PhBear (cause := some testCause)
  let gP0TurnBegan := (gPhUnderP1.record (GameEvent.turnBegan 2 p0 (extra := false)))
  let gStolenIn :=
    (gP0TurnBegan.createEffect (.layered noTrampleScope (.control p0) .indefinite)
      (cause := some (.gameRule .staticAbility))).phaseIn (gP0TurnBegan.object! p1PhBear.id) (cause := some testCause)
  let gQuietPhUnderP1 :=
    ((quiet gPhUnderP1).createEffect (.layered noTrampleScope (.control p0) .indefinite)
      (cause := some (.gameRule .staticAbility)))
  let gQuietPhIn := gQuietPhUnderP1.phaseIn (gQuietPhUnderP1.object! p1PhBear.id) (cause := some testCause)
  let gMidPh0 := addPermanent (addPermanent g4 bear p1 p1) srcDefA p0 p0
  let midBear := (gMidPh0.permanentsOf p1)[0]!
  let midSrc := (gMidPh0.permanentsOf p0).find? (·.name == srcDefA.name) |>.get!
  let gMidPh1 :=
    readyControlledForTurn
      (gMidPh0.createEffect (.layered (.objects #[midBear.id]) (.control p0) (.whileSourceOnBattlefield midSrc.id))
        (cause := some testCause)) p0
  let gMidPhOut1 := gMidPh1.phaseOut (gMidPh1.object! midBear.id) (cause := some testCause)
  let gMidPhOut2 := gMidPhOut1.phaseOut (gMidPhOut1.object! midSrc.id) (cause := some testCause)
  let gMidPhIn1 := gMidPhOut2.phaseIn (gMidPhOut2.object! midSrc.id) (cause := some testCause)
  let gMidPhToggled := gMidPhIn1.phaseIn (gMidPhIn1.object! midBear.id) (cause := some testCause)
  -- (ii) `leftTheGame` vs `lost` in historical slice (`controllerOfAt`):
  --      Between `playerLost p2` and `playerLeftGame p2`, `pl.leftTheGame` is still `false`, so `cDefP2` (`defaultController := some p2`)
  --      still has `controllerOfAt == some p2` before `playerLeftGame` and `none` after `playerLeftGame`!
  let gLostVsLeft0 := addPermanent g4 bear p0 p2
  let cDefP2 := (gLostVsLeft0.permanentsOf p2)[0]!
  let gAfterLostOnly := gLostVsLeft0.record (GameEvent.playerLost gLostVsLeft0.turnNumber p2 .conceded (cause := some testCause))
  let gAfterLeft := gAfterLostOnly.record (GameEvent.playerLeftGame gAfterLostOnly.turnNumber p2 (cause := some testCause))
  -- (iii) `.whileSourceHasCounter` Layer 2 control in `hasSummoningSickness` (created in log and pre-`events[0]` + expired):
  let gCntSick0 := addPermanent (addPermanent g4 bear p1 p1) srcDefB p0 p0
  let cntBear := (gCntSick0.permanentsOf p1)[0]!
  let cntSrc := (gCntSick0.permanentsOf p0).find? (·.name == srcDefB.name) |>.get!
  let gCntSick1 :=
    readyControlledForTurn
      ((gCntSick0.recordPutCounters cntSrc.id .charge 1 (some p0) (cause := some testCause)).createEffect
        (.layered (.objects #[cntBear.id]) (.control p0) (.whileSourceHasCounter cntSrc.id .charge))
        (cause := some testCause)) p0
  let cntReadyBefore := !gCntSick1.hasSummoningSickness (gCntSick1.object! cntBear.id)
  let gCntToggled :=
    (gCntSick1.recordRemoveCounters cntSrc.id .charge 1 (some p0) (cause := some testCause)).recordPutCounters
      cntSrc.id .charge 1 (some p0) (cause := some testCause)
  -- Pre-`events[0]` `.whileSourceHasCounter` `.control p1` effect on `p0`'s creature that toggles on mid-turn and then expires:
  let gPreCnt0 :=
    quiet
      (readyControlledForTurn
        ((addPermanent (addPermanent g4 bear p0 p0) srcDefB p0 p0)) p0)
  let preCntBearId := (gPreCnt0.permanentsOf p0).find? (·.name == bear.name) |>.get!.id
  let preCntSrcId := (gPreCnt0.permanentsOf p0).find? (·.name == srcDefB.name) |>.get!.id
  let gPreCnt1 :=
    quiet
      (gPreCnt0.createEffect
        (.layered (.objects #[preCntBearId]) (.control p1) (.whileSourceHasCounter preCntSrcId .charge))
        (cause := some testCause))
  let preCntReadyBefore := !gPreCnt1.hasSummoningSickness (gPreCnt1.object! preCntBearId)
  let gPreCntTurnedOn := gPreCnt1.recordPutCounters preCntSrcId .charge 1 (some p0) (cause := some testCause)
  let (gPreCntExpired, _) := gPreCntTurnedOn.move preCntSrcId (.graveyard p0) none
  -- (iv) DFC `PermanentEvent.transformed` in `hasSummoningSickness`:
  --      Front face has `trample := false` (stolen by `noTrampleScope` `.control p0`), back face has `trample := true` (reverts to `p1`!):
  let dfcBackTrample : CardDef := { bear with name := "P42i3 TrampleBack", keywords := #[Keyword.trample] }
  let dfcFrontNoTrample : CardDef := { bear with name := "P42i3 PlainFront", otherFace := some dfcBackTrample }
  let gDfc0 :=
    readyControlledForTurn
      ((addPermanent g4 dfcFrontNoTrample p1 p1).createEffect
        (.layered noTrampleScope (.control p0) .indefinite) (cause := some (.gameRule .staticAbility))) p0
  let dfcId := (gDfc0.permanentsOf p0).find? (·.name == dfcFrontNoTrample.name) |>.get!.id
  let dfcReadyBefore := !gDfc0.hasSummoningSickness (gDfc0.object! dfcId)
  let gDfcBackAndForth :=
    (gDfc0.transformPermanent p0 (some dfcId) (cause := some testCause)).transformPermanent
      p0 (some dfcId) (cause := some testCause)
  let item3bOk :=
    gStolenIn.hasSummoningSickness (gStolenIn.object! p1PhBear.id) &&
    gQuietPhIn.hasSummoningSickness (gQuietPhIn.object! p1PhBear.id) &&
    gMidPhToggled.hasSummoningSickness (gMidPhToggled.object! midBear.id) &&
    gAfterLostOnly.controllerOf (gAfterLostOnly.object! cDefP2.id) == some p2 &&
    gAfterLeft.controllerOf (gAfterLeft.object! cDefP2.id) == none &&
    cntReadyBefore && gCntToggled.hasSummoningSickness (gCntToggled.object! cntBear.id) &&
    preCntReadyBefore &&
    gPreCntExpired.activeEffects.isEmpty &&
    gPreCntExpired.controllerOf (gPreCntExpired.object! preCntBearId) == some p0 &&
    gPreCntExpired.hasSummoningSickness (gPreCntExpired.object! preCntBearId) &&
    dfcReadyBefore && gDfcBackAndForth.hasSummoningSickness (gDfcBackAndForth.object! dfcId)
  mustHold "3b.summoningSicknessHistorical" item3bOk &&
  mustHold "3.replay" (replayOk #[gStolenIn]) &&
  mustHold "3.replay" (replayOk #[gMidPhToggled]) &&
  mustHold "3.replay" (replayOk #[gAfterLeft]) &&
  mustHold "3.replay" (replayOk #[gCntToggled]) &&
  mustHold "3.replay" (replayOk #[gDfcBackAndForth])

#guard
  -- 3c. `Phasing.phaseInControlled` historical `Core.controllerOfAt` lookup:
  --     (i) `matStealId` materialized phased out while controlled by `p1` via `p1`'s `srcDefA` (which leaves when `p1` concedes,
  --         so current `g.controllerOf` is `some p0` and `appliedControlEffectIds` is empty!), PLUS a later `.control p2` effect
  --         created AFTER `matStealId` arrived phased out;
  --     (ii) `preId` already phased out under `p1`'s `.whileSourceOnBattlefield p0Src.id` control before `events[0]` (`quiet`),
  --          plus `concedePreId` & `revPreId` exercising real `concede` (`ctrlEids` expiration of pre-log `.control p1` effects
  --          with both earlier and later surviving pre-log `.control p2` timestamps)!
  let gHist0 := addPermanent g4 srcDefA p1 p1
  let p1Src := (gHist0.permanentsOf p1)[0]!
  let gHist1 :=
    gHist0.createEffect (.layered noTrampleScope (.control p1) (.whileSourceOnBattlefield p1Src.id))
      (cause := some (.gameRule .staticAbility))
  let gHist2 :=
    insertObject gHist1 bear p0 .battlefield (some p0) { summoningSick := false, phasedOut := true }
  let matStealId := gHist2.objects.back!.id
  -- Create a LATER static `.control p2` after `matStealId` arrived phased out, and emit an in-place `.materializeObject` while phased out:
  let gHist3 :=
    gHist2.createEffect (.layered (.objects #[matStealId]) (.control p2) .indefinite)
      (cause := some (.gameRule .staticAbility))
  let curMatSteal := gHist3.object! matStealId
  let gHist4 := gHist3.change (.materializeObject curMatSteal)
  let gHistAfterP1Concede := (mustApply gHist4 p1 .concede).startNextTurnAndBegin
  -- Pre-`events[0]` (`quiet`) phased-out permanent controlled at `evLen = 0` by `p1` via `.whileSourceOnBattlefield p0Src.id`,
  -- then `p0Src` phases out after `events[0]`:
  let gPre0 := addPermanent (addPermanent g4 bear p0 p0) srcDefA p0 p0
  let preId := (gPre0.permanentsOf p0).find? (·.name == bear.name) |>.get!.id
  let p0SrcId := (gPre0.permanentsOf p0).find? (·.name == srcDefA.name) |>.get!.id
  let gPre1 :=
    quiet
      ((gPre0.createEffect (.layered (.objects #[preId]) (.control p1) (.whileSourceOnBattlefield p0SrcId))
        (cause := some testCause)).phaseOut (gPre0.object! preId) (cause := some testCause))
  let gPreSrcOut := gPre1.phaseOut (gPre1.object! p0SrcId) (cause := some testCause)
  let gPreExpiredAndSkip := (mustApply gPreSrcOut p1 .concede).startNextTurnAndBegin
  -- Real `concede p1` (`ctrlEids` expiration) on a quiet position where `concedePreId` had an earlier `.control p2`
  -- and a later `.control p1` before `events[0]`, and `revPreId` had an earlier `.control p1` and a later `.control p2`:
  let gRealPre0 := addPermanent (addPermanent g4 bear p0 p0) hero p0 p0
  let concedePreId := (gRealPre0.permanentsOf p0).find? (·.name == bear.name) |>.get!.id
  let revPreId := (gRealPre0.permanentsOf p0).find? (·.name == hero.name) |>.get!.id
  let gRealPre1 :=
    quiet
      ((((((gRealPre0.createEffect (.layered (.objects #[concedePreId]) (.control p2) .indefinite)
            (cause := some testCause)).createEffect
          (.layered (.objects #[concedePreId]) (.control p1) .indefinite)
          (cause := some testCause)).createEffect
        (.layered (.objects #[revPreId]) (.control p1) .indefinite)
        (cause := some testCause)).createEffect
      (.layered (.objects #[revPreId]) (.control p2) .indefinite)
      (cause := some testCause)).phaseOut (gRealPre0.object! concedePreId) (cause := some testCause)).phaseOut
      (gRealPre0.object! revPreId) (cause := some testCause))
  let gAfterRealConcede := mustApply gRealPre1 p1 .concede
  let gAfterRealConcedeSkip := gAfterRealConcede.startNextTurnAndBegin
  let item3cOk :=
    gHistAfterP1Concede.activePlayer == p2 &&
    !(gHistAfterP1Concede.object! matStealId).status.phasedOut &&
    gPreSrcOut.controllerOf (gPreSrcOut.object! preId) == some p0 &&
    (gPreSrcOut.object! preId).status.phasedOutController == some p1 &&
    gPreExpiredAndSkip.activePlayer == p2 &&
    !(gPreExpiredAndSkip.object! preId).status.phasedOut &&
    !gAfterRealConcede.activeEffects.any (fun (_, s) => s == .layered (.objects #[concedePreId]) (.control p1) .indefinite) &&
    gAfterRealConcede.controllerOf (gAfterRealConcede.object! concedePreId) == some p2 &&
    (gAfterRealConcede.object! concedePreId).status.phasedOutController == some p1 &&
    (gAfterRealConcede.object! revPreId).status.phasedOutController == some p2 &&
    gAfterRealConcedeSkip.activePlayer == p2 &&
    !(gAfterRealConcedeSkip.object! concedePreId).status.phasedOut
  mustHold "3c.phaseInHistoricalCtrl" item3cOk &&
  mustHold "3.replay" (replayOk #[gHistAfterP1Concede])

end Part10G3

end Phase42Item3EventAlignment

section Phase42Item4EventAlignment

namespace Part10G4

private def p0 : PlayerId := ⟨0⟩

private def g2 := miniAfterDraw

private def canAct0 (g0 : Game) (oid : ObjectId) : Bool :=
  let o := g0.object! oid
  g0.canActivate p0 o (g0.activatedAbilitiesOf o)[0]!

private def stillPayable (g0 : Game) : Bool :=
  g0.sourceStillPayable g0.proposedSpell.get!

-- 4b. `removeStoryCounter`, `removeIndestructibleCounter`, and graveyard/hand cost-zone legality
--     in `Activation.validateActivation` (`canActivate`) & `Choices.sourceStillPayable`:
private def storyCardDef : CardDef := {
  name := "P42i4 StorySaga"
  types := #[.enchantment]
  activatedAbilities := #[{
    cost := CostSpec.ofItems #[.mana (ManaCost.ofGeneric 1), .removeCounters (.exact 1) (some .story) .self]
    effect := Effect.gainLife 1
  }]
}

private def indCardDef : CardDef := {
  creature "P42i4 ArwenLike" ManaCost.empty #[.elf, .noble] 2 2 with
  activatedAbilities := #[{
    cost := CostSpec.ofItems #[.mana (ManaCost.ofGeneric 1), .removeCounters (.exact 1) (some .indestructible) .self]
    effect := Effect.gainLife 1
  }]
}

private def gCntAct0 := (addPermanent (addPermanent g2 storyCardDef p0 p0) indCardDef p0 p0).addMana p0 .colorless 2

private def storyObj := (gCntAct0.permanentsOf p0).find? (·.name == storyCardDef.name) |>.get!

private def indObj := (gCntAct0.permanentsOf p0).find? (·.name == indCardDef.name) |>.get!

private def gCntActWith :=
  (gCntAct0.recordPutCounters storyObj.id .story 1 (some p0) (cause := some testCause)).recordPutCounters
    indObj.id .indestructible 1 (some p0) (cause := some testCause)

private def gStoryProp := mustApply gCntActWith p0 (.activate storyObj.id 0)

#guard
  -- 4a. Resolving stack-object `abId` (`g.resolvingAbility <|> g.resolvingSpell`) before `resolvingForObj` (`o.sourceId`)
  --     in `ResolutionChoices` `.mayPayPickThen`:
  --     Push `.proposalScope`, record a same-checkpoint `.costPayment .tap p0 (some dorkObj.id)`, untap `dorkObj`,
  --     and resolve `.mayPayPickThen .tapUntappedCreature` under `resolvingAbility := some trigAb.id` (whose `o.sourceId == some dorkObj.id`!)
  --     and under `resolvingSpell := some spellObj.id`:
  let gAb0 := readyControlledForTurn (addPermanent g2 bear p0 p0) p0
  let dorkObj := (gAb0.permanentsOf p0).find? (·.name == bear.name) |>.get!
  let gSameCkptTap :=
    setTapped
      ((gAb0.pushProposalScope p0 .activatedAbility).becomeTapped dorkObj
        (cause := some (.costPayment .tap p0 (some dorkObj.id))))
      dorkObj.id false
  let (gWithTrigAb, trigAb) := gSameCkptTap.allocStackAbility (gSameCkptTap.object! dorkObj.id) p0
  let preAbTapEvIdx := gWithTrigAb.events.size
  let tapCrPick : CostPick := .custom CostSpec.tapUntappedCreature.items[0]!
  let tapPickChoice : ResolutionChoice :=
    .chooseObjects {
      prompt := s!"may {tapCrPick.phrase}, or decline"
      policy := .costPick tapCrPick (some dorkObj.id) (canDecline := true)
      defaultPick := .decline
      action := .payPickThen tapCrPick (Instruction.gainLifeFixed 2) (some dorkObj.id)
    }
  let gFraAbPrompt :=
    gWithTrigAb.changes #[
      .pushContinuationFrame { resolvingAbility := some trigAb.id },
      .pending (.resolutionChoice p0 tapPickChoice) ]
  let gFraAbPaid := mustApply gFraAbPrompt p0 (.choosePermanents #[dorkObj.id])
  let abTappedForTrigId :=
    (gFraAbPaid.events.extract preAbTapEvIdx gFraAbPaid.events.size).any fun ev =>
      match ev with
      | .rules _ (.permanent (.tapped snap true)) (.costPayment .tap q (some fid)) _ =>
        snap.id == some dorkObj.id && q == p0 && fid == trigAb.id && fid != dorkObj.id
      | _ => false
  let gSpellBase := setTapped gSameCkptTap dorkObj.id false
  let gSpellIns := insertObject gSpellBase bear p0 .stack (some p0)
  let spellObj := (gSpellIns.objects.filter (·.zone == .stack)).back!
  let preSpTapEvIdx := gSpellIns.events.size
  let gFraSpPrompt :=
    gSpellIns.changes #[
      .pushContinuationFrame { resolvingSpell := some spellObj.id },
      .pending (.resolutionChoice p0 tapPickChoice) ]
  let gFraSpPaid := mustApply gFraSpPrompt p0 (.choosePermanents #[dorkObj.id])
  let spTappedForSpellId :=
    (gFraSpPaid.events.extract preSpTapEvIdx gFraSpPaid.events.size).any fun ev =>
      match ev with
      | .rules _ (.permanent (.tapped snap true)) (.costPayment .tap q (some fid)) _ =>
        snap.id == some dorkObj.id && q == p0 && fid == spellObj.id && fid != dorkObj.id
      | _ => false
  let item4aOk :=
    abTappedForTrigId && (gFraAbPaid.object! dorkObj.id).status.tapped && gFraAbPaid.pending == .none &&
    spTappedForSpellId && (gFraSpPaid.object! dorkObj.id).status.tapped && gFraSpPaid.pending == .none
  let zeroCountersRejected :=
    !canAct0 gCntAct0 storyObj.id &&
    (gCntAct0.activateAbility p0 storyObj.id 0).toOption.isNone &&
    !canAct0 gCntAct0 indObj.id &&
    (gCntAct0.activateAbility p0 indObj.id 0).toOption.isNone
  let withCountersAllowed :=
    canAct0 gCntActWith storyObj.id &&
    canAct0 gCntActWith indObj.id
  mustHold "4a.mayPayPickStackAbId" item4aOk &&
  mustHold "4.replay" (replayOk #[gFraAbPaid]) &&
  mustHold "4.replay" (replayOk #[gFraSpPaid]) &&
  mustHold "4b.counterAndZoneCostLegality" zeroCountersRejected &&
  mustHold "4b.counterAndZoneCostLegality" withCountersAllowed &&
  mustHold "4b.counterAndZoneCostLegality" (stillPayable gStoryProp)

#guard
  let gyExileCardDef : CardDef := {
    name := "P42i4 GyRelic"
    types := #[.artifact]
    activatedAbilities := #[{
      cost := CostSpec.ofItems #[.mana (ManaCost.ofGeneric 1), .exile (.exact 1) .yourGraveyard .self]
      effect := Effect.gainLife 2
    }]
  }
  let handDiscCardDef : CardDef := {
    creature "P42i4 Channeler" ManaCost.empty #[.spirit] 2 2 with
    activatedAbilities := #[{
      cost := CostSpec.ofItems #[.mana (ManaCost.ofGeneric 1), .discard (.exact 1) .self]
      effect := Effect.gainLife 2
    }]
  }
  let handExileCardDef : CardDef := {
    creature "P42i4 HandExiler" ManaCost.empty #[.elemental] 2 2 with
    activatedAbilities := #[{
      cost := CostSpec.ofItems #[.mana (ManaCost.ofGeneric 1), .exile (.exact 1) .yourHand .self]
      effect := Effect.gainLife 2
    }]
  }
  let gStoryLostCnt := gStoryProp.recordRemoveCounters storyObj.id .story 1 (some p0) (cause := some testCause)
  let gStoryActivated := mustApply gStoryProp p0 .pay
  let gIndProp := mustApply gCntActWith p0 (.activate indObj.id 0)
  let gIndLostCnt := gIndProp.recordRemoveCounters indObj.id .indestructible 1 (some p0) (cause := some testCause)
  let gIndActivated := mustApply gIndProp p0 .pay
  -- Zone-cost legality across `.battlefield`, `.graveyard`, and `.hand` + `Choices.sourceStillPayable`:
  let gZones0 :=
    (insertObject
      (insertObject
        (insertObject
          (addPermanent
            (addPermanent (addPermanent g2 gyExileCardDef p0 p0) handDiscCardDef p0 p0)
            handExileCardDef p0 p0)
          gyExileCardDef p0 (.graveyard p0))
        handDiscCardDef p0 (.hand p0))
      handExileCardDef p0 (.hand p0)).addMana p0 .colorless 3
  let bfGyObj := (gZones0.permanentsOf p0).find? (·.name == gyExileCardDef.name) |>.get!
  let bfDiscObj := (gZones0.permanentsOf p0).find? (·.name == handDiscCardDef.name) |>.get!
  let bfHexObj := (gZones0.permanentsOf p0).find? (·.name == handExileCardDef.name) |>.get!
  let gyId := (gZones0.player p0).graveyard.back!
  let handIds := (gZones0.player p0).hand
  let handDiscId := handIds.find? (fun oid => (gZones0.object! oid).name == handDiscCardDef.name) |>.get!
  let handExileId := handIds.find? (fun oid => (gZones0.object! oid).name == handExileCardDef.name) |>.get!
  let wrongZonesRejected :=
    !canAct0 gZones0 bfGyObj.id &&
    !canAct0 gZones0 bfDiscObj.id &&
    !canAct0 gZones0 bfHexObj.id &&
    (gZones0.activateAbility p0 bfGyObj.id 0).toOption.isNone &&
    (gZones0.activateAbility p0 bfDiscObj.id 0).toOption.isNone &&
    (gZones0.activateAbility p0 bfHexObj.id 0).toOption.isNone
  let rightZonesAllowed :=
    canAct0 gZones0 gyId &&
    canAct0 gZones0 handDiscId &&
    canAct0 gZones0 handExileId
  -- Propose `.activate` (pauses at `.pay` for `{1}`), check `sourceStillPayable` before & if moved out of zone, then pay `{1}`:
  let gGyProposed := mustApply gZones0 p0 (.activate gyId 0)
  let (gGyMovedAway, _) := gGyProposed.move gyId .exile none (cause := some testCause)
  let gGyPaid := mustApply gGyProposed p0 .pay
  let gHandDiscProposed := mustApply gZones0 p0 (.activate handDiscId 0)
  let (gHandDiscMovedAway, _) := gHandDiscProposed.move handDiscId .exile none (cause := some testCause)
  let gHandDiscPaid := mustApply gHandDiscProposed p0 .pay
  let gHandExileProposed := mustApply gZones0 p0 (.activate handExileId 0)
  let (gHandExileMovedAway, _) := gHandExileProposed.move handExileId (.graveyard p0) none (cause := some testCause)
  let gHandExilePaid := mustApply gHandExileProposed p0 .pay
  mustHold "4b.counterAndZoneCostLegality" (!stillPayable gStoryLostCnt) &&
  mustHold "4b.counterAndZoneCostLegality" ((gStoryActivated.object! storyObj.id).status.story == 0) &&
  mustHold "4b.counterAndZoneCostLegality" (gStoryActivated.stack.size == 1) &&
  mustHold "4.replay" (replayOk #[gStoryActivated]) &&
  mustHold "4b.counterAndZoneCostLegality" (stillPayable gIndProp) &&
  mustHold "4b.counterAndZoneCostLegality" (!stillPayable gIndLostCnt) &&
  mustHold "4b.counterAndZoneCostLegality" ((gIndActivated.object! indObj.id).status.indestructibleCounters == 0) &&
  mustHold "4b.counterAndZoneCostLegality" (gIndActivated.stack.size == 1) &&
  mustHold "4.replay" (replayOk #[gIndActivated]) &&
  mustHold "4b.counterAndZoneCostLegality" wrongZonesRejected &&
  mustHold "4b.counterAndZoneCostLegality" rightZonesAllowed &&
  mustHold "4b.counterAndZoneCostLegality" (stillPayable gGyProposed) &&
  mustHold "4b.counterAndZoneCostLegality" (!stillPayable gGyMovedAway) &&
  mustHold "4b.counterAndZoneCostLegality" ((gGyPaid.followMovedToZone? gyId (· == .exile)).isSome) &&
  mustHold "4b.counterAndZoneCostLegality" (gGyPaid.stack.size == 1) &&
  mustHold "4.replay" (replayOk #[gGyProposed]) &&
  mustHold "4.replay" (replayOk #[gGyPaid]) &&
  mustHold "4b.counterAndZoneCostLegality" (stillPayable gHandDiscProposed) &&
  mustHold "4b.counterAndZoneCostLegality" (!stillPayable gHandDiscMovedAway) &&
  mustHold "4b.counterAndZoneCostLegality" ((gHandDiscPaid.followMovedToZone? handDiscId (· == .graveyard p0)).isSome) &&
  mustHold "4b.counterAndZoneCostLegality" (gHandDiscPaid.stack.size == 1) &&
  mustHold "4.replay" (replayOk #[gHandDiscPaid]) &&
  mustHold "4b.counterAndZoneCostLegality" (stillPayable gHandExileProposed) &&
  mustHold "4b.counterAndZoneCostLegality" (!stillPayable gHandExileMovedAway) &&
  mustHold "4b.counterAndZoneCostLegality" ((gHandExilePaid.followMovedToZone? handExileId (· == .exile)).isSome) &&
  mustHold "4b.counterAndZoneCostLegality" (gHandExilePaid.stack.size == 1) &&
  mustHold "4.replay" (replayOk #[gHandExilePaid])

end Part10G4

end Phase42Item4EventAlignment

section Phase43Item1EventAlignment

namespace Part10G5

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def p3 : PlayerId := ⟨3⟩

private def g4 :=
  (miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })).change
    (.addPlayer { id := p3, name := "Jace" })

private def legBearDef : CardDef := { bear with supertypes := #[.legendary] }

private def fragileLordDef : CardDef := creature "P43i1 FragileLord" ManaCost.empty #[.wizard] 1 0

#guard
  let shockBearDef : CardDef := { bear with staticAbilities := #[.entersTappedUnlessPayLife 2] }
  -- 1a. Dismissed-batch SBA flushing in `concede` (`concedeTail` preserving non-active `savedPriority`),
  --     `queuedLinkedExile` re-pause (`newBid != origBid`) under `checkSBACountedWithLeaves` vs `runSbaFixpointCore`,
  --     and LIFO `Game.tasks` ordering across `checkSBACounted`:
  -- (i) `concede` on a stale paused batch (`.chooseLegend p2 ...` with non-active `.driver (.receivePriority p3)`
  --     and `.sbaFixpoint` on `g.tasks`): `p2` conceding flushes the dismissed batch,
  --     runs SBAs (killing 1/0 `fragileLordDef`), and grants priority to `p3` (NOT `p0`)!
  let gP2LegPaused :=
    (addPermanent (addPermanent g4 legBearDef p2 p2) legBearDef p2 p2).receivePriority p3
  let gWithZeroToughness := addPermanent gP2LegPaused fragileLordDef p0 p0
  let zeroToughId := (gWithZeroToughness.permanentsOf p0).find? (·.name == fragileLordDef.name) |>.get!.id
  let gAfterP2Concede := mustApply gWithZeroToughness p2 .concede
  let concedeFlushOk :=
    gP2LegPaused.queuedPriorityRecipient? == some p3 &&
    gAfterP2Concede.currentBatch.isNone &&
    gAfterP2Concede.pending == .none &&
    (gAfterP2Concede.followMovedToZone? zeroToughId (· == .graveyard p0)).isSome &&
    gAfterP2Concede.priority == p3
  -- (ii) `queuedLinkedExile` `newBid != origBid` re-pause in `checkSBACountedWithLeaves` vs `runSbaFixpointCore`:
  --      Pause on a 2-copy legend batch `origQBid` for `p0`, queue an exiled creature `exBear` (`entersTappedUnlessPayLife := some 2`)
  --      in `queuedLinkedExile`, chain `.gainLife p1 5` after `.closeBatch`, set `p1` at 0 life, and exile one legend copy
  --      so `origQBid` flushes and `returnQueuedLinkedExile` re-pauses on `newBid != origQBid`:
  let gQBase0 :=
    insertObject
      (addPermanent (addPermanent g4 legBearDef p0 p0) legBearDef p0 p0)
      shockBearDef p0 .exile
  let exBearId := (gQBase0.objects.filter (·.zone == .exile))[0]!.id
  let gQPaused0 := gQBase0.checkSBA
  let origQBid := gQPaused0.currentBatch.get!.1
  let qLegId0 := match gQPaused0.pending with | .chooseLegend _ _ ids => ids[0]! | _ => ⟨999999⟩
  let gQQueued :=
    ((gQPaused0.change (.queueLinkedExile #[exBearId])).chainWork
      (.gainLife p1 5 (some testCause))).setLifeTotal p1 0
  let payGen1 (q : PlayerId) : Pending :=
    .resolutionChoice q (.chooseBool "may pay {1}"
      (cost? := some (CostSpec.ofGeneric 1))
      (defaultAns := .payManaForAgent) (kind := .interp true none))
  let (gQInv, _) := gQQueued.move qLegId0 .exile none (cause := some testCause) (suppressInteractive := true)
  let (gQRepFalse, qDidFalse, qDepFalse) :=
    gQInv.checkSBACountedWithLeaves
      (savedIn := some (payGen1 p0)) (departedIn := #[p2])
  let newQBid := gQRepFalse.currentBatch.get!.1
  let qRidFalse := match gQRepFalse.pending with | .chooseReplacement _ rids => rids[0]! | _ => { kind := .entersTappedDeclinePayLife }
  let gQRepFalseDone := mustApply gQRepFalse p0 (.chooseReplacement qRidFalse)
  let (gQRepTrue, stQTrue, doneQTrue) :=
    gQInv.runSbaFixpointCore
      { savedPending := some (payGen1 p0), departed := #[p2], deferRestore := true }
  let qRidTrue := match gQRepTrue.pending with | .chooseReplacement _ rids => rids[0]! | _ => { kind := .entersTappedDeclinePayLife }
  let gQRepTrueDone := mustApply gQRepTrue p0 (.chooseReplacement qRidTrue)
  let gQRepTrueDrained := gQRepTrueDone.drainPendingContinuations
  let queuedRepauseOk :=
    qDidFalse && qDepFalse == #[p2] &&
    newQBid != origQBid &&
    (match gQRepFalse.pending with | .chooseReplacement q _ => q == p0 | _ => false) &&
    -- `checkSBACountedWithLeaves`: `.sbaFixpoint` ran right after `newQBid` closed (ahead of `.gainLife p1 5`), so `p1` left and `payGen1` restored:
    (gQRepFalseDone.player p1).leftTheGame &&
    gQRepFalseDone.pending == payGen1 p0 &&
    -- `runSbaFixpointCore` (`deferRestore := true`): `.sbaFixpoint` was NOT pushed above `.gainLife p1 5`, so `.gainLife p1 5` saved `p1` at 5 life:
    !doneQTrue && stQTrue.savedPending == some (payGen1 p0) &&
    !(gQRepTrueDone.player p1).leftTheGame &&
    !(gQRepTrueDrained.player p1).leftTheGame &&
    (gQRepTrueDrained.player p1).life == 5
  mustHold "1a.concedeFlushRepauseAndOrder" concedeFlushOk &&
  mustHold "1.replay" (replayOk #[gAfterP2Concede]) &&
  mustHold "1a.concedeFlushRepauseAndOrder" queuedRepauseOk &&
  mustHold "1.replay" (replayOk #[gQRepFalse]) &&
  mustHold "1.replay" (replayOk #[gQRepFalseDone]) &&
  mustHold "1.replay" (replayOk #[gQRepTrueDone]) &&
  mustHold "1.replay" (replayOk #[gQRepTrueDrained])

#guard
  -- (iii) `checkSBACounted` with pre-existing lost player `p1` / 0-toughness `fragileLordDef` + LIFO `Game.tasks` ordering:
  let gPreLost0 :=
    (g4.record (GameEvent.playerLost g4.turnNumber p1 .conceded (cause := some testCause))).changes #[
      .pending (.chooseLegend p0 "Stale" #[⟨999999⟩]),
      .pushContinuationFrame {},
      .pushTask (.work (.gainLife p0 4 (some testCause))),
      .pushTask (.sbaFixpoint {}) ]
  let (gPreLost1, _) := gPreLost0.checkSBACounted
  let gPreLostDone := gPreLost1.drainPendingContinuations
  let gPeelSba0 :=
    (addPermanent g4 fragileLordDef p0 p0).changes #[
      .pending (.chooseLegend p0 "Stale" #[⟨999999⟩]),
      .pushContinuationFrame {},
      .pushTask (.work (.gainLife p0 6 (some testCause))),
      .pushTask (.sbaFixpoint {}) ]
  let (gPeelSba1, peelSbaDid) := gPeelSba0.checkSBACounted
  -- `peelSbaDid == true` (`fragileLordDef` died), and `.sbaFixpoint {}` remains ahead of `.gainLife p0 6`:
  let gPeelSbaDone := gPeelSba1.drainPendingContinuations
  -- LIFO task stack ordering (`+2` -> `+3` -> `+5` after `.sbaFixpoint {}`):
  let gOrder0 :=
    g4.changes #[
      .pending (.chooseLegend p0 "Stale" #[⟨999999⟩]),
      .pushContinuationFrame {},
      .pushTask (.work (.gainLife p0 5 (some testCause))),
      .pushTask (.work (.gainLife p0 3 (some testCause))),
      .pushTask (.work (.gainLife p0 2 (some testCause))),
      .pushTask (.sbaFixpoint {}) ]
  let preOrdEvIdx := gOrder0.events.size
  let gOrderDone := (gOrder0.checkSBA).drainPendingContinuations
  let ordGains :=
    (gOrderDone.events.extract preOrdEvIdx gOrderDone.events.size).filterMap fun ev =>
      match ev.change with
      | .rules (.life (.gained q amt)) => if q == p0 then some amt else none
      | _ => none
  let rechainingAndOrderOk :=
    (gPreLostDone.player p1).leftTheGame &&
    (gPreLostDone.player p0).life == (g4.player p0).life + 4 &&
    peelSbaDid &&
    gPeelSba1.tasks.back? == some (.sbaFixpoint {}) &&
    (gPeelSbaDone.player p0).life == (g4.player p0).life + 6 &&
    ordGains == #[2, 3, 5]
  mustHold "1a.concedeFlushRepauseAndOrder" rechainingAndOrderOk &&
  mustHold "1.replay" (replayOk #[gPreLostDone]) &&
  mustHold "1.replay" (replayOk #[gPeelSbaDone]) &&
  mustHold "1.replay" (replayOk #[gOrderDone])

#guard
  let nonAttGrantorDef : CardDef := { name := "P43i1 RelicGrantor", types := #[.artifact] }
  let attGrantorDef : CardDef := { name := "P43i1 EqGrantor", types := #[.artifact], subtypes := #[.equipment] }
  -- 1b. `Leaving.preBatchLegendSnapshotValid` & `normalizePendingLegendChoice`:
  --     (i) 2-group snapshot-backed SBA sweep (`fragileLordDef` dies granting `.legendary` to both 2 bears and 2 heroes):
  --         answering `keepLegend` for Group 1 puts Group 1's other copy into the graveyard after `startIdx`, which MUST NOT
  --         invalidate Group 2's snapshot-backed `.chooseLegend` prompt!
  let gSnap2Grp0 :=
    addPermanent
      (addPermanent
        (addPermanent (addPermanent (addPermanent g4 bear p0 p0) bear p0 p0) hero p0 p0)
        hero p0 p0)
      fragileLordDef p0 p0
  let s2Bears := ((gSnap2Grp0.permanentsOf p0).filter (·.name == bear.name)).map (·.id)
  let s2Heroes := ((gSnap2Grp0.permanentsOf p0).filter (·.name == hero.name)).map (·.id)
  let s2Lord := (gSnap2Grp0.permanentsOf p0).find? (·.name == fragileLordDef.name) |>.get!
  let gSnap2GrpPaused1 :=
    (gSnap2Grp0.createEffect
      (.layered (.objects (s2Bears ++ s2Heroes)) (.types .add #[] #[] #[.legendary]) (.whileSourceOnBattlefield s2Lord.id))
      (cause := some testCause)).checkSBA
  let (grp1Name, grp1Ids) :=
    match gSnap2GrpPaused1.pending with | .chooseLegend _ nm ids => (nm, ids) | _ => ("", #[])
  let expectedGrp2Name := if grp1Name == bear.name then hero.name else bear.name
  let gSnap2GrpPaused2 := mustApply gSnap2GrpPaused1 p0 (.keepLegend grp1Ids[0]!)
  let grp2KeepId := match gSnap2GrpPaused2.pending with | .chooseLegend _ _ ids => ids[0]! | _ => ⟨999999⟩
  let gSnap2GrpDone := mustApply gSnap2GrpPaused2 p0 (.keepLegend grp2KeepId)
  --     (ii) 3-copy narrowing (`#[b1, b2, b3]` -> `#[b2, b3]`): both snapshot-backed on `p2` departure AND printed-legendary
  --          via `normalizePendingLegendChoice`:
  let gThreeSnap0 :=
    addPermanent
      (addPermanent (addPermanent (addPermanent g4 bear p2 p0) bear p0 p0) bear p0 p0)
      fragileLordDef p0 p0
  let tsIds := ((gThreeSnap0.permanentsOf p0).filter (·.name == bear.name)).map (·.id)
  let tsLord := (gThreeSnap0.permanentsOf p0).find? (·.name == fragileLordDef.name) |>.get!
  let gThreeSnapPaused :=
    (gThreeSnap0.createEffect
      (.layered (.objects tsIds) (.types .add #[] #[] #[.legendary]) (.whileSourceOnBattlefield tsLord.id))
      (cause := some testCause)).checkSBA
  let gThreeSnapAfterDep := mustApply gThreeSnapPaused p2 .concede
  let gThreeSnapKept := mustApply gThreeSnapAfterDep p0 (.keepLegend tsIds[1]!)
  let gThreePrinted0 :=
    (addPermanent (addPermanent (addPermanent g4 legBearDef p0 p0) legBearDef p0 p0) legBearDef p0 p0).checkSBA
  let tpIds := match gThreePrinted0.pending with | .chooseLegend _ _ ids => ids | _ => #[]
  let (gThreePrintedMoved, _) := gThreePrinted0.move tpIds[0]! .exile none (cause := some testCause) (suppressInteractive := true)
  let (gThreePrintedNorm, narrowedPrinted, clearedPrinted) := gThreePrintedMoved.normalizePendingLegendChoice
  --     (iii) Cumulative `curPreG` departure updates (non-attachment legend source + `.unattached` + `.expired`
  --           in `preBatchLegendSnapshotValid`) AND controller-scoped `.legendRuleOff` (`p2`'s `.legendRuleOff`
  --           expiring on `p2`'s departure does NOT invalidate `p0`'s legend prompt!):
  let gCum0 :=
    addPermanent
      (addPermanent
        (addPermanent (addPermanent (addPermanent g4 bear p0 p0) bear p0 p0) fragileLordDef p0 p0)
        nonAttGrantorDef p0 p0)
      attGrantorDef p0 p0
  let cBears := ((gCum0.permanentsOf p0).filter (·.name == bear.name)).map (·.id)
  let cLord := (gCum0.permanentsOf p0).find? (·.name == fragileLordDef.name) |>.get!
  let cNonAtt := (gCum0.permanentsOf p0).find? (·.name == nonAttGrantorDef.name) |>.get!
  let cAtt := (gCum0.permanentsOf p0).find? (·.name == attGrantorDef.name) |>.get!
  let gCum1 :=
    ((((gCum0.record (GameEvent.attached gCum0.turnNumber (gCum0.snapshot cAtt) cBears[0]! (cause := testCause))).createEffect
      -- Fragile lord grants `.legendary` to `cBears[0]`, `cNonAtt` grants `.legendary` to `cBears[1]`, and `p2` has `.legendRuleOff`:
      (.layered (.objects #[cBears[0]!]) (.types .add #[] #[] #[.legendary]) (.whileSourceOnBattlefield cLord.id))
      (cause := some testCause)).createEffect
      (.layered (.objects #[cBears[1]!]) (.types .add #[] #[] #[.legendary]) (.whileSourceOnBattlefield cNonAtt.id))
      (cause := some testCause)).createEffect
      (.playerRule p2 .legendRuleOff .untilEndOfTurn)
      (cause := some testCause)).checkSBA
  -- First, `p2` concedes: `p2`'s `.legendRuleOff` expires, which MUST NOT invalidate `p0`'s `.chooseLegend` prompt!
  let gCumAfterP2 := mustApply gCum1 p2 .concede
  -- Next, unattach `cAtt` (harmless) AND exile `cNonAtt` (which granted `.legendary` to `cBears[1]`!) -> now invalidates `p0`'s prompt!
  let (gCumAfterNonAttLeft, _) := gCumAfterP2.move cNonAtt.id .exile none (cause := some testCause) (suppressInteractive := true)
  let (gCumFlushed, _, _) := gCumAfterNonAttLeft.checkSBACountedWithLeaves
  let item1bOk :=
    (match gSnap2GrpPaused2.pending with | .chooseLegend q nm ids => q == p0 && nm == expectedGrp2Name && ids.size == 2 | _ => false) &&
    gSnap2GrpDone.pending == .none && gSnap2GrpDone.currentBatch.isNone &&
    (gSnap2GrpDone.permanentsOf p0).size == 2 &&
    tsIds.size == 3 &&
    gThreeSnapAfterDep.pending == .chooseLegend p0 bear.name #[tsIds[1]!, tsIds[2]!] &&
    gThreeSnapKept.pending == .none && gThreeSnapKept.currentBatch.isNone &&
    (gThreeSnapKept.permanentsOf p0).map (·.id) == #[tsIds[1]!] &&
    narrowedPrinted && !clearedPrinted &&
    gThreePrintedNorm.pending == .chooseLegend p0 bear.name #[tpIds[1]!, tpIds[2]!] &&
    gCumAfterP2.pending == .chooseLegend p0 bear.name cBears &&
    gCumFlushed.pending == .none && gCumFlushed.currentBatch.isNone
  mustHold "1b.legendSnapshotMultiAndNarrow" item1bOk &&
  mustHold "1.replay" (replayOk #[gSnap2GrpPaused2]) &&
  mustHold "1.replay" (replayOk #[gSnap2GrpDone]) &&
  mustHold "1.replay" (replayOk #[gThreeSnapAfterDep]) &&
  mustHold "1.replay" (replayOk #[gThreeSnapKept]) &&
  mustHold "1.replay" (replayOk #[gThreePrintedNorm]) &&
  mustHold "1.replay" (replayOk #[gCumAfterP2]) &&
  mustHold "1.replay" (replayOk #[gCumFlushed])

#guard
  let p2LandDef : CardDef := { name := "P43i1 Forest", types := #[.land], activatedAbilities := #[ActivatedAbility.manaAbility (.fixed #[.colored .green])] }
  let painLandDef : CardDef := {
    name := "P43i1 PainLand"
    types := #[.land]
    activatedAbilities := #[ActivatedAbility.manaAbility
      (.oneOf (.explicit #[.colored .red, .colored .green]) (.const 1)) (damageYou := 1)]
  }
  -- 1c. Explicit bottom control-owner (`ensureControlOwner`) across `finishAndGrantPriority` & `activateManaAbility`,
  --     unpaused non-carrier `ContinuationFrame` draining in `ManaAbilities`, and pre-existing `.work` draining:
  -- (i) `finishAndGrantPriority p2` when `g.tasks` has `.work (.gainLife p0 2)` (no control owner):
  --     inserts `.driver (.receivePriority p2)` at index 0, so `p2` (NOT `activePlayer == p0`) receives priority!
  let gFgp0 :=
    (g4.change (.priority p2)).changes #[
      .pushContinuationFrame {},
      .pushTask (.work (.gainLife p0 2 (some testCause))) ]
  let gFgpDone := gFgp0.finishAndGrantPriority p2
  -- (ii) Unpaused mana ability inside a non-carrier `ContinuationFrame` (`resolvingAbility := some ab.id`) with
  --      outer `.work (.gainLife p1 5)` on non-active `p2` (`p1` at 0 life): drains outer `.gainLife p1 5`
  --      before `.driver (.receivePriority p2)` checks SBAs and grants priority to `p2`!
  let gManaBase := ((addPermanent (addPermanent g4 p2LandDef p2 p2) painLandDef p2 p2).change (.priority p2)).setLifeTotal p1 0
  let p2Forest := (gManaBase.permanentsOf p2).find? (·.name == p2LandDef.name) |>.get!
  let (gNonCarrier0, dummyAb) := gManaBase.allocStackAbility p2Forest p2
  let gNonCarrier1 :=
    gNonCarrier0.changes #[
      .pushContinuationFrame { resolvingAbility := some dummyAb.id },
      .pushTask (.work (.gainLife p1 5 (some testCause))) ]
  let gNonCarrierDone : Game :=
    match gNonCarrier1.activateManaAbility p2 p2Forest.id 0 #[.colored .green] with
    | .ok g => g.runUntilIdleOrPrompt 0
    | .error e => panic! e
  -- (iii) `activateManaAbility` with `prevPending == .none` and pre-existing `.work (.gainLife p1 5)`:
  --       drains `.gainLife p1 5` before `.driver (.receivePriority p2)`, and leaves `tasks` empty!
  let gStash0 :=
    gManaBase.chainWork (.gainLife p1 5 (some testCause))
  let gStashDone : Game :=
    match gStash0.activateManaAbility p2 p2Forest.id 0 #[.colored .green] with
    | .ok g => g.runUntilIdleOrPrompt 0
    | .error e => panic! e
  let item1cOk :=
    (gFgpDone.player p0).life == (g4.player p0).life + 2 &&
    gFgpDone.priority == p2 &&
    !(gNonCarrierDone.player p1).lost && (gNonCarrierDone.player p1).life == 5 && gNonCarrierDone.priority == p2 &&
    !(gStashDone.player p1).lost && (gStashDone.player p1).life == 5 &&
    gStashDone.tasks.isEmpty && gStashDone.priority == p2
  mustHold "1c.finishFraPrioAndManaDrain" item1cOk &&
  mustHold "1.replay" (replayOk #[gFgpDone]) &&
  mustHold "1.replay" (replayOk #[gNonCarrierDone]) &&
  mustHold "1.replay" (replayOk #[gStashDone])

end Part10G5

end Phase43Item1EventAlignment

section Phase43Item2EventAlignment

namespace Part10G6

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def p3 : PlayerId := ⟨3⟩

private def g4 :=
  (miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })).change
    (.addPlayer { id := p3, name := "Jace" })

private def eqDef : CardDef := { name := "P43i2 Sword", types := #[.artifact], subtypes := #[.equipment] }

-- (ii) Active-only CR 800.4c vs CR 800.4a classification:
--      `cPrior` (`owner := p0, defaultController := p2`) had a `.control p1` effect that ALREADY expired on an earlier turn;
--      when `p2` concedes now, `cPrior` has NO active control-changing effect and must log `(CR 800.4a)` (NOT `(CR 800.4c)`)!
--      Also attach `coDepEq` (`owner := p0, defaultController := p2`) to `p2Host` (`owner := p2`): both depart in `playerLeavesGameCore`,
--      so `coDepEq` is in `coDepartingIds` and emits NO `.unattached`!
--      And attach `survivingEq` (`owner := p0, defaultController := p0`, pumped by `p2Host`'s `.whileSourceOnBattlefield`) to `p2Host`
--      and copy `cPrior` via `.whileSourceOnBattlefield p2Host.id`: `survivingEq`'s `.unattached` snapshot preserves pre-leave state,
--      and `cPrior` (co-exiled when `p2` leaves) does NOT emit a stale `"is no longer a copy"` log!
private def gPrior0 :=
  addPermanent
    (addPermanent
      (addPermanent (addPermanent g4 bear p0 p2) eqDef p0 p2)
      bear p2 p2)
    eqDef p0 p0

private def cPrior := ((gPrior0.permanentsOf p2).filter (·.name == bear.name)).find? (·.owner == p0) |>.get!

private def coDepEq := ((gPrior0.permanentsOf p2).filter (·.name == eqDef.name))[0]!

private def p2Host := ((gPrior0.permanentsOf p2).filter (·.name == bear.name)).find? (·.owner == p2) |>.get!

private def survivingEq := (gPrior0.permanentsOf p0).find? (·.name == eqDef.name) |>.get!

private def gPrior1 :=
  ((((((gPrior0.createEffect (.layered (.objects #[cPrior.id]) (.control p1) .untilEndOfTurn)
      (cause := some testCause)).clearEOT).record
      (GameEvent.attached gPrior0.turnNumber (gPrior0.snapshot coDepEq) p2Host.id (cause := testCause))).record
      (GameEvent.attached gPrior0.turnNumber (gPrior0.snapshot survivingEq) p2Host.id (cause := testCause))).createEffect
      (.layered (.objects #[survivingEq.id]) (.copy hero) (.whileSourceOnBattlefield p2Host.id))
      (cause := some testCause)).createEffect
      (.layered (.objects #[cPrior.id]) (.copy hero) (.whileSourceOnBattlefield p2Host.id))
      (cause := some testCause))

private def gPriorAfter := mustApply gPrior1 p2 .concede

#guard
  let auraDef : CardDef := { name := "P43i2 Aura", types := #[.enchantment], subtypes := #[.aura] }
  let ltbWatcherDef : CardDef := {
    creature "P43i2 LTBWatcher" ManaCost.empty #[.cleric] 2 2 with
    triggeredAbilities := #[
      TriggeredAbility.mkTrigger (.permanentLeaves (.all #[.hasType .creature, .controlledBy .you]))
        { body := Instruction.gainLifeFixed 3 }
    ]
  }
  -- 2a. Unbatched CR 800.4c `lkiController?` (`before.controller == some p0` LKI + CR 603.10a trigger
  --     + multi-permanent single-batch wrapping + `replaceZoneMove` living `lkiController?` CR 616.1 chooser)
  --     + active-only CR 800.4c vs CR 800.4a classification + co-exiled/co-departing `skipUnattachIds`
  --     + `Attachments.unattachFrom` `preState?` + `restoreCopiesUntilSourceLeaves` `suppressLog`:
  -- (i) `p1` owns `stBear`, `stHero`, and `stEq` (`defaultController := p2`, `stEq` attached to `stBear`, counters on creatures),
  --     all stolen by `p0` under `.untilEndOfTurn`; `p2` concedes (staying on battlefield under `p0`), then `clearEOT` ends all 3 `.control p0` effects:
  --     - all 3 exile in ONE batch (`ev.batch` shared),
  --     - `ZoneEvent.moved.before.controller == some p0` (firing `p0`'s `.creatureYouControlLeaves` trigger twice!),
  --     - `stEq` does NOT emit `.unattached` before co-exiling with `stBear`!
  let g8004c0 :=
    addPermanent
      (addPermanent
        (addPermanent (addPermanent g4 ltbWatcherDef p0 p0) bear p1 p2)
        hero p1 p2)
      eqDef p1 p2
  let stBear := (g8004c0.permanentsOf p2).find? (·.name == bear.name) |>.get!
  let stHero := (g8004c0.permanentsOf p2).find? (·.name == hero.name) |>.get!
  let stEq := (g8004c0.permanentsOf p2).find? (·.name == eqDef.name) |>.get!
  let g8004c1 :=
    ((((((g8004c0.recordPutCounters stBear.id .plusOnePlusOne 1 (some p0) (cause := some testCause)).recordPutCounters
      stHero.id .plusOnePlusOne 1 (some p0) (cause := some testCause)).record
      (GameEvent.attached g8004c0.turnNumber (g8004c0.snapshot stEq) stBear.id (cause := testCause))).createEffect
      (.layered (.objects #[stBear.id]) (.control p0) .untilEndOfTurn) (cause := some testCause)).createEffect
      (.layered (.objects #[stHero.id]) (.control p0) .untilEndOfTurn) (cause := some testCause)).createEffect
      (.layered (.objects #[stEq.id]) (.control p0) .untilEndOfTurn) (cause := some testCause))
  let g8004cAfterLeave := mustApply g8004c1 p2 .concede
  let preEotEvIdx := g8004cAfterLeave.events.size
  let g8004cEot := g8004cAfterLeave.clearEOT
  let eotSlice := g8004cEot.events.extract preEotEvIdx g8004cEot.events.size
  let movedExiles :=
    eotSlice.filterMap fun ev =>
      match ev.change with
      | .rules (.zone (.moved before _ .battlefield .exile ..)) => some (before.id, before.controller, ev.batch)
      | _ => none
  let eotUnattached :=
    eotSlice.filter fun ev =>
      match ev.change with | .rules (.permanent (.unattached ..)) => true | _ => false
  -- `replaceZoneMove` living `lkiController?` CR 616.1 chooser when `g.controllerOf old == none` (`defaultController := p2` already departed):
  let rLeyA := (addPermanent (addPermanent g8004cAfterLeave auraDef p1 p1) eqDef p1 p1)
  let rIdA := (rLeyA.permanentsOf p1).find? (·.name == auraDef.name) |>.get!.id
  let rIdB := (rLeyA.permanentsOf p1).find? (·.name == eqDef.name) |>.get!.id
  let zRidA : ReplacementId := { kind := .exileOppDeath, object := some rIdA }
  let zRidB : ReplacementId := { kind := .exileOppDeath, object := some rIdB }
  let gLkiChoose0 :=
    ((rLeyA.expireMatching (fun
      | .layered (.objects ids) (.control _) _ => ids.contains stBear.id
      | _ => false) (cause := some testCause) (reconcileControl := false)).createEffect
      (.replacement { id := zRidA, source := some rIdA, controller := some p1, affectedPlayer := p0, kind := .exileInsteadOfGraveyard (some stBear.id) false }) (cause := some testCause)).createEffect
      (.replacement { id := zRidB, source := some rIdB, controller := some p1, affectedPlayer := p0, kind := .exileInsteadOfGraveyard (some stBear.id) false }) (cause := some testCause)
  let (gLkiChoosePaused, _) :=
    gLkiChoose0.move stBear.id (.graveyard p1) none (cause := some testCause) (lkiController? := some p0)
  let prePriorLogIdx := gPrior1.log.size
  let priorLogs := gPriorAfter.log.extract prePriorLogIdx gPriorAfter.log.size
  mustHold "2a.lkiCtrl8004cAndUnattach" (movedExiles.size == 3) &&
  mustHold "2a.lkiCtrl8004cAndUnattach" (movedExiles.all (fun (_, ctrl, b) => ctrl == some p0 && b.isSome && b == movedExiles[0]!.2.2)) &&
  mustHold "2a.lkiCtrl8004cAndUnattach" eotUnattached.isEmpty &&
  mustHold "2a.lkiCtrl8004cAndUnattach" (g8004cEot.waitingTriggers.size == 2) &&
  mustHold "2.replay" (replayOk #[g8004cEot]) &&
  mustHold "2a.lkiCtrl8004cAndUnattach" (gLkiChoose0.controllerOf (gLkiChoose0.object! stBear.id) == none) &&
  mustHold "2a.lkiCtrl8004cAndUnattach" (match gLkiChoosePaused.pending with | .chooseReplacement q rids => q == p0 && rids.size == 2 | _ => false) &&
  mustHold "2.replay" (replayOk #[g8004cAfterLeave]) &&
  mustHold "2.replay" (replayOk #[gLkiChoosePaused]) &&
  mustHold "2a.lkiCtrl8004cAndUnattach" (priorLogs.any (fun s => s.contains "(CR 800.4a)")) &&
  mustHold "2a.lkiCtrl8004cAndUnattach" (!priorLogs.any (fun s => s.contains "(CR 800.4c)")) &&
  mustHold "2a.lkiCtrl8004cAndUnattach" (!priorLogs.any (fun s => s.contains s!"{bear.name} is no longer a copy")) &&
  mustHold "2a.lkiCtrl8004cAndUnattach" (priorLogs.any (fun s => s.contains s!"{eqDef.name} is no longer a copy"))

#guard
  let embDef : CardDef := { name := "P43i2 TempEmblem", types := #[] }
  let prePriorEvIdx := gPrior1.events.size
  let priorSlice := gPriorAfter.events.extract prePriorEvIdx gPriorAfter.events.size
  let priorUnatt :=
    priorSlice.filterMap fun ev =>
      match ev.change with
      | .rules (.permanent (.unattached eo _)) => some (eo.id, eo.name)
      | _ => none
  -- 2b. Multi-effect & orphaned `.commandEmblem` expiry in `Turns.expireUntilTurnCommandEffects` + cease-first
  --     `"<embName> ends"` logging across `expireEffectsByDuration` / `clearEOT` / `expireUntilNextTurnEffects`,
  --     and `(reconcileControl := false)` in `expireUntilNextTurnEffects`:
  -- (i) Multi-effect `embShared` referenced by an earlier `.untilNextTurnOf p0` AND a later `.untilNextTurnOf p1`
  --     (which previously shadowed `p0`), plus orphaned `orphanEmbId` (object already absent before expiry):
  --     expiring `p0`'s turn matches the earlier `.untilNextTurnOf p0`, ceases `embShared` BEFORE `effectExpired`,
  --     logs `"<embName> ends"`, and cleans up `orphanEmbId`'s orphaned `.commandEmblem` effect!
  let gMultiEmb0 := insertObject g4 embDef p0 .command (some p0)
  let embShared := (gMultiEmb0.objects.filter (·.zone == .command))[0]!
  let orphanEmbId : ObjectId := ⟨999888⟩
  let gMultiEmb1 :=
    (((gMultiEmb0.createEffect (.gameRule (.commandEmblem embShared.id) (.untilNextTurnOf p0))
      (cause := some testCause)).createEffect
      (.gameRule (.commandEmblem embShared.id) (.untilNextTurnOf p1))
      (cause := some testCause)).createEffect
      (.gameRule (.commandEmblem orphanEmbId) (.untilNextTurnOf p0))
      (cause := some testCause))
  let preEmbP0Idx := gMultiEmb1.events.size
  let gMultiEmbAfterP0 := gMultiEmb1.expireUntilTurnCommandEffects p0
  let embP0Slice := gMultiEmbAfterP0.events.extract preEmbP0Idx gMultiEmbAfterP0.events.size
  let ceasePos? := embP0Slice.findIdx? (fun ev =>
    match ev.change with | .rules (.zone (.ceasedToExist eo)) => eo.id == some embShared.id | _ => false)
  let expPos? := embP0Slice.findIdx? (fun ev =>
    match ev.change with | .rules (.continuousEffect (.expired ..)) => true | _ => false)
  -- (ii) `.commandEmblem` with `.untilEndOfTurn` in `clearEOT` also ceases the command-zone emblem and logs `"<embName> ends"`:
  let gEotEmb0 := insertObject g4 embDef p0 .command (some p0)
  let embEot := (gEotEmb0.objects.filter (·.zone == .command))[0]!
  let gEotEmb1 :=
    (gEotEmb0.createEffect (.gameRule (.commandEmblem embEot.id) .untilEndOfTurn) (cause := some testCause)).clearEOT
  let item2bOk :=
    (gMultiEmbAfterP0.findObject? embShared.id).isNone &&
    gMultiEmbAfterP0.activeEffects.isEmpty &&
    gMultiEmbAfterP0.log.any (· == s!"{embDef.name} ends") &&
    (match ceasePos?, expPos? with | some cIdx, some eIdx => cIdx < eIdx | _, _ => false) &&
    (gEotEmb1.findObject? embEot.id).isNone &&
    gEotEmb1.log.any (· == s!"{embDef.name} ends")
  mustHold "2a.lkiCtrl8004cAndUnattach" (priorUnatt == #[(some survivingEq.id, hero.name)]) &&
  mustHold "2.replay" (replayOk #[gPriorAfter]) &&
  mustHold "2b.multiEmblemAndEndsLog" item2bOk &&
  mustHold "2.replay" (replayOk #[gMultiEmbAfterP0]) &&
  mustHold "2.replay" (replayOk #[gEotEmb1])

#guard
  -- 2c. 2HG multi-round extra-turn `inProgress` splice (`#[⟨0⟩, ⟨1⟩, ⟨0⟩, ⟨1⟩]` with `⟨0⟩` departed:
  --     on Extra Turn 1 at `⟨1⟩`, adding Team B extra turn splices `#[⟨2⟩, ⟨3⟩, ⟨0⟩, ⟨1⟩]`),
  --     decoupled `.untilEndOfNextTurnOf ⟨1⟩` vs `.untilNextTurnOf ⟨1⟩` when `⟨0⟩` departed and `⟨1⟩` lives,
  --     and departed 2HG CR 800.4i `.untilEndOfTurn` `.playFromExile` expiry:
  let cfg2hg : StartConfig := {
    seats := #[
      { name := "A0", deck := testRedDeck, teammate := some ⟨1⟩ },
      { name := "A1", deck := testGreenDeck, teammate := some ⟨0⟩ },
      { name := "B0", deck := testRedDeck, teammate := some ⟨3⟩ },
      { name := "B1", deck := testGreenDeck, teammate := some ⟨2⟩ },
      { name := "C0", deck := testRedDeck, teammate := some ⟨5⟩ },
      { name := "C1", deck := testGreenDeck, teammate := some ⟨4⟩ }
    ]
    format := .constructed
    seed := 432
    startingPlayer := some 0
  }
  let gT0 : Game :=
    match Start.start cfg2hg with
    | .ok g => (keepOpeningHands g 30).advanceStep
    | .error e => panic! e
  -- Move to Team B (`⟨2⟩`), add TWO extra turns for Team A (`#[⟨0⟩, ⟨1⟩, ⟨0⟩, ⟨1⟩]`), eliminate `⟨0⟩` ONLY (`playerLost` + `playerLeftGame` on `⟨0⟩` in 2HG? No, in 2HG teammates lose together on `concede`, so test individual departed seat via `playerLost`/`playerLeftGame` OR test 2 rounds with both alive `#[⟨0⟩, ⟨1⟩, ⟨0⟩, ⟨1⟩]` while on `⟨0⟩`!):
  -- Even better: with BOTH `⟨0⟩` and `⟨1⟩` alive on Extra Turn 1 (`activePlayer == ⟨0⟩`, `seats == #[⟨0⟩]`, `extraTurns == #[⟨1⟩, ⟨0⟩, ⟨1⟩]`),
  -- adding an extra turn for Team B (`⟨2⟩`) MUST splice after `inProgress == 1` (`#[⟨1⟩]`), producing `#[⟨1⟩, ⟨2⟩, ⟨3⟩, ⟨0⟩, ⟨1⟩]`
  -- (NOT consuming round 2's `#[⟨0⟩, ⟨1⟩]` into `inProgress == 3` `#[⟨1⟩, ⟨0⟩, ⟨1⟩, ⟨2⟩, ⟨3⟩]`)!
  let gTwoRounds0 :=
    (((gT0.startNextTurnAndBegin).record
      (GameEvent.extraTurnAdded gT0.turnNumber ⟨0⟩ (cause := testCause))).record
      (GameEvent.extraTurnAdded gT0.turnNumber ⟨0⟩ (cause := testCause))).startNextTurnAndBegin
  -- Now on Extra Turn 1 of Team A: `activePlayer == ⟨0⟩`, `extraTurns == #[⟨1⟩, ⟨0⟩, ⟨1⟩]`:
  let gSplicedTeamB :=
    gTwoRounds0.record (GameEvent.extraTurnAdded gTwoRounds0.turnNumber ⟨2⟩ (cause := testCause))
  -- Advance across `⟨1⟩` (finishes Team A Extra Turn 1) -> next turn MUST be Team B (`⟨2⟩`), NOT Team A's Round 2 `⟨0⟩`!
  let gAfterA1 := (gSplicedTeamB.startNextTurnAndBegin).startNextTurnAndBegin
  -- Departed 2HG CR 800.4i `.untilEndOfTurn` `.playFromExile`: Team A concedes on `⟨2⟩`'s turn; when Team A's next turn
  -- would have begun (after Team C finishes), `expireUntilNextTurnEffects` expires `.playFromExile` `.untilEndOfTurn` for `⟨0⟩` and `⟨1⟩`!
  let gExPerm0 := insertObject (gT0.startNextTurnAndBegin) bear ⟨0⟩ .exile -- now on `⟨2⟩`
  let exCard0 := (gExPerm0.objects.filter (·.zone == .exile))[0]!.id
  let gExPerm1 :=
    (mustApply
      (gExPerm0.createEffect
        (.permission (some ⟨1⟩) (.playFromExile exCard0 { player := ⟨1⟩ }) .untilEndOfTurn)
        (cause := some testCause))
      ⟨0⟩ .concede)
  -- Advance `⟨2⟩ -> ⟨3⟩ -> ⟨4⟩ -> ⟨5⟩ -> ⟨2⟩` (skipping departed Team A `⟨0⟩, ⟨1⟩`):
  let gExPermAfterSkip :=
    (((gExPerm1.startNextTurnAndBegin).startNextTurnAndBegin).startNextTurnAndBegin).startNextTurnAndBegin
  let item2cOk :=
    gTwoRounds0.activePlayer == ⟨0⟩ &&
    gTwoRounds0.extraTurnPlayers == #[⟨1⟩, ⟨0⟩, ⟨1⟩] &&
    gSplicedTeamB.extraTurnPlayers == #[⟨1⟩, ⟨2⟩, ⟨3⟩, ⟨0⟩, ⟨1⟩] &&
    gAfterA1.activePlayer == ⟨2⟩ &&
    !gExPermAfterSkip.activeEffects.any (fun (_, e) =>
      match e with | .permission _ (.playFromExile ..) _ => true | _ => false)
  mustHold "2c.twoHgExtraSpliceAndPlayPerm" item2cOk &&
  mustHold "2.replay" (replayOk #[gSplicedTeamB]) &&
  mustHold "2.replay" (replayOk #[gAfterA1]) &&
  mustHold "2.replay" (replayOk #[gExPermAfterSkip])

end Part10G6

end Phase43Item2EventAlignment

end Mtg.Engine.EventTests
