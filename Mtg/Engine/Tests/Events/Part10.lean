import Mtg.Engine.Agent
import Mtg.Engine.Tests.Builders
import Mtg.Engine.Tests.Events.Common

-- Consolidated from Part10.lean
section
-- Merged from Part10a.lean
namespace Mtg.Engine.EventTests.Shard1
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

end Mtg.Engine.EventTests.Shard1

-- Merged from Part10b.lean
namespace Mtg.Engine.EventTests.Shard2
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

section Phase43Item3EventAlignment

namespace Part10G7

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def p3 : PlayerId := ⟨3⟩

private def g4 :=
  (miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })).change
    (.addPlayer { id := p3, name := "Jace" })

private def noTrampleScope : ObjectScope := .creaturesWithout #[Keyword.trample]

-- 3a. Historical-slice `Core.controlChanged`:
--     (i) Pre-`events[0]` (`quiet`) filter `.control p1` (`noTrampleScope`) on `p0`'s `bear` that expires at `events[0]` (`clearEOT`):
--         `g.controllerOf` is `some p0` now, yet `controlChanged` is `true` (while a `hero` with printed `trample := true` has `controlChanged == false`!)
private def trampleHeroDef : CardDef := { hero with keywords := #[Keyword.trample] }

#guard
  let constructScope : ObjectScope := .permanentsOfSubtype p0 .construct
  let constructDef : CardDef := creature "P43i3 Construct" ManaCost.empty #[.construct] 2 2
  let gCtrlPre0 :=
    quiet
      ((addPermanent (addPermanent g4 bear p0 p0) trampleHeroDef p0 p0).createEffect
        (.layered noTrampleScope (.control p1) .untilEndOfTurn) (cause := some testCause))
  let preBearId := (gCtrlPre0.permanentsOf p1).find? (·.name == bear.name) |>.get!.id
  let preTrampleId := (gCtrlPre0.permanentsOf p0).find? (·.name == trampleHeroDef.name) |>.get!.id
  let gCtrlPreExpired := gCtrlPre0.clearEOT
  --     (ii) Pre-`events[0]` (`quiet`) `noTrampleScope` `.control p1` STILL in `activeEffects`, then `bear` copies `trampleHeroDef`
  --          in Layer 1 so current controller is `p0` again -> `controlChanged` is STILL `true`!
  let gCtrlStill0 :=
    quiet
      ((addPermanent g4 bear p0 p0).createEffect
        (.layered noTrampleScope (.control p1) .indefinite) (cause := some testCause))
  let stillBearId := (gCtrlStill0.permanentsOf p1)[0]!.id
  let gCtrlGainedTrample :=
    gCtrlStill0.createEffect
      (.layered (.objects #[stillBearId]) (.copy trampleHeroDef) .indefinite)
      (cause := some testCause)
  --     (iii) Creature enters in `g.events` under a pre-`events[0]` `.whileSourceOnBattlefield src.id` filter `.control p1`,
  --           and `src` later leaves the battlefield -> `controlChanged` is `true`!
  let gCtrlArr0 := addPermanent g4 constructDef p1 p1
  let ctrlSrcId := (gCtrlArr0.permanentsOf p1)[0]!.id
  let gCtrlArr1 :=
    quiet
      (gCtrlArr0.createEffect
        (.layered constructScope (.control p1) (.whileSourceOnBattlefield ctrlSrcId))
        (cause := some testCause))
  let gCtrlArr2 := addPermanent gCtrlArr1 constructDef p0 p0
  let arrivedConstructId :=
    ((gCtrlArr2.permanentsOf p1).filter (fun o => o.id != ctrlSrcId))[0]!.id
  let (gCtrlArrSrcGone, _) := gCtrlArr2.move ctrlSrcId (.graveyard p1) none (cause := some testCause)
  let item3aOk :=
    gCtrlPreExpired.controllerOf (gCtrlPreExpired.object! preBearId) == some p0 &&
    gCtrlPreExpired.controlChanged (gCtrlPreExpired.object! preBearId) &&
    !gCtrlPreExpired.controlChanged (gCtrlPreExpired.object! preTrampleId) &&
    gCtrlGainedTrample.controllerOf (gCtrlGainedTrample.object! stillBearId) == some p0 &&
    gCtrlGainedTrample.controlChanged (gCtrlGainedTrample.object! stillBearId) &&
    gCtrlArrSrcGone.controllerOf (gCtrlArrSrcGone.object! arrivedConstructId) == some p0 &&
    gCtrlArrSrcGone.controlChanged (gCtrlArrSrcGone.object! arrivedConstructId)
  -- 3b. Dead `before.id` cleanup (`after.id != some bid` leaves no ghost `missingObjs` entry in `toZ`)
  --     and pre-existence state (`controllerOfAt obj 0 == none` and `objectZoneAndPhasedOutAt? obj.id 0 == none`
  --     before `.created`, initial `.materializeObject`, or newly-allocated `.moved`, while same-ID `.moved` preserves pre-move state):
  -- (i) Token created after `events[0]`, initial `.materializeObject` after `events[0]`, and card moved `.hand -> .battlefield` after `events[0]`:
  let (gTokAfter0, tokObj) := g4.createOneToken p0 bear (cause := some testCause)
  let tokId := tokObj.id
  let gHand0 := insertObject (quiet g4) bear p0 (.hand p0)
  let handCardId := (gHand0.player p0).hand.back!
  let (gMovedAfter0, bfNewId) := gHand0.move handCardId .battlefield (some p0) (cause := some testCause)
  -- Dead `before.id` check: `src` on battlefield has `.whileInZone deadBid (.graveyard p0)` `.control p1`;
  -- moving `deadBid` from `.battlefield` to `.graveyard p0` allocates `newGyId != deadBid`, so `deadBid` is `.outside` (NOT in `.graveyard p0`!):
  let gDeadBid0 := quiet (addPermanent (addPermanent g4 bear p0 p0) hero p0 p0)
  let deadBid := (gDeadBid0.permanentsOf p0).find? (·.name == hero.name) |>.get!.id
  let watchBearId := (gDeadBid0.permanentsOf p0).find? (·.name == bear.name) |>.get!.id
  let (gDeadBid1, newGyId) := gDeadBid0.move deadBid (.graveyard p0) none (cause := some testCause)
  let gDeadBid2 :=
    gDeadBid1.createEffect
      (.layered (.objects #[watchBearId]) (.control p1) (.whileInZone deadBid (.graveyard p0)))
      (cause := some testCause)
  let gDeadBid3 := gDeadBid2.gainLife p0 1 (cause := some testCause)
  -- (ii) `isInitial` on `.materializeObject`:
  --      In-place `.materializeObject olderPreBear` stamps `isInitial := false`, so `objectZoneAndPhasedOutAt?`
  --      preserves pre-event `.battlefield` state at index 0.
  let gMatRef0 := quiet (addPermanent (addPermanent g4 bear p0 p0) hero p0 p0)
  let olderPreBear := (gMatRef0.permanentsOf p0).find? (·.name == bear.name) |>.get!
  let newerPreHero := (gMatRef0.permanentsOf p0).find? (·.name == hero.name) |>.get!
  let gMatRef1 :=
    (gMatRef0.record (GameEvent.tapped gMatRef0.turnNumber (gMatRef0.snapshot newerPreHero) (cause := testCause))).change
      (.materializeObject olderPreBear)
  let item3bOk :=
    gTokAfter0.objectZoneAndPhasedOutAt? tokId 0 == none &&
    gHand0.objectZoneAndPhasedOutAt? handCardId 0 == none &&
    gMovedAfter0.objectZoneAndPhasedOutAt? bfNewId 1 == none &&
    newGyId != deadBid &&
    gDeadBid3.controllerOf (gDeadBid3.object! watchBearId) == some p0 &&
    olderPreBear.id.raw < newerPreHero.id.raw &&
    gMatRef1.objectZoneAndPhasedOutAt? olderPreBear.id 0 == some (Zone.battlefield, false) &&
    gMatRef1.controllerOf (gMatRef1.object! olderPreBear.id) == some p0
  mustHold "3a.historicalControlChanged" item3aOk &&
  mustHold "3b.deadBeforeIdAndPreExistence" item3bOk &&
  mustHold "3.replay" (replayOk #[gTokAfter0])

#guard
  -- 3c. `Phasing`:
  --     (i) Pre-`events[0]` (`phasedOutEventIdx == none`, `phasedOutController == some p1`) phased-out permanent
  --         under departed `p1` phases in when `startNextTurnAndBegin` skips `p1` (`p0 -> p2`, emitting `departedTurnSkipped`);
  --     (ii) Taking an EXTRA turn for `p2` does NOT skip departed `p1`'s regular turn (CR 500.7)!
  let gPhTmp := addPermanent (mustApply g4 p1 .concede) bear p0 p1
  let phTarget := (gPhTmp.objects.filter (fun o => o.zone == .battlefield && o.name == bear.name))[0]!
  let gPhSkip0 := quiet (gPhTmp.phaseOut phTarget (cause := some testCause))
  let phSkipId := phTarget.id
  let gPhSkipRegular := gPhSkip0.startNextTurnAndBegin
  let gPhSkipOnExtra :=
    (gPhSkip0.record (GameEvent.extraTurnAdded gPhSkip0.turnNumber p2 (cause := testCause))).startNextTurnAndBegin
  let item3cOk :=
    (gPhSkip0.object! phSkipId).status.phasedOut &&
    gPhSkipRegular.activePlayer == p2 &&
    gPhSkipRegular.events.any (fun ev =>
      match ev.change with
      | .rules (.permanent (.phasedIn eo _)) => eo.id == some phSkipId
      | _ => false) &&
    (gPhSkipRegular.followMovedToZone? phSkipId (· == .exile)).isSome &&
    gPhSkipOnExtra.activePlayer == p2 &&
    (gPhSkipOnExtra.object! phSkipId).status.phasedOut
  let gFullHist3 :=
    ((addPermanent (addPermanent g4 bear p0 p0) trampleHeroDef p0 p0).createEffect
      (.layered noTrampleScope (.control p1) .untilEndOfTurn) (cause := some testCause)).clearEOT
  mustHold "3c.phasingPreLogAndExtraGuard" item3cOk &&
  mustHold "3.replay" (replayOk #[gFullHist3])

end Part10G7

end Phase43Item3EventAlignment

section Phase43Item4EventAlignment

namespace Part10G8

private def p0 : PlayerId := ⟨0⟩

private def g2 := miniAfterDraw

private def stillPayable (g0 : Game) : Bool :=
  g0.sourceStillPayable g0.proposedSpell.get!

private def storyPowerExhaustDef : CardDef := {
  creature "P43i4 Dynamo" ManaCost.empty #[.construct] 2 2 with
  activatedAbilities := #[
    -- idx 0: `removeStoryCounter` + `exhaust` mana ability
    { cost := CostSpec.ofItems #[.removeCounters (.exact 1) (some .story) .self]
      tag? := some .exhaust
      lifetimeLimit? := some 1
      effect := { Effect.addMana #[.colored .blue] with } },
    -- idx 1: `powerUp` + `timing := .sorcery` mana ability costing `{2}`
    { cost := CostSpec.ofItems #[.mana (ManaCost.ofGeneric 2)]
      tag? := some .powerUp
      lifetimeLimit? := some 1
      timing := .sorcery
      effect := { Effect.addMana #[.colored .red, .colored .red, .colored .red] with } }
  ]
}

private def selfSacManaAndManaAbDef : CardDef := {
  name := "P43i4 LotusAltar"
  types := #[.artifact]
  staticAbilities := #[.otherPowerUpCostsLess 1]
  activatedAbilities := #[
    -- idx 0: mana-only activated ability `{2}: Gain 3 life.` (does NOT need battlefield source at CR 601.2h!)
    { cost := CostSpec.ofItems #[.mana (ManaCost.ofGeneric 2)]
      effect := Effect.gainLife 3 },
    -- idx 1: `{2}, {T}: Gain 3 life.` (DOES need battlefield source `{T}`!)
    { cost := CostSpec.ofItems #[.mana (ManaCost.ofGeneric 2), .tapSelf]
      effect := Effect.gainLife 3 },
    -- mana def 0: `{T}: Add {C}.`
    ActivatedAbility.manaAbility (.sequence #[(.colorless, .const 1)]),
    -- mana def 1: `{T}, Sacrifice: Add three mana of any one color.`
    ActivatedAbility.manaAbility (.oneOf .anyColor (.const 3))
      (cost := CostSpec.ofItems #[.tapSelf, .sacrifice (.exact 1) .self])
  ]
}

-- Add only `{1}` colorless mana so `dynObj`'s `{2}` `powerUp` mana ability requires `altarObj`'s `.otherPowerUpCostsLess 1` reduction!
private def gParity0 :=
  ((addPermanent (addPermanent g2 storyPowerExhaustDef p0 p0) selfSacManaAndManaAbDef p0 p0).addMana p0 .colorless 1)

private def dynObj := (gParity0.permanentsOf p0).find? (·.name == storyPowerExhaustDef.name) |>.get!

private def gWithStory := gParity0.recordPutCounters dynObj.id .story 2 (some p0) (cause := some testCause)

private def gExhaust1 : Game :=
  match gWithStory.activateManaAbility p0 dynObj.id 0 #[.colored .blue] with
  | .ok g => g
  | .error e => panic! e

private def gPowerUp1 : Game :=
  match gExhaust1.activateManaAbility p0 dynObj.id 1 #[.colored .red, .colored .red, .colored .red] with
  | .ok g => g
  | .error e => panic! e

-- Propose ability 0 (`{2}: Gain 3 life`, no `{T}`), check `manaSourcesForProposed` includes `altarId` (only `{C}`, NOT the self-sac colors!),
-- sacrifice `altarObj` for `{W}{W}{W}` during CR 601.2g, check `stillPayable == true`, and `.pay`!
private def gAltarBase := addPermanent g2 selfSacManaAndManaAbDef p0 p0

private def altarId := (gAltarBase.permanentsOf p0).find? (·.name == selfSacManaAndManaAbDef.name) |>.get!.id

private def gAltarProp0 := mustApply gAltarBase p0 (.activate altarId 0)

private def gAltarSacForMana : Game :=
  match gAltarProp0.activateManaAbility p0 altarId 1 #[.colored .white, .colored .white, .colored .white] with
  | .ok g => g
  | .error e => panic! e

private def gAltarPaid := mustApply gAltarSacForMana p0 .pay

-- 4d. `tapForMana` rejects unusable mana abilities (`"cannot produce"`) instead of falling back past `manaAbilityDefUsable`
--     while still advancing to a later usable mana ability, AND `.crew` / `.zemoBoast` clear battlefield-source reservation once paid:
private def p1 : PlayerId := ⟨1⟩

private def crewManaChariotDef : CardDef := {
  name := "P43i4 ManaChariot"
  types := #[.artifact]
  subtypes := #[.vehicle]
  power := some (.fixed 4)
  toughness := some (.fixed 4)
  activatedAbilities := #[
    { cost := CostSpec.ofItems #[.mana (ManaCost.ofGeneric 1), .tapObjects (.totalPowerAtLeast (.const 2)) (.all #[.otherThan .this, .hasType .creature, .tapped false, .controlledBy .you])], effect := Effect.gainLife 3 },
    { cost := CostSpec.ofItems #[.mana (ManaCost.ofGeneric 2), .tapObjects (.totalPowerAtLeast (.const 2)) (.all #[.otherThan .this, .hasType .creature, .tapped false, .controlledBy .you])], effect := Effect.gainLife 5 },
    { cost := CostSpec.ofItems #[.mana (ManaCost.ofGeneric 1), .tapObjects (.totalPowerAtLeast (.const 0)) (.all #[.otherThan .this, .hasType .creature, .tapped false, .controlledBy .you])], effect := Effect.gainLife 1 },
    { cost := CostSpec.ofItems #[.mana (ManaCost.ofGeneric 1), .tapSelf, .tapObjects (.totalPowerAtLeast (.const 2)) (.all #[.otherThan .this, .hasType .creature, .tapped false, .controlledBy .you])], effect := Effect.gainLife 7 },
    ActivatedAbility.manaAbility (.sequence #[(.colorless, .const 1)]),
    ActivatedAbility.manaAbility (.oneOf .anyColor (.const 3))
      (cost := CostSpec.ofItems #[.tapSelf, .sacrifice (.exact 1) .self])
  ]
}

private def gCrBase := addPermanent (addPermanent g2 crewManaChariotDef p0 p0) bear p0 p0

private def chariotId := (gCrBase.permanentsOf p0).find? (·.name == crewManaChariotDef.name) |>.get!.id

private def pilotId := (gCrBase.permanentsOf p0).find? (·.name == bear.name) |>.get!.id

private def gCrSac1 := mustApply gCrBase p0 (.activate chariotId 1)

private def gCrSac2 : Game :=
  match gCrSac1.activateManaAbility p0 chariotId 1 #[.colored .red, .colored .red, .colored .red] with
  | .ok g => g
  | .error e => panic! e

private def gCrSac3 := mustApply gCrSac2 p0 .pay

#guard
  -- 4a. Resolving stack-object `forObject` priority (`resolvingAbility` / `resolvingSpell` ahead of permanent `sourceId`
  --     in `Decisions.payGeneric` / `ResolutionChoices.mayPaySymbolsThen` / `Interpreter` `.nivPay`) AND `spellCast`-bounded
  --     `manaSpentOn`, `treasureManaSpentOn`, `legendaryManaSpentOn`, and `ancestryManaSpentOn`:
  let ancestryLandDef : CardDef := {
    name := "P43i4 PathOfAncestry"
    types := #[.land]
    triggeredAbilities := #[TriggeredAbility.onManaSpentCastCommanderTypeScry]
    activatedAbilities := #[ActivatedAbility.manaAbility (.sequence #[(.colorless, .const 1)])]
  }
  let legManaArtifactDef : CardDef := {
    name := "P43i4 MoxRelic"
    supertypes := #[.legendary]
    types := #[.artifact]
    activatedAbilities := #[ActivatedAbility.manaAbility (.sequence #[(.colorless, .const 1)])]
  }
  let treasureDef : CardDef := {
    name := "P43i4 Treasure"
    types := #[.artifact]
    subtypes := #[.treasure]
    activatedAbilities := #[{
      cost := CostSpec.ofItems #[.tapSelf, .sacrifice (.exact 1) .self]
      effect := { Effect.addMana #[.colorless] with }
    }]
  }
  let gBound0 :=
    insertObject
      (addPermanent (addPermanent (addPermanent g2 ancestryLandDef p0 p0) legManaArtifactDef p0 p0) treasureDef p0 p0)
      bear p0 .stack (some p0)
  let ancId := (gBound0.permanentsOf p0).find? (·.name == ancestryLandDef.name) |>.get!.id
  let legSrcId := (gBound0.permanentsOf p0).find? (·.name == legManaArtifactDef.name) |>.get!.id
  let trSrcId := (gBound0.permanentsOf p0).find? (·.name == treasureDef.name) |>.get!.id
  let castSpellObj := (gBound0.objects.filter (·.zone == .stack)).back!
  -- Cast `castSpellObj` spending ONLY 1 plain unattributed mana BEFORE `spellCast`, then spend Treasure, Legendary, and Ancestry mana
  -- with `forObject := some castSpellObj.id` AFTER `spellCast` (during resolution, e.g. `.mayPayGeneric`):
  let gPreCastSpent :=
    ((gBound0.addMana p0 .colorless 1).record
      (GameEvent.manaSpent gBound0.turnNumber p0 #[{ mana := .colorless }] (forObject := some castSpellObj.id)))
  let gCastRecorded :=
    gPreCastSpent.record
      (GameEvent.spellCast gPreCastSpent.turnNumber p0 (gPreCastSpent.snapshot castSpellObj) (.hand p0))
  let postUnits : Array ManaUnit := #[
    { mana := .colorless, source := some trSrcId, fromTreasure := true },
    { mana := .colorless, source := some legSrcId, restriction := some .legendarySpell },
    { mana := .colorless, source := some ancId }
  ]
  let gPostCastSpent :=
    (gCastRecorded.record (GameEvent.manaAdded gCastRecorded.turnNumber p0 postUnits)).record
      (GameEvent.manaSpent gCastRecorded.turnNumber p0 postUnits (forObject := some castSpellObj.id))
  -- Also check `Action.payGeneric` (`chooseBool` with generic mana cost) under `resolvingAbility := some abObj.id` (`abObj.sourceId == some ancId`):
  let (gPayGen0, abObj) := (gBound0.addMana p0 .colorless 1).allocStackAbility (gBound0.object! ancId) p0
  let prePayGenIdx := gPayGen0.events.size
  let gPayGenPrompt :=
    gPayGen0.changes #[
      .pushContinuationFrame { resolvingAbility := some abObj.id },
      .pending (.resolutionChoice p0 (.chooseBool "may pay {1}"
        (cost? := some (CostSpec.ofGeneric 1))
        (defaultAns := .payManaForAgent) (kind := .interp true none))) ]
  let gPayGenDone := mustApply gPayGenPrompt p0 .payGeneric
  let payGenAttributedToAb :=
    (gPayGenDone.events.extract prePayGenIdx gPayGenDone.events.size).any fun ev =>
      match ev.change with
      | .rules (.player (.manaSpent _ _ forObj)) => forObj == some abObj.id && forObj != some ancId
      | _ => false
  let item4aOk :=
    GameEvent.manaSpentOn gPostCastSpent.events castSpellObj.id == 1 &&
    !GameEvent.treasureManaSpentOn gPostCastSpent.events castSpellObj.id &&
    !GameEvent.legendaryManaSpentOn gPostCastSpent.events castSpellObj.id &&
    !gPostCastSpent.ancestryManaSpentOn castSpellObj.id &&
    payGenAttributedToAb
  mustHold "4a.forObjAndCastManaBounds" item4aOk &&
  mustHold "4.replay" (replayOk #[gPostCastSpent]) &&
  mustHold "4.replay" (replayOk #[gPayGenDone])

#guard
  let canAct0 (g0 : Game) (oid : ObjectId) : Bool :=
    let o := g0.object! oid
    g0.canActivate p0 o (g0.activatedAbilitiesOf o)[0]!
  -- 4b. Battlefield-source & mixed graveyard/hand cost-zone guards (`.crew` & `.zemoBoast` off-battlefield rejected,
  --     `fromGy && fromHand` and `(fromGy || fromHand) && needsBattlefieldSource` rejected, while graveyard
  --     `sacrificeAnotherCreatureOrArtifact` remains legal):
  let crewCardDef : CardDef := {
    name := "P43i4 Skiff"
    types := #[.artifact]
    subtypes := #[.vehicle]
    power := some (.fixed 3)
    toughness := some (.fixed 3)
    activatedAbilities := #[{
      cost := CostSpec.ofItems #[.tapObjects (.totalPowerAtLeast (.const 1)) (.all #[.otherThan .this, .hasType .creature, .tapped false, .controlledBy .you])]
      activeZones := #[.graveyard]
      effect := Effect.gainLife 1
    }]
  }
  let mixedGyHandDef : CardDef := {
    creature "P43i4 MixedGyHand" ManaCost.empty #[.spirit] 2 2 with
    activatedAbilities := #[{
      cost := CostSpec.ofItems #[.exile (.exact 1) .yourGraveyard .self, .discard (.exact 1) .self]
      activeZones := #[.graveyard, .hand]
      effect := Effect.gainLife 1
    }]
  }
  let mixedGyTapDef : CardDef := {
    creature "P43i4 MixedGyTap" ManaCost.empty #[.zombie] 2 2 with
    activatedAbilities := #[{
      cost := CostSpec.ofItems #[.tapSelf, .mana (ManaCost.ofGeneric 1)]
      activeZones := #[.graveyard]
      effect := Effect.gainLife 1
    }]
  }
  let gySacOtherDef : CardDef := {
    creature "P43i4 GyAltars" ManaCost.empty #[.cleric] 2 2 with
    activatedAbilities := #[{
      cost := CostSpec.ofItems #[.mana (ManaCost.ofGeneric 1), .sacrifice (.exact 1) (.filter (.all #[.otherThan .this, .any #[.hasType .creature, .hasType .artifact]]))]
      activeZones := #[.graveyard]
      effect := Effect.gainLife 2
    }]
  }
  let gZoneGuards0 :=
    (insertObject
      (insertObject
        (insertObject
          (insertObject
            (insertObject (readyControlledForTurn (addPermanent g2 bear p0 p0) p0) crewCardDef p0 (.graveyard p0))
            mixedGyHandDef p0 (.graveyard p0))
          mixedGyHandDef p0 (.hand p0))
        mixedGyTapDef p0 (.graveyard p0))
      gySacOtherDef p0 (.graveyard p0)).addMana p0 .colorless 2
  let gyIds := (gZoneGuards0.player p0).graveyard
  let crewGyId := gyIds.find? (fun id => (gZoneGuards0.object! id).name == crewCardDef.name) |>.get!
  let mixGyId := gyIds.find? (fun id => (gZoneGuards0.object! id).name == mixedGyHandDef.name) |>.get!
  let mixTapGyId := gyIds.find? (fun id => (gZoneGuards0.object! id).name == mixedGyTapDef.name) |>.get!
  let gySacOtherId := gyIds.find? (fun id => (gZoneGuards0.object! id).name == gySacOtherDef.name) |>.get!
  let mixHandId := (gZoneGuards0.player p0).hand.find? (fun id => (gZoneGuards0.object! id).name == mixedGyHandDef.name) |>.get!
  let bfFodderId := (gZoneGuards0.permanentsOf p0).find? (·.name == bear.name) |>.get!.id
  let gGySacProp := mustApply gZoneGuards0 p0 (.activate gySacOtherId 0)
  let gGySacPaying := mustApply gGySacProp p0 .pay
  let gGySacPaid := mustApply gGySacPaying p0 (.sacrifice bfFodderId)
  let item4bOk :=
    !canAct0 gZoneGuards0 crewGyId &&
    !canAct0 gZoneGuards0 mixGyId &&
    !canAct0 gZoneGuards0 mixHandId &&
    !canAct0 gZoneGuards0 mixTapGyId &&
    canAct0 gZoneGuards0 gySacOtherId &&
    gGySacPaid.stack.size == 1 &&
    (gGySacPaid.followMovedToZone? bfFodderId (· == .graveyard p0)).isSome
  -- 4c. `Timing.isManaActivation` & `ManaAbilities` parity (modal activated abilities, `fromGy`/`fromHand`, `removeStoryCounter`,
  --     `powerUp` + `activationManaCost` + `powerUpActivations`, `exhaust` + `exhaustUsed`, `timing := .sorcery`, `turnLimit?`)
  --     AND CR 601.2g self-sacrificing mana abilities (`isPlainTap == false`, `manaSourcesForProposed` source reservation,
  --     and `sourceStillPayable` + `Action.pay` succeeding after sacrificing `src` to a CR 601.2g mana ability):
  let modalAddManaAb : ActivatedAbility :=
    ActivatedAbility.mkModal (CostSpec.ofItems #[.tapSelf]) #[
      { Effect.addMana #[.colorless] with },
      Effect.gainLife 1
    ]
  mustHold "4b.zoneAndBattlefieldSourceGuards" item4bOk &&
  mustHold "4.replay" (replayOk #[gGySacPaid]) &&
  mustHold "4c.manaParityAndSelfSac6012g" (Game.isManaActivation modalAddManaAb)

#guard
  let gyAddManaAb : ActivatedAbility := {
    cost := CostSpec.ofItems #[.exile (.exact 1) .yourGraveyard .self]
    activeZones := #[.graveyard]
    effect := { Effect.addMana #[.colorless] with }
  }
  let altarObj := (gParity0.permanentsOf p0).find? (·.name == selfSacManaAndManaAbDef.name) |>.get!
  -- Without a story counter, mana ability 0 on `dynObj` fails; with 2 story counters it succeeds once and sets `exhaustUsed` so a 2nd try fails!
  let noStoryFails := (gParity0.activateManaAbility p0 dynObj.id 0 #[.colored .blue]).toOption.isNone
  let exhaustSecondFails := (gExhaust1.activateManaAbility p0 dynObj.id 0 #[.colored .blue]).toOption.isNone
  -- `powerUp` + `onlyAsSorcery`: fails when `priority != p0` (non-sorcery), succeeds at sorcery speed paying reduced `{1}` (leaving `{U}` in pool!),
  -- increments `powerUpActivations`, and a 2nd `powerUp` try fails at `powerUpActivationLimit == 1`!
  let powerUpNonSorceryFails :=
    ((gExhaust1.change (.priority ⟨1⟩)).activateManaAbility p0 dynObj.id 1 #[.colored .red, .colored .red, .colored .red]).toOption.isNone
  let powerUpSecondFails :=
    (gPowerUp1.activateManaAbility p0 dynObj.id 1 #[.colored .red, .colored .red, .colored .red]).toOption.isNone
  -- CR 601.2g self-sacrificing mana ability on `altarObj` (mana def 0 is plain `{T}: Add {C}`, mana def 1 is `.tapSacrificeAddThreeOfOneColor`):
  let altarManaDef := (gParity0.manaAbilityDefs altarObj)[1]!
  let prop0SourcesIncludeAltar :=
    (gAltarProp0.manaSourcesForProposed p0 gAltarProp0.proposedSpell.get!).any
      (fun (o, ts) => o.id == altarId && ts == #[.colorless])
  mustHold "4c.manaParityAndSelfSac6012g" (Game.isManaActivation gyAddManaAb) &&
  mustHold "4c.manaParityAndSelfSac6012g" noStoryFails &&
  mustHold "4c.manaParityAndSelfSac6012g" ((gExhaust1.object! dynObj.id).status.story == 1) &&
  mustHold "4c.manaParityAndSelfSac6012g" (gExhaust1.exhaustUsed dynObj.id) &&
  mustHold "4c.manaParityAndSelfSac6012g" exhaustSecondFails &&
  mustHold "4c.manaParityAndSelfSac6012g" powerUpNonSorceryFails &&
  mustHold "4c.manaParityAndSelfSac6012g" (gPowerUp1.powerUpActivations dynObj.id == 1) &&
  mustHold "4c.manaParityAndSelfSac6012g" powerUpSecondFails &&
  mustHold "4c.manaParityAndSelfSac6012g" !altarManaDef.isPlainTap &&
  mustHold "4c.manaParityAndSelfSac6012g" prop0SourcesIncludeAltar &&
  mustHold "4c.manaParityAndSelfSac6012g" (stillPayable gAltarSacForMana) &&
  mustHold "4c.manaParityAndSelfSac6012g" (gAltarPaid.stack.size == 1)

#guard
  -- By contrast, proposing ability 1 (`{2}, {T}: Gain 3 life`) reserves `altarId` so `manaSourcesForProposed` excludes `altarId`
  -- and `activateManaAbility` refuses to sacrifice `altarId`!
  let gAltarTapProp := mustApply gAltarBase p0 (.activate altarId 1)
  let prop1SourcesIncludeAltar :=
    (gAltarTapProp.manaSourcesForProposed p0 gAltarTapProp.proposedSpell.get!).any (fun (o, _) => o.id == altarId)
  let sacTapSourceRejected :=
    (gAltarTapProp.activateManaAbility p0 altarId 1 #[.colored .white, .colored .white, .colored .white]).toOption.isNone
  let cannotProduceErr (res : Except String Game) : Bool :=
    match res with
    | .error msg => mentions msg "cannot produce"
    | .ok _ => false
  let tapNoStoryCannotProduce := cannotProduceErr (gParity0.tapForMana p0 dynObj.id (.colored .blue))
  let tapExhaustedCannotProduce := cannotProduceErr (gExhaust1.tapForMana p0 dynObj.id (.colored .blue))
  let tapNonSorceryCannotProduce :=
    cannotProduceErr ((gExhaust1.change (.priority p1)).tapForMana p0 dynObj.id (.colored .red))
  let tapPowerUpUsedCannotProduce := cannotProduceErr (gPowerUp1.tapForMana p0 dynObj.id (.colored .red))
  mustHold "4c.manaParityAndSelfSac6012g" ((gAltarPaid.player p0).manaPool.total == 1) &&
  mustHold "4.replay" (replayOk #[gAltarSacForMana]) &&
  mustHold "4.replay" (replayOk #[gAltarPaid]) &&
  mustHold "4c.manaParityAndSelfSac6012g" !prop1SourcesIncludeAltar &&
  mustHold "4c.manaParityAndSelfSac6012g" sacTapSourceRejected &&
  mustHold "4.replay" (replayOk #[gAltarTapProp]) &&
  mustHold "4d.tapFallbackAndPostFraUnreserve" tapNoStoryCannotProduce &&
  mustHold "4d.tapFallbackAndPostFraUnreserve" tapExhaustedCannotProduce &&
  mustHold "4d.tapFallbackAndPostFraUnreserve" tapNonSorceryCannotProduce &&
  mustHold "4d.tapFallbackAndPostFraUnreserve" tapPowerUpUsedCannotProduce &&
  mustHold "4.replay" (replayOk #[gExhaust1]) &&
  mustHold "4.replay" (replayOk #[gPowerUp1])

#guard
  let dualBlueDef : CardDef := {
    name := "P43i4 DualWell"
    types := #[.artifact]
    activatedAbilities := #[
      { cost := CostSpec.ofItems #[.tapSelf], tag? := some .exhaust, lifetimeLimit? := some 1
        effect := { Effect.addMana #[.colored .blue] with } },
      { cost := CostSpec.ofItems #[.tapSelf, .payLife (.const 1)]
        effect := { Effect.addMana #[.colored .blue] with } }
    ]
  }
  let gDual0 := addPermanent g2 dualBlueDef p0 p0
  let dualId := (gDual0.permanentsOf p0).find? (·.name == dualBlueDef.name) |>.get!.id
  let gDual1 := mustApply gDual0 p0 (.tapForMana dualId (.colored .blue))
  let gDualUntapped := gDual1.untapPermanent (gDual1.object! dualId) (cause := some testCause)
  let gDual2 := mustApply gDualUntapped p0 (.tapForMana dualId (.colored .blue))
  let gCrCombat := mustApply (mustApply gCrBase p0 .pass) p1 .pass
  let agentChoosesCrewMana :=
    match Agent.choose gCrCombat p0 with
    | some (.activate id 0) => id == chariotId
    | _ => false
  let gCrStep1 := mustApply gCrBase p0 (.activate chariotId 0)
  let crUnreservedAtMana := !gCrStep1.proposedNeedsBattlefieldSource gCrStep1.proposedSpell.get!
  let crInManaSources :=
    (gCrStep1.manaSourcesForProposed p0 gCrStep1.proposedSpell.get!).any (fun (o, _) => o.id == chariotId)
  let agentTapsChariot :=
    match Agent.choose gCrStep1 p0 with
    | some (.tapForMana id .colorless) => id == chariotId
    | _ => false
  let gCrStep2 := mustApply gCrStep1 p0 (.tapForMana chariotId .colorless)
  let gCrStep3 := mustApply gCrStep2 p0 .pay
  let gCrStep4 := mustApply gCrStep3 p0 (.choosePermanents #[pilotId])
  let gCrZero1 := mustApply gCrBase p0 (.activate chariotId 2)
  let gCrZero2 := mustApply gCrZero1 p0 (.tapForMana chariotId .colorless)
  let gCrZero3 := mustApply gCrZero2 p0 .pay
  let gCrZero4 := mustApply gCrZero3 p0 (.choosePermanents #[])
  let gCrTap1 := mustApply gCrBase p0 (.activate chariotId 3)
  let crTapStillReserved :=
    gCrTap1.proposedNeedsBattlefieldSource gCrTap1.proposedSpell.get! &&
    (gCrTap1.tapForMana p0 chariotId .colorless).toOption.isNone &&
    (gCrTap1.activateManaAbility p0 chariotId 1 #[.colored .red, .colored .red, .colored .red]).toOption.isNone
  mustHold "4d.tapFallbackAndPostFraUnreserve" ((gDual1.player p0).life == 20) &&
  mustHold "4d.tapFallbackAndPostFraUnreserve" (gDual1.exhaustUsed dualId) &&
  mustHold "4d.tapFallbackAndPostFraUnreserve" ((gDual2.player p0).life == 19) &&
  mustHold "4d.tapFallbackAndPostFraUnreserve" ((gDual2.player p0).manaPool.blue == 2) &&
  mustHold "4.replay" (replayOk #[gDual2]) &&
  mustHold "4d.tapFallbackAndPostFraUnreserve" agentChoosesCrewMana &&
  mustHold "4d.tapFallbackAndPostFraUnreserve" crUnreservedAtMana &&
  mustHold "4d.tapFallbackAndPostFraUnreserve" crInManaSources &&
  mustHold "4d.tapFallbackAndPostFraUnreserve" agentTapsChariot &&
  mustHold "4d.tapFallbackAndPostFraUnreserve" (gCrStep4.stack.size == 1) &&
  mustHold "4d.tapFallbackAndPostFraUnreserve" ((gCrStep4.object! chariotId).status.tapped) &&
  mustHold "4.replay" (replayOk #[gCrStep4]) &&
  mustHold "4d.tapFallbackAndPostFraUnreserve" (gCrZero4.stack.size == 1) &&
  mustHold "4d.tapFallbackAndPostFraUnreserve" ((gCrZero4.object! chariotId).status.tapped) &&
  mustHold "4.replay" (replayOk #[gCrZero4]) &&
  mustHold "4d.tapFallbackAndPostFraUnreserve" crTapStillReserved &&
  mustHold "4.replay" (replayOk #[gCrTap1]) &&
  mustHold "4d.tapFallbackAndPostFraUnreserve" (stillPayable gCrSac2) &&
  mustHold "4d.tapFallbackAndPostFraUnreserve" (stillPayable gCrSac3)

#guard
  let gCrSac4 := mustApply gCrSac3 p0 (.choosePermanents #[pilotId])
  let black15Def : CardDef :=
    creature "P43i4 Black15" { symbols := Array.replicate 15 (.colored .black) } #[.horror] 2 2
  let boastManaZemoDef : CardDef := {
    creature "P43i4 ManaZemo" ManaCost.empty #[.human, .villain] 3 3 with
    activatedAbilities := #[
      { cost := CostSpec.ofItems #[.mana (ManaCost.ofGeneric 2), .exile (.totalManaSymbolsAtLeast (some .black) (.const 15)) .yourGraveyard (.filter (.all #[.hasColor (.literal .black), .isKind .card]))], effect := Effect.gainLife 4, tag? := some .boast },
      ActivatedAbility.manaAbility (.oneOf .anyColor (.const 3))
        (cost := CostSpec.ofItems #[.tapSelf, .sacrifice (.exact 1) .self])
    ]
  }
  let gZm0 := insertObject (addPermanent g2 boastManaZemoDef p0 p0) black15Def p0 (.graveyard p0)
  let zemoObj := (gZm0.permanentsOf p0).find? (·.name == boastManaZemoDef.name) |>.get!
  let zemoId := zemoObj.id
  let black15Id := (gZm0.player p0).graveyard.back!
  let gZmBase := gZm0.record (GameEvent.attacked gZm0.turnNumber p0 (gZm0.snapshot zemoObj) p1)
  let gZm1 := mustApply gZmBase p0 (.activate zemoId 0)
  let zmUnreservedAtMana := !gZm1.proposedNeedsBattlefieldSource gZm1.proposedSpell.get!
  let gZm2 : Game :=
    match gZm1.activateManaAbility p0 zemoId 0 #[.colored .black, .colored .black, .colored .black] with
    | .ok g => g
    | .error e => panic! e
  let gZm3 := mustApply gZm2 p0 .pay
  let gZm4 := mustApply gZm3 p0 (.choosePermanents #[black15Id])
  mustHold "4d.tapFallbackAndPostFraUnreserve" (gCrSac4.stack.size == 1) &&
  mustHold "4d.tapFallbackAndPostFraUnreserve" ((gCrSac4.player p0).manaPool.total == 1) &&
  mustHold "4.replay" (replayOk #[gCrSac2]) &&
  mustHold "4.replay" (replayOk #[gCrSac3]) &&
  mustHold "4.replay" (replayOk #[gCrSac4]) &&
  mustHold "4d.tapFallbackAndPostFraUnreserve" zmUnreservedAtMana &&
  mustHold "4d.tapFallbackAndPostFraUnreserve" (stillPayable gZm2) &&
  mustHold "4d.tapFallbackAndPostFraUnreserve" (stillPayable gZm3) &&
  mustHold "4d.tapFallbackAndPostFraUnreserve" (gZm4.stack.size == 1) &&
  mustHold "4d.tapFallbackAndPostFraUnreserve" (gZm4.boastUsedThisTurn zemoId) &&
  mustHold "4d.tapFallbackAndPostFraUnreserve" ((gZm4.player p0).manaPool.total == 1) &&
  mustHold "4.replay" (replayOk #[gZm2]) &&
  mustHold "4.replay" (replayOk #[gZm3]) &&
  mustHold "4.replay" (replayOk #[gZm4])

end Part10G8

end Phase43Item4EventAlignment

section Phase44Item1EventAlignment

namespace Part10G9

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def p3 : PlayerId := ⟨3⟩

private def g4 :=
  (miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })).change
    (.addPlayer { id := p3, name := "Jace" })

private def p2AnchorDef : CardDef := { name := "P44i1 P2Anchor", types := #[.artifact] }

#guard
  let legBearDef : CardDef := { bear with supertypes := #[.legendary] }
  let legHeroDef : CardDef := { hero with supertypes := #[.legendary] }
  let leyADef : CardDef := { name := "P44i1 LeyA", types := #[.enchantment] }
  let leyBDef : CardDef := { name := "P44i1 LeyB", types := #[.enchantment] }
  -- 1a(i). Multi-group legend invalidation across consecutive `checkSBACountedWithLeaves` calls:
  --        Pause on 2-group legend batch (`grp1` + `grp2`), set `p1` to 0 life, and invalidate `grp1` so
  --        `checkSBACountedWithLeaves` flushes `grp1` and re-pauses on `grp2` with `.sbaFixpoint` chained on `g.tasks`;
  --        subsequently invalidating `grp2` still runs the queued `.sbaFixpoint`, eliminates `p1`, and restores `.mayPayGeneric p0 1`!
  let gTwoGrp0 :=
    addPermanent
      (addPermanent
        (addPermanent (addPermanent g4 legBearDef p0 p0) legBearDef p0 p0)
        legHeroDef p0 p0)
      legHeroDef p0 p0
  let gTwoPaused0 := gTwoGrp0.checkSBA
  let grp1CopyId := match gTwoPaused0.pending with | .chooseLegend _ _ ids => ids[0]! | _ => ⟨999999⟩
  let (gGrp1Inv0, _) :=
    (gTwoPaused0.setLifeTotal p1 0).move grp1CopyId .exile none (cause := some testCause) (suppressInteractive := true)
  let payGen1 (q : PlayerId) : Pending :=
    .resolutionChoice q (.chooseBool "may pay {1}"
      (cost? := some (CostSpec.ofGeneric 1))
      (defaultAns := .payManaForAgent) (kind := .interp true none))
  let (gRepMid1, repDid1, _) :=
    gGrp1Inv0.checkSBACountedWithLeaves
      (savedIn := some (payGen1 p0)) (departedIn := #[p2])
  let grp2CopyId := match gRepMid1.pending with | .chooseLegend _ _ ids => ids[0]! | _ => ⟨999998⟩
  let (gGrp2Inv, _) := gRepMid1.move grp2CopyId .exile none (cause := some testCause) (suppressInteractive := true)
  let (gRepAfterSecondFlush, _, _) := gGrp2Inv.checkSBACountedWithLeaves
  let gRepDrained := gRepAfterSecondFlush.drainPendingContinuations
  -- 1a(ii). `isPreProposalCheckpointBatch` across `flushDismissedPausedBatch`, `.restorePending`,
  --         and `applyDeferredProposalRewind` when a proposal started inside an already-open batch `preCkptBid`
  --         is aborted by a departure that pauses on its own departure batch `depBid`:
  let preCkptBid : BatchId := ⟨9441⟩
  let gPreB0 :=
    addPermanent
      (addPermanent
        (addPermanent
          (addPermanent (addPermanent g4 bear p3 p3) p2AnchorDef p2 p2)
          bear p2 p2)
        leyADef p0 p0)
      leyBDef p0 p0
  let preTargetBear := (gPreB0.permanentsOf p3)[0]!
  let preP2Anchor := (gPreB0.permanentsOf p2).find? (·.name == p2AnchorDef.name) |>.get!
  let preP2Bear := (gPreB0.permanentsOf p2).find? (·.name == bear.name) |>.get!
  let preLeyA := (gPreB0.permanentsOf p0).find? (·.name == leyADef.name) |>.get!.id
  let preLeyB := (gPreB0.permanentsOf p0).find? (·.name == leyBDef.name) |>.get!.id
  let preRidA : ReplacementId := { kind := .entersWithExtraCounters, object := some preLeyA, counterKind := some .plusOnePlusOne }
  let preRidB : ReplacementId := { kind := .entersWithExtraCounters, object := some preLeyB, counterKind := some .plusOnePlusOne }
  let gPreBLink := addPermanent gPreB0 bear p0 p0
  let p0LinkBear := (gPreBLink.permanentsOf p0).find? (·.name == bear.name) |>.get!
  let gPreB1 :=
    ((((gPreBLink.exileUntilSourceLeaves (some preP2Bear.id) p0LinkBear (cause := some testCause)).createEffect
      (.layered (.objects #[preTargetBear.id]) (.control p0) (.whileSourceOnBattlefield preP2Anchor.id))
      (cause := some testCause)).createEffect
      (.replacement {
        id := preRidA, source := some preLeyA, controller := some p0, affectedPlayer := p0,
        kind := .entersWithExtraCounters none .plusOnePlusOne 1 }) (cause := some testCause)).createEffect
      (.replacement {
        id := preRidB, source := some preLeyB, controller := some p0, affectedPlayer := p0,
        kind := .entersWithExtraCounters none .plusOnePlusOne 2 }) (cause := some testCause))
  let gPreBOpen :=
    gPreB1.changes #[
      .pauseBatch preCkptBid (some testCause) none (some {
        objects := gPreB1.objects, players := gPreB1.players, effects := gPreB1.activeEffects,
        pending := .none, stack := gPreB1.stack }),
      .pushContinuationFrame {},
      .pushTask (.work (.closeBatch preCkptBid gPreB1.events.size)),
      .pushTask (.work (.gainLife p0 7 (some testCause))),
      .pushProposalScope p0 .activatedAbility ]
  let (gPreB2, preAb) := gPreBOpen.putStackAbility preTargetBear p0 (abilityEffect := some (Effect.gainLife 1))
  let preProp : ProposedSpell := {
    caster := p0, cost := ManaCost.empty, spellId := preAb.id, original := preAb
    originalSnapshot := gPreB2.snapshot preAb, kind := .activatedAbility
    sourceId := some preTargetBear.id, resolutionCast := true
  }
  let gPreBProposed := gPreB2.changes #[.proposedSpell (some preProp), .pending (.chooseX p0)]
  let gPreBPausedOnDep := mustApply gPreBProposed p2 .concede
  let depBatchId := gPreBPausedOnDep.currentBatch.map Prod.fst
  let gPreBResolved := mustApply gPreBPausedOnDep p0 (.chooseReplacement preRidA)
  let item1aOk :=
    repDid1 &&
    !gRepMid1.tasks.isEmpty &&
    (gRepDrained.player p1).leftTheGame &&
    gRepDrained.pending == payGen1 p0 &&
    depBatchId.isSome && depBatchId != some preCkptBid &&
    (gPreBResolved.player p2).leftTheGame &&
    gPreBResolved.proposedSpell.isNone &&
    gPreBResolved.proposalCheckpoints.isEmpty &&
    gPreBResolved.currentBatch.isNone &&
    (gPreBResolved.player p0).life == 27
  mustHold "1a.repauseChainAndPreCkptBatch" item1aOk &&
  mustHold "1.replay" (replayOk #[gRepMid1]) &&
  mustHold "1.replay" (replayOk #[gRepDrained]) &&
  mustHold "1.replay" (replayOk #[gPreBPausedOnDep]) &&
  mustHold "1.replay" (replayOk #[gPreBResolved])

#guard
  let nonAttGrantorDef : CardDef := { name := "P44i1 RelicGrantor", types := #[.artifact] }
  -- 1b. `Leaving.preBatchLegendSnapshotValid`:
  --     (i) Harmless Layer 5/7, non-static `.abilities` on filter/objects scopes, opponent filter-scope static effects,
  --         and `.player (.leftGame p2)` on `curPreG` keep `p0`'s snapshot-backed `.chooseLegend` valid!
  --     (ii) `openBatchPending` fallback when `g.pending` is `.none` and `false` on empty `promptIds`:
  let gLeg0 :=
    addPermanent
      (addPermanent
        (addPermanent
          (addPermanent (addPermanent g4 bear p0 p0) bear p0 p0)
          nonAttGrantorDef p0 p0)
        p2AnchorDef p2 p2)
      p2AnchorDef p1 p1
  let legBears := ((gLeg0.permanentsOf p0).filter (·.name == bear.name)).map (·.id)
  let p0Grantor := (gLeg0.permanentsOf p0).find? (·.name == nonAttGrantorDef.name) |>.get!
  let p2Src := (gLeg0.permanentsOf p2)[0]!
  let gLegPaused :=
    ((((((gLeg0.createEffect
      (.layered (.objects legBears) (.types .add #[] #[] #[.legendary]) (.whileSourceOnBattlefield p0Grantor.id))
      (cause := some testCause)).createEffect
      (.layered (.creaturesControlledBy p0) (.ptModify 1 1) (.whileSourceOnBattlefield p2Src.id))
      (cause := some testCause)).createEffect
      (.layered (.objects legBears) (.colors .set { blue := true }) (.whileSourceOnBattlefield p2Src.id))
      (cause := some testCause)).createEffect
      (.layered (.creaturesControlledBy p0) (.abilities { keywords := #[Keyword.flying] } .none) (.whileSourceOnBattlefield p2Src.id))
      (cause := some testCause)).createEffect
      (.layered (.creaturesControlledBy p1) (.types .add #[] #[] #[.legendary]) (.whileSourceOnBattlefield p2Src.id))
      (cause := some testCause)).checkSBA)
  let gLegAfterP2 := mustApply gLegPaused p2 .concede
  let stashedBid : BatchId := ⟨gLegAfterP2.nextBatchId + 40⟩
  let gStashedLegendBatch :=
    gLegAfterP2.changes #[
      .pending .none,
      .pauseBatch stashedBid (some testCause) none (some {
        objects := gLegPaused.objects, players := gLegPaused.players, effects := gLegPaused.activeEffects,
        pending := .chooseLegend p0 bear.name legBears, stack := gLegPaused.stack }) ]
  let openBatchFallbackValid := gStashedLegendBatch.preBatchLegendSnapshotValid
  let emptyBid : BatchId := ⟨gLegAfterP2.nextBatchId + 41⟩
  let gEmptyPromptBatch :=
    g4.changes #[
      .pauseBatch emptyBid (some testCause) none (some {
        objects := g4.objects, players := g4.players, effects := g4.activeEffects,
        pending := .none, stack := g4.stack }) ]
  let emptyPromptInvalid := !gEmptyPromptBatch.preBatchLegendSnapshotValid
  let item1bOk :=
    legBears.size == 2 &&
    gLegAfterP2.pending == .chooseLegend p0 bear.name legBears &&
    gLegAfterP2.preBatchLegendSnapshotValid &&
    openBatchFallbackValid &&
    emptyPromptInvalid
  mustHold "1b.preBatchLegendSnapshotValid" item1bOk &&
  mustHold "1.replay" (replayOk #[gLegAfterP2]) &&
  mustHold "1.replay" (replayOk #[gStashedLegendBatch])

#guard
  let p3LandDef : CardDef := { name := "P44i1 Forest", types := #[.land], activatedAbilities := #[ActivatedAbility.manaAbility (.sequence #[(.colored .green, .const 1)])] }
  -- 1c. Explicit control-flow owner (`TaskFrame.isControlOwner` / `hasControlOwner` / `queuedPriorityRecipient?`),
  --     `finishResolutionChoice` & `finishAndGrantPriority` respecting existing `.driver (.receivePriority _)`,
  --     and `.driver .finishResolution` (non-owner) receiving explicit bottom `.driver (.receivePriority p3)`:
  let gExplicitTail :=
    g4.changes #[
      .pushTask (.driver (.receivePriority p3)),
      .pushTask (.work (.gainLife p0 1 (some testCause))) ]
  let gExplicitTailDrained := gExplicitTail.finishAndGrantPriority p0
  let ensurePreservesExplicit :=
    gExplicitTail.hasControlOwner &&
    gExplicitTail.queuedPriorityRecipient? == some p3 &&
    (gExplicitTailDrained.player p0).life == (g4.player p0).life + 1 &&
    gExplicitTailDrained.priority == p3
  let gFraAlready :=
    (g4.changes #[.pushContinuationFrame {}, .pushTask (.driver (.receivePriority p3))]).finishResolutionChoice
  let gExplicitOuterThroughFrc :=
    g4.changes #[
      .pushContinuationFrame {},
      .pushTask (.driver (.receivePriority p2)),
      .pushTask (.driver .finishResolution) ]
  let explicitThroughFrcDetected :=
    gExplicitOuterThroughFrc.hasControlOwner &&
    gExplicitOuterThroughFrc.queuedPriorityRecipient? == some p2
  let gExplicitDrained := gExplicitOuterThroughFrc.finishAndGrantPriority p3
  let gImplicitWithStale :=
    g4.changes #[
      .pushContinuationFrame {},
      .pushTask (.work (.gainLife p0 0 (some testCause))),
      .pushTask (.driver .finishResolution) ]
  let implicitDetected :=
    !gImplicitWithStale.hasControlOwner &&
    gImplicitWithStale.queuedPriorityRecipient?.isNone
  let gStampedOverStale := gImplicitWithStale.finishAndGrantPriority p3
  let gManaStale0 :=
    (addPermanent g4 p3LandDef p3 p3).changes #[
      .priority p3,
      .pushContinuationFrame {},
      .pushTask (.driver .finishResolution) ]
  let p3LandId := (gManaStale0.permanentsOf p3)[0]!.id
  let gManaStamped := mustApply gManaStale0 p3 (.tapForMana p3LandId (.colored .green))
  let item1cOk :=
    ensurePreservesExplicit &&
    gFraAlready.priority == p3 &&
    explicitThroughFrcDetected &&
    gExplicitDrained.priority == p2 &&
    implicitDetected &&
    gStampedOverStale.priority == p3 &&
    (gStampedOverStale.events.any fun ev =>
      ev.change == .engine (.insertTask 0 (.driver (.receivePriority p3)))) &&
    gManaStamped.priority == p3 &&
    (gManaStamped.events.any fun ev =>
      ev.change == .engine (.insertTask 0 (.driver (.receivePriority p3))))
  mustHold "1c.priorityContinuationGuards" item1cOk &&
  mustHold "1.replay" (replayOk #[gFraAlready]) &&
  mustHold "1.replay" (replayOk #[gExplicitDrained]) &&
  mustHold "1.replay" (replayOk #[gStampedOverStale]) &&
  mustHold "1.replay" (replayOk #[gManaStamped])

end Part10G9

end Phase44Item1EventAlignment

end Mtg.Engine.EventTests.Shard2

-- Merged from Part10c.lean
namespace Mtg.Engine.EventTests.Shard3
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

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
      | .rules _ (.permanent (.tapped snap true _)) (.costPayment .tap q (some fid)) _ =>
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
      | .rules _ (.permanent (.tapped snap true _)) (.costPayment .tap q (some fid)) _ =>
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

end Mtg.Engine.EventTests.Shard3

-- Merged from Part10d.lean
namespace Mtg.Engine.EventTests.Shard4
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

section Phase44Item2EventAlignment

namespace Part10G10

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def p3 : PlayerId := ⟨3⟩

private def g4 :=
  (miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })).change
    (.addPlayer { id := p3, name := "Jace" })

private def eqDef : CardDef := { name := "P44i2 Eq", types := #[.artifact], subtypes := #[.equipment] }

#guard
  let survEqDef : CardDef := { name := "P44i2 SurvEq", types := #[.artifact], subtypes := #[.equipment] }
  -- 2a. `coDepartingIds` `.whileInZone` + `extraSkipIds` in `endControlEffectsSimultaneously` & `runEndControlExileLoop`,
  --     `skipLogIds` on co-departing copy restoration (while preserving copy-end log on surviving permanents),
  --     and `pre.name` in `Attachments.unattachFrom` + `(preState? := some board)` in `Movement.move`:
  let gP3Gone := mustApply g4 p3 .concede
  let gCo0 :=
    insertObject
      (addPermanent
        (addPermanent (addPermanent gP3Gone eqDef p0 p3) survEqDef p0 p0)
        bear p2 p2)
      bear p2 (.graveyard p2)
  let stolenEq := (gCo0.objects.filter (fun o => o.zone == .battlefield && o.name == eqDef.name))[0]!
  let survEq := (gCo0.permanentsOf p0).find? (·.name == survEqDef.name) |>.get!
  let p2Host := (gCo0.permanentsOf p2).find? (·.name == bear.name) |>.get!
  let p2GyId := (gCo0.player p2).graveyard.back!
  let gCo1 :=
    (((((gCo0.createEffect
        (.layered (.objects #[stolenEq.id]) (.control p2) (.whileInZone p2GyId (.graveyard p2)))
        (cause := some testCause)).record
        (GameEvent.attached gCo0.turnNumber (gCo0.snapshot stolenEq) p2Host.id (cause := testCause))).record
        (GameEvent.attached gCo0.turnNumber (gCo0.snapshot survEq) p2Host.id (cause := testCause))).createEffect
        (.layered (.objects #[stolenEq.id]) (.copy hero) (.whileSourceOnBattlefield p2Host.id))
        (cause := some testCause)).createEffect
        (.layered (.objects #[survEq.id]) (.copy hero) (.whileSourceOnBattlefield p2Host.id))
        (cause := some testCause))
  let preCoEvIdx := gCo1.events.size
  let preCoLogIdx := gCo1.log.size
  let gCoAfter := mustApply gCo1 p2 .concede
  let coSlice := gCoAfter.events.extract preCoEvIdx gCoAfter.events.size
  let coLogs := gCoAfter.log.extract preCoLogIdx gCoAfter.log.size
  let coUnattachedIds :=
    coSlice.filterMap fun ev =>
      match ev.change with
      | .rules (.permanent (.unattached eo _)) => eo.id
      | _ => none
  -- `Movement.move` `(preState? := some board)` + `Attachments.unattachFrom` `pre.name`:
  let gMoveUn0 := addPermanent (addPermanent g4 bear p0 p0) eqDef p0 p0
  let muHost := (gMoveUn0.permanentsOf p0).find? (·.name == bear.name) |>.get!
  let muEq := (gMoveUn0.permanentsOf p0).find? (·.name == eqDef.name) |>.get!
  let gMoveUn1 :=
    (gMoveUn0.record (GameEvent.attached gMoveUn0.turnNumber (gMoveUn0.snapshot muEq) muHost.id (cause := testCause))).createEffect
      (.layered (.objects #[muEq.id]) (.copy hero) (.whileSourceOnBattlefield muHost.id))
      (cause := some testCause)
  let preMuLogIdx := gMoveUn1.log.size
  let (gMoveUnAfter, _) := gMoveUn1.move muHost.id (.graveyard p0) none (cause := some testCause)
  let muLogs := gMoveUnAfter.log.extract preMuLogIdx gMoveUnAfter.log.size
  let item2aOk :=
    (gCoAfter.followMovedToZone? stolenEq.id (· == .exile)).isSome &&
    coUnattachedIds == #[survEq.id] &&
    !coLogs.any (fun s => s.contains s!"{eqDef.name} is no longer a copy") &&
    coLogs.any (fun s => s.contains s!"{survEqDef.name} is no longer a copy") &&
    muLogs.any (· == s!"{hero.name} becomes unattached") &&
    !muLogs.any (· == s!"{eqDef.name} becomes unattached")
  mustHold "2a.coDepartingAndUnattachPreName" item2aOk &&
  mustHold "2.replay" (replayOk #[gCoAfter]) &&
  mustHold "2.replay" (replayOk #[gMoveUnAfter])

#guard
  let cmdCardDef : CardDef := { name := "P44i2 CmdRelic", types := #[.artifact] }
  let embDef : CardDef := { name := "P44i2 Emblem", types := #[] }
  -- 2b. Simultaneous `Turns.clearEOT` `preExpire` `.commandEmblem` expiry (preserving `.ringBearer`),
  --     cease-first `.commandEmblem` expiry in `Core.expireEffectById`, and controlled-not-owned `.command` departure:
  let gSimEmb0 := insertObject (addPermanent g4 bear p0 p0) embDef p1 .command (some p1)
  let myRingBear := (gSimEmb0.permanentsOf p0)[0]!
  let simEmb := (gSimEmb0.objects.filter (·.zone == .command))[0]!
  let gSimEmb1 :=
    ((((gSimEmb0.createEffect
      (.gameRule (.commandEmblem simEmb.id) .untilEndOfTurn) (cause := some testCause)).createEffect
      (.layered (.objects #[myRingBear.id]) (.control p1) (.whileInZone simEmb.id .command))
      (cause := some testCause)).createEffect
      (.layered (.objects #[myRingBear.id]) (.control p0) .untilEndOfTurn)
      (cause := some testCause)).record
      (GameEvent.ringTempted gSimEmb0.turnNumber p0 (some myRingBear.id) 1 (cause := some testCause)))
  let gSimEmbAfter := gSimEmb1.clearEOT
  let gExpById0 := insertObject (addPermanent g4 eqDef p0 p0) embDef p0 .command (some p0)
  let expAnchor := (gExpById0.permanentsOf p0)[0]!
  let expEmb := (gExpById0.objects.filter (·.zone == .command))[0]!
  let gExpById1 :=
    gExpById0.createEffect
      (.gameRule (.commandEmblem expEmb.id) (.whileSourceOnBattlefield expAnchor.id))
      (cause := some testCause)
  let preExpByIdIdx := gExpById1.events.size
  let (gExpByIdAfter, _) := gExpById1.move expAnchor.id .exile none (cause := some testCause)
  let expSlice := gExpByIdAfter.events.extract preExpByIdIdx gExpByIdAfter.events.size
  let expCeasePos? := expSlice.findIdx? fun ev =>
    match ev.change with | .rules (.zone (.ceasedToExist eo)) => eo.id == some expEmb.id | _ => false
  let expEffPos? := expSlice.findIdx? fun ev =>
    match ev.change with | .rules (.continuousEffect (.expired ..)) => true | _ => false
  let gCmdDep0 :=
    insertObject
      (insertObject (mustApply g4 p3 .concede) embDef p0 .command (some p2))
      cmdCardDef p0 .command (some p2)
  let nonCardCmd := (gCmdDep0.objects.filter (fun o => o.zone == .command && o.name == embDef.name))[0]!
  let cardCmd := (gCmdDep0.objects.filter (fun o => o.zone == .command && o.name == cmdCardDef.name))[0]!
  let gCmdDepAfter := mustApply gCmdDep0 p2 .concede
  let item2bOk :=
    (gSimEmbAfter.findObject? simEmb.id).isNone &&
    (gSimEmbAfter.player p0).ringBearerId == some myRingBear.id &&
    (gExpByIdAfter.findObject? expEmb.id).isNone &&
    gExpByIdAfter.log.any (· == s!"{embDef.name} ends") &&
    (match expCeasePos?, expEffPos? with | some cIdx, some eIdx => cIdx < eIdx | _, _ => false) &&
    (gCmdDepAfter.findObject? nonCardCmd.id).isNone &&
    (gCmdDepAfter.followMovedToZone? cardCmd.id (· == .exile)).isSome
  mustHold "2b.clearEotEmblemAndCommandLeave" item2bOk &&
  mustHold "2.replay" (replayOk #[gSimEmbAfter]) &&
  mustHold "2.replay" (replayOk #[gExpByIdAfter]) &&
  mustHold "2.replay" (replayOk #[gCmdDepAfter])

#guard
  -- 2c. 2HG departed higher-index teammate CR 800.4i expiry, `.playFromExile` `grantee` normalization & expiry logging,
  --     and CR 500.7 `lastRegularTurnSeat` regular-turn resumption:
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
    seed := 442
    startingPlayer := some 0
  }
  let gT0 : Game :=
    match Start.start cfg2hg with
    | .ok g => (keepOpeningHands g 30).advanceStep
    | .error e => panic! e
  let gTWithBear := addPermanent gT0 bear ⟨0⟩ ⟨0⟩
  let a0BearId := (gTWithBear.permanentsOf ⟨0⟩)[0]!.id
  let (gB1Gone, _, _) :=
    (gTWithBear.record (GameEvent.playerLost gTWithBear.turnNumber ⟨3⟩ .lifeZeroOrLess)).playerLeavesGameCore ⟨3⟩
  let gB1Eff :=
    (gB1Gone.createEffect
      (.layered (.objects #[a0BearId]) (.ptModify 2 2) (.untilNextTurnOf ⟨3⟩))
      (cause := some testCause)).createEffect
      (.playerRule ⟨3⟩ (.additionalLands 1) .untilEndOfTurn)
      (cause := some testCause)
  -- Advance across both halves of Team A's shared turn (`⟨0⟩ -> ⟨1⟩ -> ⟨2⟩`) to Team B (`⟨2⟩`, whose higher-index teammate `⟨3⟩` already departed):
  let gAtTeamB := gB1Eff.startNextTurnAndBegin.startNextTurnAndBegin
  -- `.playFromExile` `grantee` normalization + expiry logging:
  let gPerm0 := insertObject (insertObject g4 bear p1 .exile) hero p1 .exile
  let exImpId := (gPerm0.objects.filter (fun o => o.zone == .exile && o.name == bear.name))[0]!.id
  let exWhileId := (gPerm0.objects.filter (fun o => o.zone == .exile && o.name == hero.name))[0]!.id
  let gPerm1 :=
    (gPerm0.createEffect
      (.permission (some p0) (.playFromExile exImpId { player := p1 }) (.untilNextTurnOf p0))
      (cause := some testCause)).createEffect
      (.permission (some p0) (.playFromExile exWhileId { player := p1, whileExiled := true }) (.untilNextTurnOf p0))
      (cause := some testCause)
  let normPermOk :=
    (gPerm1.playPermissionOf? (gPerm1.object! exImpId)).any (·.player == p0) &&
    gPerm1.mayPlayFromExile p0 (gPerm1.object! exImpId) &&
    !gPerm1.mayPlayFromExile p1 (gPerm1.object! exImpId)
  let prePermExpLog := gPerm1.log.size
  let gPermExpired := gPerm1.expireUntilTurnCommandEffects p0
  let permExpLogs := gPermExpired.log.extract prePermExpLog gPermExpired.log.size
  -- CR 500.7 `lastRegularTurnSeat`: `p0` on regular turn, `p2` concedes, `p1` takes an extra turn ->
  -- after `p1`'s extra turn ends, regular turn order resumes from `lastRegularTurnSeat == p0` at `p1`'s regular turn
  -- (NOT advancing past `p1` to skip `p2` into `p3`!):
  let gReg0 := addPermanent g4 bear p0 p0
  let p2PhasedId := (gReg0.permanentsOf p0)[0]!.id
  let gRegStolen :=
    gReg0.createEffect (.layered (.objects #[p2PhasedId]) (.control p2) .indefinite)
      (cause := some testCause)
  let gReg1 :=
    (mustApply (gRegStolen.phaseOut (gRegStolen.object! p2PhasedId) (cause := some testCause)) p2 .concede).record
      (GameEvent.extraTurnAdded gReg0.turnNumber p1 (cause := testCause))
  let gInP1Extra := gReg1.startNextTurnAndBegin
  let gResumedP1Regular := gInP1Extra.startNextTurnAndBegin
  let gAfterP1RegularToP3 := gResumedP1Regular.startNextTurnAndBegin
  let item2cOk :=
    gAtTeamB.activePlayer == ⟨2⟩ &&
    !gAtTeamB.activeEffects.any (fun (_, s) =>
      match s with
      | .layered _ (.ptModify 2 2) (.untilNextTurnOf _) => true
      | .playerRule q (.additionalLands 1) .untilEndOfTurn => q == ⟨3⟩
      | _ => false) &&
    normPermOk &&
    permExpLogs.any (· == s!"{bear.name} can no longer be played from exile") &&
    !permExpLogs.any (· == s!"{hero.name} can no longer be played from exile") &&
    gInP1Extra.activePlayer == p1 &&
    gInP1Extra.lastRegularTurnSeat == p0 &&
    gResumedP1Regular.activePlayer == p1 &&
    (gResumedP1Regular.object! p2PhasedId).status.phasedOut &&
    gAfterP1RegularToP3.activePlayer == p3 &&
    !(gAfterP1RegularToP3.object! p2PhasedId).status.phasedOut
  mustHold "2c.twoHgGranteeAndLastRegularTurn" item2cOk &&
  mustHold "2.replay" (replayOk #[gAtTeamB]) &&
  mustHold "2.replay" (replayOk #[gPermExpired]) &&
  mustHold "2.replay" (replayOk #[gResumedP1Regular]) &&
  mustHold "2.replay" (replayOk #[gAfterP1RegularToP3])

end Part10G10

end Phase44Item2EventAlignment

section Phase44Item3EventAlignment

namespace Part10G11

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def g3 := miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })

-- 3c. `Core.isInitialMaterialize`:
--     (i) `noSourceSentinelId` on a queued `WaitingTrigger` does NOT poison subsequent genuine `addPermanent`;
--     (ii) same-ID `.moved` / mana `.abilityActivated` on pre-existing newer object does NOT mask pre-existence;
--     (iii) pre-existing newer object that ceases after `matIdx` STILL proves `older` pre-existed (`createdSinceBound` scan);
--     (iv) secondary `ObjectId` reference (`.cantUntap` source) before `matIdx` proves pre-existence:
private def sentinelTrig : WaitingTrigger := {
  controller := p0
  source := { id := noSourceSentinelId, printed := bear, owner := p0, zone := .battlefield }
  ability := default
}

private def gSent0 := g3.change (.enqueueWaitingTriggers #[sentinelTrig])

private def gSent1 := addPermanent gSent0 bear p0 p0

#guard
  let backFlyerDef : CardDef := { hero with name := "P44i3 BackFlyer", keywords := #[Keyword.flying] }
  let frontDfcDef : CardDef := { bear with name := "P44i3 FrontWalker", otherFace := some backFlyerDef }
  -- 3a. `Core.controlChanged`: off-battlefield `false`, inactive `.objects` `.control` `false`,
  --     and same-ID `.materializeObject` historical controller change `true`:
  let gHandCard := insertObject g3 bear p0 (.hand p0)
  let handObj := gHandCard.object! (gHandCard.player p0).hand.back!
  let gInact0 := addPermanent (addPermanent g3 bear p0 p0) hero p1 p1
  let inactTarget := (gInact0.permanentsOf p0)[0]!
  let inactSrc := (gInact0.permanentsOf p1)[0]!
  let gInact1 :=
    gInact0.createEffect
      (.layered (.objects #[inactTarget.id]) (.control p1) (.whileSourceHasCounter inactSrc.id .charge))
      (cause := some testCause)
  let gMatCtrl0 := addPermanent g3 bear p0 p1
  let matPerm := (gMatCtrl0.permanentsOf p1)[0]!
  let gMatCtrl1 :=
    gMatCtrl0.change (.materializeObject { matPerm with defaultController := some p0, controller := some p0 })
  let item3aOk :=
    !gHandCard.controlChanged handObj &&
    !gInact1.controlChanged (gInact1.object! inactTarget.id) &&
    gMatCtrl1.controllerOf (gMatCtrl1.object! matPerm.id) == some p0 &&
    gMatCtrl1.controlChanged (gMatCtrl1.object! matPerm.id)
  -- 3b. `objectCounterCountAt` `.tapped` pre-snapshot (`duringControllersTurn := true`) + non-initial `.materializeObject`,
  --     `objectZoneAndPhasedOutAt?` / `HistoricalSlice` non-initial `.materializeObject` rollback,
  --     `hasSummoningSickness` non-initial arrival onto `.battlefield`, and DFC `swapCardFace` in `HistoricalSlice`:
  let gCntBase := addPermanent g3 bear p0 p0
  let gCnt0 := quiet (gCntBase.addCounters (gCntBase.permanentsOf p0)[0]! .plusOnePlusOne 2 (cause := some testCause))
  let cntObj0 := (gCnt0.permanentsOf p0)[0]!
  let gCntTapped := gCnt0.becomeTapped cntObj0 (cause := some testCause)
  let cntTappedObj := gCntTapped.object! cntObj0.id
  let gCntMatZero := gCntTapped.change (.materializeObject { cntTappedObj with status := { cntTappedObj.status with counters := #[] } })
  let gNonInit0 := quiet (insertObject g3 bear p0 (.hand p0))
  let nonInitHandObj := gNonInit0.object! (gNonInit0.player p0).hand.back!
  -- Emit a pre-materialize event referencing `nonInitHandObj` in `.hand p0`, then materialize `nonInitHandObj` onto `.battlefield`:
  let gNonInit1 :=
    (gNonInit0.record
      (GameEvent.spellCast gNonInit0.turnNumber p0 { (gNonInit0.snapshot nonInitHandObj) with zone := .hand p0 } (.hand p0))).change
      (.materializeObject { nonInitHandObj with zone := .battlefield, defaultController := some p0, controller := some p0 })
  let gDfc0 :=
    quiet
      ((addPermanent g3 frontDfcDef p0 p0).createEffect
        (.layered (.creaturesWithout #[Keyword.flying]) (.control p1) .indefinite)
        (cause := some testCause))
  let dfcId := (gDfc0.permanentsOf p1)[0]!.id
  let gDfcTransformed := gDfc0.transformPermanent p0 (some dfcId) (cause := some testCause)
  let item3bOk :=
    gCntMatZero.objectCounterCountAt cntObj0.id .plusOnePlusOne 0 == 2 &&
    gCntMatZero.objectCounterCountAt cntObj0.id .plusOnePlusOne 1 == 2 &&
    gNonInit1.objectZoneAndPhasedOutAt? nonInitHandObj.id 0 == some (.hand p0, false) &&
    gNonInit1.hasSummoningSickness (gNonInit1.object! nonInitHandObj.id) &&
    gDfc0.controllerOf (gDfc0.object! dfcId) == some p1 &&
    gDfcTransformed.controllerOf (gDfcTransformed.object! dfcId) == some p0 &&
    gDfcTransformed.controlChanged (gDfcTransformed.object! dfcId)
  mustHold "3a.controlChangedGuards" item3aOk &&
  mustHold "3.replay" (replayOk #[gHandCard]) &&
  mustHold "3.replay" (replayOk #[gInact1]) &&
  mustHold "3.replay" (replayOk #[gMatCtrl1]) &&
  mustHold "3b.counterAndNonInitialSlice" item3bOk

#guard
  let preSentIdx := gSent0.events.size
  let freshAfterSentId := (gSent1.permanentsOf p0)[0]!.id
  let manaRelicDef : CardDef := { name := "P44i3 ManaRelic", types := #[.artifact], activatedAbilities := #[ActivatedAbility.manaAbility (.sequence #[(.colorless, .const 1)])] }
  let gNewerMana0 := quiet (addPermanent (addPermanent g3 bear p0 p0) manaRelicDef p0 p0)
  let olderBear := (gNewerMana0.permanentsOf p0).find? (·.name == bear.name) |>.get!
  let newerRelic := (gNewerMana0.permanentsOf p0).find? (·.name == manaRelicDef.name) |>.get!
  let gNewerMana1 := mustApply (gNewerMana0.change (.materializeObject olderBear)) p0 (.tapForMana newerRelic.id .colorless)
  let (gTokDep0, preNewerTok) := (addPermanent g3 bear p0 p0).createOneToken p0 hero (cause := some testCause)
  let gTokDepQuiet := quiet gTokDep0
  let olderBeforeTok := (gTokDepQuiet.permanentsOf p0).find? (·.name == bear.name) |>.get!
  let gTokDep1 :=
    (gTokDepQuiet.change (.materializeObject olderBeforeTok)).ceaseToExist preNewerTok.id (cause := some testCause)
  let gSecRef0 := quiet (addPermanent (addPermanent g3 bear p0 p0) hero p0 p0)
  let secTgt := (gSecRef0.permanentsOf p0).find? (·.name == bear.name) |>.get!
  let secSrc := (gSecRef0.permanentsOf p0).find? (·.name == hero.name) |>.get!
  let gSecRef1 :=
    (gSecRef0.createEffect (.gameRule (.cantUntap secTgt.id secSrc.id) .untilEndOfTurn)
      (cause := some testCause)).change (.materializeObject secSrc)
  let item3cOk :=
    gSent1.objectZoneAndPhasedOutAt? freshAfterSentId preSentIdx == none &&
    gNewerMana1.objectZoneAndPhasedOutAt? olderBear.id 0 == some (.battlefield, false) &&
    gTokDep1.objectZoneAndPhasedOutAt? olderBeforeTok.id 0 == some (.battlefield, false) &&
    gSecRef1.objectZoneAndPhasedOutAt? secSrc.id 0 == some (.battlefield, false)
  mustHold "3c.isInitialMaterializeCoverage" item3cOk

#guard
  -- 3d. Simultaneous phase-out batch pre-slice LKI in `Phasing.phaseOutPermanents` / `phaseInControlled`
  --     and 2HG shared-extra-turn `initAp` in `departedNextTurnWouldHaveBegunSince`:
  let gPhSim0 := addPermanent (addPermanent g3 hero p0 p0) bear p1 p1
  let phCtrlSrc := (gPhSim0.permanentsOf p0)[0]!
  let phStolen := (gPhSim0.permanentsOf p1)[0]!
  let gPhSimPre :=
    gPhSim0.createEffect
      (.layered (.objects #[phStolen.id]) (.control p0) (.whileSourceOnBattlefield phCtrlSrc.id))
      (cause := some testCause)
  let gPhSim1 :=
    gPhSimPre.phaseOutPermanents #[gPhSimPre.object! phCtrlSrc.id, gPhSimPre.object! phStolen.id] (cause := some testCause)
  let gPhAfterP1Untap := gPhSim1.phaseInControlled p1
  let gPhAfterP0Untap := gPhAfterP1Untap.phaseInControlled p0
  let cfg2hg3 : StartConfig := {
    seats := #[
      { name := "A0", deck := testRedDeck, teammate := some ⟨1⟩ },
      { name := "A1", deck := testGreenDeck, teammate := some ⟨0⟩ },
      { name := "B0", deck := testRedDeck, teammate := some ⟨3⟩ },
      { name := "B1", deck := testGreenDeck, teammate := some ⟨2⟩ },
      { name := "C0", deck := testRedDeck, teammate := some ⟨5⟩ },
      { name := "C1", deck := testGreenDeck, teammate := some ⟨4⟩ }
    ]
    format := .constructed
    seed := 443
    startingPlayer := some 4
  }
  let g2hgInit0 : Game :=
    match Start.start cfg2hg3 with
    | .ok g => (keepOpeningHands g 30).advanceStep
    | .error e => panic! e
  let g2hgTeamBGone := mustApply g2hgInit0 ⟨2⟩ .concede
  let g2hgWithPerm := addPermanent g2hgTeamBGone bear ⟨0⟩ ⟨2⟩
  let b0PhasedId := (g2hgWithPerm.objects.filter (fun o => o.zone == .battlefield && o.name == bear.name))[0]!.id
  let g2hgPhased := g2hgWithPerm.phaseOut (g2hgWithPerm.object! b0PhasedId) (cause := some testCause)
  -- Advance across Team C's regular turn (`⟨4⟩ -> ⟨5⟩`) into the first half of Team A's shared extra turn (`⟨0⟩`, `extraTurns == #[⟨1⟩]`):
  let g2hgExtraA0 :=
    (g2hgPhased.record
      (GameEvent.extraTurnAdded g2hgPhased.turnNumber ⟨0⟩ (cause := testCause))).startNextTurnAndBegin.startNextTurnAndBegin
  -- Pre-`turnBegan` slice in the middle of Team A's shared extra turn (`activePlayer == ⟨0⟩`, `startingPlayer == ⟨4⟩`):
  -- advancing `⟨0⟩` extra -> `⟨1⟩` extra -> `⟨0⟩` regular must keep `b0PhasedId` phased out until Team A finishes (`⟨0⟩ -> ⟨1⟩ -> ⟨4⟩`):
  let g2hgQuietSlice :=
    ((quiet g2hgExtraA0).record (GameEvent.stepBegan g2hgExtraA0.turnNumber .precombatMain ⟨0⟩)).startNextTurnAndBegin
  let g2hgResumeRegA0 := g2hgQuietSlice.startNextTurnAndBegin
  let preAfterTeamAIdx := g2hgResumeRegA0.events.size
  let g2hgAfterTeamAToC0 := g2hgResumeRegA0.startNextTurnAndBegin.startNextTurnAndBegin
  let afterTeamAEvents := g2hgAfterTeamAToC0.events.extract preAfterTeamAIdx g2hgAfterTeamAToC0.events.size
  let item3dOk :=
    (gPhSim1.object! phCtrlSrc.id).status.phasedOut &&
    (gPhSim1.object! phStolen.id).status.phasedOut &&
    (gPhAfterP1Untap.object! phStolen.id).status.phasedOut &&
    !(gPhAfterP0Untap.object! phStolen.id).status.phasedOut &&
    g2hgQuietSlice.activePlayer == ⟨1⟩ &&
    (g2hgQuietSlice.object! b0PhasedId).status.phasedOut &&
    g2hgResumeRegA0.activePlayer == ⟨0⟩ &&
    (g2hgResumeRegA0.object! b0PhasedId).status.phasedOut &&
    g2hgAfterTeamAToC0.activePlayer == ⟨4⟩ &&
    afterTeamAEvents.any (fun ev =>
      match ev.change with
      | .rules (.permanent (.phasedIn eo _)) => eo.id == some b0PhasedId
      | _ => false) &&
    (g2hgAfterTeamAToC0.followMovedToZone? b0PhasedId (· == .exile)).isSome
  let gFullSent := gSent1
  mustHold "3d.simultaneousPhaseOutAnd2hgInitAp" item3dOk &&
  mustHold "3.replay" (replayOk #[gPhSim1]) &&
  mustHold "3.replay" (replayOk #[gPhAfterP0Untap]) &&
  mustHold "3.replay" (replayOk #[gFullSent])

end Part10G11

end Phase44Item3EventAlignment

section Phase44Item4EventAlignment

namespace Part10G12

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def g2 := miniAfterDraw

-- 4b. Plain-`{T}` `manaSourcesForProposed` & `Agent` non-`{T}` source usability,
--     plus `Agent.chooseActivate` / `defaultChoiceAction` tap-cost mana-source conflict prevention:
private def selfTapSacRelicDef : CardDef := {
  name := "P44i4 Bauble"
  types := #[.artifact]
  activatedAbilities := #[
    { cost := CostSpec.ofItems #[.mana (ManaCost.ofGeneric 1), .sacrifice (.exact 1) .self], effect := Effect.abilityDraw 1 },
    ActivatedAbility.manaAbility (.sequence #[(.colorless, .const 1)])
  ]
}

private def dork22Def : CardDef := {
  creature "P44i4 ElfDork" ManaCost.empty #[.elf, .druid] 2 2 with
  activatedAbilities := #[ActivatedAbility.manaAbility (.sequence #[(.colored .green, .const 1)])]
}

-- 4c. Non-cast `Event.castEventBound` (`0` on activated abilities, `.turnFaceUp`, and uncast permanents)
--     and `Core.treasureManaSpent` requiring `g.wasCast`:
private def treasureTokDef : CardDef := {
  name := "Treasure"
  types := #[.artifact]
  subtypes := #[.treasure]
  isToken := true
  activatedAbilities := #[{
    cost := CostSpec.ofItems #[.tapSelf, .sacrifice (.exact 1) .self]
    effect := { Effect.addMana #[.colorless] with }
  }]
}

-- 4d. `tapForMana` conditional-land fallback, Layer-6 `copiedFromGy` under `!retainsPrintedAbilities`,
--     `.elf` subtype mana restriction, and `putStunCounterOnSource` / `sacrificeAnotherCreatureOrArtifact` mana abilities:
private def condLandWithGrantDef : CardDef := {
  name := "P44i4 CondLanternLand"
  types := #[.land]
  activatedAbilities := #[
    ActivatedAbility.manaAbility (.oneOf (.explicit #[.colored .blue]) (.const 1))
      (condition? := some ActivatedAbility.condEnteredThisTurnOrControlBasicLand),
    { cost := CostSpec.ofItems #[.tapSelf], effect := { Effect.addAnyColor with } }
  ]
}

private def condLandOnlyDef : CardDef := {
  name := "P44i4 CondOnlyLand"
  types := #[.land]
  activatedAbilities := #[
    ActivatedAbility.manaAbility (.oneOf (.explicit #[.colored .blue]) (.const 1))
      (condition? := some ActivatedAbility.condEnteredThisTurnOrControlBasicLand)
  ]
}

private def gCond0 := quiet (addPermanent (addPermanent g2 condLandWithGrantDef p0 p0) condLandOnlyDef p0 p0)

private def condGrantId := (gCond0.permanentsOf p0).find? (·.name == condLandWithGrantDef.name) |>.get!.id

private def gCondTappedBlue := mustApply gCond0 p0 (.tapForMana condGrantId (.colored .blue))

-- Unrelated cost payment (`choiceCostPaid`) does not waive `sourceId` battlefield presence or control,
-- and `tapForMana` rejects tapped, summoning-sick, unaffordable, or proposal-reserved abilities:
private def crewDiscSkiffDef : CardDef := {
  name := "P44i4 CrewDiscSkiff"
  types := #[.artifact]
  subtypes := #[.vehicle]
  power := some (.fixed 3)
  toughness := some (.fixed 3)
  activatedAbilities := #[
    { cost := CostSpec.ofItems #[.discard (.exact 1) .hand, .tapObjects (.totalPowerAtLeast (.const 2)) (.all #[.otherThan .this, .hasType .creature, .tapped false, .controlledBy .you])], effect := Effect.gainLife 2 }
  ]
}

private def gCrewDisc0 := addPermanent (addPermanent g2 crewDiscSkiffDef p0 p0) bear p0 p0

private def cdSkiffId := (gCrewDisc0.permanentsOf p0).find? (·.name == crewDiscSkiffDef.name) |>.get!.id

private def cdPilotId := (gCrewDisc0.permanentsOf p0).find? (·.name == bear.name) |>.get!.id

private def gCrewAfterTap :=
  mustApply (mustApply gCrewDisc0 p0 (.activate cdSkiffId 0)) p0 (.choosePermanents #[cdPilotId])

private def gCrewBounced := (gCrewAfterTap.move cdSkiffId (.hand p0) none (cause := some testCause)).1

#guard
  -- 4a. CR 602.2b `.crew` target-before-cost ordering, `.crew` + `CostPick` handoff,
  --     and `ProposedSpell.abilityIdx` duplicate `onceEachTurn` tracking:
  let targetedCrewDef : CardDef := {
    name := "P44i4 TargetedSkiff"
    types := #[.artifact]
    subtypes := #[.vehicle]
    power := some (.fixed 3)
    toughness := some (.fixed 3)
    activatedAbilities := #[
      { cost := CostSpec.ofItems #[.tapObjects (.totalPowerAtLeast (.const 2)) (.all #[.otherThan .this, .hasType .creature, .tapped false, .controlledBy .you])], effect := Effect.pump 1 1 },
      { cost := CostSpec.ofItems #[.sacrifice (.exact 1) .self, .tapObjects (.totalPowerAtLeast (.const 2)) (.all #[.otherThan .this, .hasType .creature, .tapped false, .controlledBy .you])], effect := Effect.gainLife 2 }
    ]
  }
  let gTc0 := addPermanent (addPermanent g2 targetedCrewDef p0 p0) bear p0 p0
  let skiffId := (gTc0.permanentsOf p0).find? (·.name == targetedCrewDef.name) |>.get!.id
  let skiffPilotId := (gTc0.permanentsOf p0).find? (·.name == bear.name) |>.get!.id
  let gTcStep1 := mustApply gTc0 p0 (.activate skiffId 0)
  let targetsFirst := gTcStep1.pending == .chooseTargets p0
  let gTcStep2 := mustApply gTcStep1 p0 (.target (.permanent skiffPilotId))
  let crewSecond :=
    match gTcStep2.pending with
    | .resolutionChoice q (.payProposalCost vid (.crew _ 2)) => q == p0 && vid == skiffId
    | _ => false
  let gTcStep3 := mustApply gTcStep2 p0 (.choosePermanents #[skiffPilotId])
  -- Crew + `sacrificeSource` runs `completeActivation` (`skiffId` sacrificed to graveyard):
  let gCrewSac1 := mustApply gTc0 p0 (.activate skiffId 1)
  let gCrewSac2 := mustApply gCrewSac1 p0 (.choosePermanents #[skiffPilotId])
  -- Duplicate `turnLimit? := some 1` abilities (`abDup` at idx 0 AND idx 1): activating idx 1 marks idx 1 ONLY:
  let abDup : ActivatedAbility := {
    cost := CostSpec.empty
    effect := Effect.gainLife 1
    turnLimit? := some 1
  }
  let dupOnceDef : CardDef := {
    name := "P44i4 DupOnceRelic"
    types := #[.artifact]
    activatedAbilities := #[abDup, abDup]
  }
  let gDup0 := addPermanent g2 dupOnceDef p0 p0
  let dupId := (gDup0.permanentsOf p0)[0]!.id
  let gDup1 := mustApply gDup0 p0 (.activate dupId 1)
  let dupObj1 := gDup1.object! dupId
  let item4aOk :=
    targetsFirst && crewSecond &&
    gTcStep3.stack.size == 1 && (gTcStep3.object! skiffPilotId).status.tapped &&
    gCrewSac2.stack.size == 1 &&
    (gCrewSac2.followMovedToZone? skiffId (· == .graveyard p0)).isSome &&
    gDup1.abilitiesActivatedThisTurn dupId == #[1] &&
    gDup1.canActivate p0 dupObj1 abDup (idx? := some 0) &&
    !gDup1.canActivate p0 dupObj1 abDup (idx? := some 1)
  mustHold "4a.crewOrderAndAbilityIdx" item4aOk &&
  mustHold "4.replay" (replayOk #[gTcStep3]) &&
  mustHold "4.replay" (replayOk #[gCrewSac2]) &&
  mustHold "4.replay" (replayOk #[gDup1])

#guard
  let gBauble0 := addPermanent g2 selfTapSacRelicDef p0 p0
  let baubleId := (gBauble0.permanentsOf p0)[0]!.id
  let gBaubleProp := mustApply gBauble0 p0 (.activate baubleId 0)
  let baubleInManaSources :=
    (gBaubleProp.manaSourcesForProposed p0 gBaubleProp.proposedSpell.get!).any (fun (o, _) => o.id == baubleId)
  let agentTapsBauble :=
    match Agent.choose gBaubleProp p0 with
    | some (.tapForMana id .colorless) => id == baubleId
    | _ => false
  let gBaublePaid := mustApply (mustApply gBaubleProp p0 (.tapForMana baubleId .colorless)) p0 .pay
  let crew1ManaVehDef : CardDef := {
    name := "P44i4 ManaSkiff"
    types := #[.artifact]
    subtypes := #[.vehicle]
    power := some (.fixed 4)
    toughness := some (.fixed 4)
    activatedAbilities := #[
      { cost := CostSpec.ofItems #[.mana (ManaCost.ofGeneric 1), .tapObjects (.totalPowerAtLeast (.const 2)) (.all #[.otherThan .this, .hasType .creature, .tapped false, .controlledBy .you])], effect := Effect.gainLife 2 }
    ]
  }
  -- With ONLY `dork22Def` (`{T}: Add {G}`, summoned prior turn via `addPermanent`) and NO other creature or land,
  -- `{1}, Crew 2` needs `dork22Def` BOTH for `{1}` mana AND for `Crew 2` -> `Agent` must NOT propose `.activate`!
  let gConflictOnly := (addPermanent (addPermanent g2 crew1ManaVehDef p0 p0) dork22Def p0 p0)
  let gConflictCombat := mustApply (mustApply gConflictOnly p0 .pass) p1 .pass
  let conflictAvoided :=
    match Agent.choose gConflictCombat p0 with
    | some (.activate _ _) => false
    | _ => true
  -- Adding a non-mana `bear` lets `Agent` tap `dork22Def` for `{G}` and `defaultChoiceAction` crew with `bear`!
  let gNoConflict0 := addPermanent gConflictOnly bear p0 p0
  let ncVehId := (gNoConflict0.permanentsOf p0).find? (·.name == crew1ManaVehDef.name) |>.get!.id
  let ncDorkId := (gNoConflict0.permanentsOf p0).find? (·.name == dork22Def.name) |>.get!.id
  let ncBearId := (gNoConflict0.permanentsOf p0).find? (·.name == bear.name) |>.get!.id
  let gNc1 := mustApply gNoConflict0 p0 (.activate ncVehId 0)
  let gNc2 := mustApply gNc1 p0 (.tapForMana ncDorkId (.colored .green))
  let gNc3 := mustApply gNc2 p0 .pay
  let defaultPicksNonManaBear :=
    match gNc3.defaultChoiceAction p0 (.payProposalCost ncVehId (.crew gNc3.proposedSpell.get!.spellId 2)) with
    | .choosePermanents ids => ids == #[ncBearId]
    | _ => false
  let gNc4 := mustApply gNc3 p0 (.choosePermanents #[ncBearId])
  let item4bOk :=
    baubleInManaSources && agentTapsBauble && gBaublePaid.stack.size == 1 &&
    conflictAvoided && defaultPicksNonManaBear && gNc4.stack.size == 1
  mustHold "4b.plainTapAndAgentConflict" item4bOk &&
  mustHold "4.replay" (replayOk #[gBaublePaid]) &&
  mustHold "4.replay" (replayOk #[gNc4])

#guard
  let morphDef : CardDef := { bear with name := "P44i4 MorphBear", keywords := #[.morph (CostSpec.ofGeneric 1)] }
  let gTrCast0 :=
    addPermanent (addPermanent (addPermanent g2 morphDef p0 p0) treasureTokDef p0 p0) selfTapSacRelicDef p0 p0
  let morphId := (gTrCast0.permanentsOf p0).find? (·.name == morphDef.name) |>.get!.id
  let trId := (gTrCast0.permanentsOf p0).find? (·.name == treasureTokDef.name) |>.get!.id
  let actRelicId := (gTrCast0.permanentsOf p0).find? (·.name == selfTapSacRelicDef.name) |>.get!.id
  let gMorphDown := setFaceDown gTrCast0 morphId true
  let morphObj := gMorphDown.object! morphId
  let morphTurnUpIdx :=
    ((gMorphDown.activatedAbilitiesOf morphObj).findIdx?
      (fun ab => ab.effect.body == .permanent (.turnFaceUp .this))).getD 0
  let gMorphProp := mustApply gMorphDown p0 (.activate morphId morphTurnUpIdx)
  let gMorphMana : Game :=
    match gMorphProp.activateManaAbility p0 trId 0 #[.colorless] with
    | .ok g => g
    | .error e => panic! e
  let gMorphTurnedUp := mustApply gMorphMana p0 .pay
  let gAbTr0 := addPermanent gTrCast0 treasureTokDef p0 p0
  let trId2 := ((gAbTr0.permanentsOf p0).filter (·.name == treasureTokDef.name)).back!.id
  let gAbProp := mustApply gAbTr0 p0 (.activate actRelicId 0)
  let abStackId := gAbProp.proposedSpell.get!.spellId
  let gAbMana : Game :=
    match gAbProp.activateManaAbility p0 trId2 0 #[.colorless] with
    | .ok g => g
    | .error e => panic! e
  let gAbPaid := mustApply gAbMana p0 .pay
  let item4cOk :=
    !(gMorphTurnedUp.object! morphId).status.faceDown &&
    GameEvent.manaSpentOn gMorphTurnedUp.events morphId == 0 &&
    !GameEvent.treasureManaSpentOn gMorphTurnedUp.events morphId &&
    !gMorphTurnedUp.treasureManaSpent morphId &&
    GameEvent.manaSpentOn gAbPaid.events abStackId == 0 &&
    !GameEvent.treasureManaSpentOn gAbPaid.events abStackId &&
    !gAbPaid.treasureManaSpent abStackId
  mustHold "4c.nonCastManaSpentBounds" item4cOk &&
  mustHold "4.replay" (replayOk #[gMorphTurnedUp]) &&
  mustHold "4.replay" (replayOk #[gAbPaid]) &&
  mustHold "4d.manaAbilityParity" ((gCondTappedBlue.player p0).manaPool.blue == 1)

#guard
  let condOnlyId := (gCond0.permanentsOf p0).find? (·.name == condLandOnlyDef.name) |>.get!.id
  let condOnlyFails := (gCond0.tapForMana p0 condOnlyId (.colored .blue)).toOption.isNone
  -- `!retainsPrintedAbilities` + Layer-6 `.copyActivatedFromGySubtype .elf`:
  let gGyCopy0 := insertObject (addPermanent g2 bear p0 p0) dork22Def p0 (.graveyard p0)
  let gyTargetId := (gGyCopy0.permanentsOf p0)[0]!.id
  let gGyCopy1 :=
    (gGyCopy0.createEffect (.layered (.objects #[gyTargetId]) (.abilities {} .all) .indefinite)
      (cause := some testCause)).createEffect
      (.layered (.objects #[gyTargetId]) (.abilities { staticAbilities := #[.copyActivatedFromGySubtype .elf] } .none) .indefinite)
      (cause := some testCause)
  let gGyCopiedTapped := mustApply gGyCopy1 p0 (.tapForMana gyTargetId (.colored .green))
  -- `.addAnyColorSpendOnlySubtype .elf`, `putStunCounterOnSource`, and `sacrificeAnotherCreatureOrArtifact`:
  let stunElfManaDef : CardDef := {
    name := "P44i4 StunElfRelic"
    types := #[.artifact]
    activatedAbilities := #[
      { cost := CostSpec.ofItems #[.tapSelf, .putCounters (.const 1) .stun .self]
        effect := { Effect.addAnyColorSpendOnlySubtype "Elf" with } },
      { cost := CostSpec.ofItems #[.sacrifice (.exact 1) (.filter (.all #[.otherThan .this, .any #[.hasType .creature, .hasType .artifact]]))]
        effect := { Effect.addMana #[.colored .black, .colored .black] with } }
    ]
  }
  let gStunSac0 := addPermanent (addPermanent g2 stunElfManaDef p0 p0) bear p0 p0
  let stunRelicId := (gStunSac0.permanentsOf p0).find? (·.name == stunElfManaDef.name) |>.get!.id
  let sacFodderId := (gStunSac0.permanentsOf p0).find? (·.name == bear.name) |>.get!.id
  let gAfterStunMana : Game :=
    match gStunSac0.activateManaAbility p0 stunRelicId 0 #[.colored .green] with
    | .ok g => g
    | .error e => panic! e
  let elfPool := (gAfterStunMana.player p0).manaPool
  let gAfterSacOtherMana : Game :=
    match gAfterStunMana.activateManaAbility p0 stunRelicId 1 #[.colored .black, .colored .black] #[sacFodderId] with
    | .ok g => g
    | .error e => panic! e
  mustHold "4d.manaAbilityParity" condOnlyFails &&
  mustHold "4d.manaAbilityParity" (!gGyCopy1.retainsPrintedAbilities (gGyCopy1.object! gyTargetId)) &&
  mustHold "4d.manaAbilityParity" ((gGyCopiedTapped.player p0).manaPool.green == 1) &&
  mustHold "4.replay" (replayOk #[gGyCopiedTapped]) &&
  mustHold "4d.manaAbilityParity" gAfterStunMana.stack.isEmpty &&
  mustHold "4d.manaAbilityParity" ((gAfterStunMana.object! stunRelicId).status.counterCount .stun == 1) &&
  mustHold "4d.manaAbilityParity" (elfPool.canPay (ManaCost.ofGeneric 1) (spend := ManaSpend.forSpell #[.creature] #[] #[.elf])) &&
  mustHold "4d.manaAbilityParity" (!elfPool.canPay (ManaCost.ofGeneric 1)) &&
  mustHold "4d.manaAbilityParity" gAfterSacOtherMana.stack.isEmpty &&
  mustHold "4d.manaAbilityParity" ((gAfterSacOtherMana.followMovedToZone? sacFodderId (· == .graveyard p0)).isSome) &&
  mustHold "4d.manaAbilityParity" ((gAfterSacOtherMana.player p0).manaPool.black == 2) &&
  mustHold "4.replay" (replayOk #[gAfterStunMana]) &&
  mustHold "4.replay" (replayOk #[gAfterSacOtherMana]) &&
  mustHold "4d.manaAbilityParity" (gCrewAfterTap.proposedSpell.any (·.choiceCostPaid)) &&
  mustHold "4d.manaAbilityParity" (!gCrewBounced.sourceStillPayable (gCrewBounced.proposedSpell.get!))

#guard
  let cdHandCardId := (gCrewDisc0.player p0).hand[0]!
  let gCrewBouncedRev := mustApply gCrewBounced p0 (.choosePermanents #[cdHandCardId])
  let gCrewStolen :=
    gCrewAfterTap.createEffect
      (.layered (.objects #[cdSkiffId]) (.control p1) .indefinite)
      (cause := some testCause)
  let gCrewStolenRev := mustApply gCrewStolen p0 (.choosePermanents #[cdHandCardId])
  let borrowedRelicDef : CardDef := {
    name := "P44i4 BorrowedRelic"
    types := #[.artifact]
    activatedAbilities := #[
      { cost := CostSpec.ofItems #[.mana (ManaCost.ofGeneric 1)], effect := Effect.gainLife 1 }
    ]
  }
  let p2 : PlayerId := ⟨2⟩
  let gCtrlEx00 :=
    addPermanent
      (addPermanent (g2.change (.addPlayer { id := p2, name := "Liliana" })) treasureTokDef p0 p0)
      borrowedRelicDef p2 p1
  let ctrlTrId := (gCtrlEx00.permanentsOf p0).find? (·.name == treasureTokDef.name) |>.get!.id
  let borrowedId := (gCtrlEx00.permanentsOf p1).find? (·.name == borrowedRelicDef.name) |>.get!.id
  let gCtrlEx0 :=
    (gCtrlEx00.createEffect
      (.layered (.objects #[borrowedId]) (.control p0) (.whileSourceOnBattlefield ctrlTrId))
      (cause := some testCause)).concede p1
  let gCtrlProp := mustApply gCtrlEx0 p0 (.activate borrowedId 0)
  let gCtrlAfterSacMana : Game :=
    match gCtrlProp.activateManaAbility p0 ctrlTrId 0 #[.colorless] with
    | .ok g => g
    | .error e => panic! e
  let gCtrlRev := mustApply gCtrlAfterSacMana p0 .pay
  mustHold "4d.manaAbilityParity" ((gCrewBounced.payActivationExtraCosts p0 cdSkiffId false false 0 false
      (gCrewBounced.proposedSpell.get!.activation)).isOk == false) &&
  mustHold "4d.manaAbilityParity" gCrewBouncedRev.proposedSpell.isNone &&
  mustHold "4d.manaAbilityParity" gCrewBouncedRev.stack.isEmpty &&
  mustHold "4.replay" (replayOk #[gCrewBouncedRev]) &&
  mustHold "4d.manaAbilityParity" (!gCrewStolen.sourceStillPayable (gCrewStolen.proposedSpell.get!)) &&
  mustHold "4d.manaAbilityParity" ((gCrewStolen.payActivationExtraCosts p0 cdSkiffId false false 0 false
      (gCrewStolen.proposedSpell.get!.activation)).isOk == false) &&
  mustHold "4d.manaAbilityParity" gCrewStolenRev.proposedSpell.isNone &&
  mustHold "4d.manaAbilityParity" gCrewStolenRev.stack.isEmpty &&
  mustHold "4.replay" (replayOk #[gCrewStolenRev]) &&
  mustHold "4d.manaAbilityParity" (!gCtrlAfterSacMana.sourceRemovedByCostSince p0 borrowedId 0) &&
  mustHold "4d.manaAbilityParity" (!gCtrlAfterSacMana.sourceStillPayable (gCtrlAfterSacMana.proposedSpell.get!)) &&
  mustHold "4d.manaAbilityParity" ((gCtrlAfterSacMana.payActivationExtraCosts p0 borrowedId false false 0 false
      (gCtrlAfterSacMana.proposedSpell.get!.activation)).isOk == false) &&
  mustHold "4d.manaAbilityParity" gCtrlRev.proposedSpell.isNone &&
  mustHold "4d.manaAbilityParity" gCtrlRev.stack.isEmpty &&
  mustHold "4.replay" (replayOk #[gCtrlRev])

#guard
  let filterManaRelicDef : CardDef := {
    name := "P44i4 FilterRelic"
    types := #[.artifact]
    activatedAbilities := #[
      { cost := CostSpec.ofItems #[.mana (ManaCost.ofGeneric 2)]
        effect := { Effect.addAnyColor with } },
      { cost := CostSpec.ofItems #[.tapSelf], effect := Effect.gainLife 1 }
    ]
  }
  let gSickDork := addSickPermanent g2 dork22Def p0 p0
  let sickDorkId := (gSickDork.permanentsOf p0)[0]!.id
  let gFilter0 := addPermanent (addPermanent g2 filterManaRelicDef p0 p0) condLandWithGrantDef p0 p0
  let filterRelicId := (gFilter0.permanentsOf p0).find? (·.name == filterManaRelicDef.name) |>.get!.id
  let gTapProp :=
    let tapRelicDef : CardDef := {
      name := "P44i4 TapReservedRelic"
      types := #[.artifact]
      activatedAbilities := #[
        { cost := CostSpec.ofItems #[.mana (ManaCost.ofGeneric 1), .tapSelf], effect := Effect.gainLife 1 },
        ActivatedAbility.manaAbility (.sequence #[(.colorless, .const 1)])
      ]
    }
    let g0 := addPermanent g2 tapRelicDef p0 p0
    let rid := (g0.permanentsOf p0)[0]!.id
    (mustApply g0 p0 (.activate rid 0), rid)
  mustHold "4d.manaAbilityParity" ((gCondTappedBlue.tapForMana p0 condGrantId (.colored .blue)).isOk == false) &&
  mustHold "4d.manaAbilityParity" ((gSickDork.tapForMana p0 sickDorkId (.colored .green)).isOk == false) &&
  mustHold "4d.manaAbilityParity" ((gFilter0.tapForMana p0 filterRelicId (.colored .blue)).isOk == false) &&
  mustHold "4d.manaAbilityParity" ((gTapProp.1.tapForMana p0 gTapProp.2 .colorless).isOk == false)

end Part10G12

end Phase44Item4EventAlignment

end Mtg.Engine.EventTests.Shard4
end

-- Consolidated from Part16.lean
section
-- Merged from Part16.lean
namespace Mtg.Engine.EventTests.Shard1_1
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Game
open Mtg.Engine.Tests

section Phase50Item1EventAlignment

namespace Part16G1

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def p3 : PlayerId := ⟨3⟩

private def g4 :=
  (miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })).change
    (.addPlayer { id := p3, name := "Jace" })

private def legBearDef : CardDef := {
  creature "P50i1 LegendBear" ManaCost.empty #[.bear] 2 2 with
  supertypes := #[.legendary]
}

private def oddEvenDef : CardDef := {
  name := "P50i1 OddStatue"
  types := #[.artifact]
  staticAbilities := #[.asEntersChooseOddEven]
}

-- 1a(i). CR 800.4j `priorityInstead` normalization across trampoline execution when `p0`
--        (`g.activePlayer`) has left the game (`g.priorityInstead p0 == p1`):
private def gP0Gone := (mustApply g4 p0 .concede).change (.pending .none)

private def mkNoBatchRepauseBase (lowerTasks : Array TaskFrame) : Game × Array ObjectId := Id.run do
  let gA := insertObject (mustApply g4 p3 .concede) oddEvenDef p0 (.hand p0)
  let batchStartIdx := gA.events.size
  let (gPaused0, _) :=
    gA.putOntoBattlefield (gA.player p0).hand.back! p0 (cause := some testCause)
  let (bid, _) := gPaused0.currentBatch.get!
  let gLeg :=
    addPermanent (addPermanent (gPaused0.changes #[
      .pending (.chooseLegend p3 legBearDef.name #[⟨99998⟩, ⟨99999⟩]),
      .setTasks #[] ]) legBearDef p0 p0) legBearDef p0 p0
  let legIds := ((gLeg.permanentsOf p0).filter (·.name == legBearDef.name)).map (·.id)
  -- `flushDismissedPausedBatch` drains prefix tasks down to `indexBelowCloseBatch? bid`:
  -- `.closeBatch ⟨99999⟩` clears `currentBatch` (`curBid? == none`), then `.restorePending (.chooseLegend p0)` repauses!
  let gOut :=
    gLeg.changes #[
      .pushContinuationFrame {},
      .setTasks (lowerTasks ++ #[
        .work (.closeBatch bid batchStartIdx),
        .work (.restorePending (.chooseLegend p0 legBearDef.name legIds)),
        .work (.closeBatch ⟨99999⟩ gLeg.events.size) ]) ]
  return (gOut, legIds)

#guard
  let zeroToughDef : CardDef := creature "P50i1 Germ" ManaCost.empty #[.germ] 0 0
  let gP0GoneSba := addPermanent gP0Gone zeroToughDef p1 p1
  let gCleanupRun := gP0GoneSba.runTurnStep .cleanupAfterClearEot
  let gStepUpkeepRun := gP0Gone.runTurnStep (.beginStepCont .upkeep)
  let gBodyUpkeepRun := gP0Gone.runTurnStep (.beginStepBody .upkeep)
  let gBodyAtkRun := gP0Gone.runTurnStep (.beginStepBody .declareAttackers)
  let gPostCastDepCasterRun :=
    (gP0Gone.pushTask (.work (.finishPostCast p0 true))).runUntilIdleOrPrompt 0
  let gPostCastOpenContRun :=
    (gP0Gone.changes #[
      .pushContinuationFrame {},
      .pushTask (.driver (.receivePriority p0)),
      .pushTask (.driver .finishResolution),
      .pushTask (.work (.finishPostCast p2 true)) ]).runUntilIdleOrPrompt 0
  let gPostCastRuntime := gP0Gone.finishPostCast p0 (grantPriority := true)
  let gBecomeCastGoneSpellRun :=
    (gP0Gone.changes #[
      .pushContinuationFrame {},
      .pushTask (.driver (.receivePriority p0)),
      .pushTask (.work (.finishBecomeCast p2 ⟨999999⟩ true)) ]).runUntilIdleOrPrompt 0
  let gRecvDepartedRun :=
    (gP0Gone.pushTask (.driver (.receivePriority p0))).runUntilIdleOrPrompt 0
  let gRecvLivingRun :=
    (gP0Gone.pushTask (.driver (.receivePriority p2))).runUntilIdleOrPrompt 0
  let actShrineDef : CardDef := {
    name := "P50i1 Shrine"
    types := #[.artifact]
    activatedAbilities := #[{
      cost := CostSpec.ofItems #[.mana (ManaCost.ofGeneric 1)]
      effect := Effect.gainLife 1
    }]
  }
  let gP0GoneWithShrine :=
    ((addPermanent gP0Gone actShrineDef p2 p2).change (.priority p2)).pushTask (.driver (.receivePriority p0))
  let shrineId := (gP0GoneWithShrine.permanentsOf p2).find? (·.name == actShrineDef.name) |>.get!.id
  let gP0GoneWithProp := (mustApply gP0GoneWithShrine p2 (.activate shrineId 0)).change (.pending .none)
  let gCompActRun :=
    (gP0GoneWithProp.pushTask (.work .completeActivation)).runUntilIdleOrPrompt 0
  let gBecomeActRun :=
    (gP0Gone.changes #[
      .pushTask (.driver (.receivePriority p0)),
      .pushTask (.work (.finishBecomeActivated p2 "Src" none none none none none)) ]).runUntilIdleOrPrompt 0
  let gLoyActRun :=
    (gP0Gone.changes #[
      .pushTask (.driver (.receivePriority p0)),
      .pushTask (.work (.finishPostLoyaltyActivated p2 "Src" none none none none none)) ]).runUntilIdleOrPrompt 0
  let gPostSbaCleanupRun := gP0Gone.runTurnStep (.postSbaCleanup true)
  mustHold "1a.priorityInsteadAndKeepLegend" (mustHold "1a_priorityInsteadExecution"
      (gP0Gone.priorityInstead p0 == p1 &&
       gCleanupRun.cleanupGivesPriority && gCleanupRun.priority == p1 && gCleanupRun.pending == .none &&
       gStepUpkeepRun.step == .upkeep && gStepUpkeepRun.priority == p1 && gStepUpkeepRun.pending == .none &&
       gBodyUpkeepRun.priority == p1 && gBodyUpkeepRun.pending == .none &&
       gBodyAtkRun.priority == p1 && gBodyAtkRun.pending == .none &&
       gPostCastDepCasterRun.priority == p1 && gPostCastDepCasterRun.pending == .none &&
       gPostCastOpenContRun.priority == p1 && gPostCastOpenContRun.pending == .none &&
       gPostCastRuntime.priority == p1 &&
       gBecomeCastGoneSpellRun.priority == p1 && gBecomeCastGoneSpellRun.pending == .none &&
       gRecvDepartedRun.priority == p1 && gRecvDepartedRun.pending == .none &&
       gRecvLivingRun.priority == p2 && gRecvLivingRun.pending == .none &&
       gCompActRun.priority == p1 && gCompActRun.pending == .none &&
       gBecomeActRun.priority == p1 && gBecomeActRun.pending == .none &&
       gLoyActRun.priority == p1 && gLoyActRun.pending == .none &&
       gPostSbaCleanupRun.cleanupGivesPriority && gPostSbaCleanupRun.priority == p1 && gPostSbaCleanupRun.pending == .none)) &&
  mustHold "1.replay" (replayOk #[gCleanupRun]) &&
  mustHold "1.replay" (replayOk #[gStepUpkeepRun]) &&
  mustHold "1.replay" (replayOk #[gPostCastRuntime]) &&
  mustHold "1.replay" (replayOk #[gCompActRun])

#guard
  -- 1a(ii). `.beginTurnAfterStartExpiry` departed-active-player execution & untap phase-in draining:
  let gExpTurnResumed := gP0Gone.runTurnStep .beginTurnAfterStartExpiry
  -- Deferred `protectionFromEverything` turn-start expiry + `.untap` phase-in draining:
  let gProtExp :=
    gP0Gone.createEffect (.protectionFromEverything p0) (cause := some testCause)
  let gProtExpResumed := gProtExp.runTurnStep .beginTurnAfterStartExpiry
  -- Queued `.phaseInControlled p0` above `.beginTurnAfterStartExpiry` drains cleanly into `.upkeep` with priority `p1`:
  let gUntapPausedRun :=
    (gP0Gone.changes #[
      .pushContinuationFrame {},
      .pushTask (.driver (.turnStep .beginTurnAfterStartExpiry)),
      .pushTask (.work (.phaseInControlled p0)) ]).runUntilIdleOrPrompt 0
  let g2pOver := mustApply miniAfterDraw p0 .concede
  let g2pOverRun := g2pOver.runTurnStep .beginTurnAfterStartExpiry
  -- 1a(iii). `Decisions.keepLegend` enclosing-driver priority routing:
  let gKeepBase := addPermanent (addPermanent g4 legBearDef p0 p0) legBearDef p0 p0
  let keepLegIds := ((gKeepBase.permanentsOf p0).filter (·.name == legBearDef.name)).map (·.id)
  let gKeepQueuedP2 :=
    gKeepBase.changes #[
      .pushContinuationFrame {},
      .pushTask (.driver (.receivePriority p2)),
      .pending (.chooseLegend p0 legBearDef.name keepLegIds) ]
  let gKeepResumed := mustApply gKeepQueuedP2 p0 (.keepLegend keepLegIds[0]!)
  mustHold "1a.priorityInsteadAndKeepLegend" (mustHold "1a_beginTurnAfterStartExpiryParity"
      (gExpTurnResumed.step == .upkeep &&
       gExpTurnResumed.priority == p1 &&
       gExpTurnResumed.pending == .none &&
       gProtExpResumed.step == .upkeep &&
       gProtExpResumed.priority == p1 &&
       gProtExpResumed.pending == .none &&
       gUntapPausedRun.step == .upkeep &&
       gUntapPausedRun.priority == p1 &&
       gUntapPausedRun.pending == .none &&
       g2pOverRun.over &&
       g2pOverRun.events.size == g2pOver.events.size)) &&
  mustHold "1.replay" (replayOk #[gP0Gone]) &&
  mustHold "1.replay" (replayOk #[gExpTurnResumed]) &&
  mustHold "1.replay" (replayOk #[gProtExpResumed]) &&
  mustHold "1.replay" (replayOk #[gUntapPausedRun]) &&
  mustHold "1a.priorityInsteadAndKeepLegend" (mustHold "1a_keepLegendContinuationFirst"
      (gKeepResumed.pending == .none &&
       gKeepResumed.priority == p2)) &&
  mustHold "1.replay" (replayOk #[gKeepResumed])

#guard
  -- 1b. `StateBasedActions.checkSBACountedWithLeaves` post-close repause restoration across BOTH
  --     `curBid? == none` (`g.currentBatch.isNone && g.sbaPaused`) and `curBid? == some newBid`
  --     (`newBid != origBid`), preserving lower queued prompts, work tails, and pending losers without double-chaining:
  let liveP1Prompt : Pending :=
    .resolutionChoice p1 (.chooseBool "may pay {2}"
      (cost? := some (CostSpec.ofGeneric 2))
      (defaultAns := .payManaForAgent) (kind := .interp true none))
  -- (i) `curBid? == none` repause with lower `.work (.restorePending liveP1Prompt)` above `.gainLife p0 5`:
  let (gSbaPend0, sbaPendLegs) :=
    mkNoBatchRepauseBase #[
      .work (.gainLife p0 5 (some testCause)),
      .work (.restorePending liveP1Prompt none #[p3]),
      .sbaFixpoint {} ]
  let (gSbaPend1, sbaPendChanged, _) :=
    gSbaPend0.checkSBACountedWithLeaves (departedIn := #[p3])
  let gSbaPendAfterKeep := mustApply gSbaPend1 p0 (.keepLegend sbaPendLegs[0]!)
  let gSbaPendDone := mustApply gSbaPendAfterKeep p1 .decline
  -- (ii) `curBid? == none` repause with lower `.sbaFixpoint { savedPending := some liveP1Prompt }` above `.gainLife p0 5`:
  let (gSbaOuter0, sbaOuterLegs) :=
    mkNoBatchRepauseBase #[
      .work (.gainLife p0 5 (some testCause)),
      .sbaFixpoint { savedPending := some liveP1Prompt, departed := #[p3] } ]
  let (gSbaOuter1, sbaOuterChanged, _) :=
    gSbaOuter0.checkSBACountedWithLeaves (departedIn := #[p3])
  let gSbaOuterAfterKeep := mustApply gSbaOuter1 p0 (.keepLegend sbaOuterLegs[0]!)
  let gSbaOuterDone := mustApply gSbaOuterAfterKeep p1 .decline
  mustHold "1b.sbaPostCloseRepause" (mustHold "1b_checkSBACountedFlushedFromPendingNoBatch"
      (sbaPendChanged &&
       gSbaPend1.currentBatch.isNone &&
       (match gSbaPend1.pending with | .chooseLegend q _ _ => q == p0 | _ => false) &&
       gSbaPendAfterKeep.pending == liveP1Prompt &&
       (gSbaPendAfterKeep.player p0).life == 20 &&
       gSbaPendDone.pending == .none &&
       (gSbaPendDone.player p0).life == 25)) &&
  mustHold "1.replay" (replayOk #[gSbaPend1]) &&
  mustHold "1.replay" (replayOk #[gSbaPendAfterKeep]) &&
  mustHold "1.replay" (replayOk #[gSbaPendDone]) &&
  mustHold "1b.sbaPostCloseRepause" (mustHold "1b_checkSBACountedFlushedFromOuterNoBatch"
      (sbaOuterChanged &&
       gSbaOuter1.currentBatch.isNone &&
       (match gSbaOuter1.pending with | .chooseLegend q _ _ => q == p0 | _ => false) &&
       gSbaOuterAfterKeep.pending == liveP1Prompt &&
       (gSbaOuterAfterKeep.player p0).life == 20 &&
       gSbaOuterDone.pending == .none &&
       (gSbaOuterDone.player p0).life == 25)) &&
  mustHold "1.replay" (replayOk #[gSbaOuter1]) &&
  mustHold "1.replay" (replayOk #[gSbaOuterAfterKeep]) &&
  mustHold "1.replay" (replayOk #[gSbaOuterDone])

#guard
  -- (iii) `curBid? == none` repause with lower `.gainLife p0 7` + `.gainLife p0 5` and pending loser `p2`:
  let (gCorePend0, corePendLegs) :=
    mkNoBatchRepauseBase #[
      .work (.gainLife p0 7 (some testCause)),
      .work (.gainLife p0 5 (some testCause)),
      .sbaFixpoint {} ]
  let gCorePendLoser :=
    gCorePend0.record (GameEvent.playerLost gCorePend0.turnNumber p2 .lifeZeroOrLess)
  let (gCorePend1, corePendChanged, _) :=
    gCorePendLoser.checkSBACountedWithLeaves (departedIn := #[p3])
  let gCorePendDone := mustApply gCorePend1 p0 (.keepLegend corePendLegs[0]!)
  mustHold "1b.sbaPostCloseRepause" (mustHold "1b_checkSBACountedWithLeavesNoBatchOuterAfterAndLoser"
      (corePendChanged &&
       gCorePend1.currentBatch.isNone &&
       (match gCorePend1.pending with | .chooseLegend q _ _ => q == p0 | _ => false) &&
       (gCorePendDone.player p2).leftTheGame &&
       gCorePendDone.pending == .none &&
       (gCorePendDone.player p0).life == 32)) &&
  mustHold "1.replay" (replayOk #[gCorePend1]) &&
  mustHold "1.replay" (replayOk #[gCorePendDone])

#guard
  -- (iv) `curBid? == some newBid` (`newBid != origBid`) via `queuedLinkedExile` returning `oddEvenDef`
  --      on `.closeBatch bid`: verifies no double-chaining of lower `.gainLife 5` (`life == 32`, not `37`)
  --      while running `.gainLife 7` + loser `p2`:
  let (gNewBid0, newBidLegs, origBid) : Game × Array ObjectId × BatchId := Id.run do
    let gA0 := insertObject (mustApply g4 p3 .concede) oddEvenDef p0 .exile
    let exOddId := gA0.objects.back!.id
    let gA := insertObject gA0 oddEvenDef p0 (.hand p0)
    let batchStartIdx := gA.events.size
    let (gPaused0, _) :=
      gA.putOntoBattlefield (gA.player p0).hand.back! p0 (cause := some testCause)
    let (bid, _) := gPaused0.currentBatch.get!
    let gLeg :=
      addPermanent (addPermanent (gPaused0.changes #[
        .pending (.chooseLegend p3 legBearDef.name #[⟨99998⟩, ⟨99999⟩]),
        .setTasks #[],
        .queueLinkedExile #[exOddId],
        .pushContinuationFrame {} ]) legBearDef p0 p0) legBearDef p0 p0
    let legIds := ((gLeg.permanentsOf p0).filter (·.name == legBearDef.name)).map (·.id)
    let gWithLoser :=
      (gLeg.change (.setTasks #[
        .work (.gainLife p0 7 (some testCause)),
        .work (.gainLife p0 5 (some testCause)),
        .sbaFixpoint {},
        .work (.closeBatch bid batchStartIdx) ])).record
        (GameEvent.playerLost gLeg.turnNumber p2 .lifeZeroOrLess)
    return (gWithLoser, legIds, bid)
  let (gNewBid1, newBidChanged, _) :=
    gNewBid0.checkSBACountedWithLeaves (departedIn := #[p3])
  let gNewBidAfterMode := mustApply gNewBid1 p0 (.chooseMode 0)
  let gNewBidDone := mustApply gNewBidAfterMode p0 (.keepLegend newBidLegs[0]!)
  mustHold "1b.sbaPostCloseRepause" (mustHold "1b_checkSBACountedWithLeavesNewBatchNoDoubleChain"
      (newBidChanged &&
       gNewBid1.currentBatch.any (fun (b, _) => b != origBid) &&
       (match gNewBid1.pending with | .chooseReplacement q _ => q == p0 | _ => false) &&
       (gNewBidAfterMode.player p2).leftTheGame &&
       (match gNewBidAfterMode.pending with | .chooseLegend q _ _ => q == p0 | _ => false) &&
       gNewBidDone.pending == .none &&
       (gNewBidDone.player p0).life == 32)) &&
  mustHold "1.replay" (replayOk #[gNewBid1]) &&
  mustHold "1.replay" (replayOk #[gNewBidAfterMode]) &&
  mustHold "1.replay" (replayOk #[gNewBidDone])

end Part16G1

end Phase50Item1EventAlignment

section Phase50Item2EventAlignment

private def isCastAction (a : Option Action) (id : ObjectId) : Bool :=
  match a with
  | some (.cast cid) => cid == id
  | _ => false

private def isCastDirect (a : Action) (id : ObjectId) : Bool :=
  match a with
  | .cast cid => cid == id
  | _ => false

private def isDeclineAction (a : Option Action) : Bool :=
  match a with
  | some .decline => true
  | _ => false

private def isDeclineDirect (a : Action) : Bool :=
  match a with
  | .decline => true
  | _ => false

private def isAcceptDirect (a : Action) : Bool :=
  match a with
  | .accept => true
  | _ => false

private def isAnnounceKicker (a : Option Action) (want : Bool) : Bool :=
  match a with
  | some (.announceAlternativeCast v) => v == want
  | _ => false

namespace Part16G2

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def g3 := miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })

-- 2b. Impending (`CR 702.176a`) castability & affordability across `Casting.canCastAndPayImpending`,
--     `Agent` (`chooseCast`, `shouldActivate`, `.castDuringResolution`, `.chooseKicker`), and
--     paid `ResolutionChoices.defaultChoiceAction` `.castDuringResolution` (both Morph and Impending):
private def impendingOverlordDef : CardDef := {
  creature "P50i2 MistOverlord" (ManaCost.ofGeneric 6) #[.avatar] 5 5 with
  types := #[.enchantment, .creature]
  keywords := #[.impending 4 (CostSpec.ofGeneric 2)]
}

private def gImpBase := emptyHand g3 p0

private def gImpHand2 := (insertObject gImpBase impendingOverlordDef p0 (.hand p0)).addMana p0 .colorless 2

private def impHand2Id := (gImpHand2.player p0).hand.back!

#guard
  -- 2a. `Turns.expireUntilTurnCommandEffects` pre-copy-restore `preState?` snapshot across
  --     `expireUntilNextTurnEffects` (`!teamHasLiving`) and `beginTurn` (`isSharedTurnFirstSeat`):
  let nullSummonerCloneDef : CardDef := {
    creature "P50i2 NullSummoner" ManaCost.empty #[.wizard] 2 3 with
    staticAbilities := #[.castExiledWithSevenInGraveyard]
  }
  let exiledSpellDef : CardDef := {
    name := "P50i2 ExiledBolt"
    manaCost := ManaCost.ofGeneric 1
    types := #[.instant]
    spellAbility := some { effect := Effect.gainLife 2 }
  }
  -- Build a state where `p1` controls `bear` copied into `nullSummonerCloneDef` until `p0`'s next
  -- turn, `p1` has 7 cards in graveyard, `exId` was exiled with `exiledBy := some copierId`, and
  -- `exId` also has an expiring `.playFromExile exId { player := p2 } (.untilNextTurnOf p0)` where
  -- `p2` has left the game (`(pre.activePlayPermissions exObj).isEmpty == true`, while
  -- `pre.mayCastExiledBySource p1 exObj == true` BEFORE `restoreCopiesUntilNextTurn p0` and `false` AFTER):
  let mkPreCopyExpiryGame : Game × ObjectId := Id.run do
    let mut g := mustApply (addPermanent g3 bear p1 p1) p2 .concede
    for _ in [0:7] do
      g := insertObject g bear p1 (.graveyard p1)
    let copierId := (g.permanentsOf p1)[0]!.id
    g := insertObject g exiledSpellDef p1 (.hand p1)
    let handCardId := (g.player p1).hand.back!
    let (gMoved0, exId) :=
      g.move handCardId .exile none (cause := some testCause)
    let gMoved := gMoved0.changeObject exId (.exiledBy (some copierId))
    g :=
      (gMoved.createEffect
        (.layered (.objects #[copierId]) (.copy nullSummonerCloneDef) (.untilNextTurnOf p0))
        (cause := some testCause)).createEffect
        (.permission (some p2) (.playFromExile exId { player := p2 }) (.untilNextTurnOf p0))
        (cause := some testCause)
    return (g, exId)
  -- (i) `expireUntilNextTurnEffects p0` when `!teamHasLiving` (`p0` has left in a 4-player game):
  let p3 : PlayerId := ⟨3⟩
  let (gDepPre0, exDepId) := mkPreCopyExpiryGame
  let gDepPre1 :=
    mustApply (gDepPre0.change (.addPlayer { id := p3, name := "Jace" })) p0 .concede
  let preDepLogSize := gDepPre1.log.size
  let gDepExpired := gDepPre1.expireUntilNextTurnEffects p0
  let depLogs := gDepExpired.log.extract preDepLogSize gDepExpired.log.size
  -- (ii) `beginTurn` (`isSharedTurnFirstSeat` `preExpire` when `p0` begins their turn):
  let (gBeginPre0, exBeginId) := mkPreCopyExpiryGame
  let preBeginLogSize := gBeginPre0.log.size
  let gBeginExpired := gBeginPre0.beginTurn
  let beginLogs := gBeginExpired.log.extract preBeginLogSize gBeginExpired.log.size
  let item2aOk :=
    mustHold "2a_expireUntilNextTurnEffectsPreState"
      ((gDepExpired.findObject? exDepId).isSome &&
       depLogs.any (· == s!"{exiledSpellDef.name} can no longer be played from exile")) &&
    mustHold "2a_beginTurnSharedFirstSeatPreState"
      ((gBeginExpired.findObject? exBeginId).isSome &&
       beginLogs.any (· == s!"{exiledSpellDef.name} can no longer be played from exile"))
  let gImpHand1 := (insertObject gImpBase impendingOverlordDef p0 (.hand p0)).addMana p0 .colorless 1
  let impHand1Obj := gImpHand1.object! (gImpHand1.player p0).hand.back!
  let impHand2Obj := gImpHand2.object! impHand2Id
  let gImpGy2 := (insertObject gImpBase impendingOverlordDef p0 (.graveyard p0)).addMana p0 .colorless 2
  let impGyObj := gImpGy2.object! (gImpGy2.player p0).graveyard.back!
  mustHold "2a.expireFraUntilTurnEffectsPreState" item2aOk &&
  mustHold "2.replay" (replayOk #[gDepExpired]) &&
  mustHold "2.replay" (replayOk #[gBeginExpired]) &&
  mustHold "2b.impendingParity" (mustHold "2b_canCastAndPayImpending"
      (!gImpHand1.canCastAndPayImpending p0 impHand1Obj &&
       gImpHand2.canCastAndPayImpending p0 impHand2Obj &&
       !gImpGy2.canCastAndPayImpending p0 impGyObj))

#guard
  let impendingCyclerDef : CardDef := {
    impendingOverlordDef with
    name := "P50i2 CyclingOverlord"
    activatedAbilities := #[{
      cost := CostSpec.ofItems #[.mana (ManaCost.ofGeneric 1), .discard (.exact 1) .self]
      activeZones := #[.hand]
      effect := Effect.draw 1
    }]
  }
  -- `Agent.choose` casts `impHand2Id` from `morphOnlyPlayable`, then chooses `.announceKicker true`
  -- at `.chooseKicker` when front `{6}` is unaffordable (and `.announceKicker false` when `{6}` IS affordable):
  let agChooseCast2 := Agent.choose gImpHand2 p0
  let gImpProposed2 := mustApply gImpHand2 p0 (.cast impHand2Id)
  let agChooseKicker2 := Agent.choose gImpProposed2 p0
  let gImpCastPaid := mustApply (mustApply gImpProposed2 p0 (.announceAlternativeCast true)) p0 .pay
  let gImpEntered := mustApply (mustApply (mustApply gImpCastPaid p0 .pass) p1 .pass) p2 .pass
  let gImpHand6 := gImpHand2.addMana p0 .colorless 4
  let gImpProposed6 := mustApply gImpHand6 p0 (.cast impHand2Id)
  let agChooseKicker6 := Agent.choose gImpProposed6 p0
  -- `Agent` `shouldActivate` does not cycle `impendingCyclerDef` when Impending `{2}` is payable:
  let gCyc2 := (insertObject gImpBase impendingCyclerDef p0 (.hand p0)).addMana p0 .colorless 2
  let cycId := (gCyc2.player p0).hand.back!
  let agChooseCyc2 := Agent.choose gCyc2 p0
  mustHold "2b.impendingParity" (mustHold "2b_agentCastKickerAndNoCycle"
      (isCastAction agChooseCast2 impHand2Id &&
       isAnnounceKicker agChooseKicker2 true &&
       isAnnounceKicker agChooseKicker6 false &&
       (gImpEntered.permanentsOf p0).any (fun o =>
         o.name == impendingOverlordDef.name && o.status.time == 4 && !gImpEntered.isCreature o) &&
       isCastAction agChooseCyc2 cycId)) &&
  mustHold "2.replay" (replayOk #[gImpHand2]) &&
  mustHold "2.replay" (replayOk #[gImpProposed2]) &&
  mustHold "2.replay" (replayOk #[gImpCastPaid]) &&
  mustHold "2.replay" (replayOk #[gImpEntered]) &&
  mustHold "2.replay" (replayOk #[gImpProposed6]) &&
  mustHold "2.replay" (replayOk #[gCyc2])

#guard
  let morphBehemothDef : CardDef := {
    creature "P50i2 MorphBehemoth" (ManaCost.ofGeneric 7) #[.beast] 6 6 with
    keywords := #[.morph (CostSpec.ofGeneric 3)]
  }
  -- `Agent` `.castDuringResolution` (exiled-else-damage): casts exiled `impendingOverlordDef` with 2 mana, declines with 1 mana:
  let gExImp0 := insertObject gImpBase impendingOverlordDef p0 .exile
  let exImpId := (gExImp0.objects.filter (fun o => o.zone == .exile)).back!.id
  let exElseChoice : ResolutionChoice :=
    .castDuringResolution {
      eligible := #[exImpId]
      withoutPaying := false
      acceptSingle := true
      defaultTryCast := false
      agentTryCast := true
      filter := .fromExileNonland
      prompt := "may cast a spell, or decline"
    }
  let gExElse1 :=
    (gExImp0.addMana p0 .colorless 1).change (.pending (.resolutionChoice p0 exElseChoice))
  let gExElse2 :=
    (gExImp0.addMana p0 .colorless 2).change (.pending (.resolutionChoice p0 exElseChoice))
  let agExElse1 := Agent.choose gExElse1 p0
  let agExElse2 := Agent.choose gExElse2 p0
  -- `ResolutionChoices.defaultChoiceAction` `.castDuringResolution` (`withoutPaying := false`) handles both Impending & Morph:
  let paidCastChoice (id : ObjectId) : ResolutionChoice :=
    .castDuringResolution {
      eligible := #[id]
      withoutPaying := false
      exileInstantSorceryInstead := false
      defaultTryCast := true
      agentTryCast := true
      prompt := "may cast a spell, or decline"
    }
  let gFraImp1 := gExImp0.addMana p0 .colorless 1
  let gFraImp2 := gExImp0.addMana p0 .colorless 2
  let fraImp1Act := gFraImp1.defaultChoiceAction p0 (paidCastChoice exImpId)
  let fraImp2Act := gFraImp2.defaultChoiceAction p0 (paidCastChoice exImpId)
  let gExMorph0 := insertObject gImpBase morphBehemothDef p0 .exile
  let exMorphId := (gExMorph0.objects.filter (fun o => o.zone == .exile)).back!.id
  let gFraMorph2 := gExMorph0.addMana p0 .colorless 2
  let gFraMorph3 := gExMorph0.addMana p0 .colorless 3
  let fraMorph2Act := gFraMorph2.defaultChoiceAction p0 (paidCastChoice exMorphId)
  let fraMorph3Act := gFraMorph3.defaultChoiceAction p0 (paidCastChoice exMorphId)
  mustHold "2b.impendingParity" (mustHold "2b_agentMayCastExiledElseDamageAndFraMayCastCards"
      (isDeclineAction agExElse1 &&
       isCastAction agExElse2 exImpId &&
       isDeclineDirect fraImp1Act &&
       isCastDirect fraImp2Act exImpId &&
       isDeclineDirect fraMorph2Act &&
       isCastDirect fraMorph3Act exMorphId)) &&
  mustHold "2.replay" (replayOk #[gExElse1]) &&
  mustHold "2.replay" (replayOk #[gExElse2]) &&
  mustHold "2.replay" (replayOk #[gFraImp2]) &&
  mustHold "2.replay" (replayOk #[gFraMorph3])

end Part16G2

end Phase50Item2EventAlignment

section Phase50Item3EventAlignment

namespace Part16G3

private def p0 : PlayerId := ⟨0⟩

private def p2 : PlayerId := ⟨2⟩

private def g3 := miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })

#guard
  let p1 : PlayerId := ⟨1⟩
  let equipDef : CardDef := {
    name := "P50i3 PhaseBlade"
    types := #[.artifact]
    subtypes := #[.equipment]
  }
  let oddEvenDef : CardDef := {
    name := "P50i3 OddStatue"
    types := #[.artifact]
    staticAbilities := #[.asEntersChooseOddEven]
  }
  -- 3a(i). `Phasing.phaseInControlled` defers `targetIds` evaluation when `sbaPausedOnPhasing g`
  --        holds on entry: `p0`'s Equipment `eq` phased out indirectly with `p1`'s `host`
  --        (`phasedWith == some hostObj.id`), while an open replacement prompt precedes
  --        `phaseInControlled p0` and `p1` leaves the game (removing `host`) before `phaseInControlled p0` runs:
  let gInd0 := addPermanent (addPermanent g3 bear p1 p1) equipDef p0 p0
  let hostObj := (gInd0.permanentsOf p1)[0]!
  let eqObj0 := (gInd0.permanentsOf p0).find? (·.name == equipDef.name) |>.get!
  let gIndAttached := gInd0.attachSourceTo eqObj0 hostObj (cause := some testCause)
  -- Phase out `hostObj`: `eqObj0` phases out indirectly with `hostObj`!
  let gIndPhased := gIndAttached.phaseOut (gIndAttached.object! hostObj.id) (cause := some testCause)
  let eqIndObj := gIndPhased.object! eqObj0.id
  let initiallyIndirect :=
    eqIndObj.status.phasedOut && eqIndObj.status.phasedWith == some hostObj.id &&
      (gIndPhased.phaseInControlled p0 |>.object! eqObj0.id).status.phasedOut
  -- Pause on `oddEvenDef` entering for `p0`, then call `phaseInControlled p0` while paused:
  let gIndPause0 := insertObject gIndPhased oddEvenDef p0 (.hand p0)
  let (gIndPaused, _) :=
    gIndPause0.putOntoBattlefield (gIndPause0.player p0).hand.back! p0 (cause := some testCause)
  let gIndDeferred := gIndPaused.phaseInControlled p0
  -- Before resolving `p0`'s replacement choice, `p1` concedes (`hostObj` leaves the game, making
  -- `canPhaseInDirectly eq == true`), then `p0` resolves `.chooseMode 0`: `eq` phases in!
  let gIndP1Gone := mustApply gIndDeferred p1 .concede
  let gIndResumed := mustApply gIndP1Gone p0 (.chooseMode 0)
  -- 3a(ii). `WorkStep.phaseInControlledLoop` explicit `allowDirectSingle`:
  --         - `Game.indexBelowCloseBatch?` includes post-close `.phaseInControlledLoop #[] _ _ true _`
  --           for both `allowDirectSingle == false` and `allowDirectSingle == true`;
  --         - `.phaseInControlledLoop #[eq.id] cause none false false` (`allowDirectSingle == false`)
  --           does NOT bypass `canPhaseInDirectly` (CR 702.26h), whereas `allowDirectSingle == true`
  --           and direct `g.phaseIn eq` DO phase `eq` in!
  let testBid : BatchId := ⟨42⟩
  let gSplitFalse :=
    gIndPhased.change (.setTasks #[
      .driver (.receivePriority p0),
      .work (.phaseInControlledLoop #[] (some testCause) none true false),
      .work (.closeBatch testBid 0) ])
  let gSplitTrue :=
    gIndPhased.change (.setTasks #[
      .driver (.receivePriority p0),
      .work (.phaseInControlledLoop #[] (some testCause) none true true),
      .work (.closeBatch testBid 0) ])
  let splitPreservesFalse := gSplitFalse.indexBelowCloseBatch? testBid == some 1
  let splitPreservesTrue := gSplitTrue.indexBelowCloseBatch? testBid == some 1
  let gLoopBlocked :=
    (gIndPhased.pushTask
      (.work (.phaseInControlledLoop #[eqObj0.id] (some (.turnBased .phaseInOut)) none false false))).runUntilIdleOrPrompt 0
  let gLoopAllowed :=
    (gIndPhased.pushTask
      (.work (.phaseInControlledLoop #[eqObj0.id] (some (.turnBased .phaseInOut)) none false true))).runUntilIdleOrPrompt 0
  let gDirectAllowed :=
    gIndPhased.phaseIn (gIndPhased.object! eqObj0.id) (cause := some testCause)
  let item3aOk :=
    mustHold "3a_deferredPhaseInControlledPostPause"
      (initiallyIndirect &&
       !(gIndResumed.object! eqObj0.id).status.phasedOut) &&
    mustHold "3a_allowDirectSingleGuardAndSplit"
      (splitPreservesFalse &&
       splitPreservesTrue &&
       (gLoopBlocked.object! eqObj0.id).status.phasedOut &&
       !(gLoopAllowed.object! eqObj0.id).status.phasedOut &&
       !(gDirectAllowed.object! eqObj0.id).status.phasedOut)
  mustHold "3a.phasingPostPauseAndAllowDirectSingle" item3aOk &&
  mustHold "3.replay" (replayOk #[gIndPhased]) &&
  mustHold "3.replay" (replayOk #[gIndDeferred]) &&
  mustHold "3.replay" (replayOk #[gIndP1Gone]) &&
  mustHold "3.replay" (replayOk #[gIndResumed]) &&
  mustHold "3.replay" (replayOk #[gLoopBlocked]) &&
  mustHold "3.replay" (replayOk #[gDirectAllowed])

#guard
  -- 3b(i). CR 702.26b `!phasedOut` counter/tap trigger suppression across `Event.countersPutInEvent`,
  --        `Event.matchesTrigger`, and `Core.matchTriggers`:
  let plusOneWatcherDef : CardDef := {
    creature "P50i3 PlusOneWatcher" ManaCost.empty #[.hero] 1 4 with
    triggeredAbilities := #[TriggeredAbility.resourcePlusOneOnHeroesCreateWall]
  }
  let goblinWatcherDef : CardDef := {
    name := "P50i3 GoblinWatcher"
    types := #[.enchantment]
    triggeredAbilities := #[TriggeredAbility.ofPattern .youPutCountersOnGoblinOrcArmy (Instruction.drawFixed 1)
      (grouping := .oncePerBatch)]
  }
  let tapWatcherDef : CardDef := {
    name := "P50i3 TapWatcher"
    types := #[.enchantment]
    triggeredAbilities := #[TriggeredAbility.watchFirstTapUntap]
  }
  let goblinHeroDef : CardDef :=
    creature "P50i3 GoblinHero" ManaCost.empty #[.goblin, .hero] 2 2
  let gPo0 :=
    addPermanent
      (addPermanent
        (addPermanent (addPermanent g3 plusOneWatcherDef p0 p0) goblinWatcherDef p0 p0)
        tapWatcherDef p0 p0)
      goblinHeroDef p0 p0
  let ghObj0 := (gPo0.permanentsOf p0).find? (·.name == goblinHeroDef.name) |>.get!
  let gPo1 := gPo0.phaseOut ghObj0 (cause := some testCause)
  let phasedSnap := gPo1.snapshot (gPo1.object! ghObj0.id)
  let phasedCtrEv :=
    GameEvent.counters gPo1.turnNumber (some p0) phasedSnap .plusOnePlusOne 1 (cause := testCause)
  let phasedTapEv :=
    GameEvent.tapped gPo1.turnNumber phasedSnap (cause := testCause)
  let gPoBatch :=
    gPo1.withBatch (some testCause) fun g =>
      (g.record phasedCtrEv).record phasedTapEv
  let phasedSuppressedOk :=
    phasedSnap.phasedOut &&
    phasedCtrEv.countersPutInEvent.isEmpty &&
    !eventMatchesViaCore gPo1 phasedCtrEv p0 none .youPutPlusOneOnCreature &&
    !eventMatchesViaCore gPo1 phasedCtrEv p0 none .youPutCountersOnGoblinOrcArmy &&
    !eventMatchesViaCore gPo1 phasedTapEv p0 (some ghObj0.id) .thisBecomesTapped &&
    !eventMatchesViaCore gPo1 phasedTapEv p0 (some ghObj0.id) .creaturesYouControlBecomeTapped &&
    gPoBatch.waitingTriggers.isEmpty
  -- 3b(ii). Intra-batch LKI fallback in `Core.matchTriggers` for `.youPutPlusOne` and
  --         `.youPutCountersOnGoblinOrcArmy`:
  --         (a) Mid-batch leave-battlefield (`eo.id.bind post.findObject? == none`):
  let gMidLeave0 :=
    addPermanent (addPermanent (addPermanent g3 plusOneWatcherDef p0 p0) goblinWatcherDef p0 p0)
      goblinHeroDef p0 p0
  let midLeaveTargetId := (gMidLeave0.permanentsOf p0).find? (·.name == goblinHeroDef.name) |>.get!.id
  let gMidLeaveBatch :=
    gMidLeave0.withBatch (some testCause) fun g =>
      let g :=
        g.putCountersDeferredLog midLeaveTargetId .plusOnePlusOne 1 (some p0) (.playerPutsOn p0)
          (cause := some testCause)
      (g.move midLeaveTargetId .exile none (cause := some testCause)).1
  --         (b) Mid-batch leave-battlefield AND mid-batch phase-out of a noncreature artifact
  --             animated into a Goblin Hero Creature (`eo.toCardDef` would return `plainRelicDef`
  --             if `eo.printed` were not cleared on LKI `causeForQueue`, and `post.findObject?`
  --             returns `!isOnBattlefield` when phased out):
  let plainRelicDef : CardDef := {
    name := "P50i3 AnimRelic"
    types := #[.artifact]
  }
  let gMidPhase0 :=
    addPermanent (addPermanent (addPermanent g3 plusOneWatcherDef p0 p0) goblinWatcherDef p0 p0)
      plainRelicDef p0 p0
  let relicId := (gMidPhase0.permanentsOf p0).find? (·.name == plainRelicDef.name) |>.get!.id
  let gMidPhaseAnim :=
    (gMidPhase0.createEffect
      (.layered (.objects #[relicId]) (.types .add #[.creature] #[.goblin, .hero] #[]) .untilEndOfTurn)
      (cause := some testCause)).createEffect
      (.layered (.objects #[relicId]) (.ptSet 2 2) .untilEndOfTurn)
      (cause := some testCause)
  let gMidAnimLeaveBatch :=
    gMidPhaseAnim.withBatch (some testCause) fun g =>
      let g :=
        g.putCountersDeferredLog relicId .plusOnePlusOne 1 (some p0) (.playerPutsOn p0)
          (cause := some testCause)
      (g.move relicId .exile none (cause := some testCause)).1
  let gMidPhaseBatch :=
    gMidPhaseAnim.withBatch (some testCause) fun g =>
      let g :=
        g.putCountersDeferredLog relicId .plusOnePlusOne 1 (some p0) (.playerPutsOn p0)
          (cause := some testCause)
      g.phaseOut (g.object! relicId) (cause := some testCause)
  mustHold "3b.phasedOutGuardsAndIntraBatchCounterLki" (mustHold "3b_phasedOutCounterAndTapSuppressed"
      phasedSuppressedOk) &&
  mustHold "3.replay" (replayOk #[gPoBatch]) &&
  mustHold "3b.phasedOutGuardsAndIntraBatchCounterLki" (mustHold "3b_intraBatchLeaveBattlefieldLki"
      ((gMidLeaveBatch.findObject? midLeaveTargetId).isNone &&
       (gMidLeaveBatch.waitingTriggers.filter (·.pattern == .youPutPlusOneOnOtherHeroYouControl)).size == 1 &&
       (gMidLeaveBatch.waitingTriggers.filter (·.pattern == .youPutCountersOnGoblinOrcArmy)).size == 1 &&
       (gMidAnimLeaveBatch.findObject? relicId).isNone &&
       (gMidAnimLeaveBatch.waitingTriggers.filter (·.pattern == .youPutPlusOneOnOtherHeroYouControl)).size == 1 &&
       (gMidAnimLeaveBatch.waitingTriggers.filter (·.pattern == .youPutCountersOnGoblinOrcArmy)).size == 1)) &&
  mustHold "3.replay" (replayOk #[gMidLeaveBatch]) &&
  mustHold "3.replay" (replayOk #[gMidAnimLeaveBatch]) &&
  mustHold "3b.phasedOutGuardsAndIntraBatchCounterLki" (mustHold "3b_intraBatchAnimatedPhaseOutLki"
      ((gMidPhaseBatch.object! relicId).status.phasedOut &&
       !gMidPhaseBatch.isCreature (gMidPhaseBatch.object! relicId) &&
       (gMidPhaseBatch.waitingTriggers.filter (·.pattern == .youPutPlusOneOnOtherHeroYouControl)).size == 1 &&
       (gMidPhaseBatch.waitingTriggers.filter (·.pattern == .youPutCountersOnGoblinOrcArmy)).size == 1)) &&
  mustHold "3.replay" (replayOk #[gMidPhaseBatch])

end Part16G3

end Phase50Item3EventAlignment

section Phase50Item4EventAlignment

private def isCastDirect4 (a : Action) (id : ObjectId) : Bool :=
  match a with
  | .cast cid => cid == id
  | _ => false

private def isDeclineDirect4 (a : Action) : Bool :=
  match a with
  | .decline => true
  | _ => false

private def isAcceptDirect4 (a : Action) : Bool :=
  match a with
  | .accept => true
  | _ => false

namespace Part16G4

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def g3 := miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })

-- 4a(i). `LandsAndMana.hasUsableNonPlainManaAbility` preserves post-mana sacrifice, discard,
--        `CostPick`, and `.crew` costs (both direct `d.picks` and `effCost` plain-source taps):
private def sacSpellDef : CardDef := {
  name := "P50i4 ShrapnelBlast"
  manaCost := { symbols := #[.colored .green] }
  types := #[.instant]
  spellAbility := some { effect := Effect.gainLife 3, additionalCosts := #[AdditionalCostSpec.mandatory CostSpec.sacrificeArtifactOrCreature] }
}

private def gBase := emptyHand g3 p0

-- 4a(ii). `ResolutionChoices.defaultChoiceAction` (`.mayCastCascade`, `.mayCastCards`, `.mayCastFromGraveyard`)
--         uses `currentKeywords`, `canPaySpellCostFromSources`, and `canPayAnnouncedAdditionalFromSources`:
private def urComboLandDef : CardDef := {
  name := "P50i4 SteamConduit"
  types := #[.land]
  activatedAbilities := #[ActivatedAbility.manaAbility (.combination (.explicit #[.colored .blue, .colored .red]) (.const 2))]
}

#guard
  let (gTr1a, _) :=
    (insertObject (addPermanent gBase forest p0 p0) sacSpellDef p0 (.hand p0)).createOneToken
      p0 Game.treasureToken (cause := some testCause)
  let gTrProp1 := mustApply gTr1a p0 (.cast (gTr1a.player p0).hand.back!)
  let trLoneBlocked :=
    !gTrProp1.hasUsableNonPlainManaAbility p0 (prop? := gTrProp1.proposedSpell)
  let (gTr2a, _) :=
    (insertObject (addPermanent (addPermanent gBase forest p0 p0) bear p0 p0) sacSpellDef p0 (.hand p0)).createOneToken
      p0 Game.treasureToken (cause := some testCause)
  let gTrProp2 := mustApply gTr2a p0 (.cast (gTr2a.player p0).hand.back!)
  let trExtraAllowed :=
    gTrProp2.hasUsableNonPlainManaAbility p0 (prop? := gTrProp2.proposedSpell)
  -- Springleaf Drum (`d.picks = #[.tapUntappedCreature]`) + Vehicle Crew 1 `{1}`:
  let drumDef : CardDef := {
    name := "P50i4 Drum"
    types := #[.artifact]
    activatedAbilities := #[{
      cost := CostSpec.ofItems #[.tapSelf, .tapObjects (.exact 1) (.all #[.hasType .creature, .tapped false, .controlledBy .you])]
      effect := { body := Instruction.addSimpleMana #[.colored .blue] }
    }]
  }
  let crewSkiffDef : CardDef := {
    name := "P50i4 Skiff"
    types := #[.artifact]
    subtypes := #[.vehicle]
    activatedAbilities := #[{
      cost := CostSpec.ofItems #[.mana (ManaCost.ofGeneric 1), .tapObjects (.totalPowerAtLeast (.const 1)) (.all #[.otherThan .this, .hasType .creature, .tapped false, .controlledBy .you])]
      effect := Effect.gainLife 2
    }]
  }
  let gDrumCrew1 :=
    addPermanent (addPermanent (addPermanent (addPermanent gBase forest p0 p0) drumDef p0 p0) crewSkiffDef p0 p0) bear p0 p0
  let skiff1Id := (gDrumCrew1.permanentsOf p0).find? (·.name == crewSkiffDef.name) |>.get!.id
  let gDrumCrewProp1 := mustApply gDrumCrew1 p0 (.activate skiff1Id 0)
  let drumLoneCrewBlocked :=
    !gDrumCrewProp1.hasUsableNonPlainManaAbility p0 (prop? := gDrumCrewProp1.proposedSpell)
  let gDrumCrew2 := addPermanent gDrumCrew1 bear p0 p0
  let gDrumCrewProp2 := mustApply gDrumCrew2 p0 (.activate skiff1Id 0)
  let drumTwoCrewAllowed :=
    gDrumCrewProp2.hasUsableNonPlainManaAbility p0 (prop? := gDrumCrewProp2.proposedSpell)
  -- Filter artifact (`{1}, {T}: Add {U}{U}`) + Vehicle Crew 1 `{1}` when the ONLY plain mana source
  -- is a 1/1 haste mana Elf:
  let filterSignetDef : CardDef := {
    name := "P50i4 Signet"
    types := #[.artifact]
    activatedAbilities := #[{
      cost := CostSpec.ofItems #[.mana (ManaCost.ofGeneric 1), .tapSelf]
      effect := { body := Instruction.addSimpleMana #[.colored .blue, .colored .blue] }
    }]
  }
  let hasteElfDef : CardDef := {
    llanowarElves with
    name := "P50i4 HasteElf"
    power := some (.fixed 1)
    toughness := some (.fixed 1)
    keywords := #[Keyword.haste]
  }
  let gEffCrew1 :=
    addPermanent (addPermanent (addPermanent gBase filterSignetDef p0 p0) crewSkiffDef p0 p0) hasteElfDef p0 p0
  let effSkiffId := (gEffCrew1.permanentsOf p0).find? (·.name == crewSkiffDef.name) |>.get!.id
  let gEffCrewProp1 := mustApply gEffCrew1 p0 (.activate effSkiffId 0)
  let effLoneElfCrewBlocked :=
    !gEffCrewProp1.hasUsableNonPlainManaAbility p0 (prop? := gEffCrewProp1.proposedSpell)
  let gEffCrew2 := addPermanent gEffCrew1 forest p0 p0
  let gEffCrewProp2 := mustApply gEffCrew2 p0 (.activate effSkiffId 0)
  let effWithForestAllowed :=
    gEffCrewProp2.hasUsableNonPlainManaAbility p0 (prop? := gEffCrewProp2.proposedSpell)
  mustHold "4a.nonPlainCostPreservationAndFraDefaultActions" (mustHold "4a_nonPlainPreservesPostManaCosts"
      (trLoneBlocked &&
       trExtraAllowed &&
       drumLoneCrewBlocked &&
       drumTwoCrewAllowed &&
       effLoneElfCrewBlocked &&
       effWithForestAllowed)) &&
  mustHold "4.replay" (replayOk #[gTrProp1]) &&
  mustHold "4.replay" (replayOk #[gTrProp2]) &&
  mustHold "4.replay" (replayOk #[gDrumCrewProp1]) &&
  mustHold "4.replay" (replayOk #[gDrumCrewProp2]) &&
  mustHold "4.replay" (replayOk #[gEffCrewProp1]) &&
  mustHold "4.replay" (replayOk #[gEffCrewProp2])

#guard
  let urSpellDef : CardDef := {
    name := "P50i4 SteamBolt"
    manaCost := { symbols := #[.colored .blue, .colored .red] }
    types := #[.sorcery]
    spellAbility := some { effect := Effect.gainLife 2 }
  }
  let greenCreature2Def : CardDef :=
    creature "P50i4 SaprolingHost" { symbols := #[.generic 1, .colored .green] } #[.plant] 2 2
  let gComboEx := insertObject (addPermanent gBase urComboLandDef p0 p0) urSpellDef p0 .exile
  let comboExId := (gComboEx.objects.filter (fun o => o.zone == .exile)).back!.id
  let gComboGy0 := insertObject (addPermanent gBase urComboLandDef p0 p0) urSpellDef p0 (.graveyard p0)
  let comboGyId := (gComboGy0.player p0).graveyard.back!
  let gComboGy :=
    gComboGy0.createEffect (.permission (some p0) (.flashback comboGyId) .untilEndOfTurn)
      (cause := some testCause)
  -- Layer-6 granted `flash` on an exiled `{1}{G}` creature with a timing-bound `withoutManaCost`
  -- `.playFromExile` grant for `p1` during `p0`'s turn (`priority == p1`, `0` mana): without `flash`,
  -- `timingAllowsCast` is `false` so `paidResolutionOrigPerm?` ignores the free grant (`.decline`);
  -- with Layer-6 `flash` (`keywords := g.currentKeywords o`), `paidResolutionOrigPerm?` selects it (`.cast`)!
  let gFlash0a := (insertObject gBase greenCreature2Def p1 .exile).change (.priority p1)
  let flashExId := (gFlash0a.objects.filter (fun o => o.zone == .exile)).back!.id
  let gFlash0 :=
    gFlash0a.createEffect
      (.permission (some p1) (.playFromExile flashExId { player := p1, withoutManaCost := true }) .untilEndOfTurn)
      (cause := some testCause)
  let gFlashGranted :=
    gFlash0.createEffect
      (.layered (.objects #[flashExId]) (.abilities { keywords := #[Keyword.flash] } .none) .untilEndOfTurn)
      (cause := some testCause)
  let paidCastChoice4 (id : ObjectId) : ResolutionChoice :=
    .castDuringResolution {
      eligible := #[id]
      withoutPaying := false
      exileInstantSorceryInstead := false
      defaultTryCast := true
      agentTryCast := true
      prompt := "may cast a spell, or decline"
    }
  let gyCastChoice4 (id : ObjectId) : ResolutionChoice :=
    .castDuringResolution {
      eligible := #[id]
      withoutPaying := false
      exileInstantSorceryInstead := true
      defaultTryCast := false
      agentTryCast := true
      filter := .fromGraveyardArtifactInstantOrSorcery
      prompt := "may cast an artifact, instant, or sorcery card from your graveyard, or decline"
    }
  let flashNoKwAct := gFlash0.defaultChoiceAction p1 (paidCastChoice4 flashExId)
  let flashGrantedAct := gFlashGranted.defaultChoiceAction p1 (paidCastChoice4 flashExId)
  mustHold "4a.nonPlainCostPreservationAndFraDefaultActions" (mustHold "4a_1_availMana" (!(gComboEx.availableMana p0).canPay urSpellDef.manaCost)) &&
  mustHold "4a.nonPlainCostPreservationAndFraDefaultActions" (mustHold "4a_2_comboEx" (isCastDirect4 (gComboEx.defaultChoiceAction p0 (paidCastChoice4 comboExId)) comboExId)) &&
  mustHold "4.replay" (replayOk #[gComboEx]) &&
  mustHold "4a.nonPlainCostPreservationAndFraDefaultActions" (mustHold "4a_3_comboGy" (isCastDirect4 (gComboGy.defaultChoiceAction p0 (gyCastChoice4 comboGyId) (forAgent := true)) comboGyId)) &&
  mustHold "4.replay" (replayOk #[gComboGy]) &&
  mustHold "4a.nonPlainCostPreservationAndFraDefaultActions" (mustHold "4a_4_flashLayer6"
      (isDeclineDirect4 flashNoKwAct &&
       isCastDirect4 flashGrantedAct flashExId)) &&
  mustHold "4.replay" (replayOk #[gFlashGranted])

#guard
  let cascadeChoice4 (id : ObjectId) : ResolutionChoice :=
    .castDuringResolution {
      eligible := #[id]
      withoutPaying := true
      acceptSingle := true
      defaultTryCast := true
      agentTryCast := true
      cleanup := .bottomExiledRandom p0 #[]
      prompt := "cascade: cast the exiled card without paying its mana cost (accept), or decline"
    }
  -- `canPayAnnouncedAdditionalFromSources` on cascade `.castDuringResolution`: a spell with
  -- `additionalCostDiscardOrPayGeneric := some 2` when `p0` has an empty hand and `1`
  -- `ManaOutput.combination` (`tapAddTwoAmong`) land (`availableMana` scores it as `0`, so
  -- old `canPayAnnouncedAdditional` returned `false`, whereas `canPayAnnouncedAdditionalFromSources`
  -- sees `{2}` and accepts):
  let discardOrPay2CascDef : CardDef := {
    name := "P50i4 SteamCascade"
    manaCost := { symbols := #[.generic 2] }
    types := #[.sorcery]
    spellAbility := some { effect := Effect.gainLife 2, additionalCosts := #[AdditionalCostSpec.mandatory (CostSpec.discardCardOrPayGeneric 2)] }
  }
  let gCascPay0 := insertObject gBase discardOrPay2CascDef p0 .exile
  let cascPayId := (gCascPay0.objects.filter (fun o => o.zone == .exile)).back!.id
  let gCascPayCombo := addPermanent gCascPay0 urComboLandDef p0 p0
  let sacCascadeDef : CardDef := {
    sacSpellDef with
    name := "P50i4 SacCascade"
  }
  let gCascNoSac := insertObject gBase sacCascadeDef p0 .exile
  let cascNoSacId := (gCascNoSac.objects.filter (fun o => o.zone == .exile)).back!.id
  let gCascWithSac := addPermanent gCascNoSac bear p0 p0
  mustHold "4a.nonPlainCostPreservationAndFraDefaultActions" (mustHold "4a_5_cascComboPayExtra"
      (isDeclineDirect4 (gCascPay0.defaultChoiceAction p0 (cascadeChoice4 cascPayId)) &&
       isAcceptDirect4 (gCascPayCombo.defaultChoiceAction p0 (cascadeChoice4 cascPayId)))) &&
  mustHold "4.replay" (replayOk #[gCascPayCombo]) &&
  mustHold "4a.nonPlainCostPreservationAndFraDefaultActions" (mustHold "4a_6_cascNoSac" (isDeclineDirect4 (gCascNoSac.defaultChoiceAction p0 (cascadeChoice4 cascNoSacId)))) &&
  mustHold "4a.nonPlainCostPreservationAndFraDefaultActions" (mustHold "4a_7_cascWithSac" (isAcceptDirect4 (gCascWithSac.defaultChoiceAction p0 (cascadeChoice4 cascNoSacId)))) &&
  mustHold "4.replay" (replayOk #[gCascWithSac])

#guard
  -- 4b(i). `InterpCtx` preservation across `.unlessPays` -> `Decisions.decline`
  --        `.payOrLetCounter` AND payer `p2` conceding (CR 800.4a):
  let gUnlessB0 :=
    addPermanent (addPermanent (addPermanent g3 bear p1 p1) bear p1 p1) bear p2 p2
  let p1Bears := gUnlessB0.permanentsOf p1
  let bearAId := p1Bears[0]!.id
  let bearBId := p1Bears[1]!.id
  let p2ExtraBearId := (gUnlessB0.permanentsOf p2)[0]!.id
  -- `p2` temporarily controls `bearA` (owned by `p1`); if `p2` concedes (CR 800.4a), control of
  -- `bearA` reverts to `p1` so `Target.permanent bearAId` stays legal when the `.unlessPays` continuation runs!
  let gUnlessBase :=
    gUnlessB0.createEffect (.layered (.objects #[bearAId]) (.control p2) .untilEndOfTurn)
      (cause := some testCause)
  let innerAllCtx : Instruction :=
    .seq #[
      Instruction.ifThen (.castPred (.castFrom .graveyard .this))
        (Instruction.loseLife (.objectStat .power .this) .opponents),
      Instruction.loseLife (.objectStat .toughness .this) .opponents,
      Instruction.ifThen (.castPred (.giftPromised .this))
        (Instruction.loseLife .chosenX .opponents),
      .ifCond (.castPred (.wasKicked .this))
        (.permanent (.phaseOut (.inZones .battlefield (.all #[.hasType .creature, .controlledBy (PlayerFilter.ofExpr (.controllerOf (.target 0)))]))))
        (.permanent (.phaseOut (.target 0)))
    ]
  let unlessEff : Effect := {
    targets := .creature
    body := .unlessPays (.controllerOf (.target 0)) (CostSpec.ofGeneric 2) innerAllCtx
  }
  let gUnless0 :=
    gUnlessBase.applyUnified p0 unlessEff #[.permanent bearAId]
      (castFromGraveyard := true)
      (kicked := true)
      (giftPromised := true)
      (chosenX := some 4)
      (lastKnownPower := some 5)
      (lastKnownToughness := some 7)
  -- Decline `.payOrLetCounter` as `p2`: `p1` & `p2` each lose `5 + 7 + 4 = 16` life (`20 -> 4`),
  -- and `phaseOutKicker` (`kicked == true`) phases out BOTH creatures `p2` controls (`bearA` & `p2ExtraBearId`)!
  let gUnlessDeclined := mustApply gUnless0 p2 .decline
  -- Payer `p2` concedes at `.payOrLetCounter`: `Leaving` sets `interpChoiceVar` false, `bearA`
  -- reverts to `p1`, and the resumed `.unlessPays` continuation causes `p1` to lose `16` life (`20 -> 4`) and phases out
  -- BOTH `bearA` and `bearB` (`kicked == true`, whereas `kicked == false` would phase out only `bearA`)!
  let gUnlessFlushed := mustApply gUnless0 p2 .concede
  let unlessCtxOk :=
    match gUnless0.topInterp? with
    | some st =>
      st.ctx.castFromGraveyard && st.ctx.kicked && st.ctx.giftPromised &&
        st.ctx.chosenX == 4 && st.ctx.lastKnownPower == some 5 && st.ctx.lastKnownToughness == some 7
    | none => false
  mustHold "4b.unlessPaysResCtxAndChosenXZero" (mustHold "4b_unlessPaysResCtxDeclineAndFlush"
      (unlessCtxOk &&
       (gUnlessDeclined.player p1).life == 4 &&
       (gUnlessDeclined.player p2).life == 4 &&
       (gUnlessDeclined.object! bearAId).status.phasedOut &&
       (gUnlessDeclined.object! p2ExtraBearId).status.phasedOut &&
       !(gUnlessDeclined.object! bearBId).status.phasedOut &&
       (gUnlessFlushed.player p2).leftTheGame &&
       (gUnlessFlushed.player p1).life == 4 &&
       (gUnlessFlushed.object! bearAId).status.phasedOut &&
       (gUnlessFlushed.object! bearBId).status.phasedOut)) &&
  mustHold "4.replay" (replayOk #[gUnless0]) &&
  mustHold "4.replay" (replayOk #[gUnlessDeclined]) &&
  mustHold "4.replay" (replayOk #[gUnlessFlushed])

private def xHydraPermDef16 : CardDef :=
  creature "P50i4 XSourceHydra" { symbols := #[.x] } #[.hydra] 3 3

private def gXSrcBf16 : Game :=
  let gXSrc0 := (insertObject gBase xHydraPermDef16 p0 (.hand p0)).addMana p0 .colorless 5
  let gXSrcCast :=
    mustApply (mustApply (mustApply gXSrc0 p0 (.cast (gXSrc0.player p0).hand.back!)) p0 (.chooseX 5)) p0 .pay
  mustApply (mustApply (mustApply gXSrcCast p0 .pass) p1 .pass) p2 .pass

private def xSrcId16 : ObjectId :=
  (gXSrcBf16.permanentsOf p0).find? (·.name == xHydraPermDef16.name) |>.get!.id

private def loseXEff16 : Effect := {
  body := Instruction.loseLife .chosenX .opponents
}

#guard
  -- 4b(ii-a). Explicit `chosenX = some 0` precedence over permanent `sourceId` `chosenXOf? == some 5`
  --           across unified `Interpreter` (`createTokens`), `applyAbilityEffect`, and `TaskFrame.interp`.
  let srcHasX5 := gXSrcBf16.chosenXOf? xSrcId16 == some 5
  let warriorsEff : Effect := {
    body := Instruction.createTokens .warrior .chosenX
  }
  let gWarriorsZero := gXSrcBf16.applyEffect p0 warriorsEff #[] (chosenX := some 0) (sourceId := some xSrcId16)
  let gWarriorsFallback := gXSrcBf16.applyEffect p0 warriorsEff #[] (chosenX := none) (sourceId := some xSrcId16)
  let countWarriors (g : Game) : Nat :=
    ((g.permanentsOf p0).filter (fun o => g.hasSubtype o .warrior || o.name.contains "Warrior")).size
  let gAbZero :=
    gXSrcBf16.applyAbilityEffect p0 loseXEff16 #[] (sourceId := some xSrcId16) (chosenX := some 0)
  let gAbFallback :=
    gXSrcBf16.applyAbilityEffect p0 loseXEff16 #[] (sourceId := some xSrcId16) (chosenX := none)
  let loseXAndTghQueue : Array Instruction := #[
    Instruction.loseLife .chosenX .opponents,
    Instruction.loseLife (.objectStat .toughness .this) .opponents
  ]
  let gContAbZero :=
    (gXSrcBf16.pushTask
      (.interp {
        ctx := { controller := p0, sourceId := some xSrcId16, chosenX := 0, lastKnownPower := some 4, lastKnownToughness := some 7 }
        queue := loseXAndTghQueue
        stack := #[]
      })).runUntilIdleOrPrompt 0
  let gContAbLkiZero :=
    (gXSrcBf16.pushTask
      (.interp {
        ctx := { controller := p0, sourceId := none, chosenX := 0, lastKnownPower := some 4, lastKnownToughness := some 7 }
        queue := loseXAndTghQueue
        stack := #[]
      })).runUntilIdleOrPrompt 0
  mustHold "4b_chosenXZeroCore"
    (srcHasX5 &&
     countWarriors gWarriorsZero == 0 &&
     countWarriors gWarriorsFallback == 5 &&
     (gAbZero.player p1).life == 20 &&
     (gAbFallback.player p1).life == 15 &&
     (gContAbZero.player p1).life == 17 &&
     (gContAbLkiZero.player p1).life == 13) &&
  mustHold "4.replay" (replayOk #[gXSrcBf16, gWarriorsZero, gWarriorsFallback, gAbZero, gAbFallback, gContAbZero, gContAbLkiZero])

#guard
  -- 4b(ii-b). Explicit `chosenX = some 0` precedence across `WorkStep.continueSpellModes`,
  --           `acceptMay`, `chooseMode`, and `Instruction.addMana`.
  let gContModesZero :=
    (gXSrcBf16.pushTask
      (.work (.continueSpellModes p0 #[loseXEff16] #[] false false false (some 0) (some xSrcId16)))).runUntilIdleOrPrompt 0
  let mayXEff : Effect := {
    body := Instruction.may .you none (Instruction.loseLife .chosenX .opponents)
  }
  let gMayZero :=
    mustApply (gXSrcBf16.applyEffect p0 mayXEff #[] (chosenX := some 0) (sourceId := some xSrcId16)) p0 .accept
  let orXEff : Effect := {
    body := .chooseModes {
      modes := #[{ body := Instruction.loseLife .chosenX .opponents }, { body := Instruction.gainLifeFixed 1 }]
      chooseAtResolution := true
    }
  }
  let gOrPromptZero :=
    gXSrcBf16.applyEffect p0 orXEff #[] (chosenX := some 0) (sourceId := some xSrcId16)
  let gOrZero :=
    match gOrPromptZero.apply p0 (.chooseMode 0) with
    | .ok g' => g'
    | .error msg => panic! s!"chooseMode failed: {msg}"
  let addManaXEff : Effect := {
    body := Instruction.addMana { spec := .sequence #[(.colorless, .chosenX)] }
  }
  let gAddManaZero :=
    gXSrcBf16.applyAbilityEffect p0 addManaXEff #[] (sourceId := some xSrcId16) (chosenX := some 0)
  let gAddManaFallback :=
    gXSrcBf16.applyAbilityEffect p0 addManaXEff #[] (sourceId := some xSrcId16) (chosenX := none)
  mustHold "4b_chosenXZeroModesAndMana"
    ((gContModesZero.player p1).life == 20 &&
     (gMayZero.player p1).life == 20 &&
     (gOrZero.player p1).life == 20 &&
     (gAddManaZero.player p0).manaPool.total == 0 &&
     (gAddManaFallback.player p0).manaPool.total == 5) &&
  mustHold "4.replay" (replayOk #[gContModesZero, gMayZero, gOrZero, gAddManaZero, gAddManaFallback])

end Part16G4

end Phase50Item4EventAlignment

end Mtg.Engine.EventTests.Shard1_1

-- Merged from Part17.lean
namespace Mtg.Engine.EventTests.Shard1_2
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Game
open Mtg.Engine.Tests

section Phase51Item1EventAlignment

namespace Part17G1

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def p3 : PlayerId := ⟨3⟩

private def g4 :=
  (miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })).change
    (.addPlayer { id := p3, name := "Jace" })

private def zeroToughDef : CardDef := creature "P51i1 Germ" ManaCost.empty #[.germ] 0 0

private def zeroInstDef : CardDef := {
  name := "P51i1 ZeroInst"
  manaCost := ManaCost.zero
  types := #[.instant]
  spellAbility := some { effect := Effect.gainLife 1 }
}

--         (b) All-passed `.cleanup` (`nextTurnSeatOf` vs `cleanupGivesPriority` + EOT-exposed SBA),
--             plus `.cleanup` concession paused on `.chooseLegend` keeping priority with `p1` after `keepLegend`:
private def fcAllPassed : ConcedeTailState := { wasIdlePriority := true }

--         (e) Post-`resolveTop` `!g.stack.isEmpty`: active player `p0` loses during `resolveTop` while a lower
--             stack entry remains — BOTH `PriorityActions.pass` and `runConcedeTail` grant `p1`!
--             And when top spell opens a non-replacement prompt (`scry 1` for `p2`), `runConcedeTail` stops at `.scry p2`:
private def selfLoseInstDef : CardDef := {
  name := "P51i1 SelfFatal"
  manaCost := ManaCost.zero
  types := #[.instant]
  spellAbility := some { effect := { body := Instruction.loseLifeFixed 20 } }
}

#guard
  -- 1a(i). `Entering.stepReceivePriority` post-SBA and post-`putTriggerBatch` CR 800.4j `priorityInstead` re-resolution:
  --        (a) `p0` is at `0` life on entry (`stillInGame p0 == true`), loses & leaves in SBA,
  --            and `receivePriority p0` grants priority to `p1` (and queues `.driver (.receivePriority p1)` when
  --            `p2`'s unannounced trigger opens `.chooseTargets p2`, NOT departed `p0`):
  let gZeroLife := g4.loseLife p0 20 (cause := some testCause)
  let gRecvAfterSba := gZeroLife.receivePriority p0
  let tgtDiesZeroDef : CardDef := {
    zeroToughDef with
    name := "P51i1 TgtDiesGerm"
    triggeredAbilities := #[
      TriggeredAbility.mkTrigger .thisDies
        { targets := .player, body := Instruction.gainLifeFixed 1 (.target 0) }
    ]
  }
  let gZeroLifeWithTgtTrig := addPermanent gZeroLife tgtDiesZeroDef p2 p2
  let gRecvTgtAfterSba := gZeroLifeWithTgtTrig.receivePriority p0
  --        (b) Post-`putTriggerBatch` trigger ordering: when `p0` loses in SBA and `p1`'s `0/0` Germ
  --            simultaneously dies with TWO `.dies` triggers so `stepReceivePriority` pauses on
  --            `.chooseTriggerToStack p1`, `queuedPriorityRecipient?` is `some p1` (not `some p0`):
  let twoDiesZeroDef : CardDef := {
    zeroToughDef with
    name := "P51i1 TwoDiesGerm"
    triggeredAbilities := #[
      TriggeredAbility.mkTrigger .thisDies (Effect.gainLife 1),
      TriggeredAbility.mkTrigger .thisDies (Effect.gainLife 2)
    ]
  }
  let gZeroLifeOrder := addPermanent gZeroLife twoDiesZeroDef p1 p1
  let gRecvOrderAfterSba := gZeroLifeOrder.receivePriority p0
  -- 1a(ii). `Concede.runConcedeTail` runtime parity across deferred casts, cleanup, combat, and stack resolution:
  --         (a) Deferred exile/copy arm (`pendingMayCastFromExile` when `proposedSpell.isNone`):
  let gEx0 := insertObject g4 zeroInstDef p2 .exile
  let exCardId := (gEx0.objects.filter (·.zone == .exile)).back!.id
  let fcIdleFalse : ConcedeTailState := {}
  let gPendingExOpen :=
    gEx0.changes #[.pushContinuationFrame {}, .pendingMayCastFromExile (some (p2, #[exCardId], 1))]
  let gPendingExEmpty :=
    gEx0.changes #[.pushContinuationFrame {}, .pendingMayCastFromExile (some (p2, #[exCardId], 0))]
  let gPendingExOpenRun := gPendingExOpen.runConcedeTail fcIdleFalse
  let gPendingExEmptyRun := gPendingExEmpty.runConcedeTail fcIdleFalse
  mustHold "1a.priorityAndConcedeExecution" (mustHold "1a_receivePriorityPostSbaAndPutTriggerBatch"
      ((gRecvAfterSba.player p0).leftTheGame &&
       gRecvAfterSba.priority == p1 &&
       (gRecvTgtAfterSba.player p0).leftTheGame &&
       gRecvTgtAfterSba.pending == .chooseTargets p2 &&
       gRecvTgtAfterSba.queuedPriorityRecipient? == some p1 &&
       (gRecvOrderAfterSba.player p0).leftTheGame &&
       gRecvOrderAfterSba.pending == .chooseTriggerToStack p1 &&
       gRecvOrderAfterSba.queuedPriorityRecipient? == some p1)) &&
  mustHold "1.replay" (replayOk #[gRecvAfterSba]) &&
  mustHold "1.replay" (replayOk #[gRecvTgtAfterSba]) &&
  mustHold "1.replay" (replayOk #[gRecvOrderAfterSba]) &&
  mustHold "1a.priorityAndConcedeExecution" (mustHold "1a_concedeTailDeferredExile"
      (gPendingExOpenRun.pending == .resolutionChoice p2 (.castDuringResolution (.exileCasts #[exCardId] 1)) &&
       gPendingExOpenRun.pendingMayCastFromExile.isNone &&
       gPendingExOpenRun.queuedPriorityRecipient? == some p0 &&
       gPendingExEmptyRun.pending == .none &&
       gPendingExEmptyRun.pendingMayCastFromExile.isNone &&
       gPendingExEmptyRun.priority == p0)) &&
  mustHold "1.replay" (replayOk #[gPendingExOpenRun]) &&
  mustHold "1.replay" (replayOk #[gPendingExEmptyRun])

#guard
  let legBearDef : CardDef := { bear with name := "P51i1 LegBear", supertypes := #[.legendary] }
  let gCleanupIdle :=
    ((g4.record (GameEvent.stepBegan g4.turnNumber .cleanup p0)).change
      (.cleanupGivesPriority true)).change (.consecutivePasses 4)
  let gCleanupIdleRun := gCleanupIdle.runConcedeTail fcAllPassed
  let gCleanupGerm0 := addPermanent gCleanupIdle zeroToughDef p1 p1
  let cleanupGermId := (gCleanupGerm0.permanentsOf p1)[0]!.id
  let gCleanupGivesPrio :=
    gCleanupGerm0.createEffect
      (.layered (.objects #[cleanupGermId]) (.ptModify 1 1) .untilEndOfTurn)
      (cause := some testCause)
  let gCleanupGivesPrioRun := gCleanupGivesPrio.runConcedeTail fcAllPassed
  let gCleanupLeg0 :=
    addPermanent
      (addPermanent
        ((g4.record (GameEvent.stepBegan g4.turnNumber .cleanup p0)).change (.cleanupGivesPriority true))
        legBearDef p1 p1)
      legBearDef p1 p1
  let cleanupLegIds := ((gCleanupLeg0.permanentsOf p1).filter (·.name == legBearDef.name)).map (·.id)
  let gCleanupConcedePaused := mustApply (gCleanupLeg0.change (.consecutivePasses 4)) p2 .concede
  let gCleanupAfterKeep := mustApply gCleanupConcedePaused p1 (.keepLegend cleanupLegIds[0]!)
  --         (c) CR 508.8 empty `.declareAttackers` (`hadAttackersThisCombat == false` -> `.endOfCombat` `p0`)
  --             vs non-empty `.declareAttackers` (-> `.declareBlockers` prompt):
  let gDeclAtkEmpty :=
    ((g4.record (GameEvent.phaseBegan g4.turnNumber .combat)).record
      (GameEvent.stepBegan g4.turnNumber .declareAttackers p0)).change (.consecutivePasses 4)
  let gDeclAtkEmptyRun := gDeclAtkEmpty.runConcedeTail fcAllPassed
  let gAtkPerm0 := addPermanent gDeclAtkEmpty bear p0 p0
  let atkBearId := (gAtkPerm0.permanentsOf p0)[0]!.id
  let gDeclAtkNonEmpty :=
    gAtkPerm0.record (GameEvent.attackersDeclared gAtkPerm0.turnNumber p0
      #[(gAtkPerm0.snapshot (gAtkPerm0.object! atkBearId), .player p1)])
  let gDeclAtkNonEmptyRun := gDeclAtkNonEmpty.runConcedeTail fcAllPassed
  --         (d) CR 510.4 `.combatDamage` with `pendingRegularCombatDamage == true`: unblocked regular-strike
  --             attacker deals damage and grants `p0`, whereas multi-blocked regular-strike attacker opens assignment:
  let gRegDmgUnblocked :=
    (((gDeclAtkNonEmpty.record (GameEvent.stepBegan gDeclAtkNonEmpty.turnNumber .combatDamage p0)).record
      (GameEvent.extraStepAdded gDeclAtkNonEmpty.turnNumber .combatDamage .afterCurrent
        testCause)).change (.consecutivePasses 4))
  let gRegDmgUnblockedRun := gRegDmgUnblocked.runConcedeTail fcAllPassed
  let gRegDmgMulti0 := addPermanent (addPermanent gRegDmgUnblocked bear p1 p1) hero p1 p1
  let p1BlkIds := (gRegDmgMulti0.permanentsOf p1).map (·.id)
  let gRegDmgMulti :=
    (gRegDmgMulti0.record (GameEvent.blockersDeclared gRegDmgMulti0.turnNumber p1 #[
      (gRegDmgMulti0.snapshot (gRegDmgMulti0.object! p1BlkIds[0]!), atkBearId),
      (gRegDmgMulti0.snapshot (gRegDmgMulti0.object! p1BlkIds[1]!), atkBearId) ])).record
      (GameEvent.becameBlocked gRegDmgMulti0.turnNumber
        (gRegDmgMulti0.snapshot (gRegDmgMulti0.object! atkBearId)) #[p1BlkIds[0]!, p1BlkIds[1]!])
  let gRegDmgMultiRun := gRegDmgMulti.runConcedeTail fcAllPassed
  mustHold "1a.priorityAndConcedeExecution" (mustHold "1a_advanceStepCleanupAndCombat"
      (gCleanupIdleRun.activePlayer == p1 &&
       gCleanupIdleRun.step == .upkeep &&
       gCleanupIdleRun.priority == p1 &&
       gCleanupIdleRun.pending == .none &&
       gCleanupGivesPrioRun.cleanupGivesPriority &&
       gCleanupGivesPrioRun.activePlayer == p0 &&
       gCleanupGivesPrioRun.step == .cleanup &&
       gCleanupGivesPrioRun.priority == p0 &&
       gCleanupGivesPrioRun.pending == .none &&
       gCleanupAfterKeep.activePlayer == p1 &&
       gCleanupAfterKeep.priority == p1 &&
       gDeclAtkEmptyRun.step == .endOfCombat &&
       gDeclAtkEmptyRun.priority == p0 &&
       gDeclAtkEmptyRun.pending == .none &&
       gDeclAtkNonEmptyRun.step == .declareBlockers &&
       gDeclAtkNonEmptyRun.pending == .declareBlockers &&
       gRegDmgUnblockedRun.step == .combatDamage &&
       gRegDmgUnblockedRun.pending == .none &&
       gRegDmgUnblockedRun.priority == p0 &&
       (gRegDmgUnblockedRun.player p1).life == 18 &&
       gRegDmgMultiRun.step == .combatDamage &&
       gRegDmgMultiRun.pending == .assignCombatDamage p0 true)) &&
  mustHold "1.replay" (replayOk #[gCleanupIdleRun]) &&
  mustHold "1.replay" (replayOk #[gCleanupGivesPrioRun]) &&
  mustHold "1.replay" (replayOk #[gCleanupAfterKeep]) &&
  mustHold "1.replay" (replayOk #[gDeclAtkEmptyRun]) &&
  mustHold "1.replay" (replayOk #[gDeclAtkNonEmptyRun]) &&
  mustHold "1.replay" (replayOk #[gRegDmgUnblockedRun]) &&
  mustHold "1.replay" (replayOk #[gRegDmgMultiRun])

#guard
  let scryInstDef : CardDef := {
    name := "P51i1 ScryInst"
    manaCost := ManaCost.zero
    types := #[.instant]
    spellAbility := some { effect := { body := Instruction.scryFixed 1 } }
  }
  -- Put `zeroInstDef` at the bottom and `selfLoseInstDef` on top:
  let gBottom0 := (insertObject g4 zeroInstDef p2 (.hand p2)).change (.priority p2)
  let gBottom1 := mustApply gBottom0 p2 (.cast (gBottom0.player p2).hand.back!)
  let gTopLose0 := (insertObject gBottom1 selfLoseInstDef p0 (.hand p0)).change (.priority p0)
  let gTopLose1 := mustApply gTopLose0 p0 (.cast (gTopLose0.player p0).hand.back!)
  let gTopLoseAllPassed := gTopLose1.change (.consecutivePasses 4)
  let gTopLoseRun := gTopLoseAllPassed.runConcedeTail fcAllPassed
  let gTopLoseViaPass :=
    mustApply (mustApply (mustApply (mustApply gTopLose1 p0 .pass) p1 .pass) p2 .pass) p3 .pass
  let gTopScry0 := (insertObject (insertObject gBottom1 bear p2 (.library p2)) scryInstDef p2 (.hand p2)).change (.priority p2)
  let gTopScry1 := mustApply gTopScry0 p2 (.cast (gTopScry0.player p2).hand.back!)
  let gTopScryAllPassed := gTopScry1.change (.consecutivePasses 4)
  let gTopScryRun := gTopScryAllPassed.runConcedeTail fcAllPassed
  --         (f) Restoring a saved `.chooseReplacement` across `runConcedeTail` preserves enclosing `.driver (.receivePriority p3)`
  --             and resumes to `p3` once `p0` resolves the replacement choice:
  let headWolfDef : CardDef := {
    bear with name := "P51i1 HeadWolf", staticAbilities := #[.exileOppDeathCreateWolf]
  }
  let gTrick0 :=
    mustApply (addPermanent (addPermanent g4 bear p0 p0) headWolfDef p1 p1) p2 .concede
  let trickBearId := (gTrick0.permanentsOf p0)[0]!.id
  let gTrickFin :=
    gTrick0.recordPutCounters trickBearId .finality 1 (some p0) (cause := some testCause)
  let gPausedRepl :=
    gTrickFin.moveToOwnerGraveyard (gTrickFin.object! trickBearId) "dies" (cause := some testCause)
  let fcOverOdd : ConcedeTailState := { savedPending := some gPausedRepl.pending }
  let gFcOverOddPaused :=
    (gPausedRepl.changes #[
      .pending .none,
      .pushContinuationFrame {},
      .insertTask 0 (.driver (.receivePriority p3)) ]).runConcedeTail fcOverOdd
  let firstRepChoice :=
    match gPausedRepl.pending with | .chooseReplacement _ cs => cs[0]! | _ => default
  let gFcOverOddDone := mustApply gFcOverOddPaused p0 (.chooseReplacement firstRepChoice)
  mustHold "1a.priorityAndConcedeExecution" (mustHold "1a_postResolveTopAllPassedRecip"
      ((gTopLoseRun.player p0).leftTheGame &&
       gTopLoseRun.stack.size == 1 &&
       gTopLoseRun.priority == p1 &&
       gTopLoseRun.pending == .none)) &&
  mustHold "1.replay" (replayOk #[gTopLoseRun]) &&
  mustHold "1a.priorityAndConcedeExecution" (mustHold "1a_postResolveTopViaPass"
      ((gTopLoseViaPass.player p0).leftTheGame &&
       gTopLoseViaPass.stack.size == 1 &&
       gTopLoseViaPass.priority == p1)) &&
  mustHold "1.replay" (replayOk #[gTopLoseViaPass]) &&
  mustHold "1a.priorityAndConcedeExecution" (mustHold "1a_postResolveTopScrySettles"
      ((match gTopScryRun.pending with | .scry q _ _ => q == p2 | _ => false) &&
       gTopScryRun.queuedPriorityRecipient? == some p0)) &&
  mustHold "1.replay" (replayOk #[gTopScryRun]) &&
  mustHold "1a.priorityAndConcedeExecution" (mustHold "1a_concedeTailRestoresReplacementAndEnclosingPriority"
      (gFcOverOddPaused.pending == gPausedRepl.pending &&
       gFcOverOddPaused.queuedPriorityRecipient? == some p3 &&
       gFcOverOddDone.pending == .none &&
       gFcOverOddDone.priority == p3 &&
       (gFcOverOddDone.followMovedToZone? trickBearId (· == .exile)).isSome)) &&
  mustHold "1.replay" (replayOk #[gFcOverOddPaused]) &&
  mustHold "1.replay" (replayOk #[gFcOverOddDone])

#guard
  let oddEvenDef : CardDef := {
    name := "P51i1 OddStatue"
    types := #[.artifact]
    staticAbilities := #[.asEntersChooseOddEven]
  }
  let gTwoStack0 :=
    insertObject (insertObject g4 zeroInstDef p2 (.hand p2)) selfLoseInstDef p0 (.hand p0)
  let gTwoStack1 := mustApply gTwoStack0 p0 (.cast (gTwoStack0.player p0).hand.back!)
  -- 1b. Non-priority prompt-opening `ControlDriver.turnStep` control-ownership guards
  --     across `Trampoline` (`finishAndGrantPriority`, `finishResolutionChoice`),
  --     `Decisions.chooseReplacement`, and `ManaAbilities.activateManaAbility`:
  let gPauseClean0 := insertObject g4 oddEvenDef p0 (.hand p0)
  let (gPausedOddClean, _) :=
    gPauseClean0.putOntoBattlefield (gPauseClean0.player p0).hand.back! p0 (cause := some testCause)
  -- Queue `.driver (.turnStep (.beginStepCont .declareAttackers))` below the `.chooseReplacement` move/batch work:
  let gSettlingPaused :=
    (gPausedOddClean.record (GameEvent.phaseBegan gPausedOddClean.turnNumber .combat)).chainTask
      (.driver (.turnStep (.beginStepCont .declareAttackers)))
  let settlesWithoutGrant :=
    gSettlingPaused.hasControlOwner &&
    gSettlingPaused.queuedPriorityRecipient?.isNone
  let gAfterFagp := gSettlingPaused.finishAndGrantPriority p2
  let gAfterFfc := gSettlingPaused.finishResolutionChoice
  let gAfterChooseMode := mustApply gAfterFagp p0 (.chooseMode 0)
  -- Activating a plain mana ability while a `.turnStep` control owner is queued does NOT append `.receivePriority`:
  let gManaPause0 := addPermanent gSettlingPaused forest p0 p0
  let forestId := (gManaPause0.permanentsOf p0).find? (·.name == forest.name) |>.get!.id
  let gManaReady :=
    gManaPause0.changes #[
      .pending (.activateManaAbilities p0) ]
  let gAfterManaAct :=
    match gManaReady.activateManaAbility p0 forestId 0 #[.colored .green] with
    | .ok g' => g'
    | .error e => panic! e
  let gEmptySettleBase :=
    g4.changes #[.pushContinuationFrame {}, .pushTask (.driver (.receivePriority p0))]
  let gEmptySettleAllGone :=
    #[p0, p1, p2, p3].foldl
      (fun acc p => acc.record (GameEvent.playerLeftGame acc.turnNumber p))
      gEmptySettleBase
  let gEmptyBaseRun :=
    (gEmptySettleBase.pushTask (.work (.restorePending .none))).runUntilIdleOrPrompt 0
  let gEmptyAllGoneRun :=
    (gEmptySettleAllGone.pushTask (.work (.restorePending .none))).runUntilIdleOrPrompt 0
  let gEmptyAllGoneDiscRun :=
    (gEmptySettleAllGone.pushTask (.work (.restorePending (.resolutionChoice p0 (.payProposalCost ⟨0⟩ .discardCard))))).runUntilIdleOrPrompt 0
  let emptySettlesOk :=
    !gEmptySettleAllGone.over &&
    gEmptySettleAllGone.livingPlayers.isEmpty &&
    gEmptyBaseRun.pending == .none &&
    gEmptyBaseRun.priority == p0 &&
    gEmptyBaseRun.tasks.isEmpty &&
    gEmptyAllGoneRun.pending == .none &&
    gEmptyAllGoneRun.tasks.isEmpty &&
    gEmptyAllGoneDiscRun.pending == .none &&
    gEmptyAllGoneDiscRun.tasks.isEmpty
  let item1bOk :=
    mustHold "1b_controlOwnerGuards"
      (settlesWithoutGrant &&
       emptySettlesOk &&
       gAfterFagp.hasControlOwner &&
       gAfterFagp.queuedPriorityRecipient?.isNone &&
       gAfterFagp.pending == gSettlingPaused.pending &&
       gAfterFfc.hasControlOwner &&
       gAfterFfc.queuedPriorityRecipient?.isNone &&
       gAfterFfc.pending == gSettlingPaused.pending &&
       gAfterChooseMode.pending == .declareAttackers &&
       gAfterChooseMode.tasks.isEmpty &&
       gAfterManaAct.pending == .activateManaAbilities p0 &&
       gAfterManaAct.hasControlOwner &&
       gAfterManaAct.queuedPriorityRecipient?.isNone &&
       gAfterManaAct.tasks.contains (.driver (.turnStep (.beginStepCont .declareAttackers))))
  mustHold "1b.controlOwnerGuards" item1bOk &&
  mustHold "1.replay" (replayOk #[gAfterFagp]) &&
  mustHold "1.replay" (replayOk #[gAfterFfc]) &&
  mustHold "1.replay" (replayOk #[gAfterChooseMode]) &&
  mustHold "1.replay" (replayOk #[gAfterManaAct]) &&
  mustHold "1.replay" (replayOk #[gEmptySettleAllGone]) &&
  mustHold "1.replay" (replayOk #[gTwoStack1])

end Part17G1

end Phase51Item1EventAlignment

section Phase51Item2EventAlignment

namespace Part17G2

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def p3 : PlayerId := ⟨3⟩

private def g4 :=
  (miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })).change
    (.addPlayer { id := p3, name := "Jace" })

-- 2a(ii). Single top-copy restore logging in `Turns.expireEffectsByDuration` & `Core.restoreCopiesWhere`:
private def copy1Def : CardDef := { bear with name := "P51i2 OlderCopy" }

private def copy2Def : CardDef := { bear with name := "P51i2 TopCopy" }

private def gStackCopy0 := addPermanent g4 bear p0 p0

private def copyTargetId := (gStackCopy0.permanentsOf p0)[0]!.id

-- 2a(iii). CR 800.4c `coDepartingIds` `cmdInitSeeds` (departing player's battlefield commander
--          returning to `.command`) & `coDepartingIdsFwd` log/unattach suppression in `Movement.move`
--          and `Attachments.ceaseToExist`:
private def cmdDef : CardDef := { bear with name := "P51i2 Warlord", supertypes := #[.legendary] }

private def equipDef : CardDef := { name := "P51i2 Greaves", types := #[.artifact], subtypes := #[.equipment] }

private def cmdCfg : StartConfig := {
  seats := #[
    { name := "P0", deck := testRedDeck },
    { name := "P1", deck := testGreenDeck },
    { name := "P2", deck := testRedDeck, commanders := #[cmdDef] },
    { name := "P3", deck := testGreenDeck }
  ]
  format := .constructed
  seed := 51
  startingPlayer := some 0
}

private def gCmd0 : Game :=
  match Start.start cmdCfg with
  | .ok g => (keepOpeningHands g 20).advanceStep
  | .error e => panic! e

private def cmdInitObj := (gCmd0.objects.filter (fun o => o.name == cmdDef.name))[0]!

private def _h49 := gCmd0.move cmdInitObj.id .battlefield (some p2) (cause := some testCause)
private def gCmdBf0 := _h49.1
private def cmdBfId := _h49.2

-- `p0` owns `hostBear` whose `defaultController` is `p3` (who concedes first), and `cmdBfId` steals `hostBear` for `p2`;
-- `p2` also has a token `tokEq` attached to `hostBear` controlled by `p2`:
private def gCmdBf1 := addPermanent gCmdBf0 bear p0 p3

private def depHostId := (gCmdBf1.permanentsOf p3)[0]!.id

private def gCmdBf2 :=
  mustApply
    (gCmdBf1.createEffect
      (.layered (.objects #[depHostId]) (.control p2) (.whileSourceOnBattlefield cmdBfId))
      (cause := some testCause))
    p3 .concede

private def _h53 := gCmdBf2.createOneToken p2 equipDef (cause := some testCause)
private def gCmdBf3 := _h53.1
private def tokEq := _h53.2

private def gCmdBf4 := gCmdBf3.attachSourceTo (gCmdBf3.object! tokEq.id) (gCmdBf3.object! depHostId) (cause := some testCause)

-- `beginTurn` simultaneous direct + command-emblem `.copy` collapse (Phase 54):
-- `copyTargetId` has older `.copy copy1Def` tied to `.command` emblem `embBT` (`.untilNextTurnOf p0`)
-- and newer `.copy copy2Def` (`.untilNextTurnOf p0`). Both expire simultaneously in `beginTurn`,
-- collapsing into a single `"{bear.name} is no longer a copy of {copy2Def.name}"` log without
-- mentioning the intermediate `copy1Def.name`:
private def embBTDef : CardDef := { name := "P51i2 TurnEmb", types := #[.enchantment] }

-- Co-departing permanents via direct `Expiry.coDepartingIds` in `Movement.move`
-- and `Attachments.ceaseToExist` (phased-in CR 800.4c exile vs phased-out CR 702.26b preservation),
-- plus phased-out battlefield-seed CR 800.4c exile in `playerLeavesGameCore` (`includePhasedOut := true`):
private def anchorMoveDef : CardDef := { name := "P51i2 MoveAnchor", types := #[.artifact] }

private def gPhSkip0 :=
  insertObject (addPermanent (addPermanent g4 bear p0 p3) anchorMoveDef p2 p2) embBTDef p2 .command (some p2)

private def phDepId := (gPhSkip0.permanentsOf p3)[0]!.id

private def moveAnchorId := (gPhSkip0.permanentsOf p2)[0]!.id

#guard
  -- 2a(i). `Turns.expirePlayFromExileEffect` / `emitExpiredPlayFromExileLogs` post-simultaneous-expiry
  --        `mayCastExiledBySource` across simultaneous `.control` & `.playFromExile` EOT expiry:
  let nullSummonerDef : CardDef := {
    creature "P51i2 NullSummoner" ManaCost.empty #[.wizard] 2 3 with
    staticAbilities := #[.castExiledWithSevenInGraveyard]
  }
  let exBoltDef : CardDef := {
    name := "P51i2 ExBolt"
    manaCost := ManaCost.ofGeneric 1
    types := #[.instant]
    spellAbility := some { effect := Effect.gainLife 2 }
  }
  let mkSimulCtrlExileGame (p1AlsoSeven : Bool) (loseAbilInstead : Bool := false)
      (untilNextTurnP1 : Bool := false) : Game × ObjectId := Id.run do
    let mut g := addPermanent g4 nullSummonerDef p1 p1
    for _ in [0:7] do
      g := insertObject g bear p0 (.graveyard p0)
    if p1AlsoSeven then
      for _ in [0:7] do
        g := insertObject g bear p1 (.graveyard p1)
    let summId := (g.permanentsOf p1)[0]!.id
    g := insertObject g exBoltDef p0 (.hand p0)
    let (gM, exId) := g.move (g.player p0).hand.back! .exile none (cause := some testCause)
    g := gM.changeObject exId (.exiledBy (some summId))
    let dur : EffectDuration := if untilNextTurnP1 then .untilNextTurnOf p1 else .untilEndOfTurn
    g :=
      if loseAbilInstead then
        g.createEffect (.layered (.objects #[summId]) (.abilities {} .all) dur)
          (cause := some testCause)
      else
        g.createEffect (.layered (.objects #[summId]) (.control p0) dur)
          (cause := some testCause)
    g :=
      g.createEffect
        (.permission (some p2) (.playFromExile exId { player := p2 }) dur)
        (cause := some testCause)
    return (g, exId)
  let (gSimulLost0, exSimulLostId) := mkSimulCtrlExileGame false
  let preSimulLostLog := gSimulLost0.log.size
  let gSimulLostAfter := gSimulLost0.clearEOT
  let simulLostLogs := gSimulLostAfter.log.extract preSimulLostLog gSimulLostAfter.log.size
  let (gSimulNextLost0, exSimulNextLostId) := mkSimulCtrlExileGame false (untilNextTurnP1 := true)
  let preSimulNextLostLog := gSimulNextLost0.log.size
  let gSimulNextLostAfter := gSimulNextLost0.startNextTurnAndBegin
  let simulNextLostLogs := gSimulNextLostAfter.log.extract preSimulNextLostLog gSimulNextLostAfter.log.size
  let (gSimulRegainAbil0, _) := mkSimulCtrlExileGame true (loseAbilInstead := true)
  let preSimulRegainLog := gSimulRegainAbil0.log.size
  let gSimulRegainAfter := gSimulRegainAbil0.clearEOT
  let simulRegainLogs := gSimulRegainAfter.log.extract preSimulRegainLog gSimulRegainAfter.log.size
  let gBothEot :=
    (gStackCopy0.createEffect (.layered (.objects #[copyTargetId]) (.copy copy1Def) .untilEndOfTurn)
      (cause := some testCause)).createEffect
      (.layered (.objects #[copyTargetId]) (.copy copy2Def) .untilEndOfTurn)
      (cause := some testCause)
  let preBothEotLog := gBothEot.log.size
  let gBothEotCleared := gBothEot.clearEOT
  let bothEotLogs := gBothEotCleared.log.extract preBothEotLog gBothEotCleared.log.size
  mustHold "2a.expiryCopyAndCoDeparting" (mustHold "2a_simultaneousCtrlAndPlayFromExileLogs"
      ((gSimulLostAfter.findObject? exSimulLostId).isSome &&
       (simulLostLogs.filter (· == s!"{exBoltDef.name} can no longer be played from exile")).size == 1) &&
  mustHold "2.replay" (replayOk #[gSimulLostAfter]) &&
  mustHold "2a.expiryCopyAndCoDeparting" ((gSimulNextLostAfter.findObject? exSimulNextLostId).isSome) &&
  mustHold "2a.expiryCopyAndCoDeparting" ((simulNextLostLogs.filter (· == s!"{exBoltDef.name} can no longer be played from exile")).size == 1) &&
  mustHold "2.replay" (replayOk #[gSimulNextLostAfter]) &&
  mustHold "2a.expiryCopyAndCoDeparting" (!simulRegainLogs.any (· == s!"{exBoltDef.name} can no longer be played from exile"))) &&
  mustHold "2.replay" (replayOk #[gSimulRegainAfter]) &&
  mustHold "2a.expiryCopyAndCoDeparting" (mustHold "2a_stackedCopyRestoreSingleLog"
      ((bothEotLogs.filter (· == s!"{bear.name} is no longer a copy of {copy2Def.name}")).size == 1) &&
  mustHold "2a.expiryCopyAndCoDeparting" (!bothEotLogs.any (·.contains copy1Def.name)) &&
  mustHold "2.replay" (replayOk #[gBothEotCleared]))

#guard
  let gBothStepEnd :=
    (gStackCopy0.createEffect (.layered (.objects #[copyTargetId]) (.copy copy1Def) (.untilEndOfStepOrPhase (.step .upkeep)))
      (cause := some testCause)).createEffect
      (.layered (.objects #[copyTargetId]) (.copy copy2Def) (.untilEndOfStepOrPhase (.step .upkeep)))
      (cause := some testCause)
  let preBothStepLog := gBothStepEnd.log.size
  let gBothStepCleared := gBothStepEnd.expireAtStepEnd .upkeep
  let bothStepLogs := gBothStepCleared.log.extract preBothStepLog gBothStepCleared.log.size
  let gBaseIndefTopEot :=
    (gStackCopy0.createEffect (.layered (.objects #[copyTargetId]) (.copy copy1Def) .indefinite)
      (cause := some testCause)).createEffect
      (.layered (.objects #[copyTargetId]) (.copy copy2Def) .untilEndOfTurn)
      (cause := some testCause)
  let preTopOnlyLog := gBaseIndefTopEot.log.size
  let gTopOnlyCleared := gBaseIndefTopEot.clearEOT
  let topOnlyLogs := gTopOnlyCleared.log.extract preTopOnlyLog gTopOnlyCleared.log.size
  let gOlderEotSurvivingTop :=
    (gStackCopy0.createEffect (.layered (.objects #[copyTargetId]) (.copy copy1Def) .untilEndOfTurn)
      (cause := some testCause)).createEffect
      (.layered (.objects #[copyTargetId]) (.copy copy2Def) .indefinite)
      (cause := some testCause)
  let preSurvivingTopLog := gOlderEotSurvivingTop.log.size
  let gSurvivingTopCleared := gOlderEotSurvivingTop.clearEOT
  let survivingTopLogs := gSurvivingTopCleared.log.extract preSurvivingTopLog gSurvivingTopCleared.log.size
  let gRestoreWhere0 :=
    (gStackCopy0.createEffect (.layered (.objects #[copyTargetId]) (.copy copy1Def) (.untilNextTurnOf p1))
      (cause := some testCause)).createEffect
      (.layered (.objects #[copyTargetId]) (.copy copy2Def) (.untilNextTurnOf p1))
      (cause := some testCause)
  let preRwLog := gRestoreWhere0.log.size
  let gRestoreWhereDone := gRestoreWhere0.restoreCopiesUntilNextTurn p1
  let rwLogs := gRestoreWhereDone.log.extract preRwLog gRestoreWhereDone.log.size
  let gBtCopy0 := insertObject gStackCopy0 embBTDef p1 .command (some p1)
  let embBTId := (gBtCopy0.objects.filter (·.zone == .command)).back!.id
  let gBtCopy1 :=
    (((gBtCopy0.createEffect (.gameRule (.commandEmblem embBTId) (.untilNextTurnOf p0))
        (cause := some testCause)).createEffect
      (.layered (.objects #[copyTargetId]) (.copy copy1Def) (.whileInZone embBTId .command))
      (cause := some testCause)).createEffect
      (.layered (.objects #[copyTargetId]) (.copy copy2Def) (.untilNextTurnOf p0))
      (cause := some testCause))
  let preBtCopyLog := gBtCopy1.log.size
  let gBtCopyDone := gBtCopy1.beginTurn
  let btCopyLogs := gBtCopyDone.log.extract preBtCopyLog gBtCopyDone.log.size
  mustHold "2a.expiryCopyAndCoDeparting" ((bothStepLogs.filter (· == s!"{bear.name} is no longer a copy of {copy2Def.name}")).size == 1) &&
  mustHold "2a.expiryCopyAndCoDeparting" (!bothStepLogs.any (·.contains copy1Def.name)) &&
  mustHold "2.replay" (replayOk #[gBothStepCleared]) &&
  mustHold "2a.expiryCopyAndCoDeparting" ((topOnlyLogs.filter (· == s!"{copy1Def.name} is no longer a copy of {copy2Def.name}")).size == 1) &&
  mustHold "2.replay" (replayOk #[gTopOnlyCleared]) &&
  mustHold "2a.expiryCopyAndCoDeparting" (!survivingTopLogs.any (·.contains "is no longer a copy of")) &&
  mustHold "2.replay" (replayOk #[gSurvivingTopCleared]) &&
  mustHold "2a.expiryCopyAndCoDeparting" ((rwLogs.filter (· == s!"{bear.name} is no longer a copy of {copy2Def.name}")).size == 1) &&
  mustHold "2a.expiryCopyAndCoDeparting" (!rwLogs.any (·.contains copy1Def.name)) &&
  mustHold "2.replay" (replayOk #[gRestoreWhereDone]) &&
  mustHold "2a.expiryCopyAndCoDeparting" ((btCopyLogs.filter (· == s!"{bear.name} is no longer a copy of {copy2Def.name}")).size == 1) &&
  mustHold "2a.expiryCopyAndCoDeparting" (!btCopyLogs.any (·.contains copy1Def.name)) &&
  mustHold "2.replay" (replayOk #[gBtCopyDone])

#guard
  let coDepsForP2 := gCmdBf4.coDepartingIds #[] (departingPlayer? := some p2)
  let ceaseEmbId := (gPhSkip0.objects.filter (·.zone == .command)).back!.id
  let gLiveMoveSetup :=
    mustApply
      ((gPhSkip0.createEffect
          (.layered (.objects #[phDepId]) (.control p2) (.whileSourceOnBattlefield moveAnchorId))
          (cause := some testCause)).createEffect
        (.layered (.objects #[phDepId]) (.copy copy1Def) (.whileSourceOnBattlefield moveAnchorId))
        (cause := some testCause))
      p3 .concede
  let preLiveMoveLog := gLiveMoveSetup.log.size
  let (gLiveAfterMove, _) := gLiveMoveSetup.move moveAnchorId .exile none (cause := some testCause)
  let liveMoveLogs := gLiveAfterMove.log.extract preLiveMoveLog gLiveAfterMove.log.size
  let gLiveCeaseSetup :=
    mustApply
      (((gPhSkip0.createEffect (.gameRule (.commandEmblem ceaseEmbId) .indefinite)
          (cause := some testCause)).createEffect
          (.layered (.objects #[phDepId]) (.control p2) (.whileInZone ceaseEmbId .command))
          (cause := some testCause)).createEffect
        (.layered (.objects #[phDepId]) (.copy copy1Def) (.whileInZone ceaseEmbId .command))
        (cause := some testCause))
      p3 .concede
  let preLiveCeaseLog := gLiveCeaseSetup.log.size
  let gLiveAfterCease := gLiveCeaseSetup.ceaseToExist ceaseEmbId (cause := some testCause)
  let liveCeaseLogs := gLiveAfterCease.log.extract preLiveCeaseLog gLiveAfterCease.log.size
  let gPhMoveSetup := gLiveMoveSetup.phaseOut (gLiveMoveSetup.object! phDepId) (cause := some testCause)
  let prePhMoveLog := gPhMoveSetup.log.size
  let (gPhAfterMove, _) := gPhMoveSetup.move moveAnchorId .exile none (cause := some testCause)
  let phMoveLogs := gPhAfterMove.log.extract prePhMoveLog gPhAfterMove.log.size
  mustHold "2a.expiryCopyAndCoDeparting" (mustHold "2a_commanderCoDepartingIdsAndLogSuppression"
      (coDepsForP2.contains cmdBfId &&
       coDepsForP2.contains depHostId &&
       coDepsForP2.contains tokEq.id &&
       (gLiveMoveSetup.coDepartingIds #[moveAnchorId]).contains phDepId &&
       (gLiveCeaseSetup.coDepartingIds #[ceaseEmbId]).contains phDepId &&
       (gLiveAfterMove.followMovedToZone? phDepId (· == .exile)).isSome &&
       (gLiveAfterCease.followMovedToZone? phDepId (· == .exile)).isSome &&
       !liveMoveLogs.any (·.contains "is no longer a copy of") &&
       !liveCeaseLogs.any (·.contains "is no longer a copy of") &&
       !liveCeaseLogs.any (·.contains "returns to") &&
       !(gPhMoveSetup.coDepartingIds #[moveAnchorId]).contains phDepId &&
       (gPhAfterMove.object! phDepId).status.phasedOut &&
       phMoveLogs.any (· == s!"{bear.name} is no longer a copy of {copy1Def.name}"))) &&
  mustHold "2.replay" (replayOk #[gLiveAfterMove]) &&
  mustHold "2.replay" (replayOk #[gLiveAfterCease]) &&
  mustHold "2.replay" (replayOk #[gPhAfterMove])

#guard
  let preP2LeaveLog := gCmdBf4.log.size
  let gCmdAfterP2Leave := mustApply gCmdBf4 p2 .concede
  let p2LeaveLogs := gCmdAfterP2Leave.log.extract preP2LeaveLog gCmdAfterP2Leave.log.size
  -- Battlefield seed in `cmdInitSeeds` with `includePhasedOut := true` (`playerLeavesGameCore` ->
  -- `endControlEffectsSimultaneously`): `p2` owns `moveAnchorId`, which grants living `p1` control +
  -- `copy1Def` on phased-out `phDepId` (`fallback = departed p3 != p2`):
  let gPhLeaveSetup :=
    let gC :=
      mustApply
        ((gPhSkip0.createEffect
            (.layered (.objects #[phDepId]) (.control p1) (.whileSourceOnBattlefield moveAnchorId))
            (cause := some testCause)).createEffect
          (.layered (.objects #[phDepId]) (.copy copy1Def) (.whileSourceOnBattlefield moveAnchorId))
          (cause := some testCause))
        p3 .concede
    gC.phaseOut (gC.object! phDepId) (cause := some testCause)
  let prePhLeaveLog := gPhLeaveSetup.log.size
  let gPhAfterP2Leave := mustApply gPhLeaveSetup p2 .concede
  let phLeaveLogs := gPhAfterP2Leave.log.extract prePhLeaveLog gPhAfterP2Leave.log.size
  mustHold "2a.expiryCopyAndCoDeparting" ((gPhLeaveSetup.coDepartingIds #[moveAnchorId] (departingPlayer? := some p2) (includePhasedOut := true)).contains phDepId) &&
  mustHold "2a.expiryCopyAndCoDeparting" ((gPhAfterP2Leave.followMovedToZone? phDepId (· == .exile)).isSome) &&
  mustHold "2a.expiryCopyAndCoDeparting" (!phLeaveLogs.any (·.contains "is no longer a copy of")) &&
  mustHold "2.replay" (replayOk #[gPhAfterP2Leave]) &&
  mustHold "2a.expiryCopyAndCoDeparting" ((gCmdAfterP2Leave.followMovedToZone? depHostId (· == .exile)).isSome) &&
  mustHold "2a.expiryCopyAndCoDeparting" ((gCmdAfterP2Leave.findObject? tokEq.id).isNone) &&
  mustHold "2a.expiryCopyAndCoDeparting" (!p2LeaveLogs.any (·.contains "becomes unattached")) &&
  mustHold "2a.expiryCopyAndCoDeparting" (!p2LeaveLogs.any (·.contains "Control of")) &&
  mustHold "2.replay" (replayOk #[gCmdBf4]) &&
  mustHold "2.replay" (replayOk #[gCmdAfterP2Leave])

#guard
  -- 2b. 2HG `isSharedTurnFirstSeat` + `includeTeammates := true` `Phasing.phaseInControlled` parity
  --     in `Turns.stepTurnMachine` `.beginStepBody .untap` and `.beginTurnAfterStartExpiry`:
  let cfg2hg : StartConfig := {
    seats := #[
      { name := "A0", deck := testRedDeck, teammate := some ⟨1⟩ },
      { name := "A1", deck := testGreenDeck, teammate := some ⟨0⟩ },
      { name := "B0", deck := testRedDeck, teammate := some ⟨3⟩ },
      { name := "B1", deck := testGreenDeck, teammate := some ⟨2⟩ }
    ]
    format := .constructed
    seed := 512
    startingPlayer := some 0
  }
  let g2hg0 : Game :=
    match Start.start cfg2hg with
    | .ok g => (keepOpeningHands g 20).advanceStep
    | .error e => panic! e
  let g2hg1 := addPermanent (addPermanent g2hg0 bear ⟨2⟩ ⟨2⟩) hero ⟨3⟩ ⟨3⟩
  let b0PermId := (g2hg1.permanentsOf ⟨2⟩)[0]!.id
  let b1PermId := (g2hg1.permanentsOf ⟨3⟩)[0]!.id
  let g2hgPhased :=
    (g2hg1.phaseOut (g2hg1.object! b0PermId) (cause := some testCause)).phaseOut
      (g2hg1.object! b1PermId) (cause := some testCause)
  -- Advance across Team A (`⟨0⟩ -> ⟨1⟩ -> ⟨2⟩`): when Team B's shared turn begins on `⟨2⟩`,
  -- BOTH `b0PermId` (`⟨2⟩`) and `b1PermId` (`⟨3⟩`) phase in together!
  let gTeamBBegan := (g2hgPhased.startNextTurnAndBegin).startNextTurnAndBegin
  -- Now phase out `b0PermId` during `⟨2⟩`'s half of Team B's shared turn, and advance to `⟨3⟩`:
  -- `⟨3⟩` is NOT `isSharedTurnFirstSeat`, so `b0PermId` must STAY phased out on `⟨3⟩`'s half!
  let gTeamBHalfPhased := gTeamBBegan.phaseOut (gTeamBBegan.object! b0PermId) (cause := some testCause)
  let gTeamBSecondSeat := gTeamBHalfPhased.startNextTurnAndBegin
  let item2bOk :=
    mustHold "2b_2hgSharedTurnPhaseInControlledParity"
      (gTeamBBegan.activePlayer == ⟨2⟩ &&
       !(gTeamBBegan.object! b0PermId).status.phasedOut &&
       !(gTeamBBegan.object! b1PermId).status.phasedOut &&
       gTeamBSecondSeat.activePlayer == ⟨3⟩ &&
       (gTeamBSecondSeat.object! b0PermId).status.phasedOut)
  mustHold "2b.twoHeadedGiantPhasing" item2bOk &&
  mustHold "2.replay" (replayOk #[gTeamBBegan]) &&
  mustHold "2.replay" (replayOk #[gTeamBSecondSeat])

end Part17G2

end Phase51Item2EventAlignment

section Phase51Item3EventAlignment

namespace Part17G3

private def p0 : PlayerId := ⟨0⟩

private def p2 : PlayerId := ⟨2⟩

private def g3 := miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })

#guard
  let p1 : PlayerId := ⟨1⟩
  -- 3a(i). `GameObject.isLkiSnapshot` isolation in `damageSourceObjectFromLki` & `makeEventObjFromSnapshot`:
  --        No counter double-counting (`+1/+1` counters) and no post-departure anthem/ability-strip leakage!
  let anthemDef : CardDef := {
    name := "P51i3 WarBanner"
    types := #[.artifact]
    staticAbilities := #[.creaturesYouControlGet 1 1]
  }
  let gLki0 := addPermanent (addPermanent g3 anthemDef p0 p0) bear p0 p0
  let lkiBearId := (gLki0.permanentsOf p0).find? (·.name == bear.name) |>.get!.id
  let gLki1 :=
    (((gLki0.addCounters (gLki0.object! lkiBearId) .plusOnePlusOne 2 (byPlayer := some p0)
        (cause := some testCause)).createEffect
      (.layered (.objects #[lkiBearId]) (.abilities { keywords := #[Keyword.lifelink] } .none) .untilEndOfTurn)
      (cause := some testCause)).createEffect
      (.layered (.objects #[lkiBearId]) (.types .add #[] #[.goblin] #[]) .untilEndOfTurn)
      (cause := some testCause))
  let liveBearObj := gLki1.object! lkiBearId
  let livePtBefore := (gLki1.power liveBearObj, gLki1.toughness liveBearObj) -- 2 + 2 (+1/+1) + 1 (anthem) = (5, 5)
  let bearSnap := gLki1.snapshot liveBearObj
  let (gLkiExiled0, _) := gLki1.move lkiBearId .exile none (cause := some testCause)
  -- Add a second post-departure anthem (`+1/+1`) and expire EOT effects (`clearEOT`):
  let gLkiPost := (addPermanent gLkiExiled0 anthemDef p0 p0).clearEOT
  let lkiReconstructed := Game.damageSourceObjectFromLki bearSnap
  -- 3a(ii). `.phasedOut` in `Event.lastKnownBefore?`, `Damage`, `ResolutionEffects.abilitySourceFor`,
  --         and intra-batch `Core.matchTriggers` (`.sagaChapter`, `.nthPlanCounter`, `.damage`):
  let gPhLki := gLki1.phaseOut (gLki1.object! lkiBearId) (cause := some testCause)
  let phLastKnown? := GameEvent.lastKnownBefore? gPhLki.events lkiBearId
  let phLastPower? := gPhLki.lastKnownPowerOf? lkiBearId
  let phDmgSrc? := gPhLki.damageSourceById? lkiBearId
  let phAbSrc := gPhLki.abilitySourceFor p0 (some lkiBearId)
  -- Dealing 3 damage from phased-out `lkiBearId` uses its pre-phase-out LKI (`lifelink == true`), gaining 3 life!
  let gPhDealt := gPhLki.dealDamageToPlayer p1 3 (source := phDmgSrc?) (cause := some testCause)
  -- Intra-batch `.sagaChapter` & `.nthPlanCounter` when the permanent phases out later in the SAME batch:
  let sagaPermDef : CardDef :=
    fromOracle [
      "P51i3 LoreSaga",
      "{1}{G}",
      "Enchantment — Saga",
      "I — You gain 1 life.",
      "II — You gain 2 life."
    ]
  let planPermDef : CardDef := {
    name := "P51i3 MasterPlan"
    types := #[.enchantment]
    triggeredAbilities := #[TriggeredAbility.mkTrigger (.putCountersOnSelf .plan) (Effect.gainLife 2) (word := .when) (grouping := .counterThreshold .plan #[1])]
  }
  let gSagaPlan0 :=
    addPermanent (addPermanent g3 sagaPermDef p0 p0) planPermDef p0 p0
  let sagaId := (gSagaPlan0.permanentsOf p0).find? (·.name == sagaPermDef.name) |>.get!.id
  let planId := (gSagaPlan0.permanentsOf p0).find? (·.name == planPermDef.name) |>.get!.id
  -- `addPermanent` puts `sagaPermDef` directly onto `.battlefield` with 0 lore counters;
  -- put 1 `.lore` counter on `sagaId` and 1 `.plan` counter on `planId`, then phase BOTH out in the same batch!
  let gSagaPlanBatch :=
    gSagaPlan0.withBatch (some testCause) fun g =>
      let g := g.putCountersDeferredLog sagaId .lore 1 (some p0) (.playerPutsOn p0) (cause := some testCause)
      let g := g.putCountersDeferredLog planId .plan 1 (some p0) (.playerPutsOn p0) (cause := some testCause)
      let g := g.phaseOut (g.object! sagaId) (cause := some testCause)
      g.phaseOut (g.object! planId) (cause := some testCause)
  let item3aOk :=
    mustHold "3a_isLkiSnapshotNoDoubleCountOrPostDepartureLeak"
      (livePtBefore == (5, 5) &&
       lkiReconstructed.isLkiSnapshot &&
       (gLkiPost.power lkiReconstructed, gLkiPost.toughness lkiReconstructed) == (5, 5) &&
       KeywordAbility.hasLifelink (gLkiPost.currentKeywords lkiReconstructed) &&
       gLkiPost.hasSubtype lkiReconstructed .goblin &&
       gLkiPost.controllerOf lkiReconstructed == some p0) &&
    mustHold "3a_phasedOutLastKnownBeforeAndDamageLki"
      (phLastKnown?.any (fun s => s.power == some 5 && KeywordAbility.hasLifelink s.keywords) &&
       phLastPower? == some 5 &&
       phDmgSrc?.any (fun o =>
         o.isLkiSnapshot &&
         (gPhLki.power o, gPhLki.toughness o) == (5, 5) &&
         KeywordAbility.hasLifelink (gPhLki.currentKeywords o)) &&
       phAbSrc.isLkiSnapshot &&
       KeywordAbility.hasLifelink (gPhLki.currentKeywords phAbSrc) &&
       (gPhDealt.player p1).life == 17 &&
       (gPhDealt.player p0).life == 23) &&
    mustHold "3a_intraBatchSagaAndPlanPhasedOutLki"
      ((gSagaPlanBatch.object! sagaId).status.phasedOut &&
       (gSagaPlanBatch.object! planId).status.phasedOut &&
       gSagaPlanBatch.waitingTriggers.any (fun wt => wt.source.id == sagaId) &&
       gSagaPlanBatch.waitingTriggers.any (fun wt => wt.source.id == planId))
  mustHold "3a.isLkiSnapshotAndPhasedLki" item3aOk &&
  mustHold "3.replay" (replayOk #[gLki1]) &&
  mustHold "3.replay" (replayOk #[gLkiPost]) &&
  mustHold "3.replay" (replayOk #[gPhLki]) &&
  mustHold "3.replay" (replayOk #[gPhDealt]) &&
  mustHold "3.replay" (replayOk #[gSagaPlanBatch])

#guard
  -- 3b(i). `.equippedBecomesTapped` CR 702.26b suppression & intra-batch `preFallbackEqs` vs `detachedBeforeTap`:
  let tapBowDef : CardDef :=
    fromOracle [
      "P51i3 TapBow",
      "{R}",
      "Artifact — Equipment",
      "Whenever equipped creature becomes tapped, it deals 1 damage to each opponent.",
      "Equip {1}"
    ]
  let gEq0 := addPermanent (addPermanent g3 bear p0 p0) tapBowDef p0 p0
  let eqHostId := (gEq0.permanentsOf p0).find? (·.name == bear.name) |>.get!.id
  let eqBowId := (gEq0.permanentsOf p0).find? (·.name == tapBowDef.name) |>.get!.id
  let gEqAttached := gEq0.attachSourceTo (gEq0.object! eqBowId) (gEq0.object! eqHostId) (cause := some testCause)
  -- Directly phase out ONLY `eqBowId` (`eqHostId` stays phased in), then tap `eqHostId`: NO trigger!
  let gEqPhased := gEqAttached.phaseOut (gEqAttached.object! eqBowId) (cause := some testCause)
  let gHostTappedWhileEqPhased := setTapped gEqPhased eqHostId true
  -- Conversely, when `eqBowId` is phased in at tap time and exiled AFTER the tap in the SAME batch, it DOES trigger!
  let gHostTappedThenEqExiled :=
    gEqAttached.withBatch (some testCause) fun g =>
      let g := setTapped g eqHostId true
      (g.move eqBowId .exile none (cause := some testCause)).1
  -- And if `eqBowId` is exiled BEFORE `eqHostId` is tapped in the SAME batch (`detachedBeforeTap`), it does NOT trigger!
  let gEqExiledThenHostTapped :=
    gEqAttached.withBatch (some testCause) fun g =>
      let g := (g.move eqBowId .exile none (cause := some testCause)).1
      setTapped g eqHostId true
  -- 3b(ii). CR 702.26b `!phasedOut` + `fromZone != .battlefield` across `Event` predicates,
  --         `Core.eventSuppressedByKarn`, and `Movement` `.wouldDie` replacement suppression:
  let karnDef : CardDef := {
    name := "P51i3 KarnGuard"
    types := #[.planeswalker]
    loyalty := some 5
    staticAbilities := #[.enteringArtifactsCreaturesDontTrigger]
  }
  let gKarn := addPermanent g3 karnDef p0 p0
  let dummyId : ObjectId := ⟨777777⟩
  let phasedGobArtSnap : EventObject := {
    id := some dummyId
    name := "P51i3 PhasedGobCog"
    owner := p0
    controller := some p0
    zone := .battlefield
    phasedOut := true
    attacking := true
    types := #[.artifact, .creature]
    subtypes := #[.goblin]
    power := some 2
    toughness := some 2
  }
  let liveGobArtSnap : EventObject := { phasedGobArtSnap with phasedOut := false }
  let phasedDeathEv := GameEvent.moved 1 phasedGobArtSnap .battlefield (.graveyard p0) (cause := testCause)
  let phasedEtbEv := GameEvent.moved 1 phasedGobArtSnap .stack .battlefield (cause := testCause)
  let sameZoneMoveEv := GameEvent.moved 1 liveGobArtSnap .battlefield .battlefield (cause := testCause)
  let realEtbEv := GameEvent.moved 1 liveGobArtSnap .stack .battlefield (cause := testCause)
  let phasedCreatedEv := GameEvent.created 1 p0 { phasedGobArtSnap with token := true } (cause := testCause)
  let phasedCtrEv := GameEvent.counters 1 (some p0) phasedGobArtSnap .plusOnePlusOne 1 (cause := testCause)
  let phasedTapEv := GameEvent.tapped 1 phasedGobArtSnap (cause := testCause)
  let gWithPhasedDeath := (quiet g3).record phasedDeathEv
  -- Moving a phased-out creature with `.exileIfDiesUntilEot` to graveyard does NOT apply `.wouldDie` exile replacement:
  let gDie0 := addPermanent g3 bear p0 p0
  let dieBearId := (gDie0.permanentsOf p0)[0]!.id
  let gDiePhased :=
    (gDie0.createEffect (.exileIfDiesUntilEot dieBearId) (cause := some testCause)).phaseOut
      (gDie0.object! dieBearId) (cause := some testCause)
  let (gDieMoved, dieNewId) := gDiePhased.move dieBearId (.graveyard p0) none (cause := some testCause)
  let item3bOk :=
    mustHold "3b_equippedBecomesTappedPhasedAndIntraBatch"
      (gHostTappedWhileEqPhased.waitingTriggers.isEmpty &&
       gHostTappedThenEqExiled.waitingTriggers.size == 1 &&
       gEqExiledThenHostTapped.waitingTriggers.isEmpty) &&
    mustHold "3b_eventPredicatesAndKarnAndWouldDie"
      (!phasedDeathEv.isCreatureToGraveyard &&
       GameEvent.creatureDeaths #[phasedDeathEv] 1 == 0 &&
       gWithPhasedDeath.loggedCreatureDeaths == 0 &&
       !phasedDeathEv.isPermanentToGraveyard &&
       (GameEvent.creaturesToGraveyard #[phasedDeathEv] 1).isEmpty &&
       (GameEvent.lastDiedAttacker #[phasedDeathEv]).isNone &&
       !phasedEtbEv.enteredBattlefield &&
       !sameZoneMoveEv.enteredBattlefield &&
       !GameEvent.artifactEntered #[phasedEtbEv, phasedCreatedEv, sameZoneMoveEv] 1 p0 &&
       !GameEvent.subtypeEntered #[phasedEtbEv, phasedCreatedEv, sameZoneMoveEv] 1 p0 .goblin &&
       !GameEvent.objectEntered #[phasedEtbEv, sameZoneMoveEv] 1 dummyId &&
       !phasedCreatedEv.watches .wouldCreateToken &&
       !phasedCtrEv.watches .wouldPutCounter &&
       (GameEvent.lastBecameTapped #[phasedTapEv]).isNone &&
       !gKarn.eventSuppressedByKarn phasedEtbEv &&
       !gKarn.eventSuppressedByKarn phasedCreatedEv &&
       !gKarn.eventSuppressedByKarn sameZoneMoveEv &&
       gKarn.eventSuppressedByKarn realEtbEv &&
       (gDieMoved.object! dieNewId).zone == Zone.graveyard p0)
  mustHold "3b.phasedSuppressionPredicatesAndKarn" item3bOk &&
  mustHold "3.replay" (replayOk #[gHostTappedWhileEqPhased]) &&
  mustHold "3.replay" (replayOk #[gHostTappedThenEqExiled]) &&
  mustHold "3.replay" (replayOk #[gEqExiledThenHostTapped]) &&
  mustHold "3.replay" (replayOk #[gKarn]) &&
  mustHold "3.replay" (replayOk #[gDieMoved])

end Part17G3

end Phase51Item3EventAlignment

section Phase51Item4EventAlignment

private def isCastDirect51 (a : Action) (id : ObjectId) : Bool :=
  match a with
  | .cast cid => cid == id
  | _ => false

private def isDeclineDirect51 (a : Action) : Bool :=
  match a with
  | .decline => true
  | _ => false

private def isOptCast51 (a? : Option Action) (id : ObjectId) : Bool :=
  match a? with
  | some (.cast cid) => cid == id
  | _ => false

private def isOptDecline51 (a? : Option Action) : Bool :=
  match a? with
  | some .decline => true
  | _ => false

private def isOptAnnounceKickerTrue51 (a? : Option Action) : Bool :=
  match a? with
  | some (.announceAlternativeCast true) => true
  | _ => false

namespace Part17G4

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def gBase := emptyHand (miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })) p0

private def lookedSorcDef : CardDef := {
  name := "P51i4 LookedSorc"
  manaCost := ManaCost.ofGeneric 2
  types := #[.sorcery]
  spellAbility := some { effect := Effect.gainLife 2 }
}

#guard
  -- 4a(i). Layer-6 `flash` in `Decisions.castAsPartOfResolution` (`ignoreTiming := false`):
  let gResFlash0 := (insertObject gBase bear p1 .exile).change (.priority p1)
  let resExBearId := (gResFlash0.objects.filter (·.zone == .exile)).back!.id
  let resNoFlash : Game :=
    gResFlash0.castAsPartOfResolution p1 resExBearId (withoutManaCost := true) (ignoreTiming := false)
  let gResFlashGranted :=
    gResFlash0.createEffect
      (.layered (.objects #[resExBearId]) (.abilities { keywords := #[Keyword.flash] } .none) .untilEndOfTurn)
      (cause := some testCause)
  let resWithFlash : Game :=
    gResFlashGranted.castAsPartOfResolution p1 resExBearId (withoutManaCost := true) (ignoreTiming := false)
  -- 4a(ii). `ResolutionChoices.defaultChoiceAction` `.mayCastFromGraveyard`:
  --         (a) Zone precondition (`o.zone == .graveyard o.owner`) and type precondition (`isArtifact || isInstantOrSorcery`);
  --         (b) Impending fallback (`impending := some (4, {2})`, front `{6}`) on an artifact creature in graveyard!
  let zeroArtDef : CardDef := { name := "P51i4 ZeroRelic", manaCost := ManaCost.zero, types := #[.artifact] }
  let artOverlordDef : CardDef := {
    creature "P51i4 GearOverlord" (ManaCost.ofGeneric 6) #[.construct] 5 5 with
    types := #[.artifact, .creature]
    keywords := #[.impending 4 (CostSpec.ofGeneric 2)]
  }
  let gGy0 := insertObject gBase zeroArtDef p0 (.graveyard p0)
  let gyArtId := (gGy0.player p0).graveyard.back!
  let (gGyMovedToExile, movedExId) := gGy0.move gyArtId .exile none (cause := some testCause)
  -- Non-artifact, non-instant/sorcery card in graveyard (`bear`, cost `{0}` variant):
  let zeroBearDef : CardDef := creature "P51i4 ZeroBear" ManaCost.zero #[.bear] 2 2
  let gGyNonArt := insertObject gBase zeroBearDef p0 (.graveyard p0)
  let gyNonArtId := (gGyNonArt.player p0).graveyard.back!
  let gGyImp0 := insertObject gBase artOverlordDef p0 (.graveyard p0)
  let gyImpId := (gGyImp0.player p0).graveyard.back!
  let gGyImp1 := gGyImp0.addMana p0 .colorless 1
  let gGyImp2 := gGyImp0.addMana p0 .colorless 2
  let gyCastChoice51 (id : ObjectId) : ResolutionChoice :=
    .castDuringResolution {
      eligible := #[id]
      withoutPaying := false
      exileInstantSorceryInstead := true
      defaultTryCast := false
      agentTryCast := true
      filter := .fromGraveyardArtifactInstantOrSorcery
      prompt := "may cast an artifact, instant, or sorcery card from your graveyard, or decline"
    }
  mustHold "4a.flashFraGraveyardAndAgent" (mustHold "4a_castAsPartOfResolutionLayer6Flash"
      (resNoFlash.stack.isEmpty &&
       resWithFlash.stack.size == 1)) &&
  mustHold "4.replay" (replayOk #[resNoFlash]) &&
  mustHold "4.replay" (replayOk #[resWithFlash]) &&
  mustHold "4.replay" (replayOk #[gResFlashGranted]) &&
  mustHold "4a.flashFraGraveyardAndAgent" (mustHold "4a_mayCastFromGraveyardZoneTypeAndImpending"
      (isCastDirect51 (gGy0.defaultChoiceAction p0 (gyCastChoice51 gyArtId) (forAgent := true)) gyArtId &&
       isDeclineDirect51 (gGyMovedToExile.defaultChoiceAction p0 (gyCastChoice51 movedExId) (forAgent := true)) &&
       isDeclineDirect51 (gGyNonArt.defaultChoiceAction p0 (gyCastChoice51 gyNonArtId) (forAgent := true)) &&
       isDeclineDirect51 (gGyImp1.defaultChoiceAction p0 (gyCastChoice51 gyImpId) (forAgent := true)) &&
       isCastDirect51 (gGyImp2.defaultChoiceAction p0 (gyCastChoice51 gyImpId) (forAgent := true)) gyImpId)) &&
  mustHold "4.replay" (replayOk #[gGyMovedToExile]) &&
  mustHold "4.replay" (replayOk #[gGyNonArt]) &&
  mustHold "4.replay" (replayOk #[gGyImp2])

#guard
  -- 4a(iii). `Agent.choose`:
  --          (a) `.chooseKicker` Morph/Impending fallback when `prop.alternativeCost == true`
  --              (e.g. unpayable `payLifeEqualManaValue := true` alongside a clean `.playFromExile` permission):
  let morph5Def : CardDef := {
    creature "P51i4 ExMorph" (ManaCost.ofGeneric 5) #[.beast] 4 4 with
    keywords := #[.morph (CostSpec.ofGeneric 2)]
  }
  let gAltMorph0 := ((insertObject gBase morph5Def p0 .exile).loseLife p0 14 (cause := some testCause)).addMana p0 .colorless 3
  let altMorphExId := (gAltMorph0.objects.filter (·.zone == .exile)).back!.id
  -- `p0` starts at `6` life so `payLifeEqualManaValue := true` (`payLife == 5`) wins `playPermissionFor?` (`alternativeCost == true`),
  -- then loses `4` life (`2` life < `5`) before answering `.chooseKicker` while a clean `.playFromExile` permission allows `{3}` Morph:
  let gAltMorphPerms :=
    (gAltMorph0.createEffect
      (.permission (some p0) (.playFromExile altMorphExId { player := p0, payLifeEqualManaValue := true }) .untilEndOfTurn)
      (cause := some testCause)).createEffect
      (.permission (some p0) (.playFromExile altMorphExId { player := p0 }) .untilEndOfTurn)
      (cause := some testCause)
  let gAltMorphProposed :=
    (mustApply gAltMorphPerms p0 (.cast altMorphExId)).loseLife p0 4 (cause := some testCause)
  let agAltMorphChoice := Agent.choose gAltMorphProposed p0
  --          (b) `.mayCastFromLooked` checks spell taxes (`opponentsNoncreatureSpellsCostMore`) and mandatory additional costs:
  let taxPermDef : CardDef := {
    name := "P51i4 TaxStatue"
    types := #[.artifact]
    staticAbilities := #[.opponentsNoncreatureSpellsCostMore]
  }
  let sacLookedSorcDef : CardDef := {
    lookedSorcDef with
    name := "P51i4 LookedSacSorc"
    spellAbility := some { additionalCosts := #[AdditionalCostSpec.mandatory CostSpec.sacrificeCreature] }
  }
  let gLooked0 := addPermanent (insertObject gBase lookedSorcDef p0 (.library p0)) taxPermDef p1 p1
  let lookedCardId := (gLooked0.player p0).library.back!
  let gLookedUnpaid := gLooked0.change (.pending (.resolutionChoice p0 (.castDuringResolution (.looked p0 #[lookedCardId] (some 3)))))
  let gLookedPaid := (gLooked0.addMana p0 .colorless 1).change (.pending (.resolutionChoice p0 (.castDuringResolution (.looked p0 #[lookedCardId] (some 3)))))
  let gLookedSac0 := insertObject gBase sacLookedSorcDef p0 (.library p0)
  let lookedSacId := (gLookedSac0.player p0).library.back!
  let gLookedNoCreature := gLookedSac0.change (.pending (.resolutionChoice p0 (.castDuringResolution (.looked p0 #[lookedSacId] (some 3)))))
  let gLookedWithCreature := (addPermanent gLookedSac0 bear p0 p0).change (.pending (.resolutionChoice p0 (.castDuringResolution (.looked p0 #[lookedSacId] (some 3)))))
  mustHold "4a.flashFraGraveyardAndAgent" (mustHold "4a_agentChooseKickerAltCostAndMayCastFromLooked"
      (gAltMorphProposed.proposedSpell.any (·.alternativeCost) &&
       isOptAnnounceKickerTrue51 agAltMorphChoice &&
       isOptDecline51 (Agent.choose gLookedUnpaid p0) &&
       isOptCast51 (Agent.choose gLookedPaid p0) lookedCardId &&
       isOptDecline51 (Agent.choose gLookedNoCreature p0) &&
       isOptCast51 (Agent.choose gLookedWithCreature p0) lookedSacId)) &&
  mustHold "4.replay" (replayOk #[gAltMorphProposed]) &&
  mustHold "4.replay" (replayOk #[gLookedUnpaid]) &&
  mustHold "4.replay" (replayOk #[gLookedPaid]) &&
  mustHold "4.replay" (replayOk #[gLookedNoCreature]) &&
  mustHold "4.replay" (replayOk #[gLookedWithCreature])

#guard
  -- 4b. `Casting.tapPreservesPostManaCosts`: `teamworkCreatures`, `needsBehold`,
  --     `sneakAttacker`-excluded `sacrificeCreatureOrArtifactChoices`, tap-less `costPicksPayable`, and `zemoBoast`:
  let gTw0 := addPermanent (insertObject gBase lookedSorcDef p0 (.hand p0)) bear p0 p0
  let twBearId := (gTw0.permanentsOf p0)[0]!.id
  let gTwProp0 := mustApply gTw0 p0 (.cast (gTw0.player p0).hand.back!)
  let propTw := { gTwProp0.proposedSpell.get! with teamworkPaid := true, teamworkCreatures := #[twBearId] }
  let gTwTapped := setTapped gTwProp0 twBearId true
  let propBehold := { gTwProp0.proposedSpell.get! with needsBehold := some .dragon }
  let dragonDef : CardDef := creature "P51i4 Whelp" ManaCost.empty #[.dragon] 2 2
  let gWithDragon := addPermanent gTwProp0 dragonDef p0 p0
  let sacCreatureSpellDef : CardDef := {
    name := "P51i4 SneakSac"
    manaCost := ManaCost.ofGeneric 1
    types := #[.sorcery]
    spellAbility := some { effect := Effect.gainLife 2, additionalCosts := #[AdditionalCostSpec.mandatory CostSpec.sacrificeCreature] }
  }
  let gSnk0 := addPermanent (insertObject gBase sacCreatureSpellDef p0 (.hand p0)) bear p0 p0
  let snkAtkId := (gSnk0.permanentsOf p0)[0]!.id
  let gSnkProp0 := mustApply gSnk0 p0 (.cast (gSnk0.player p0).hand.back!)
  let propSneakSac := {
    gSnkProp0.proposedSpell.get! with
    needsSacrificeOther := true
    sneakAttacker := some snkAtkId
  }
  let gSnkExtra := addPermanent gSnkProp0 hero p0 p0
  let taplessSacRelicDef : CardDef := {
    name := "P51i4 SacAltar"
    types := #[.artifact]
    activatedAbilities := #[{
      cost := CostSpec.ofItems #[.mana (ManaCost.ofGeneric 1), .sacrifice (.exact 1) (.filter (.all #[.otherThan .this, .any #[.hasType .creature, .hasType .artifact]]))]
      effect := Effect.gainLife 1
    }]
  }
  let gAltar0 := addPermanent gBase taplessSacRelicDef p0 p0
  let altarId := (gAltar0.permanentsOf p0)[0]!.id
  let propAltar : ProposedSpell := {
    caster := p0
    cost := ManaCost.ofGeneric 1
    spellId := ⟨999991⟩
    original := gAltar0.object! altarId
    originalSnapshot := gAltar0.snapshot (gAltar0.object! altarId)
    kind := .activatedAbility
    sourceId := some altarId
    activation := some taplessSacRelicDef.activatedAbilities[0]!
    needsSacrificeOther := true
  }
  let gAltarWithBear := addPermanent gAltar0 bear p0 p0
  let item4bOk :=
    mustHold "4b_tapPreservesPostManaCostsAllPreconditions"
      (gTwProp0.tapPreservesPostManaCosts p0 propTw #[] &&
       !gTwProp0.tapPreservesPostManaCosts p0 propTw #[twBearId] &&
       !gTwTapped.tapPreservesPostManaCosts p0 propTw #[] &&
       !gTwProp0.tapPreservesPostManaCosts p0 propBehold #[] &&
       gWithDragon.tapPreservesPostManaCosts p0 propBehold #[] &&
       !gSnkProp0.tapPreservesPostManaCosts p0 propSneakSac #[] &&
       gSnkExtra.tapPreservesPostManaCosts p0 propSneakSac #[] &&
       !gAltar0.tapPreservesPostManaCosts p0 propAltar #[] &&
       gAltarWithBear.tapPreservesPostManaCosts p0 propAltar #[])
  mustHold "4b.tapPreservesPostManaCosts" item4bOk &&
  mustHold "4.replay" (replayOk #[gTwProp0]) &&
  mustHold "4.replay" (replayOk #[gTwTapped]) &&
  mustHold "4.replay" (replayOk #[gWithDragon]) &&
  mustHold "4.replay" (replayOk #[gSnkProp0]) &&
  mustHold "4.replay" (replayOk #[gSnkExtra]) &&
  mustHold "4.replay" (replayOk #[gAltar0]) &&
  mustHold "4.replay" (replayOk #[gAltarWithBear])

end Part17G4

end Phase51Item4EventAlignment

end Mtg.Engine.EventTests.Shard1_2

-- Merged from Part18.lean
namespace Mtg.Engine.EventTests.Shard1_3
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Game
open Mtg.Engine.Tests

section Phase52Item1EventAlignment

namespace Part18G1

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def p3 : PlayerId := ⟨3⟩

private def g4 :=
  (miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })).change
    (.addPlayer { id := p3, name := "Jace" })

private def legBearDef : CardDef := { bear with name := "P52i1 LegBear", supertypes := #[.legendary] }

private def zeroInstDef : CardDef := {
  name := "P52i1 ZeroInst"
  manaCost := ManaCost.zero
  types := #[.instant]
  spellAbility := some { effect := Effect.gainLife 1 }
}

private def tgtDiesDef : CardDef := {
  creature "P52i1 TgtGerm" ManaCost.empty #[.germ] 0 0 with
  triggeredAbilities := #[
    TriggeredAbility.mkTrigger .thisDies
      { targets := .player, body := Instruction.gainLifeFixed 1 (.target 0) }
  ]
}

-- `.cleanupAfterClearEot` opening `.chooseLegend` pauses on `.chooseLegend` before granting cleanup priority:
private def gCleanupLeg0 := addPermanent (addPermanent g4 legBearDef p0 p0) legBearDef p0 p0

-- `.postSbaCleanup true` when a waiting trigger requires targets (`.chooseTargets`) or ordering (`.chooseTriggerToStack`):
private def gCleanupTgt0 := addPermanent g4 tgtDiesDef p1 p1

private def _sharedTuple26 := gCleanupTgt0.checkSBACountedWithLeaves
private def gCleanupTgt1 := _sharedTuple26.1

private def isLegendPromptFor (g : Game) (who : PlayerId) : Bool :=
  match g.pending with
  | .chooseLegend q nm ids => q == who && nm == legBearDef.name && ids.size == 2
  | _ => false

#guard
  -- 1a(i). `Entering.receivePriority` `.chooseReplacement` control-owner guards (`!g.hasControlOwner`):
  --        (a) Already paused on `.chooseReplacement` with an existing control owner `.driver (.turnStep (.beginStepCont .declareAttackers))`:
  --            `receivePriority p2` does NOT insert a duplicate `.driver (.receivePriority p2 .full)`!
  let gRepSettling :=
    g4.changes #[
      .pushContinuationFrame {},
      .pushTask (.driver (.turnStep (.beginStepCont .declareAttackers))),
      .pending (.chooseReplacement p0 #[]) ]
  let gRepAfterRecvSettling := gRepSettling.receivePriority p2
  --        (b) Already paused on `.chooseReplacement` with `.driver .finishResolution` (not a control owner):
  --            `receivePriority p2` inserts `.driver (.receivePriority p2 .full)` beneath it so priority returns to `p2` once idle!
  let gRepImplicit :=
    g4.changes #[
      .pushContinuationFrame {},
      .pushTask (.driver .finishResolution),
      .pending (.chooseReplacement p0 #[]) ]
  let gRepAfterRecvImplicit := gRepImplicit.receivePriority p2
  let gRepAfterRecvImplicitDone := (gRepAfterRecvImplicit.change (.pending .none)).runUntilIdleOrPrompt 0
  --        (c) Already paused on `.chooseReplacement` with atomic work `.work (.finishPostStep (.logExiledIfInExile ...))`:
  --            `receivePriority p2` inserts `.driver (.receivePriority p2 .full)` beneath the work frame!
  let nonSettlingWork : WorkStep := .finishPostStep (.logExiledIfInExile ⟨9999⟩ "msg")
  let gRepNonSettling :=
    g4.changes #[
      .pushContinuationFrame {},
      .pushTask (.work nonSettlingWork),
      .pending (.chooseReplacement p0 #[]) ]
  let gRepAfterRecvNonSettling := gRepNonSettling.receivePriority p2
  let gRepAfterRecvNonSettlingDone := (gRepAfterRecvNonSettling.change (.pending .none)).runUntilIdleOrPrompt 0
  mustHold "1a.priorityAndTurnCleanupProbes" (mustHold "1a_receivePriorityChooseReplacementGuards"
      (gRepAfterRecvSettling.tasks == gRepSettling.tasks &&
       gRepAfterRecvImplicit.tasks == #[.driver (.receivePriority p2 .full), .driver .finishResolution] &&
       gRepAfterRecvImplicit.queuedPriorityRecipient? == some p2 &&
       gRepAfterRecvImplicitDone.pending == .none &&
       gRepAfterRecvImplicitDone.priority == p2 &&
       gRepAfterRecvNonSettling.tasks == #[.driver (.receivePriority p2 .full), .work nonSettlingWork] &&
       gRepAfterRecvNonSettling.queuedPriorityRecipient? == some p2 &&
       gRepAfterRecvNonSettlingDone.pending == .none &&
       gRepAfterRecvNonSettlingDone.priority == p2)) &&
  mustHold "1.replay"
    (replayOk #[gRepAfterRecvSettling]) &&
  mustHold "1.replay"
    (replayOk #[gRepAfterRecvImplicit]) &&
  mustHold "1.replay"
    (replayOk #[gRepAfterRecvImplicitDone]) &&
  mustHold "1.replay"
    (replayOk #[gRepAfterRecvNonSettling]) &&
  mustHold "1.replay"
    (replayOk #[gRepAfterRecvNonSettlingDone])

#guard
  -- 1a(ii). Direct trampoline runs across post-`resolveTop` concede tail, cleanup SBA/trigger steps,
  --         and turn-starting `.startNextTurn` / `.continueStartNextTurn` / `.beginTurnAfterStartExpiry`:
  let zeroLegBearDef : CardDef := { legBearDef with manaCost := ManaCost.zero }
  -- Post-`resolveTop` resolving a second duplicate legend -> `.sbaFixpoint` opens `.chooseLegend` before granting priority!
  let gStackLeg0 := addPermanent (insertObject g4 zeroLegBearDef p0 (.hand p0)) legBearDef p0 p0
  let gStackLeg1 := mustApply gStackLeg0 p0 (.cast (gStackLeg0.player p0).hand.back!)
  let gStackLegAllPassed := gStackLeg1.change (.consecutivePasses 4)
  let gStackLegRun := gStackLegAllPassed.runConcedeTail { wasIdlePriority := true }
  let gCleanupLegRun := gCleanupLeg0.runTurnStep .cleanupAfterClearEot
  -- PR #700 review regressions:
  -- (1) `.postSbaCleanup true` runs `.receivePriority` at `.full` (checking SBAs even on `.postSbaCleanup true`
  --     and before stacking waiting triggers per CR 704.3):
  let gCleanupLegWithTrig :=
    let wt : WaitingTrigger := {
      controller := p1
      source := (gCleanupLeg0.permanentsOf p0)[0]!
      ability := TriggeredAbility.mkTrigger .thisDies (Effect.gainLife 1)
      pattern := .thisDies
    }
    gCleanupLeg0.change (.waitingTriggers #[wt])
  let gPostSbaLegRun := gCleanupLeg0.runTurnStep (.postSbaCleanup true)
  let gPostSbaLegTrigRun := gCleanupLegWithTrig.runTurnStep (.postSbaCleanup true)
  mustHold "1a.priorityAndTurnCleanupProbes" (mustHold "1a_postResolveTopLegend"
      (gStackLegRun.stack.isEmpty &&
       isLegendPromptFor gStackLegRun p0 &&
       gStackLegRun.queuedPriorityRecipient? == some p0)) &&
  mustHold "1.replay"
    (replayOk #[gStackLegRun]) &&
  mustHold "1a.priorityAndTurnCleanupProbes" (mustHold "1a_cleanupClearEotLegend"
      (!gCleanupLegRun.cleanupGivesPriority &&
       isLegendPromptFor gCleanupLegRun p0)) &&
  mustHold "1.replay"
    (replayOk #[gCleanupLegRun]) &&
  mustHold "1a.priorityAndTurnCleanupProbes" (mustHold "1a_postSbaCleanupChecksSba"
      (gPostSbaLegRun.cleanupGivesPriority &&
       isLegendPromptFor gPostSbaLegRun p0 &&
       gPostSbaLegRun.queuedPriorityRecipient? == some p0 &&
       gPostSbaLegTrigRun.cleanupGivesPriority &&
       isLegendPromptFor gPostSbaLegTrigRun p0 &&
       !gPostSbaLegTrigRun.waitingTriggers.isEmpty &&
       gPostSbaLegTrigRun.queuedPriorityRecipient? == some p0)) &&
  mustHold "1.replay"
    (replayOk #[gPostSbaLegRun]) &&
  mustHold "1.replay"
    (replayOk #[gPostSbaLegTrigRun])

#guard
  let twoDiesDef : CardDef := {
    creature "P52i1 TwoDiesGerm" ManaCost.empty #[.germ] 0 0 with
    triggeredAbilities := #[
      TriggeredAbility.mkTrigger .thisDies (Effect.gainLife 1),
      TriggeredAbility.mkTrigger .thisDies (Effect.gainLife 2)
    ]
  }
  let gPostSbaTgtRun := gCleanupTgt1.runTurnStep (.postSbaCleanup true)
  let gCleanupOrder0 := addPermanent g4 twoDiesDef p1 p1
  let (gCleanupOrder1, _, _) := gCleanupOrder0.checkSBACountedWithLeaves
  let gPostSbaOrderRun := gCleanupOrder1.runTurnStep (.postSbaCleanup true)
  mustHold "1a.priorityAndTurnCleanupProbes" (mustHold "1a_postSbaCleanupTriggers"
      (gPostSbaTgtRun.pending == .chooseTargets p1 &&
       gPostSbaTgtRun.queuedPriorityRecipient? == some p0 &&
       gPostSbaOrderRun.pending == .chooseTriggerToStack p1 &&
       gPostSbaOrderRun.queuedPriorityRecipient? == some p0)) &&
  mustHold "1.replay"
    (replayOk #[gPostSbaTgtRun]) &&
  mustHold "1.replay"
    (replayOk #[gPostSbaOrderRun])

#guard
  -- Healthy next-turn transitions advance to `p1`'s upkeep and grant `p1` priority:
  let gStartNextRun := g4.runTurnStep (.startNextTurn true)
  let gEndTurnRun := g4.runTurnStep .endTurnAfterCleanupStepEnded
  let gPostSbaFalseRun := g4.runTurnStep (.postSbaCleanup false)
  mustHold "1a.priorityAndTurnCleanupProbes" (mustHold "1a_startNextTurnHealthy"
      (gStartNextRun.pending == .none &&
       gStartNextRun.activePlayer == p1 &&
       gStartNextRun.step == .upkeep &&
       gStartNextRun.priority == p1 &&
       gEndTurnRun.pending == .none &&
       gEndTurnRun.activePlayer == p1 &&
       gEndTurnRun.step == .upkeep &&
       gEndTurnRun.priority == p1 &&
       gPostSbaFalseRun.pending == .none &&
       gPostSbaFalseRun.activePlayer == p1 &&
       gPostSbaFalseRun.step == .upkeep &&
       gPostSbaFalseRun.priority == p1)) &&
  mustHold "1.replay"
    (replayOk #[gStartNextRun]) &&
  mustHold "1.replay"
    (replayOk #[gEndTurnRun]) &&
  mustHold "1.replay"
    (replayOk #[gPostSbaFalseRun])

#guard
  -- Turn-starting transitions when next player `p1` has a live `legBearDef` AND a phased-out `legBearDef`
  -- that phases in during `p1`'s untap step: `p1`'s upkeep `.sbaFixpoint` opens `.chooseLegend`!
  let gNextLeg0 := addPermanent (addPermanent g4 legBearDef p1 p1) legBearDef p1 p1
  let nextLeg2Id := (gNextLeg0.permanentsOf p1)[1]!.id
  let gNextLegPhased := gNextLeg0.phaseOut (gNextLeg0.object! nextLeg2Id) (cause := some testCause)
  let gNextLegStartRun := gNextLegPhased.runTurnStep (.startNextTurn true)
  let gNextLegContRun := gNextLegPhased.runTurnStep (.continueStartNextTurn p1 #[] true)
  -- (2) `.beginTurnAfterStartExpiry` stops without clearing an active `.chooseReplacement` or preempting a
  --     higher paused frame on `g.tasks`:
  let repCycleId : ReplacementId := { kind := .replaceDraw, player := some p0 }
  let gTurnCycle :=
    g4.changes #[
      .replacementOrder #[repCycleId],
      .pending (.chooseReplacement p0 #[repCycleId]) ]
  let gTurnCycleRun := gTurnCycle.runTurnStep .beginTurnAfterStartExpiry
  let gTurnPausedRun :=
    (gCleanupLeg0.changes #[
      .pushTask (.driver (.turnStep .beginTurnAfterStartExpiry)),
      .pushTask (.driver (.receivePriority p0 .full)) ]).runUntilIdleOrPrompt 0
  mustHold "1a.priorityAndTurnCleanupProbes" (mustHold "1a_startNextTurnUpkeepLegend"
      (gNextLegStartRun.activePlayer == p1 &&
       gNextLegStartRun.step == .upkeep &&
       isLegendPromptFor gNextLegStartRun p1 &&
       gNextLegStartRun.queuedPriorityRecipient? == some p1 &&
       gNextLegContRun.activePlayer == p1 &&
       gNextLegContRun.step == .upkeep &&
       isLegendPromptFor gNextLegContRun p1 &&
       gNextLegContRun.queuedPriorityRecipient? == some p1)) &&
  mustHold "1.replay"
    (replayOk #[gNextLegStartRun]) &&
  mustHold "1.replay"
    (replayOk #[gNextLegContRun]) &&
  mustHold "1a.priorityAndTurnCleanupProbes" (mustHold "1a_beginTurnAfterStartExpiryStopsOnPrompt"
      (gTurnCycleRun.pending == .chooseReplacement p0 #[repCycleId] &&
       gTurnCycleRun.step == gTurnCycle.step &&
       isLegendPromptFor gTurnPausedRun p0 &&
       gTurnPausedRun.step == gCleanupLeg0.step &&
       gTurnPausedRun.tasks.contains (.driver (.turnStep .beginTurnAfterStartExpiry)))) &&
  mustHold "1.replay"
    (replayOk #[gTurnCycleRun]) &&
  mustHold "1.replay"
    (replayOk #[gTurnPausedRun])

#guard
  -- 1b. Resolution-cast `.finishProposedSpellCosts` (`grantPriority == false`), pre-`.finalize` stage failures,
  --     unpaid `sneakAttacker` exclusion, and `finishResolutionChoice` prompt-vs-priority split:
  let gEx0 := insertObject g4 zeroInstDef p2 .exile
  let exCardId := (gEx0.objects.filter (·.zone == .exile)).back!.id
  let gFrcOpensExile :=
    gEx0.changes #[.pushContinuationFrame {}, .pendingMayCastFromExile (some (p2, #[exCardId], 1))]
  let gFrcOpensExileRun := gFrcOpensExile.finishResolutionChoice
  let gFrcOpensTargets :=
    (gCleanupTgt1.putTriggerBatch gCleanupTgt1.currentTriggerBatch).change (.pending .none)
  let gFrcOpensTargetsRun := gFrcOpensTargets.finishResolutionChoice
  let gFrcGrantsRun := (g4.change (.priority p1)).finishResolutionChoice
  mustHold "1b.resolutionCastAndStageProbes" (mustHold "1b_finishResolutionChoiceSplit"
      (gFrcOpensExileRun.pending == .resolutionChoice p2 (.castDuringResolution (.exileCasts #[exCardId] 1)) &&
       gFrcOpensExileRun.queuedPriorityRecipient? == some p0 &&
       gFrcOpensTargetsRun.pending == .chooseTargets p1 &&
       gFrcOpensTargetsRun.queuedPriorityRecipient? == some p0 &&
       gFrcGrantsRun.pending == .none &&
       gFrcGrantsRun.priority == p0 &&
       gFrcGrantsRun.tasks.isEmpty)) &&
  mustHold "1.replay"
    (replayOk #[gFrcOpensExileRun]) &&
  mustHold "1.replay"
    (replayOk #[gFrcOpensTargetsRun]) &&
  mustHold "1.replay"
    (replayOk #[gFrcGrantsRun])

private def resPropSetup : Game × ProposedSpell :=
  let gRes0 := insertObject (emptyHand g4 p0) zeroInstDef p0 (.hand p0)
  let resOrigId := (gRes0.player p0).hand.back!
  let resOrig := gRes0.object! resOrigId
  let gResCkpt := gRes0.pushProposalScope p0 (.spell false)
  let (gResOnStack, resSpellId) := gResCkpt.move resOrigId .stack (some p0) (verb := some .cast) (actor := some p0)
  let gResOnStack := gResOnStack.putStackEntry p0 resSpellId
  let resProp : ProposedSpell := {
    caster := p0
    spellId := resSpellId
    original := resOrig
    originalSnapshot := gRes0.snapshot resOrig
    cost := ManaCost.empty
    resolutionCast := true
  }
  (gResOnStack.change (.proposedSpell (some resProp)), resProp)

#guard
  -- Resolution-cast proposed spell on stack (`prop.resolutionCast == true`, `grantPriority == false`):
  let gResPropClean := resPropSetup.1
  let gResPropCleanRun :=
    ((gResPropClean.change (.priority p1)).pushTask (.work (.finishProposedSpellCosts .finalize false))).runUntilIdleOrPrompt 0
  let gResPropCleanOuterRun :=
    ((gResPropClean.change (.insertTask 0 (.driver (.receivePriority p2 .full)))).pushTask
      (.work (.finishProposedSpellCosts .finalize false))).runUntilIdleOrPrompt 0
  let gResPropExBase := insertObject gResPropClean zeroInstDef p2 .exile
  let resExId := (gResPropExBase.objects.filter (·.zone == .exile)).back!.id
  let gResPropWithExile :=
    gResPropExBase.changes #[
      .pushContinuationFrame {},
      .pendingMayCastFromExile (some (p2, #[resExId], 1)) ]
  let gResPropWithExileRun :=
    (gResPropWithExile.pushTask (.work (.finishProposedSpellCosts .finalize false))).runUntilIdleOrPrompt 0
  mustHold "1b_resolutionCastFinishProposedSpellCosts"
    (gResPropCleanRun.pending == .none &&
     gResPropCleanRun.proposedSpell.isNone &&
     !gResPropCleanRun.hasProposalScope &&
     gResPropCleanRun.stack.size == 1 &&
     gResPropCleanRun.priority == p0 &&
     gResPropCleanOuterRun.pending == .none &&
     gResPropCleanOuterRun.proposedSpell.isNone &&
     !gResPropCleanOuterRun.hasProposalScope &&
     gResPropCleanOuterRun.stack.size == 1 &&
     gResPropCleanOuterRun.priority == p2 &&
     gResPropWithExileRun.pending == .resolutionChoice p2 (.castDuringResolution (.exileCasts #[resExId] 1)) &&
     gResPropWithExileRun.proposedSpell.isNone &&
     !gResPropWithExileRun.hasProposalScope &&
     gResPropWithExileRun.stack.size == 1 &&
     gResPropWithExileRun.queuedPriorityRecipient? == some p0) &&
  mustHold "1.replay" (replayOk #[gResPropCleanRun, gResPropCleanOuterRun, gResPropWithExileRun])

#guard
  -- Pre-`.finalize` stage failures (`.teamwork` tapped, `.behold` missing Dragon, `.sneak` blocked/unpaid):
  let (gResPropClean, resProp) := resPropSetup
  let gTw0 := addPermanent gResPropClean bear p0 p0
  let twBearId := (gTw0.permanentsOf p0)[0]!.id
  let gTwTapped :=
    (setTapped gTw0 twBearId true).change
      (.proposedSpell (some { resProp with resolutionCast := false, teamworkPaid := true, teamworkCreatures := #[twBearId] }))
  let gTwTappedRun :=
    (gTwTapped.pushTask (.work (.finishProposedSpellCosts .teamwork true))).runUntilIdleOrPrompt 0
  let gTwTappedNoCkpt := gTwTapped.clearProposalScope
  let gBeholdMissing :=
    gResPropClean.change
      (.proposedSpell (some { resProp with resolutionCast := false, needsBehold := some .dragon }))
  let gBeholdMissingRun :=
    (gBeholdMissing.pushTask (.work (.finishProposedSpellCosts .behold true))).runUntilIdleOrPrompt 0
  let gBeholdMissingNoCkpt := gBeholdMissing.clearProposalScope
  let gSneakBlocked :=
    gTw0.change
      (.proposedSpell (some { resProp with resolutionCast := false, sneakAttacker := some twBearId }))
  let gSneakBlockedRun :=
    (gSneakBlocked.pushTask (.work (.finishProposedSpellCosts .sneak true))).runUntilIdleOrPrompt 0
  let gSneakSoleSac0 :=
    let g := addPermanent (insertObject g4 zeroInstDef p0 (.hand p0)) bear p0 p0
    let atkId := (g.permanentsOf p0)[0]!.id
    let g := g.beginStep .declareAttackers
    let g := mustApply g p0 (.declareAttackers #[atkId] none #[] #[])
    let g := g.advanceStep
    let g := mustApply g p1 (.declareBlockers #[])
    let spId := (g.player p0).hand.back!
    let orig := g.object! spId
    let g := g.pushProposalScope p0 (.spell true)
    let (g, stId) := g.move spId .stack (some p0) (verb := some .cast) (actor := some p0)
    g.change (.proposedSpell (some {
      caster := p0
      spellId := stId
      original := orig
      originalSnapshot := g.snapshot orig
      cost := ManaCost.empty
      sneakAttacker := some atkId
      needsSacrificeOther := true
    }))
  let gSneakSoleSacRun :=
    (gSneakSoleSac0.pushTask (.work (.finishProposedSpellCosts .sneak true))).runUntilIdleOrPrompt 0
  let gSneakSoleSacNoCkpt := gSneakSoleSac0.clearProposalScope
  let gSneakWithExtraSac := addPermanent gSneakSoleSac0 hero p0 p0
  let gSneakWithExtraSacRun :=
    (gSneakWithExtraSac.pushTask (.work (.finishProposedSpellCosts .sneak true))).runUntilIdleOrPrompt 0
  mustHold "1b_preFinalizeStageAndUnpaidSneakAttacker"
    (gTwTappedRun.pending == .none &&
     gTwTappedRun.proposedSpell.isNone &&
     !gTwTappedRun.hasProposalScope &&
     gTwTappedRun.stack.isEmpty &&
     gTwTappedRun.priority == p0 &&
     !(gTwTappedNoCkpt.finishProposedSpellCosts .teamwork true).isOk &&
     gBeholdMissingRun.pending == .none &&
     gBeholdMissingRun.proposedSpell.isNone &&
     !gBeholdMissingRun.hasProposalScope &&
     gBeholdMissingRun.stack.isEmpty &&
     gBeholdMissingRun.priority == p0 &&
     !(gBeholdMissingNoCkpt.finishProposedSpellCosts .behold true).isOk &&
     gSneakBlockedRun.pending == .none &&
     gSneakBlockedRun.proposedSpell.isNone &&
     !gSneakBlockedRun.hasProposalScope &&
     gSneakBlockedRun.stack.isEmpty &&
     gSneakBlockedRun.priority == p0 &&
     gSneakSoleSacRun.pending == .none &&
     gSneakSoleSacRun.proposedSpell.isNone &&
     !gSneakSoleSacRun.hasProposalScope &&
     gSneakSoleSacRun.stack.isEmpty &&
     gSneakSoleSacRun.priority == p0 &&
     !(gSneakSoleSacNoCkpt.finishProposedSpellCosts .sneak true).isOk &&
     (match gSneakWithExtraSacRun.pending with | .resolutionChoice q (.payProposalCost _ .sacrificeArtifactOrCreature) => q == p0 | _ => false) &&
     gSneakWithExtraSacRun.proposedSpell.isSome) &&
  mustHold "1.replay" (replayOk #[gTwTappedRun, gBeholdMissingRun, gSneakBlockedRun, gSneakSoleSacRun, gSneakWithExtraSacRun])

#guard
  -- (3) `finishProposedSpellCosts .sneak` -> `.finalize` after `paySneak`:
  --     an owned card returned to hand by `paySneak` opens `.discardForAdditionalCost`, whereas both an owned token
  --     (not a card under CR 108.2b / 111.8) and an opponent-owned attacker leave `p0` with no discardable card and
  --     reverse under CR 734.1:
  let tokBearDef : CardDef := { bear with name := "P52i1 TokBear", isToken := true, keywords := #[Keyword.haste] }
  let mkSneakDiscardProbe (atkDef : CardDef) (atkOwner : PlayerId) : Game :=
    let g := addPermanent (insertObject (emptyHand g4 p0) zeroInstDef p0 (.hand p0)) atkDef atkOwner p0
    let atkId := (g.permanentsOf p0)[0]!.id
    let g := g.beginStep .declareAttackers
    let g := mustApply g p0 (.declareAttackers #[atkId] none #[] #[])
    let g := g.advanceStep
    let g := mustApply g p1 (.declareBlockers #[])
    let spId := (g.player p0).hand.back!
    let orig := g.object! spId
    let g := g.pushProposalScope p0 (.spell true)
    let (g, stId) := g.move spId .stack (some p0) (verb := some .cast) (actor := some p0)
    g.change (.proposedSpell (some {
      caster := p0
      spellId := stId
      original := orig
      originalSnapshot := g.snapshot orig
      cost := ManaCost.empty
      sneakAttacker := some atkId
      needsDiscardCard := true
    }))
  let gSneakTokDisc0 := mkSneakDiscardProbe tokBearDef p0
  let gSneakTokDiscRun :=
    match gSneakTokDisc0.finishProposedSpellCosts .sneak true with
    | .ok g => g
    | .error e => panic! s!"gSneakTokDiscRun failed: {e}"
  let gSneakOppDisc0 := mkSneakDiscardProbe bear p1
  let gSneakOppDiscNoCkpt := gSneakOppDisc0.clearProposalScope
  let gSneakOppDiscRun :=
    match gSneakOppDisc0.finishProposedSpellCosts .sneak true with
    | .ok g => g
    | .error e => panic! s!"gSneakOppDiscRun failed: {e}"
  let gSneakCardDisc0 := mkSneakDiscardProbe bear p0
  let gSneakCardDiscRun :=
    match gSneakCardDisc0.finishProposedSpellCosts .sneak true with
    | .ok g => g
    | .error e => panic! s!"gSneakCardDiscRun failed: {e}"
  mustHold "1b.resolutionCastAndStageProbes" (mustHold "1b_sneakDiscardTokenVsCard"
      (gSneakTokDiscRun.pending == .none &&
       gSneakTokDiscRun.proposedSpell.isNone &&
       !gSneakTokDiscRun.hasProposalScope &&
       gSneakTokDiscRun.stack.isEmpty &&
       gSneakTokDiscRun.priority == p0 &&
       gSneakOppDiscRun.pending == .none &&
       gSneakOppDiscRun.proposedSpell.isNone &&
       !gSneakOppDiscRun.hasProposalScope &&
       gSneakOppDiscRun.stack.isEmpty &&
       gSneakOppDiscRun.priority == p0 &&
       !(gSneakOppDiscNoCkpt.finishProposedSpellCosts .sneak true).isOk &&
       (match gSneakCardDiscRun.pending with | .resolutionChoice q (.payProposalCost _ .discardCard) => q == p0 | _ => false) &&
       gSneakCardDiscRun.proposedSpell.isSome)) &&
  mustHold "1.replay"
    (replayOk #[gSneakTokDiscRun]) &&
  mustHold "1.replay"
    (replayOk #[gSneakOppDiscRun]) &&
  mustHold "1.replay"
    (replayOk #[gSneakCardDiscRun])

end Part18G1


end Phase52Item1EventAlignment

section Phase52Item2EventAlignment

namespace Part18G2

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def p3 : PlayerId := ⟨3⟩

private def g4 :=
  (miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })).change
    (.addPlayer { id := p3, name := "Jace" })

private def copy1Def : CardDef := { bear with name := "P52i2 CopyOne" }

private def relicDef : CardDef := { name := "P52i2 Relic", types := #[.artifact] }

#guard
  let embDef : CardDef := { name := "P52i2 BaseEmb", types := #[.enchantment] }
  -- 2a(i)-(ii). `Turns.beginTurn` `preTurnExp` copy-emblem & `Leaving.recordRemoveCountersMulti` pre-removal `coDepartingIds`:
  let gEmbCopy0 := insertObject g4 embDef p1 .command (some p1)
  let embCopyId := (gEmbCopy0.objects.filter (·.zone == .command)).back!.id
  let gEmbCopy1 :=
    (gEmbCopy0.createEffect (.gameRule (.commandEmblem embCopyId) (.untilNextTurnOf p0))
      (cause := some testCause)).createEffect
      (.layered (.objects #[embCopyId]) (.copy copy1Def) (.untilNextTurnOf p0))
      (cause := some testCause)
  let preEmbCopyEvs := gEmbCopy1.events.size
  let gEmbCopyAfter := gEmbCopy1.beginTurn
  let embCeasedWithCopyName :=
    (gEmbCopyAfter.events.extract preEmbCopyEvs gEmbCopyAfter.events.size).any fun ev =>
      match ev.change with
      | .rules (.zone (.ceasedToExist eo)) =>
        eo.id == some embCopyId && eo.name == copy1Def.name
      | _ => false
  let gCtr0 := addPermanent (addPermanent g4 relicDef p2 p2) bear p0 p3
  let ctrSrcId := (gCtr0.permanentsOf p2)[0]!.id
  let ctrDepId := (gCtr0.permanentsOf p3)[0]!.id
  let gCtr1 :=
    let g := gCtr0.recordPutCounters ctrSrcId .charge 1 (some p2) (cause := some testCause)
    let g := g.createEffect (.layered (.objects #[ctrDepId]) (.control p1) (.whileSourceHasCounter ctrSrcId .charge))
      (cause := some testCause)
    let g := g.createEffect (.layered (.objects #[ctrDepId]) (.copy copy1Def) (.whileSourceHasCounter ctrSrcId .charge))
      (cause := some testCause)
    let g := mustApply g p3 .concede
    g.phaseOut (g.object! ctrDepId) (cause := some testCause)
  let preCtrLog := gCtr1.log.size
  let gCtrAfter := gCtr1.recordRemoveCountersMulti ctrSrcId #[(.charge, 1)] (byPlayer := some p2) (cause := some testCause)
  let ctrLogs := gCtrAfter.log.extract preCtrLog gCtrAfter.log.size
  mustHold "2a_beginTurnPreTurnExpCopyEmblem" embCeasedWithCopyName &&
  mustHold "2a_preRemovalCounterCoDepartingPhased"
    ((gCtrAfter.followMovedToZone? ctrDepId (· == .exile)).isSome &&
     !ctrLogs.any (·.contains "is no longer a copy of")) &&
  mustHold "2.replay" (replayOk #[gEmbCopyAfter, gCtrAfter])

#guard
  let copy2Def : CardDef := { bear with name := "P52i2 CopyTwo" }
  let embDef : CardDef := { name := "P52i2 BaseEmb", types := #[.enchantment] }
  -- 2a(iii)-(iv). Multi-step `Core.restoreCopiesWhere` & `.copy`-aware `Leaving.coDepartingIds`:
  let gComb0 := insertObject (addPermanent (addPermanent g4 bear p0 p0) relicDef p2 p2) embDef p2 .command (some p2)
  let combTgtId := (gComb0.permanentsOf p0)[0]!.id
  let combSrcId := (gComb0.permanentsOf p2)[0]!.id
  let combEmbId := (gComb0.objects.filter (·.zone == .command)).back!.id
  let gComb1 :=
    (((gComb0.createEffect (.gameRule (.commandEmblem combEmbId) (.whileSourceOnBattlefield combSrcId))
        (cause := some testCause)).createEffect
      (.layered (.objects #[combTgtId]) (.copy copy1Def) (.whileInZone combEmbId .command))
      (cause := some testCause)).createEffect
      (.layered (.objects #[combTgtId]) (.copy copy2Def) (.whileSourceOnBattlefield combSrcId))
      (cause := some testCause))
  let preCombLog := gComb1.log.size
  let (gCombAfter, _) := gComb1.move combSrcId .exile none (cause := some testCause)
  let combLogs := gCombAfter.log.extract preCombLog gCombAfter.log.size
  let gTwoStep0 :=
    (gComb0.createEffect (.layered (.objects #[combTgtId]) (.copy copy1Def) (.untilNextTurnOf p1))
      (cause := some testCause)).createEffect
      (.layered (.objects #[combTgtId]) (.copy copy2Def) .untilEndOfTurn)
      (cause := some testCause)
  let preTwoStepLog := gTwoStep0.log.size
  let gTwoStep1 := gTwoStep0.restoreCopiesWhere (fun _ _ _ d => d == .untilEndOfTurn) (preState? := some gTwoStep0)
  let gTwoStep2 := gTwoStep1.restoreCopiesWhere (fun _ _ _ d => d == .untilNextTurnOf p1) (preState? := some gTwoStep0)
  let twoStepLogs := gTwoStep2.log.extract preTwoStepLog gTwoStep2.log.size
  let gCopyCtrl0 := addPermanent g4 relicDef p0 p3
  let copyCtrlId := (gCopyCtrl0.permanentsOf p3)[0]!.id
  let gCopyCtrlWithCopy :=
    gCopyCtrl0.createEffect (.layered (.objects #[copyCtrlId]) (.copy bear) .untilEndOfTurn)
      (cause := some testCause)
  let copyCtrlEid := gCopyCtrlWithCopy.activeEffects.back!.1
  let gCopyCtrl1 :=
    let g := gCopyCtrlWithCopy.createEffect
      (.layered (.creaturesWithout #[Keyword.flying]) (.control p1) .indefinite)
      (cause := some testCause)
    mustApply g p3 .concede
  let preCopyCtrlLog := gCopyCtrl1.log.size
  let gCopyCtrlAfter := gCopyCtrl1.clearEOT
  let copyCtrlLogs := gCopyCtrlAfter.log.extract preCopyCtrlLog gCopyCtrlAfter.log.size
  let gCopyCtrlPhased := gCopyCtrl1.phaseOut (gCopyCtrl1.object! copyCtrlId) (cause := some testCause)
  let phasedCopyCoDep :=
    gCopyCtrlPhased.coDepartingIds #[] (endingCopyEids := #[copyCtrlEid]) (includePhasedOut := true)
  mustHold "2a_multiStepRestoreCopiesWhere"
    ((combLogs.filter (· == s!"{bear.name} is no longer a copy of {copy2Def.name}")).size == 1 &&
     !combLogs.any (·.contains copy1Def.name) &&
     twoStepLogs.any (· == s!"{copy1Def.name} is no longer a copy of {copy2Def.name}") &&
     twoStepLogs.any (· == s!"{bear.name} is no longer a copy of {copy1Def.name}")) &&
  mustHold "2a_copyAwareCoDepartingIds"
    ((gCopyCtrlAfter.followMovedToZone? copyCtrlId (· == .exile)).isSome &&
     !copyCtrlLogs.any (·.contains "is no longer a copy of") &&
     phasedCopyCoDep.contains copyCtrlId) &&
  mustHold "2.replay" (replayOk #[gCombAfter, gTwoStep2, gCopyCtrlAfter])

#guard
  -- 2b(i). 2HG departed-team `Phasing.phaseInControlled` indirect phase-in:
  let eq2hgDef : CardDef := { name := "P52i2 2HGBlade", types := #[.artifact], subtypes := #[.equipment] }
  let cfg2hg : StartConfig := {
    seats := #[
      { name := "A0", deck := testRedDeck, teammate := some ⟨1⟩ },
      { name := "A1", deck := testGreenDeck, teammate := some ⟨0⟩ },
      { name := "B0", deck := testRedDeck, teammate := some ⟨3⟩ },
      { name := "B1", deck := testGreenDeck, teammate := some ⟨2⟩ }
    ]
    format := .constructed
    seed := 522
    startingPlayer := some 0
  }
  let g2hg0 : Game :=
    match Start.start cfg2hg with
    | .ok g => (keepOpeningHands g 20).advanceStep
    | .error e => panic! e
  let g2hg1 := addPermanent (addPermanent g2hg0 bear ⟨0⟩ ⟨0⟩) eq2hgDef ⟨2⟩ ⟨3⟩
  let host2hgId := (g2hg1.permanentsOf ⟨0⟩)[0]!.id
  let att2hgId := (g2hg1.permanentsOf ⟨3⟩)[0]!.id
  let g2hg2 :=
    let g := g2hg1.attachSourceTo (g2hg1.object! att2hgId) (g2hg1.object! host2hgId) (cause := some testCause)
    let g := g.phaseOut (g.object! host2hgId) (cause := some testCause)
    g.record (GameEvent.playerLeftGame g.turnNumber ⟨3⟩)
  let g2hgTeamB := (g2hg2.startNextTurnAndBegin).startNextTurnAndBegin
  let (g2hgHostGone, _) := g2hgTeamB.move host2hgId .exile none (cause := some testCause)
  let g2hgOppUntap := g2hgHostGone.startNextTurnAndBegin
  let g2hgTeamBNext := (g2hgOppUntap.startNextTurnAndBegin).startNextTurnAndBegin
  mustHold "2b_2hgDepartedTeamIndirectPhaseIn"
    ((g2hgTeamB.object! att2hgId).status.phasedOut &&
     g2hgOppUntap.activePlayer == ⟨0⟩ &&
     (g2hgOppUntap.object! att2hgId).status.phasedOut &&
     g2hgTeamBNext.activePlayer == ⟨2⟩ &&
     (g2hgTeamBNext.events.extract g2hgOppUntap.events.size g2hgTeamBNext.events.size).any (fun ev =>
       match ev.change with
       | .rules (.permanent (.phasedIn eo _)) => eo.id == some att2hgId
       | _ => false)) &&
  mustHold "2.replay" (replayOk #[g2hgOppUntap, g2hgTeamBNext])

#guard
  let exSpellDef : CardDef := {
    name := "P52i2 ExSpell"
    manaCost := ManaCost.ofGeneric 1
    types := #[.instant]
    spellAbility := some { effect := Effect.gainLife 1 }
  }
  let nullSummonerDef : CardDef := {
    creature "P52i2 NullSummoner" ManaCost.empty #[.wizard] 2 3 with
    staticAbilities := #[.castExiledWithSevenInGraveyard]
  }
  -- 2b(ii)-(iii). Non-`Turns` `.playFromExile` logs, deferred `.logExpiredPlayFromExile`, and `.whileInZone` expiry logs:
  let gExMove0 := insertObject (addPermanent g4 relicDef p0 p0) exSpellDef p0 .exile
  let exMoveSrcId := (gExMove0.permanentsOf p0)[0]!.id
  let exMoveCardId := (gExMove0.objects.filter (·.zone == .exile)).back!.id
  let gExMove1 :=
    gExMove0.createEffect
      (.permission (some p0) (.playFromExile exMoveCardId { player := p0 }) (.whileSourceOnBattlefield exMoveSrcId))
      (cause := some testCause)
  let preExMoveLog := gExMove1.log.size
  let (gExMoveAfter, _) := gExMove1.move exMoveSrcId .exile none (cause := some testCause)
  let exMoveLogs := gExMoveAfter.log.extract preExMoveLog gExMoveAfter.log.size
  let gExCtr0 :=
    let g := gExMove0.recordPutCounters exMoveSrcId .charge 1 (some p0) (cause := some testCause)
    g.createEffect
      (.permission (some p0) (.playFromExile exMoveCardId { player := p0 }) (.whileSourceHasCounter exMoveSrcId .charge))
      (cause := some testCause)
  let preExCtrLog := gExCtr0.log.size
  let gExCtrAfter := gExCtr0.recordRemoveCountersMulti exMoveSrcId #[(.charge, 1)] (byPlayer := some p0) (cause := some testCause)
  let exCtrLogs := gExCtrAfter.log.extract preExCtrLog gExCtrAfter.log.size
  let gPauseEx0 : Game := Id.run do
    let mut g := addPermanent g4 nullSummonerDef p0 p3
    for _ in [0:7] do
      g := insertObject g bear p0 (.graveyard p0)
    let summId := (g.permanentsOf p3)[0]!.id
    g := insertObject g exSpellDef p0 .exile
    let exId := (g.objects.filter (·.zone == .exile)).back!.id
    g := g.changeObject exId (.exiledBy (some summId))
    g := g.createEffect (.layered (.objects #[summId]) (.control p0) .untilEndOfTurn) (cause := some testCause)
    g := g.createEffect (.permission (some p2) (.playFromExile exId { player := p2 }) .untilEndOfTurn) (cause := some testCause)
    g := mustApply g p3 .concede
    g := g.changes #[
      .pushContinuationFrame {},
      .pushTask (.work (.endControlExileLoop #[(summId, s!"{nullSummonerDef.name} is exiled (CR 800.4c)", some p0)] (some testCause) none #[])),
      .pending (.chooseReplacement p0 #[]) ]
    g := g.expireMatching (fun | .permission _ (.playFromExile ..) _ => true | _ => false) (cause := some testCause)
    return g
  let prePauseLog := gPauseEx0.log.size
  let gPauseExResumed := (gPauseEx0.change (.pending .none)).runUntilIdleOrPrompt 0
  let pauseExLogs := gPauseExResumed.log.extract prePauseLog gPauseExResumed.log.size
  let gWiz0 := insertObject (addPermanent g4 bear p0 p0) exSpellDef p1 .exile
  let wizTgtId := (gWiz0.permanentsOf p0)[0]!.id
  let wizSrcId := (gWiz0.objects.filter (·.zone == .exile)).back!.id
  let gWiz1 :=
    (gWiz0.createEffect (.layered (.objects #[wizTgtId]) (.copy copy1Def) (.whileInZone wizSrcId .exile))
      (cause := some testCause)).createEffect
      (.layered (.objects #[wizTgtId]) (.control p1) (.whileInZone wizSrcId .exile))
      (cause := some testCause)
  let preWizMoveLog := gWiz1.log.size
  let (gWizAfterMove, _) := gWiz1.move wizSrcId (.graveyard p1) none (cause := some testCause)
  let wizMoveLogs := gWizAfterMove.log.extract preWizMoveLog gWizAfterMove.log.size
  let preWizCeaseLog := gWiz1.log.size
  let gWizAfterCease := gWiz1.ceaseToExist wizSrcId (cause := some testCause)
  let wizCeaseLogs := gWizAfterCease.log.extract preWizCeaseLog gWizAfterCease.log.size
  mustHold "2b_playFromExileDeferredAndNonTurnsLogs"
    (exMoveLogs.any (· == s!"{exSpellDef.name} can no longer be played from exile") &&
     exCtrLogs.any (· == s!"{exSpellDef.name} can no longer be played from exile") &&
     !gPauseEx0.log.any (· == s!"{exSpellDef.name} can no longer be played from exile") &&
     pauseExLogs.any (· == s!"{exSpellDef.name} can no longer be played from exile")) &&
  mustHold "2b_whileInZoneCopyAndControlLogs"
    (wizMoveLogs.any (· == s!"{bear.name} is no longer a copy of {copy1Def.name}") &&
     wizMoveLogs.any (· == s!"{bear.name} returns to {(gWiz1.player p0).name}'s control") &&
     wizCeaseLogs.any (· == s!"{bear.name} is no longer a copy of {copy1Def.name}") &&
     wizCeaseLogs.any (· == s!"{bear.name} returns to {(gWiz1.player p0).name}'s control")) &&
  mustHold "2.replay" (replayOk #[gExMoveAfter, gExCtrAfter, gPauseExResumed, gWizAfterMove, gWizAfterCease])

end Part18G2


end Phase52Item2EventAlignment

section Phase52Item3EventAlignment

namespace Part18G3

private def p0 : PlayerId := ⟨0⟩

private def g2 := emptyHand miniAfterDraw p0

-- 3a(ii). `eo.faceDown` masking on live phased-out, battlefield LKI, and stack LKI:
private def morphRichDef : CardDef := {
  creature "P52i3 RichMorph" (ManaCost.ofGeneric 5) #[.beast] 5 5 with
  keywords := #[.morph (CostSpec.ofGeneric 2)]
  activatedAbilities := #[{ cost := CostSpec.ofGeneric 1, effect := Effect.gainLife 1 }]
  loyalty := some 4
}

private def gFd0 := (insertObject g2 morphRichDef p0 (.hand p0)).addMana p0 .colorless 3

private def gFd1 := mustApply (mustApply (mustApply gFd0 p0 (.cast (gFd0.player p0).hand.back!)) p0 (.announceAlternativeCast true)) p0 .pay

private def gFdDown := gFd1.resolveTop

private def fdId := (gFdDown.permanentsOf p0)[0]!.id

#guard
  -- 3a(i). `isLkiSnapshot` stack `{X}` mana value (`damageSourceObjectFromLki` / `lkiEventObjectAsGameObject`)
  --        + `Core.staticManaValue` / `Core.objectManaValue` parity + `noSourceSentinelId` cleanup:
  let xFireballDef : CardDef := {
    name := "P52i3 XFire"
    manaCost := ⟨#[.x, .colored .red]⟩
    types := #[.sorcery]
    spellAbility := some { effect := Effect.gainLife 1 }
  }
  let gX0 := (insertObject g2 xFireballDef p0 (.hand p0)).addMana p0 (.colored .red) 1 |>.addMana p0 .colorless 3
  let gX1 := mustApply (mustApply (mustApply gX0 p0 (.cast (gX0.player p0).hand.back!)) p0 (.chooseX 3)) p0 .pay
  let xSpellId := gX1.stack.back!.objectId
  let xSnap := gX1.snapshot (gX1.object! xSpellId)
  let xLkiDmg := Game.damageSourceObjectFromLki xSnap
  let xLkiObj := Game.lkiEventObjectAsGameObject xSnap
  let xNoIdLki := Game.lkiEventObjectAsGameObject { xSnap with id := none }
  let xSynthSnap : EventObject := {
    id := none, name := "P52i3 SynthX", owner := p0, controller := some p0,
    zone := .stack, manaValue := 4, chosenX := some 3, types := #[.sorcery]
  }
  let xSynthLki := Game.damageSourceObjectFromLki xSynthSnap
  let gFdPhased := gFdDown.phaseOut (gFdDown.object! fdId) (cause := some testCause)
  let fdSnap := gFdDown.snapshot (gFdDown.object! fdId)
  let fdLki := Game.lkiEventObjectAsGameObject fdSnap
  let fdStackSnap : EventObject := { fdSnap with zone := .stack, chosenX := some 4 }
  let fdStackLki := Game.damageSourceObjectFromLki fdStackSnap
  let fdCov := gFdDown.copiableValues fdLki
  mustHold "3a.isLkiSnapshotFidelity" (mustHold "3a_stackXManaValueAndSentinel"
      (xSnap.manaValue == 4 &&
       xLkiDmg.printed.manaCost == xFireballDef.manaCost &&
       xLkiObj.printed.manaCost == xFireballDef.manaCost &&
       gX1.objectManaValue xLkiDmg == 4 &&
       gX1.objectManaValue xLkiObj == 4 &&
       gX1.objectManaValue xSynthLki == 4 &&
       xNoIdLki.id == noSourceSentinelId &&
       xSynthLki.id == noSourceSentinelId)) &&
  mustHold "3.replay"
    (replayOk #[gX1]) &&
  mustHold "3a.isLkiSnapshotFidelity" (mustHold "3a_faceDownMaskingAndZeroManaValue"
      (gFdPhased.objectManaValue (gFdPhased.object! fdId) == 0 &&
       gFdDown.objectManaValue fdLki == 0 &&
       gFdDown.objectManaValue fdStackLki == 0 &&
       fdCov.name == "" &&
       fdCov.types == #[.creature] &&
       fdCov.manaCost == ManaCost.empty &&
       fdCov.activatedAbilities.isEmpty &&
       fdCov.loyalty.isNone)) &&
  mustHold "3.replay"
    (replayOk #[gFdPhased])

#guard
  -- 3a(iii). Layer-6 ability-loss / granted-ability / non-duplicated `triggeredAbilities` fidelity on `isLkiSnapshot`:
  let impEqWardDef : CardDef := {
    creature "P52i3 ImpEquip" (ManaCost.ofGeneric 4) #[.construct] 3 3 with
    types := #[.artifact, .creature]
    subtypes := #[.equipment]
    keywords := #[.impending 3 (CostSpec.ofGeneric 2), Keyword.prowess, .ward (CostSpec.ofGeneric 2)]
    activatedAbilities := #[
      Catalog.equipAbility (ManaCost.ofGeneric 1),
      { cost := CostSpec.ofGeneric 2, effect := Effect.gainLife 1 }
    ]
  }
  let gL60 := addPermanent g2 impEqWardDef p0 p0
  let l6Id := (gL60.permanentsOf p0)[0]!.id
  let l6IntactSnap := gL60.snapshot (gL60.object! l6Id)
  let l6IntactLki := Game.lkiEventObjectAsGameObject l6IntactSnap
  let gL6Stripped :=
    gL60.createEffect (.layered (.objects #[l6Id]) (.abilities {} .all) .untilEndOfTurn)
      (cause := some testCause)
  let l6StrippedSnap := gL6Stripped.snapshot (gL6Stripped.object! l6Id)
  let l6StrippedLki := Game.lkiEventObjectAsGameObject l6StrippedSnap
  let grantedTrig := TriggeredAbility.mkTrigger .thisDies (Effect.gainLife 3)
  let gFdGranted :=
    gFdDown.createEffect
      (.layered (.objects #[fdId])
        (.abilities {
          keywords := #[Keyword.prowess, .ward (CostSpec.ofGeneric 1)]
          triggeredAbilities := #[grantedTrig]
        } .none)
        .untilEndOfTurn)
      (cause := some testCause)
  let fdGrantedSnap := gFdGranted.snapshot (gFdGranted.object! fdId)
  let fdGrantedLki := Game.lkiEventObjectAsGameObject fdGrantedSnap
  mustHold "3a.isLkiSnapshotFidelity" (mustHold "3a_layer6LkiFidelityAndNoImpendingDuplication"
      (gL60.retainsPrintedAbilities l6IntactLki &&
       (gL60.triggeredAbilities l6IntactLki).size == 1 &&
       !(gL60.prowessTriggers l6IntactLki).isEmpty &&
       !(gL60.wardCostsOn l6IntactLki).isEmpty &&
       (gL60.activatedAbilitiesOf l6IntactLki).size == 2 &&
       EvalExpr.viewHasKeyword gL60 (.lki l6IntactSnap) (.param .equip) &&
       EvalExpr.viewHasKeyword gL60 (.lki l6IntactSnap) (.param .ward) &&
       !gL6Stripped.retainsPrintedAbilities l6StrippedLki &&
       (gL6Stripped.triggeredAbilities l6StrippedLki).isEmpty &&
       (gL6Stripped.prowessTriggers l6StrippedLki).isEmpty &&
       (gL6Stripped.wardCostsOn l6StrippedLki).isEmpty &&
       (gL6Stripped.activatedAbilitiesOf l6StrippedLki).isEmpty &&
       !EvalExpr.viewHasKeyword gL6Stripped (.lki l6StrippedSnap) (.param .equip) &&
       !EvalExpr.viewHasKeyword gL6Stripped (.lki l6StrippedSnap) (.param .ward) &&
       !gFdGranted.retainsPrintedAbilities fdGrantedLki &&
       (gFdGranted.triggeredAbilities fdGrantedLki).size == 1 &&
       !(gFdGranted.prowessTriggers fdGrantedLki).isEmpty &&
       !(gFdGranted.wardCostsOn fdGrantedLki).isEmpty &&
       EvalExpr.viewHasKeyword gFdGranted (.lki fdGrantedSnap) (.param .ward))) &&
  mustHold "3.replay"
    (replayOk #[gL6Stripped]) &&
  mustHold "3.replay"
    (replayOk #[gFdGranted])

#guard
  -- 3b(i)-(ii). `.phasedIn` & `!before.phasedOut` LKI boundaries & `findLiveSourceObject?` trigger-queue snapshots:
  let trDef : CardDef := { name := "P52i3 GoldBox", types := #[.artifact], subtypes := #[.treasure] }
  let gPhBound0 := addPermanent g2 trDef p0 p0
  let trId := (gPhBound0.permanentsOf p0)[0]!.id
  let gPhBoundOut := gPhBound0.phaseOut (gPhBound0.object! trId) (cause := some testCause)
  let (gPhOutThenExiled, _) := gPhBoundOut.move trId .exile none (cause := some testCause)
  let gPhBoundIn := gPhBoundOut.phaseInControlled p0
  let gPhInNotTr :=
    gPhBoundIn.createEffect (.layered (.objects #[trId]) (.types .set #[.artifact] #[] #[]) .untilEndOfTurn)
      (cause := some testCause)
  let anthemDef : CardDef := {
    name := "P52i3 Banner", types := #[.artifact],
    staticAbilities := #[.creaturesYouControlGet 3 3]
  }
  let trigBearDef : CardDef := {
    bear with
    name := "P52i3 TrigBear"
    triggeredAbilities := #[TriggeredAbility.mkTrigger .thisAttacks (Effect.gainLife 1)]
  }
  let gTq0 := addPermanent (addPermanent g2 anthemDef p0 p0) trigBearDef p0 p0
  let tqBearId := (gTq0.permanentsOf p0).find? (·.name == trigBearDef.name) |>.get!.id
  let gTqPhased := gTq0.phaseOut (gTq0.object! tqBearId) (cause := some testCause)
  let preTqEvs := gTqPhased.events.size
  let gTqStacked :=
    gTqPhased.putTriggeredAbilityOnStack p0 (gTqPhased.object! tqBearId) trigBearDef.triggeredAbilities[0]!
      "attacked" (eventCause := some testCause)
  let tqPutSnapOk :=
    (gTqStacked.events.extract preTqEvs gTqStacked.events.size).any fun ev =>
      match ev.change with
      | .rules (.triggerQueue (.putOnStack _ srcSnap _ _)) =>
        srcSnap.id == some tqBearId && srcSnap.power == some 5 && !srcSnap.phasedOut
      | _ => false
  let wtTq : WaitingTrigger := {
    controller := p0
    source := gTqPhased.object! tqBearId
    ability := trigBearDef.triggeredAbilities[0]!
    pattern := .thisAttacks
  }
  let gTqWait := gTqPhased.putWaitingTrigger wtTq .thisAttacks
  let tqWaitSnapOk :=
    (gTqWait.events.extract preTqEvs gTqWait.events.size).any fun ev =>
      match ev.change with
      | .rules (.triggerQueue (.triggered srcSnap _ _ _)) =>
        srcSnap.id == some tqBearId && srcSnap.power == some 5 && !srcSnap.phasedOut
      | _ => false
  mustHold "3b_phasedInAndNonPhasedOutLkiBoundaries"
    ((GameEvent.lastKnownBefore? gPhBoundIn.events trId).isNone &&
     (GameEvent.lastKnownBefore? gPhOutThenExiled.events trId).any (fun eo => !eo.phasedOut && eo.subtypes.contains .treasure) &&
     GameEvent.isTreasureSourceInLog gPhOutThenExiled.events trId &&
     !GameEvent.isTreasureSourceInLog gPhInNotTr.events trId) &&
  mustHold "3b_triggerQueueFindLiveSourceLki" (tqPutSnapOk && tqWaitSnapOk) &&
  mustHold "3.replay" (replayOk #[gPhOutThenExiled, gPhBoundIn, gPhInNotTr, gTqStacked, gTqWait])

#guard
  let p1 : PlayerId := ⟨1⟩
  -- 3b(iii)-(iv). Phased-out attachment / `EvalExpr` LKI & pre-`removeFromCombat` `Phasing.phaseOut` combat LKI:
  let bladeDef : CardDef := { name := "P52i3 Blade", types := #[.artifact], subtypes := #[.equipment] }
  let gAtt0 := addPermanent (addPermanent g2 bear p0 p0) bladeDef p0 p0
  let attHostId := (gAtt0.permanentsOf p0).find? (·.name == bear.name) |>.get!.id
  let attBladeId := (gAtt0.permanentsOf p0).find? (·.name == bladeDef.name) |>.get!.id
  let gAtt1 := gAtt0.attachSourceTo (gAtt0.object! attBladeId) (gAtt0.object! attHostId) (cause := some testCause)
  let gAttPhased := gAtt1.phaseOut (gAtt1.object! attHostId) (cause := some testCause)
  let attEnv : EvalEnv := { controller := p0, sourceId := some attHostId }
  let bladeEnv : EvalEnv := { controller := p0, sourceId := some attBladeId }
  let eqFilter : ObjectFilter := { zones := .battlefield, pred := .hasSubtype (.literal .equipment) }
  let eqCountExpr : ValueExpr :=
    .aggregate .count .one (.inZones .battlefield (.all #[.hasSubtype (.literal .equipment), .attachedTo .this]))
  let phEqCount := EvalExpr.evalValue gAttPhased attEnv eqCountExpr
  let phHostView? := EvalExpr.resolveObjectView? gAttPhased attEnv attHostId
  let phHasAttEval :=
    match phHostView? with
    | some v => EvalExpr.evalObjectPred gAttPhased attEnv v (.hasAttachment eqFilter)
    | none => false
  let phCoreHasAtt :=
    gAttPhased.evalTriggerCond p0 (some (gAttPhased.object! attHostId)) none
      (.exists (.filter .this (.hasAttachment eqFilter)))
  let phCoreAttachedHost :=
    gAttPhased.evalTriggerCond p0 (some (gAttPhased.object! attBladeId)) none
      (.exists (.filter .attachedHost (.hasType .creature)))
  let phEvalAttachedTo :=
    match EvalExpr.resolveObjectView? gAttPhased bladeEnv attBladeId with
    | some v => EvalExpr.evalObjectPred gAttPhased attEnv v (.attachedTo .this)
    | none => false
  let gCbt0 := addPermanent g2 bear p0 p0
  let cbtBearId := (gCbt0.permanentsOf p0)[0]!.id
  let gCbtAtk := mustApply (gCbt0.beginStep .declareAttackers) p0 (.declareAttackers #[cbtBearId] none #[] #[])
  let gCbtPhased := gCbtAtk.phaseOut (gCbtAtk.object! cbtBearId) (cause := some testCause)
  let cbtPhasedSnap? := GameEvent.lastKnownBefore? gCbtPhased.events cbtBearId
  let cbtEnv : EvalEnv := { controller := p0, sourceId := some cbtBearId }
  let cbtEvalAttacking :=
    EvalExpr.evalCondition gCbtPhased cbtEnv (.exists (.filter .this (.combatRole .attacking)))
  let cbtCoreAttacking :=
    gCbtPhased.evalTriggerCond p0 (some (gCbtPhased.object! cbtBearId)) none
      (.exists (.filter .this (.combatRole .attacking)))
  let cbtDefendingPlayer :=
    EvalExpr.evalPlayerPred gCbtPhased cbtEnv p1 .isDefendingPlayer
  mustHold "3b_phasedOutAttachmentAndEvalExprLki"
    ((match phHostView? with | some (.lki _) => true | _ => false) &&
     phEqCount == 1 &&
     phHasAttEval &&
     phCoreHasAtt &&
     phEvalAttachedTo &&
     phCoreAttachedHost &&
     EvalExpr.evalValue gAttPhased { controller := p0, sourceId := some attHostId }
       (.count (.inZones .battlefield (.all #[.hasSubtype (.literal .equipment), .attachedTo .this]))) == 1) &&
  mustHold "3b_phaseOutPreRemoveFromCombatLki"
    (cbtPhasedSnap?.any (fun eo => eo.attacking && eo.attackingTarget == some (.player p1)) &&
     cbtEvalAttacking &&
     cbtCoreAttacking &&
     cbtDefendingPlayer) &&
  mustHold "3.replay" (replayOk #[gAttPhased, gCbtPhased])

end Part18G3


end Phase52Item3EventAlignment

section Phase52Item4EventAlignment

private def isOptChooseX52 (a? : Option Action) (n : Nat) : Bool :=
  match a? with
  | some (.chooseX k) => k == n
  | _ => false

private def isOptAnnounceKickerTrue52 (a? : Option Action) : Bool :=
  match a? with
  | some (.announceAlternativeCast true) => true
  | _ => false

namespace Part18G4

private def p0 : PlayerId := ⟨0⟩

private def gBase := emptyHand miniAfterDraw p0

#guard
  -- 4a(i) & 4a(iv)(a). `ManaAbilities.addTapManaToPool` / `TapManaChoice.applyToPool` provenance
  --                    & `Casting.tapPreservesPostManaCosts` unpaid `prop.tapSource`:
  let trLandDef : CardDef := {
    name := "P52i4 TreasureLand"
    types := #[.artifact, .land]
    subtypes := #[.treasure]
    activatedAbilities := #[ActivatedAbility.manaAbility (.fixedOne (.colored .red))]
  }
  let gTrTap0 := addPermanent gBase trLandDef p0 p0
  let trLandObj := (gTrTap0.permanentsOf p0)[0]!
  let poolFromAddTap := gTrTap0.addTapManaToPool ManaPool.empty trLandObj (.colored .red)
  let tapChoicesTr := gTrTap0.tapChoicesForSource trLandObj #[.colored .red] (ManaCost.ofColor .red)
  let poolFromChoice := (tapChoicesTr[0]!).applyToPool ManaPool.empty
  let tapEnchDef : CardDef := {
    name := "P52i4 ManaEnch"
    types := #[.enchantment]
    activatedAbilities := #[
      ActivatedAbility.manaAbility (.fixedOne .colorless),
      { cost := CostSpec.ofItems #[.mana (ManaCost.ofGeneric 1), .tapSelf], effect := Effect.gainLife 2 }
    ]
  }
  let gEnch0 := addPermanent (addPermanent gBase tapEnchDef p0 p0) forest p0 p0
  let enchObj := (gEnch0.permanentsOf p0).find? (·.name == tapEnchDef.name) |>.get!
  let forestObj := (gEnch0.permanentsOf p0).find? (·.name == forest.name) |>.get!
  let propEnch : ProposedSpell := {
    caster := p0
    cost := ManaCost.ofGeneric 1
    spellId := ⟨987654⟩
    original := enchObj
    originalSnapshot := gEnch0.snapshot enchObj
    kind := .activatedAbility
    sourceId := some enchObj.id
    activation := some tapEnchDef.activatedAbilities[1]!
    tapSource := true
  }
  let enchSourcesAll := #[(enchObj, #[ManaType.colorless]), (forestObj, #[ManaType.colored .green])]
  let enchSourcesOnly := #[(enchObj, #[ManaType.colorless])]
  mustHold "4a_addTapManaAndChoiceProvenance"
    (poolFromAddTap.units.size == 1 &&
     poolFromAddTap.units[0]!.source == some trLandObj.id &&
     poolFromAddTap.units[0]!.fromTreasure &&
     poolFromChoice.units.size == 1 &&
     poolFromChoice.units[0]!.source == some trLandObj.id &&
     poolFromChoice.units[0]!.fromTreasure) &&
  mustHold "4a_enchTapPreservesEmpty" (gEnch0.tapPreservesPostManaCosts p0 propEnch #[]) &&
  mustHold "4a_enchTapPreservesSelfFalse" (!gEnch0.tapPreservesPostManaCosts p0 propEnch #[enchObj.id]) &&
  mustHold "4a_enchSubsetAllTrue" (gEnch0.hasCostPreservingPaymentSubset ManaPool.empty (ManaCost.ofGeneric 1) enchSourcesAll {} (some (p0, propEnch))) &&
  mustHold "4a_enchSubsetOnlyFalse" (!gEnch0.hasCostPreservingPaymentSubset ManaPool.empty (ManaCost.ofGeneric 1) enchSourcesOnly {} (some (p0, propEnch))) &&
  mustHold "4.replay" (replayOk #[gTrTap0, gEnch0])

#guard
  -- 4a(iv)(b). `Casting.hasCostPreservingPaymentSubset` `.tapObjects` + `teamworkCreatures`:
  let tapEnchPickAb : ActivatedAbility := {
    cost := CostSpec.ofItems #[
      .mana (ManaCost.ofGeneric 1),
      .tapObjects (.count (.const 1)) (.all #[.hasType .enchantment, .tapped false, .controlledBy .you])
    ]
    effect := Effect.gainLife 1
  }
  let tapEnchPickDef : CardDef := {
    name := "P52i4 PickEnch"
    types := #[.enchantment]
    activatedAbilities := #[
      ActivatedAbility.manaAbility (.fixedOne .colorless),
      tapEnchPickAb
    ]
  }
  let gEnchPick1 := addPermanent gBase tapEnchPickDef p0 p0
  let enchPickA := (gEnchPick1.permanentsOf p0)[0]!
  let propEnchPick1 : ProposedSpell := {
    caster := p0
    cost := ManaCost.ofGeneric 1
    spellId := ⟨987655⟩
    original := enchPickA
    originalSnapshot := gEnchPick1.snapshot enchPickA
    kind := .activatedAbility
    sourceId := some enchPickA.id
    activation := some tapEnchPickAb
  }
  let gEnchPick2 := addPermanent gEnchPick1 tapEnchPickDef p0 p0
  let enchPickB := (gEnchPick2.permanentsOf p0)[1]!
  let dorkDef : CardDef := {
    creature "P52i4 Dork" ManaCost.empty #[.elf] 1 1 with
    keywords := #[Keyword.haste]
    activatedAbilities := #[ActivatedAbility.manaAbility (.fixedOne (.colored .green))]
  }
  let gDork0 := addPermanent (addPermanent gBase dorkDef p0 p0) dorkDef p0 p0
  let dorkA := (gDork0.permanentsOf p0)[0]!
  let dorkB := (gDork0.permanentsOf p0)[1]!
  let gDork1 := insertObject gDork0 { name := "P52i4 TwSpell", manaCost := ManaCost.ofColor .green, types := #[.sorcery], spellAbility := some { effect := Effect.gainLife 1 } } p0 (.hand p0)
  let gDorkProp := mustApply gDork1 p0 (.cast (gDork1.player p0).hand.back!)
  let propTwDork := { gDorkProp.proposedSpell.get! with teamworkPaid := true, teamworkCreatures := #[dorkA.id] }
  let dorkSources := #[(dorkA, #[ManaType.colored .green]), (dorkB, #[ManaType.colored .green])]
  mustHold "4a_enchTapObjectsOnlyFalse" (!gEnchPick1.hasCostPreservingPaymentSubset ManaPool.empty (ManaCost.ofGeneric 1) #[(enchPickA, #[ManaType.colorless])] {} (some (p0, propEnchPick1))) &&
  mustHold "4a_enchTapObjectsTwoTrue" (gEnchPick2.hasCostPreservingPaymentSubset ManaPool.empty (ManaCost.ofGeneric 1) #[(enchPickA, #[ManaType.colorless]), (enchPickB, #[ManaType.colorless])] {} (some (p0, propEnchPick1))) &&
  mustHold "4a_dorkTwSubsetTrue" (gDorkProp.hasCostPreservingPaymentSubset ManaPool.empty (ManaCost.ofColor .green) dorkSources {} (some (p0, propTwDork))) &&
  mustHold "4a_dorkTwOnlyFalse" (!gDorkProp.hasCostPreservingPaymentSubset ManaPool.empty (ManaCost.ofColor .green) #[(dorkA, #[ManaType.colored .green])] {} (some (p0, propTwDork))) &&
  mustHold "4.replay" (replayOk #[gDorkProp])

#guard
  -- 4b(i)-(ii). `Decisions.castAsPartOfResolution` clean-permission `canMorph` gate & `.chooseX` resolution additional cost:
  let morphSorcDef : CardDef := {
    name := "P52i4 ResMorphSorc"
    manaCost := ManaCost.ofGeneric 5
    types := #[.sorcery]
    spellAbility := some { effect := Effect.gainLife 1 }
    keywords := #[.morph (CostSpec.ofGeneric 2)]
  }
  let radagastDef : CardDef := {
    creature "P52i4 FlashGrant" ManaCost.empty #[.wizard] 2 2 with
    staticAbilities := #[StaticAbility.firstCreatureHasFlash]
  }
  let dummyStackInst : CardDef := {
    name := "P52i4 StackDummy"
    manaCost := ManaCost.zero
    types := #[.instant]
    spellAbility := some { effect := Effect.gainLife 1 }
  }
  let gResMorph0 :=
    let g := addPermanent (insertObject (insertObject gBase morphSorcDef p0 .exile) dummyStackInst p0 (.hand p0)) radagastDef p0 p0
    let exId := (g.objects.filter (·.zone == .exile)).back!.id
    let g := g.createEffect
      (.permission (some p0) (.playFromExile exId { player := p0, withoutManaCost := true }) .untilEndOfTurn)
      (cause := some testCause)
    let g := mustApply g p0 (.cast (g.player p0).hand.back!)
    g.addMana p0 .colorless 3
  let resMorphExId := (gResMorph0.objects.filter (·.zone == .exile)).back!.id
  let gResMorphCast :=
    gResMorph0.castAsPartOfResolution p0 resMorphExId (ignoreTiming := false) (withoutManaCost := false)
  let xChoiceSpellDef : CardDef := {
    name := "P52i4 XChoice"
    manaCost := ⟨#[.x, .colored .red]⟩
    types := #[.sorcery]
    spellAbility := some {
      effect := Effect.gainLife 1
      additionalCosts := #[AdditionalCostSpec.mandatory (CostSpec.sacrificeArtifactOrCreatureOrPayGeneric 2)]
    }
  }
  let gResX0 :=
    (insertObject gBase xChoiceSpellDef p0 .exile).addMana p0 (.colored .red) 1 |>.addMana p0 .colorless 4
  let resXExId := (gResX0.objects.filter (·.zone == .exile)).back!.id
  let gResXPrompt :=
    gResX0.castAsPartOfResolution p0 resXExId (ignoreTiming := true) (withoutManaCost := false)
  let agResXChoice := Agent.choose gResXPrompt p0
  mustHold "4b_castAsPartOfResolutionCleanPermMorph"
    (gResMorphCast.stack.size == 2 &&
     gResMorphCast.proposedSpell.isSome) &&
  mustHold "4b_agentChooseXResolutionCastAdditionalCost"
    (gResXPrompt.pending == .chooseX p0 &&
     isOptChooseX52 agResXChoice 2) &&
  mustHold "4.replay" (replayOk #[gResMorphCast, gResXPrompt])

#guard
  let p1 : PlayerId := ⟨1⟩
  -- 4b(iii)-(iv). `Agent.choose` `.chooseKicker` `preSpell` affordability & Sneak `sneakAttacker` sacrifice exclusion:
  let notFromHandRedDef : CardDef := {
    name := "P52i4 ExileDiscount"
    types := #[.enchantment]
    staticAbilities := #[
      .costModifier none (.spells .you .anyObject none (some .hand) #[.battlefield]) (.reduceGeneric (.const 3))
    ]
  }
  let morphChoiceHandDef : CardDef := {
    creature "P52i4 MorphChoice" (ManaCost.ofGeneric 3) #[.beast] 4 4 with
    keywords := #[.morph (CostSpec.ofGeneric 2)]
    spellAbility := some {
      additionalCosts := #[AdditionalCostSpec.mandatory (CostSpec.sacrificeArtifactOrCreatureOrPayGeneric 2)]
    }
  }
  let gPreSpell0 :=
    (addPermanent (insertObject gBase morphChoiceHandDef p0 (.hand p0)) notFromHandRedDef p0 p0).addMana p0 .colorless 3
  let gPreSpellKicker := mustApply gPreSpell0 p0 (.cast (gPreSpell0.player p0).hand.back!)
  let agPreSpellChoice := Agent.choose gPreSpellKicker p0
  let sneakMandSacDef : CardDef := {
    bear with
    name := "P52i4 SneakMandSac"
    manaCost := ManaCost.ofGeneric 4
    spellAbility := some { additionalCosts := #[AdditionalCostSpec.mandatory CostSpec.sacrificeCreature] }
    keywords := #[.sneak CostSpec.empty]
  }
  let sneakChoiceSacDef : CardDef := {
    bear with
    name := "P52i4 SneakChoiceSac"
    manaCost := ManaCost.ofGeneric 4
    spellAbility := some {
      additionalCosts := #[AdditionalCostSpec.mandatory (CostSpec.sacrificeArtifactOrCreatureOrPayGeneric 2)]
    }
    keywords := #[.sneak CostSpec.empty]
  }
  let gSnkBase :=
    let g := addPermanent (insertObject (insertObject gBase sneakMandSacDef p0 (.hand p0)) sneakChoiceSacDef p0 (.hand p0)) bear p0 p0
    let atkId := (g.permanentsOf p0)[0]!.id
    let g := g.beginStep .declareAttackers
    let g := mustApply g p0 (.declareAttackers #[atkId] none #[] #[])
    let g := g.advanceStep
    mustApply g p1 (.declareBlockers #[])
  let snkAtkId := (gSnkBase.permanentsOf p0)[0]!.id
  let snkMandId := ((gSnkBase.player p0).hand.filter (fun id => (gSnkBase.object! id).name == sneakMandSacDef.name))[0]!
  let snkChoiceId := ((gSnkBase.player p0).hand.filter (fun id => (gSnkBase.object! id).name == sneakChoiceSacDef.name))[0]!
  let snkMandRejected := !(gSnkBase.apply p0 (.castWithSneak snkMandId snkAtkId)).isOk
  let gSnkChoicePrompt := mustApply gSnkBase p0 (.castWithSneak snkChoiceId snkAtkId)
  let snkChoiceProp := gSnkChoicePrompt.proposedSpell.get!
  let snkAnnounceSacRejected := !(gSnkChoicePrompt.apply p0 (.chooseAdditionalCost false)).isOk
  mustHold "4b_agentChooseKickerPreSpellNotFromHand"
    (gPreSpellKicker.pending == .chooseAlternativeCast p0 .morph &&
     isOptAnnounceKickerTrue52 agPreSpellChoice) &&
  mustHold "4b_sneakAttackerSacrificeExclusion"
    (snkMandRejected &&
     gSnkChoicePrompt.additionalCostChoosesGeneric p0 snkChoiceProp &&
     snkAnnounceSacRejected &&
     (gSnkBase.mandatorySacrificeError? p0 snkMandId sneakMandSacDef (excludeExtra? := some snkAtkId)).isSome) &&
  mustHold "4.replay" (replayOk #[gPreSpellKicker, gSnkChoicePrompt])

end Part18G4


end Phase52Item4EventAlignment

end Mtg.Engine.EventTests.Shard1_3
end
