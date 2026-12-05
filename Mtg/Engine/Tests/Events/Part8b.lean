import Mtg.Engine.Agent
import Mtg.Engine.Tests.Builders
import Mtg.Engine.Tests.Events.Common

namespace Mtg.Engine.EventTests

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

end Mtg.Engine.EventTests
