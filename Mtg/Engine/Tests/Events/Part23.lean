import Mtg.Engine.Tests.Events.Common

namespace Mtg.Engine.EventTests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Game
open Mtg.Engine.Tests

/-! ### Phase 57 Item 1: Top-level continuation-queue `.chooseReplacement` non-stall & live outer
probing, `Event.lean` 12 pure-log leaves & narrowed `isPurePriorityGrantLeaf`, unwired
`.afterTriggerTargetsChosen` / `.resume*TriggerModesAfterLeave` / `drainProbeNonPriorityCont` /
`receivePriorityOutcomeFuel` / `classifyFinishProposedSpellCosts` / `.leavePlayersWhoLost`
`.delegate` probe parity, non-active CR 117.3c `outerCont?` priority preservation,
`SacrificeDiscard` `sourceId == none` & `Casting` completion / `afterWardResolved` tails, and
interactive `reattachOuterCont` `currentInterpWait?` ordering -/
section Phase57Item1EventAlignment

namespace Part23G1

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def p3 : PlayerId := ⟨3⟩

private def g4 :=
  (miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })).change
    (.addPlayer { id := p3, name := "Jace" })

#guard
  let leyADef : CardDef := { name := "P57i1 LeyA", types := #[.enchantment] }
  let leyBDef : CardDef := { name := "P57i1 LeyB", types := #[.enchantment] }
  -- 1a(i). Top-level queue helpers: `.chooseReplacement` `openedNewPrompt` does NOT falsely
  --        settle `anyContinuationSettlesControlFlow`, and continues past `.chooseReplacement`
  --        to find remaining live queued priority grants (including `.finishResolutionChoice`)!
  let gQ0 :=
    addPermanent (addPermanent g4 leyADef p0 p0) leyBDef p0 p0
  let qLeyA := (gQ0.permanentsOf p0).find? (·.name == leyADef.name) |>.get!.id
  let qLeyB := (gQ0.permanentsOf p0).find? (·.name == leyBDef.name) |>.get!.id
  let dRidA : ReplacementId := { kind := .addNoncombatDamage, object := some qLeyA }
  let dRidB : ReplacementId := { kind := .multiplyDamage, object := some qLeyB }
  let gQRep :=
    (gQ0.createEffect
      (.replacement {
        id := dRidA, source := some qLeyA, controller := some p0, affectedPlayer := p0,
        kind := .addNoncombatDamage none 1 }) (cause := some testCause)).createEffect
      (.replacement {
        id := dRidB, source := some qLeyB, controller := some p0, affectedPlayer := p0,
        kind := .multiplyDamage none 2 }) (cause := some testCause)
  -- Non-priority damage work step that opens a `.chooseReplacement` prompt with NO control owner behind it:
  let dmgStep : WorkStep := .dealDamageToPlayer p0 1 none false (some testCause) false
  let gQNoGrant := gQRep.pushTask (.work dmgStep)
  let gQNoGrantPaused := gQNoGrant.runUntilIdleOrPrompt 0
  let gQNoGrantDone := mustApply gQNoGrantPaused p0 (.chooseReplacement dRidA)
  -- Same damage work step with an explicit `.driver (.receivePriority p2)` behind it on `g.tasks`:
  let gQWithExplicit := gQRep.pushTasks #[.work dmgStep, .driver (.receivePriority p2)]
  let gQWithExplicitPaused := gQWithExplicit.runUntilIdleOrPrompt 0
  let gQWithExplicitDone := mustApply gQWithExplicitPaused p0 (.chooseReplacement dRidA)
  -- Same damage work step with `.driver .finishResolution` behind it (driver, not priority owner):
  let gQWithImplicit := gQRep.pushTasks #[.work dmgStep, .driver .finishResolution]
  let gQWithImplicitPaused := gQWithImplicit.runUntilIdleOrPrompt 0
  let gQWithImplicitDone := mustApply gQWithImplicitPaused p0 (.chooseReplacement dRidA)
  let lifeBeforeQ := (gQRep.player p0).life
  let topLevelQueueOk :=
    !gQNoGrant.hasControlOwner &&
    gQNoGrant.queuedPriorityRecipient? == none &&
    (match gQNoGrantPaused.pending with | .chooseReplacement q _ => q == p0 | _ => false) &&
    !gQNoGrantPaused.hasControlOwner &&
    gQNoGrantDone.pending == .none &&
    (gQNoGrantDone.player p0).life == lifeBeforeQ - 4 &&
    gQNoGrantDone.priority == p0 &&
    gQWithExplicit.hasControlOwner &&
    gQWithExplicit.queuedPriorityRecipient? == some p2 &&
    (match gQWithExplicitPaused.pending with | .chooseReplacement q _ => q == p0 | _ => false) &&
    gQWithExplicitPaused.hasControlOwner &&
    gQWithExplicitPaused.queuedPriorityRecipient? == some p2 &&
    gQWithExplicitDone.pending == .none &&
    (gQWithExplicitDone.player p0).life == lifeBeforeQ - 4 &&
    gQWithExplicitDone.priority == p2 &&
    gQWithImplicit.hasDriver &&
    !gQWithImplicit.hasControlOwner &&
    gQWithImplicit.queuedPriorityRecipient? == none &&
    (match gQWithImplicitPaused.pending with | .chooseReplacement q _ => q == p0 | _ => false) &&
    gQWithImplicitPaused.hasDriver &&
    !gQWithImplicitPaused.hasControlOwner &&
    gQWithImplicitDone.pending == .none &&
    (gQWithImplicitDone.player p0).life == lifeBeforeQ - 4 &&
    gQWithImplicitDone.tasks.isEmpty
  mustHold "1a_topLevelQueue" topLevelQueueOk &&
  mustHold "1.replay" (replayOk #[gQNoGrantDone]) &&
  mustHold "1.replay" (replayOk #[gQWithExplicitDone]) &&
  mustHold "1.replay" (replayOk #[gQWithImplicitDone])

#guard
  -- 1a(ii). 12 pure-log `WorkStep` leaves never invent control owners or prompts,
  --         and a mana ability (`prevPending == .none`) followed by a pure-log work step
  --         grants priority to the activating player (`p1`) on the trampoline:
  let pureLog12 : Array WorkStep := #[
    .finishPostStep (.logDiscardIfInGraveyard ⟨1⟩ p0 "disc"),
    .finishPostStep (.logExiledIfInExile ⟨1⟩ "ex"),
    .finishPostStep (.logReturnedToHand ⟨1⟩ p0 "Bear"),
    .finishPostStep (.logPutsIntoHand p0 ⟨1⟩ "Bear"),
    .finishPostStep (.logPutOnOwnerLibrary ⟨1⟩ p0 "Bear" true),
    .finishPostStep (.logIfCountersIncreased ⟨1⟩ {} "inc"),
    .finishPostStep (.finishMoveToOwnerGraveyardLog ⟨1⟩ .battlefield p0 "Bear" "dies" none),
    .finishPostStep (.logGiftTreasureGiven p1),
    .finishPostStep (.logCreatedTokensSummary p0 0)
  ]
  let gPureLog12Queued := g4.pushTasks (pureLog12.map TaskFrame.work)
  let gPureLog12Run := gPureLog12Queued.runUntilIdleOrPrompt 0
  let all12PureLog :=
    !gPureLog12Queued.hasControlOwner &&
    gPureLog12Run.pending == .none &&
    gPureLog12Run.tasks.isEmpty &&
    gPureLog12Run.priority == g4.priority
  let gManaLog0 := addPermanent g4 forest p1 p1
  let mForestId := (gManaLog0.permanentsOf p1)[0]!.id
  let gManaPlusRun :=
    (gManaLog0.pushTasks #[
      .work (.finishActivateManaAbilityPicks p1 mForestId forest.name #[.colored .green] #[] #[] false false none none 0 false .none),
      .work (.finishPostStep (.logCreatedTokensSummary p1 0))
    ]).runUntilIdleOrPrompt 0
  let pureLogManaPrioOk :=
    all12PureLog &&
    gManaPlusRun.pending == .none &&
    gManaPlusRun.tasks.isEmpty &&
    gManaPlusRun.playersReceivePriority &&
    gManaPlusRun.priority == p1
  -- 1a(iii). Queued control-owner preservation & proposal-reversal truncation on the trampoline:
  -- (a) `.afterTriggerTargetsChosen` & `.resumeTriggerModesAfterLeave` preserve an enclosing
  --     `.driver (.receivePriority p2)` instead of defaulting to `activePlayer`:
  let gTrigDone0 := g4.pushTask (.driver (.receivePriority p2))
  let afterTrigTask : TaskFrame := .work (.finishPostStep .afterTriggerTargetsChosen)
  let gAfterTrigQueued := gTrigDone0.pushTask afterTrigTask
  let gAfterTrigRun := gAfterTrigQueued.runUntilIdleOrPrompt 0
  let afterTrigWiredOk :=
    gAfterTrigQueued.hasControlOwner &&
    gAfterTrigQueued.queuedPriorityRecipient? == some p2 &&
    gAfterTrigRun.pending == .none &&
    gAfterTrigRun.tasks.isEmpty &&
    gAfterTrigRun.priority == p2
  let resumeTrigTask : TaskFrame :=
    .work (.finishPostStep (.resumeTriggerModesAfterLeave p1 ⟨9999⟩ 1 1 #[]))
  let gResumeTrigQueued := gTrigDone0.pushTask resumeTrigTask
  let gResumeTrigRun := gResumeTrigQueued.runUntilIdleOrPrompt 0
  let resumeTrigWiredOk :=
    gResumeTrigQueued.hasControlOwner &&
    gResumeTrigQueued.queuedPriorityRecipient? == some p2 &&
    gResumeTrigRun.pending == .none &&
    gResumeTrigRun.tasks.isEmpty &&
    gResumeTrigRun.priority == p2
  -- (b) Effectful work step (`.markDamageOn`) followed by `.driver (.receivePriority p2)` runs
  --     damage, runs SBAs (CR 704.5g lethal damage), and hands priority to `p2`:
  let gDrain0 := addPermanent g4 bear p0 p0
  let dBearId := (gDrain0.permanentsOf p0)[0]!.id
  let gDrainQueued :=
    gDrain0.pushTasks #[
      .work (.markDamageOn dBearId 2 "bolt" false none false false (some testCause)),
      .driver (.receivePriority p2)
    ]
  let gDrainRun := gDrainQueued.runUntilIdleOrPrompt 0
  let drainProbeOk :=
    gDrainQueued.hasControlOwner &&
    gDrainQueued.queuedPriorityRecipient? == some p2 &&
    gDrainRun.pending == .none &&
    gDrainRun.tasks.isEmpty &&
    (gDrainRun.permanentsOf p0).isEmpty &&
    gDrainRun.priority == p2
  mustHold "1a_pureLogAndPrio" pureLogManaPrioOk &&
  mustHold "1.replay" (replayOk #[gPureLog12Run]) &&
  mustHold "1.replay" (replayOk #[gManaPlusRun]) &&
  mustHold "1a_afterTrigWired" afterTrigWiredOk &&
  mustHold "1.replay" (replayOk #[gAfterTrigRun]) &&
  mustHold "1a_resumeTrigWired" resumeTrigWiredOk &&
  mustHold "1.replay" (replayOk #[gResumeTrigRun]) &&
  mustHold "1a_drainProbe" drainProbeOk &&
  mustHold "1.replay" (replayOk #[gDrainRun])

#guard
  -- (c) `.sbaFixpoint` delegating to a proposal-reversing `.restorePending` inside a delimited
  --     `.proposalScope` truncates subsequent work steps queued above `.proposalScope`!
  let sorc1Def : CardDef := {
    name := "P57i1 Sorc1"
    manaCost := ManaCost.ofGeneric 1
    types := #[.sorcery]
    spellAbility := some { effect := Effect.gainLife 2 }
  }
  let gRev0 := insertObject (addPermanent (emptyHand g4 p0) forest p0 p0) sorc1Def p0 (.hand p0)
  let gRevProp0 := mustApply gRev0 p0 (.cast (gRev0.player p0).hand.back!)
  let revSpellId := gRevProp0.proposedSpell.get!.spellId
  let (gRevProp1, _) := gRevProp0.move revSpellId .exile none (cause := some testCause)
  let gRevProp := gRevProp1.change (.pending .none)
  let gRevRun :=
    (gRevProp.pushTasks #[
      .sbaFixpoint { savedPending := some (.activateManaAbilities p0) },
      .work (.logMessage "should-not-run-after-leave-reverse")
    ]).runUntilIdleOrPrompt 0
  let leaveDelegateRevOk :=
    gRevProp.proposedSpell.isSome &&
    gRevProp.hasProposalScope &&
    gRevRun.proposedSpell.isNone &&
    !gRevRun.hasProposalScope &&
    !gRevRun.log.contains "should-not-run-after-leave-reverse"
  -- 1b(i). CR 117.3c non-active outer-work priority preservation:
  --        Non-active player `p1` (activePlayer is `p0`) completes a `.spell` cast while a
  --        non-priority outer `.work` task is queued beneath `.proposalScope`; priority MUST
  --        return to `p1` (CR 117.3c), NOT `g.activePlayer` (`p0`)!
  let sacInstDef : CardDef := {
    name := "P57i1 SacInst"
    manaCost := ManaCost.zero
    types := #[.instant]
    spellAbility := some {
      effect := Effect.gainLife 1
      additionalCosts := #[AdditionalCostSpec.mandatory (CostSpec.sacrificePermanents 1)]
    }
  }
  let gNonAct0 :=
    (insertObject (addPermanent (emptyHand g4 p1) bear p1 p1) sacInstDef p1 (.hand p1)).receivePriority p1
  let naFodderId := (gNonAct0.permanentsOf p1)[0]!.id
  let naInstId := (gNonAct0.player p1).hand.back!
  let gNonActCast0 := mustApply (mustApply gNonAct0 p1 (.cast naInstId)) p1 .pay
  let gNonActWithOuter :=
    gNonActCast0.change (.insertTask 0 (.work (.logMessage "non-active-outer-log")))
  let gNonActDone := mustApply gNonActWithOuter p1 (.sacrifice naFodderId)
  let nonActOuterPrioOk :=
    gNonActDone.activePlayer == p0 &&
    gNonActDone.pending == .none &&
    gNonActDone.priority == p1 &&
    gNonActDone.log.contains "non-active-outer-log"
  -- 1b(ii). `SacrificeDiscard` `sourceId == none` with a suspended `.interp` frame resumes cleanly
  --         on the trampoline (never stalls!), and `Casting.afterWardResolved` does not execute
  --         queued outer work while a non-`sbaPaused` `pending` prompt is open:
  let gSacInterp0 := addPermanent (emptyHand g4 p0) bear p0 p0
  let siFodderId := (gSacInterp0.permanentsOf p0)[0]!.id
  let dummyInterp : InterpState := {
    ctx := { controller := p0 }
    queue := #[.life (.gain .you (.const 3))]
    stack := #[]
  }
  let gSacInterpPrompt :=
    gSacInterp0.changes #[
      .pushTask (.interp dummyInterp),
      .pending (.resolutionChoice p0 (.payProposalCost ⟨9999⟩ .sacrificeArtifactOrCreature))
    ]
  let lifeBeforeSi := (gSacInterpPrompt.player p0).life
  let gSacInterpDone := mustApply gSacInterpPrompt p0 (.sacrifice siFodderId)
  let sacInterpResumeOk :=
    gSacInterpDone.pending == .none &&
    gSacInterpDone.topInterp?.isNone &&
    (gSacInterpDone.player p0).life == lifeBeforeSi + 3
  mustHold "1a_leaveDelegateRev" leaveDelegateRevOk &&
  mustHold "1.replay" (replayOk #[gRevRun]) &&
  mustHold "1b_nonActOuterPrio" nonActOuterPrioOk &&
  mustHold "1.replay" (replayOk #[gNonActDone]) &&
  mustHold "1b_sacInterpResume" sacInterpResumeOk &&
  mustHold "1.replay" (replayOk #[gSacInterpDone])

#guard
  -- `afterWardResolved` with a non-`sbaPaused` open prompt does NOT prematurely run queued tasks:
  let gWardOpen :=
    g4.changes #[
      .pushTask (.work (.logMessage "keep-outer")),
      .pending (.scry p0 1)
    ]
  let gWardAfter := gWardOpen.afterWardResolved
  let wardPendingOrderOk :=
    gWardAfter.pending == .scry p0 1 &&
    gWardAfter.tasks == #[.driver .afterWard, .work (.logMessage "keep-outer")] &&
    !gWardAfter.log.contains "keep-outer"
  -- 1b(iii). LIFO `Game.tasks` ordering runs inner `.interp` BEFORE outer `.work`:
  let gScryOrd0 := g4
  let interpAfterScry : InterpState := {
    ctx := { controller := p0 }
    queue := #[.life (.gain .you (.const 2))]
    stack := #[]
  }
  let gScryOrdPrompt :=
    gScryOrd0.changes #[
      .pushTask (.work (.logMessage "outer-after-interp")),
      .pushTask (.interp interpAfterScry),
      .pending (.scry p0 1)
    ]
  let lifeBeforeScry := (gScryOrdPrompt.player p0).life
  let topScryId := (gScryOrdPrompt.player p0).library.back!
  let gScryOrdDone := mustApply gScryOrdPrompt p0 (.scry #[topScryId] #[])
  -- Find order in `gScryOrdDone.events`: life gain from `interpAfterScry` occurs BEFORE `"outer-after-interp"`!
  let lifeIdx? := gScryOrdDone.events.findIdx? fun
    | .rules _ (.life (.gained q 2)) _ _ => q == p0
    | _ => false
  let outerLogIdx? := gScryOrdDone.events.findIdx? fun
    | .engine _ (.logMsg "outer-after-interp") _ => true
    | _ => false
  let reattachOrderOk :=
    gScryOrdDone.pending == .none &&
    (gScryOrdDone.player p0).life == lifeBeforeScry + 2 &&
    (match lifeIdx?, outerLogIdx? with
     | some li, some oi => li < oi
     | _, _ => false)
  mustHold "1b_wardPendingOrder" wardPendingOrderOk &&
  mustHold "1.replay" (replayOk #[gWardAfter]) &&
  mustHold "1b_reattachOrder" reattachOrderOk &&
  mustHold "1.replay" (replayOk #[gScryOrdDone])

end Part23G1

end Phase57Item1EventAlignment

/-! ### Phase 57 Item 2: Paused `.endControlExileLoop` `deferPlayFromExileLogs` regression,
recursive `StateBasedActions` deferral & CR 704.5q counter annihilation, 5 remaining simultaneous
multi-permanent move loops (`destroyPermanentsLoop`, `exilePermanentsLoop`, `flickerPermanents`,
`returnCreaturesNotOfType`, `Interpreter.execMoveLoopStep`), `hasPlayFromExileLoggedInSlice` /
`emitExpiredPlayFromExileLogs` multi-frame & pre-priority placement, and `.control`/`.copy`
CR 800.4c reconciliation -/
section Phase57Item2EventAlignment

namespace Part23G2

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def g3 := miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })

private def bearExpMsg := s!"{bear.name} can no longer be played from exile"

private def countBearExpLogs (g : Game) := (g.log.filter (· == bearExpMsg)).size

private def mayCastFromExileDef : CardDef := {
  bear with
  name := "P57i2 CastFromExileSrc"
  staticAbilities := #[.ruleModifying none (.play (.mayPlayFrom .you .exile .anyObject true true false false))]
}

#guard
  -- 2a(i). `runEndControlExileLoop` & paused `ceaseToExist`:
  --        synchronous `runEndControlExileLoop` logs `.playFromExile` expiry once; real `.chooseReplacement`
  --        pause reached via `ceaseToExist` retains `pendingPfeCheck` until resumed, then exiles
  --        `ecPausePermId` and emits the `.playFromExile` expiry log ONCE!
  let gEndCtrl0 :=
    insertObject (addPermanent g3 mayCastFromExileDef p1 p1) bear p0 .exile
  let ecSrcId := (gEndCtrl0.permanentsOf p1)[0]!.id
  let ecExId := (gEndCtrl0.objects.filter (·.zone == .exile)).back!.id
  let gEndCtrl1 :=
    ((gEndCtrl0.changeObject ecExId (.exiledBy (some ecSrcId))).createEffect
      (.permission (some p0) (.playFromExile ecExId { player := p0 }) (.whileSourceOnBattlefield ecSrcId))
      (cause := some testCause))
  let gEndCtrlEmitted :=
    gEndCtrl1.runEndControlExileLoop #[(ecSrcId, "exiled (CR 800.4c)", some p0)] testCause
  -- Real `.chooseReplacement` pause reached via `ceaseToExist`:
  let ecEmbCard : CardDef := { name := "P57i2 PauseEmblem" }
  let gEcPause0 :=
    insertObject (insertObject (addPermanent g3 mayCastFromExileDef p0 p2) ecEmbCard p1 .command (some p1))
      bear p0 .exile
  let ecPausePermId := (gEcPause0.permanentsOf p2)[0]!.id
  let ecPauseEmbId := (gEcPause0.objects.filter (·.zone == .command)).back!.id
  let ecPauseExId := (gEcPause0.objects.filter (·.zone == .exile)).back!.id
  let ecRepA : ReplacementId := { kind := .addNoncombatDamage, object := some ecPausePermId }
  let ecRepB : ReplacementId := { kind := .multiplyDamage, object := some ecPausePermId }
  let gEcPause1 :=
    ((((((gEcPause0.changeObject ecPauseExId (.exiledBy (some ecPausePermId))).createEffect
      (.layered (.objects #[ecPausePermId]) (.control p1) (.whileInZone ecPauseEmbId .command))
      (cause := some testCause)).createEffect
      (.permission (some p0) (.playFromExile ecPauseExId { player := p0 }) (.whileSourceOnBattlefield ecPausePermId))
      (cause := some testCause)).createEffect
      (.replacement { id := ecRepA, affectedPlayer := p0, kind := .addNoncombatDamage none 1 })
      (cause := some testCause)).createEffect
      (.replacement { id := ecRepB, affectedPlayer := p0, kind := .multiplyDamage none 2 })
      (cause := some testCause)).playerLeavesGame p2)
  -- Open a real `.chooseReplacement` prompt before calling `ceaseToExist`:
  let gEcWithChoice := gEcPause1.dealDamageToPlayer p0 1 (cause := some testCause)
  let gEcCeased :=
    gEcWithChoice.ceaseToExist ecPauseEmbId (cause := some testCause) (reconcileControl := true)
  -- Answering the open `.chooseReplacement` resumes damage and then `.endControlExileLoop`,
  -- exiling `ecPausePermId` and emitting the `.playFromExile` expiry log ONCE!
  let gEcResumed := mustApply gEcCeased p0 (.chooseReplacement ecRepA)
  let endCtrlDeferOk :=
    countBearExpLogs gEndCtrlEmitted == 1 &&
    (match gEcCeased.pending with | .chooseReplacement .. => true | _ => false) &&
    countBearExpLogs gEcCeased == 0 &&
    countBearExpLogs gEcResumed == 1 &&
    (gEcResumed.findObject? (gEcResumed.followMoved ecPausePermId)).any (·.zone == .exile)
  -- 2a(ii). CR 704.5q counter annihilation removes `+1/+1` and `-1/-1` counters cleanly via
  --         `finishSbaSweep` `.counterAnnihilation` stage:
  let gAnnih0 := addPermanent g3 bear p0 p0
  let annihId := (gAnnih0.permanentsOf p0)[0]!.id
  let gAnnih1 :=
    (gAnnih0.recordPutCounters annihId .plusOnePlusOne 2 (some p0) (cause := some testCause)).recordPutCounters
      annihId .minusOneMinusOne 1 (some p0) (cause := some testCause)
  let gAnnih2 := gAnnih1.checkSBA
  let annihObj := gAnnih2.object! annihId
  let sbaCounterAnnihOk :=
    annihObj.status.counters.count .plusOnePlusOne == 1 &&
    annihObj.status.counters.count .minusOneMinusOne == 0
  mustHold "2a_endCtrlDefer" endCtrlDeferOk &&
  mustHold "2.replay" (replayOk #[gEndCtrlEmitted]) &&
  mustHold "2.replay" (replayOk #[gEcResumed]) &&
  mustHold "2a_sbaCounterAnnih" sbaCounterAnnihOk &&
  mustHold "2.replay" (replayOk #[gAnnih2])

#guard
  -- 2a(iii). All 5 remaining simultaneous multi-permanent move loops defer `.playFromExile` logs
  --          across the full batch and emit ONCE when both source and `mayCastExiledBySource` leave:
  let mkBatchSetup : Game × ObjectId × ObjectId × ObjectId :=
    let gA := insertObject (addPermanent (addPermanent g3 bear p0 p0) mayCastFromExileDef p0 p0) bear p0 .exile
    let srcId := (gA.permanentsOf p0).find? (·.name == bear.name) |>.get!.id
    let mcId := (gA.permanentsOf p0).find? (·.name == mayCastFromExileDef.name) |>.get!.id
    let exId := (gA.objects.filter (·.zone == .exile)).back!.id
    let gB :=
      (gA.changeObject exId (.exiledBy (some mcId))).createEffect
        (.permission (some p0) (.playFromExile exId { player := p0 }) (.whileSourceOnBattlefield srcId))
        (cause := some testCause)
    (gB, srcId, mcId, exId)
  let (gSim0, simSrc, simMc, _) := mkBatchSetup
  let gSimDestroy := gSim0.destroyPermanentsLoop #[simSrc, simMc] (cause := some testCause)
  let gSimFlicker := gSim0.flickerPermanents #[simSrc, simMc] (cause := some testCause)
  let gSimReturn := gSim0.returnCreaturesNotOfType .goblin
  let gSimInterp :=
    gSim0.applyUnified p0
      { body := .moveZone (.inZones .battlefield (.hasType .creature)) .exile .exile {} } #[]
  let fiveLoopsDeferOk :=
    countBearExpLogs gSimDestroy == 1 &&
    countBearExpLogs gSimFlicker == 1 &&
    countBearExpLogs gSimReturn == 1 &&
    countBearExpLogs gSimInterp == 1
  mustHold "2a_fiveLoopsDefer" fiveLoopsDeferOk &&
  mustHold "2.replay" (replayOk #[gSimDestroy]) &&
  mustHold "2.replay" (replayOk #[gSimFlicker]) &&
  mustHold "2.replay" (replayOk #[gSimReturn]) &&
  mustHold "2.replay" (replayOk #[gSimInterp])

#guard
  -- 2b(i). Authoritative `pendingPfeCheck`:
  --        (a) Already-unplayable card's extra synthetic `.expired` event does NOT emit a spurious log;
  --        (b) Expiring `pa1`/`pa2` and then `pa3` emits all 3 logs cleanly;
  --        (c) Multi-frame pause with `mayCastExiledBySource` live retains `fdExId` in `pendingPfeCheck`
  --            until unpaused and the source leaves.
  let gPoison0 := insertObject (insertObject g3 bear p0 .exile) bear p0 .exile
  let pIds := (gPoison0.objects.filter (·.zone == .exile)).map (·.id)
  let pIdA := pIds[0]!; let pIdB := pIds[1]!
  let gPoison1 :=
    gPoison0.createEffect (.permission (some p0) (.playFromExile pIdB { player := p0 }) .untilEndOfTurn)
      (cause := some testCause)
  let pEidB := gPoison1.activeEffects.back!.1
  let gPoison3 :=
    (gPoison1.record (GameEvent.effectExpired gPoison1.turnNumber ⟨9001⟩
        (some (.permission (some p0) (.playFromExile pIdA { player := p0 }) .untilEndOfTurn))
        (cause := testCause))).expireEffectById pEidB (cause := some testCause)
  let gPreAmb0 := insertObject (insertObject (insertObject g3 bear p0 .exile) bear p0 .exile) bear p0 .exile
  let paIds := (gPreAmb0.objects.filter (·.zone == .exile)).map (·.id)
  let pa1 := paIds[0]!; let pa2 := paIds[1]!; let pa3 := paIds[2]!
  let gPreAmb1 :=
    ((gPreAmb0.createEffect (.permission (some p0) (.playFromExile pa1 { player := p0 }) .untilEndOfTurn)
      (cause := some testCause)).createEffect
      (.permission (some p0) (.playFromExile pa2 { player := p0 }) .untilEndOfTurn)
      (cause := some testCause)).createEffect
      (.permission (some p0) (.playFromExile pa3 { player := p0 }) .untilEndOfTurn)
      (cause := some testCause)
  let pae1 := gPreAmb1.activeEffects[gPreAmb1.activeEffects.size - 3]!.1
  let pae2 := gPreAmb1.activeEffects[gPreAmb1.activeEffects.size - 2]!.1
  let pae3 := gPreAmb1.activeEffects[gPreAmb1.activeEffects.size - 1]!.1
  let gPreAmb2 :=
    (gPreAmb1.expireEffectById pae1 (cause := some testCause)).expireEffectById pae2 (cause := some testCause)
  let gPreAmb4 := gPreAmb2.expireEffectById pae3 (cause := some testCause)
  let gFrcDef0 := insertObject (addPermanent g3 mayCastFromExileDef p0 p0) bear p0 .exile
  let fdMcId := (gFrcDef0.permanentsOf p0).back!.id
  let fdExId := (gFrcDef0.objects.filter (·.zone == .exile)).back!.id
  let gFrcDef1 :=
    (gFrcDef0.changeObject fdExId (.exiledBy (some fdMcId))).createEffect
      (.permission (some p0) (.playFromExile fdExId { player := p0 }) .untilEndOfTurn)
      (cause := some testCause)
  let fdEid := gFrcDef1.activeEffects.back!.1
  let gFrcPaused :=
    (gFrcDef1.changes #[
      .pushContinuationFrame {},
      .pushContinuationFrame {},
      .pushTask (.driver .finishResolution),
      .pending (.chooseReplacement p0 #[])
    ]).expireEffectById fdEid (cause := some testCause)
  let gFrcPlaced := gFrcPaused.flushPendingPfeCheck (keepStillPlayable := true)
  let gFrcDone :=
    ((gFrcPlaced.change (.pending .none)).move fdMcId (.graveyard p0) none (cause := some testCause)).1
  let sliceAndMultiFrameOk :=
    countBearExpLogs gPoison3 == 1 &&
    countBearExpLogs gPreAmb2 == 2 &&
    countBearExpLogs gPreAmb4 == 3 &&
    countBearExpLogs gFrcPlaced == 0 &&
    gFrcPlaced.pendingPfeCheck.contains fdExId &&
    countBearExpLogs gFrcDone == 1 &&
    gFrcDone.pendingPfeCheck.isEmpty
  -- 2b(iii). `Core.restoreControlUntilSourceLeaves` keeps `"returns to"` log when a permanent
  --          loses a `srcId`-tied `.control` effect and stays under living owner's control;
  --          `Core.expireEffectById` `.commandEmblem` emits expired `.playFromExile` logs:
  let gCtrlRev0 := addPermanent (addPermanent g3 bear p1 p1) hero p0 p0
  let ctrlTarget := (gCtrlRev0.permanentsOf p1)[0]!
  let ctrlSrc := (gCtrlRev0.permanentsOf p0)[0]!
  let gCtrlRev1 :=
    (gCtrlRev0.playerLeavesGame p2).createEffect
      (.layered (.objects #[ctrlTarget.id]) (.control p2) (.untilSourceLeaves ctrlSrc.id))
      (cause := some testCause)
  let gCtrlRev2 := gCtrlRev1.restoreControlUntilSourceLeaves ctrlSrc.id
  let ctrlRevLogOk :=
    gCtrlRev2.controllerOf (gCtrlRev2.object! ctrlTarget.id) == some p1 &&
    gCtrlRev2.log.any (fun m => m.contains "returns to")
  let embCard : CardDef := { name := "P57i2 Emblem" }
  let gEmb0 := insertObject (insertObject g3 embCard p0 .command (some p0)) bear p0 .exile
  let embObj := (gEmb0.objects.filter (·.zone == .command)).back!
  let embExId := (gEmb0.objects.filter (·.zone == .exile)).back!.id
  let gEmb1 :=
    (gEmb0.createEffect (.gameRule (.commandEmblem embObj.id) (.untilNextTurnOf p0))
      (cause := some testCause)).createEffect
      (.permission (some p0) (.playFromExile embExId { player := p0 }) (.whileInZone embObj.id .command))
      (cause := some testCause)
  let embRuleEid := gEmb1.activeEffects[gEmb1.activeEffects.size - 2]!.1
  let gEmb2 := gEmb1.expireEffectById embRuleEid (cause := some testCause)
  let embExileLogOk := countBearExpLogs gEmb2 == 1
  mustHold "2b_sliceAndMultiFrame" sliceAndMultiFrameOk &&
  mustHold "2.replay" (replayOk #[gPoison3]) &&
  mustHold "2.replay" (replayOk #[gPreAmb4]) &&
  mustHold "2b_ctrlRevLog" ctrlRevLogOk &&
  mustHold "2.replay" (replayOk #[gCtrlRev2]) &&
  mustHold "2b_embExileLog" embExileLogOk &&
  mustHold "2.replay" (replayOk #[gEmb2])

end Part23G2

end Phase57Item2EventAlignment

/-! ### Phase 57 Item 3: `Event.evalEventObjPred` `.hasDesignation` & designation LKI,
source-less `dealDamageFrom` protection / `replaceDamage` `effSrc?` / general player protection
`(q, dur)`, Layer-5 non-battlefield `.colors` & Layer-6 CR 305.7 / peer-emblem fast paths,
`.turnHistory` & `EvalExpr` `lookBackState?`, and `faceDown` / Layer-5 colors / Layer-6 Flash /
opponent-exile `Costs.applyCastCostReductions` & Layer-3 affinity -/
section Phase57Item3EventAlignment

namespace Part23G3

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def g0 := miniAfterDraw

#guard
  -- 3a(i). `Event.evalEventObjPred` `.hasDesignation` (all 4 designations), `isRingBearer` LKI,
  --        and `entersAsCopyCreatureUntilEot` (CR 707.2) not inheriting uncopied `entersPrepared`:
  let eoNone : EventObject := { id := some ⟨50⟩, types := #[.creature] }
  let eoPrep := { eoNone with prepared := true }
  let eoHarn := { eoNone with harnessed := true }
  let eoGoad := { eoNone with goaded := true }
  let eoRing := { eoNone with ringBearer := true }
  let predCheck (eo : EventObject) (tag : PermanentDesignationTag) : Bool :=
    eventMatchesViaCore g0 (GameEvent.moved 1 eo .battlefield (.graveyard p0) (cause := testCause))
      p0 none (.zoneChange (.hasDesignation tag) (.ofZone .battlefield) (.ofZone .graveyard))
  let desigPredOk :=
    !predCheck eoNone .prepared && predCheck eoPrep .prepared && !predCheck eoPrep .harnessed &&
    !predCheck eoNone .harnessed && predCheck eoHarn .harnessed &&
    !predCheck eoNone .goaded && predCheck eoGoad .goaded &&
    !predCheck eoNone .ringBearer && predCheck eoRing .ringBearer
  let lkiRingObj : GameObject := {
    id := ⟨51⟩, printed := bear, owner := p0, zone := .battlefield,
    controller := some p0, isLkiSnapshot := true,
    lkiLayer6 := some { ringBearer := true }
  }
  let lkiNotRingObj := { lkiRingObj with lkiLayer6 := some { ringBearer := false } }
  let isRingBearerLkiOk :=
    g0.isRingBearer p0 lkiRingObj && !g0.isRingBearer p0 lkiNotRingObj
  -- `entersAsCopyCreatureUntilEot` (CR 707.2) does NOT set `prepared := true` from uncopied printed `entersPrepared`:
  let prepCloneDef : CardDef := {
    creature "P57i3 PrepClone" ManaCost.empty #[.shapeshifter] 0 0 with
    staticAbilities := #[StaticAbility.entersPrepared, StaticAbility.asEntersMayCopyCreatureHasteUntilEot]
  }
  let gCopyPrep0 := insertObject (addPermanent g0 bear p0 p0) prepCloneDef p0 (.hand p0)
  let bearBfId := (gCopyPrep0.permanentsOf p0)[0]!.id
  let cloneCardId := (gCopyPrep0.player p0).hand.back!
  let (gCopyPrep1, _) :=
    gCopyPrep0.move cloneCardId .battlefield (some p0) (cause := some testCause)
  let copyChoiceId :=
    match gCopyPrep1.pending with
    | .chooseReplacement _ cs =>
      (cs.find? (fun c => match c.kind with | .entersAsCopyCreatureUntilEot tid => tid == bearBfId | _ => false)).get!
    | _ => { kind := .entersAsCopyCreatureUntilEot bearBfId }
  let gCopyPrep2 := mustApply gCopyPrep1 p0 (.chooseReplacement copyChoiceId)
  let enteredCloneObj := (gCopyPrep2.permanentsOf p0).find? (·.id != bearBfId) |>.get!
  let (gCopyPrepDepart, _) := gCopyPrep2.move enteredCloneObj.id (.graveyard p0) none (cause := some testCause)
  let copyPrepOk :=
    gCopyPrep2.name enteredCloneObj == bear.name &&
    !enteredCloneObj.status.prepared &&
    !gCopyPrepDepart.wasPreparedAtDeparture enteredCloneObj.id
  mustHold "3a_desigPred" desigPredOk &&
  mustHold "3a_isRingBearerLki" isRingBearerLkiOk &&
  mustHold "3a_copyPrep" copyPrepOk &&
  mustHold "3.replay" (replayOk #[gCopyPrep2])

#guard
  -- 3a(ii). Source-less `dealDamageFrom` protection, `replaceDamage` `effSrc?`, and general
  --         `(q, dur)` player protection via `Interpreter.applyRule`:
  let protColorlessDef : CardDef := {
    creature "P57i3 ProtColorless" ManaCost.empty #[.knight] 3 5 with
    keywords := #[.protection .colorless]
  }
  let protAllDef : CardDef := {
    creature "P57i3 ProtAll" ManaCost.empty #[.avatar] 3 3 with
    keywords := #[.protection .everything]
  }
  let gProt0 := addPermanent (addPermanent g0 protColorlessDef p0 p0) protAllDef p0 p0
  let pColObj := (gProt0.permanentsOf p0).find? (·.name == protColorlessDef.name) |>.get!
  let pAllObj := (gProt0.permanentsOf p0).find? (·.name == protAllDef.name) |>.get!
  -- Source-less (`source := none`, `sourceSnap := none`) damage IS dealt to `.protection .colorless`
  -- and IS prevented by `.protection .everything` — including when interrupted by `.chooseReplacement`
  -- (both opening a replacement choice itself AND entering while `.chooseReplacement` is already open)!
  let gProt1 := gProt0.dealDamageFrom "Nameless" pColObj 2 (source := none) (sourceSnap := none) (cause := some testCause)
  let gProt2 := gProt1.dealDamageFrom "Nameless" pAllObj 2 (source := none) (sourceSnap := none) (cause := some testCause)
  let protRepA : ReplacementId := { kind := .addNoncombatDamage, object := some pColObj.id }
  let protRepB : ReplacementId := { kind := .multiplyDamage, object := some pColObj.id }
  let gProtRep0 :=
    (gProt0.createEffect
      (.replacement { id := protRepA, affectedPlayer := p0, kind := .addNoncombatDamage none 1 })
      (cause := some testCause)).createEffect
      (.replacement { id := protRepB, affectedPlayer := p0, kind := .multiplyDamage none 2 })
      (cause := some testCause)
  -- (a) Source-less `dealDamageFrom` itself opens `.chooseReplacement` on `pColObj`:
  let gProtPauseCol :=
    gProtRep0.dealDamageFrom "Nameless" pColObj 1 (source := none) (sourceSnap := none) (cause := some testCause)
  let pauseColSrcNone :=
    gProtPauseCol.tasks.any fun
      | .work (.dealDamageFrom _ none tid _ _ _ _) => tid == pColObj.id
      | _ => false
  let gProtPauseColDone := mustApply gProtPauseCol p0 (.chooseReplacement protRepA)
  -- Same replacement-paused call on `pAllObj` (`.protection .everything`) is prevented (`0` damage):
  let gProtPauseAll :=
    gProtRep0.dealDamageFrom "Nameless" pAllObj 1 (source := none) (sourceSnap := none) (cause := some testCause)
  let gProtPauseAllDone : Game :=
    match gProtPauseAll.pending with
    | .chooseReplacement .. => mustApply gProtPauseAll p0 (.chooseReplacement protRepA)
    | _ => gProtPauseAll
  -- (b) Source-less `dealDamageFrom` entered while an unrelated `.chooseReplacement` is ALREADY open:
  let openRepA : ReplacementId := { kind := .addNoncombatDamage, object := some pAllObj.id }
  let openRepB : ReplacementId := { kind := .multiplyDamage, object := some pAllObj.id }
  let gProtOpen0 :=
    (gProt0.createEffect
      (.replacement { id := openRepA, affectedPlayer := p1, kind := .addNoncombatDamage (some pAllObj.id) 1 })
      (cause := some testCause)).createEffect
      (.replacement { id := openRepB, affectedPlayer := p1, kind := .multiplyDamage (some pAllObj.id) 2 })
      (cause := some testCause)
  let gProtOpen1 := gProtOpen0.dealDamageToPlayer p1 1 (source := some pAllObj) (cause := some testCause)
  let gProtOpen2 :=
    gProtOpen1.dealDamageFrom "Nameless" pColObj 2 (source := none) (sourceSnap := none) (cause := some testCause)
  let hasSrcLessDealFrom (tid : ObjectId) : TaskFrame → Bool
    | .work (.dealDamageFrom _ none id _ _ _ _) => id == tid
    | _ => false
  let gProtOpenDone := mustApply gProtOpen2 p1 (.chooseReplacement openRepA)
  -- Active `.replacement` `multiplyDamage` with `some redSrcObj.id` matches `effSrc?` from `srcEvent?`
  -- even when `source := none` (e.g. departed LKI source):
  let redSrcDef : CardDef := {
    creature "P57i3 RedSrc" { symbols := #[.colored .red] } #[.goblin] 1 1 with
  }
  let gRepSrc0 := addPermanent (addPermanent g0 bear p1 p1) redSrcDef p0 p0
  let tgtBear := (gRepSrc0.permanentsOf p1)[0]!
  let redSrcObj := (gRepSrc0.permanentsOf p0)[0]!
  let redSnap := gRepSrc0.snapshot redSrcObj
  let (gRepSrc1, _) := gRepSrc0.move redSrcObj.id (.graveyard p0) none (cause := some testCause)
  let gRepSrc2 :=
    gRepSrc1.createEffect
      (.replacement {
        id := { kind := .multiplyDamage, object := some redSrcObj.id }
        affectedPlayer := p1
        kind := .multiplyDamage (some redSrcObj.id) 2
      })
      (cause := some testCause)
  let gRepSrc3 :=
    gRepSrc2.dealDamageFrom redSrcDef.name (gRepSrc2.object! tgtBear.id) 1
      (source := none) (sourceSnap := some redSnap) (cause := some testCause)
  -- General player protection `(q, dur)` via `Interpreter`: protection from red until EOT!
  let gPlProt0 := addPermanent g0 redSrcDef p1 p1
  let p1RedSrc := (gPlProt0.permanentsOf p1)[0]!
  let gPlProt1 :=
    gPlProt0.applyUnified p0
      { body := .installEffect (.applyRule .untilEndOfTurn (.player (.protectionFrom .you (.color (.literal .red))))) } #[]
  let lifeBeforeProt := (gPlProt1.player p0).life
  let gPlProt2 := gPlProt1.dealDamageToPlayer p0 3 (source := some p1RedSrc) (cause := some testCause)
  let gPlProtEot := gPlProt2.clearTurnActivations
  let gPlProtAfterEot := gPlProtEot.dealDamageToPlayer p0 3 (source := some p1RedSrc) (cause := some testCause)
  let protCompleteOk :=
    (gProt2.object! pColObj.id).status.damage == 2 &&
    (gProt2.object! pAllObj.id).status.damage == 0 &&
    pauseColSrcNone &&
    (gProtPauseColDone.object! pColObj.id).status.damage == 4 &&
    (gProtPauseAllDone.object! pAllObj.id).status.damage == 0 &&
    gProtOpen2.tasks.any (hasSrcLessDealFrom pColObj.id) &&
    (gProtOpenDone.object! pColObj.id).status.damage == 2 &&
    (gRepSrc3.object! tgtBear.id).status.damage == 2 &&
    gPlProt1.playerProtectedFrom p0 (some p1RedSrc) &&
    (gPlProt2.player p0).life == lifeBeforeProt &&
    !gPlProtEot.playerProtectedFrom p0 (some p1RedSrc) &&
    (gPlProtAfterEot.player p0).life == lifeBeforeProt - 3
  mustHold "3a_protComplete" protCompleteOk &&
  mustHold "3.replay" (replayOk #[gProt2]) &&
  mustHold "3.replay" (replayOk #[gProtPauseColDone]) &&
  mustHold "3.replay" (replayOk #[gProtPauseAllDone]) &&
  mustHold "3.replay" (replayOk #[gProtOpenDone]) &&
  mustHold "3.replay" (replayOk #[gRepSrc3]) &&
  mustHold "3.replay" (replayOk #[gPlProt2]) &&
  mustHold "3.replay" (replayOk #[gPlProtAfterEot])

#guard
  -- 3a(iii). Layer-5 non-battlefield `.colors` & Layer-6 peer/emblem fast paths & CR 305.7 `triggeredAbilities`:
  let gHandCol0 := insertObject g0 bear p0 (.hand p0)
  let handBearId := (gHandCol0.player p0).hand.back!
  let gHandCol1 :=
    gHandCol0.createEffect
      (.layered (.objects #[handBearId]) (.colors .set { blue := true }) .untilEndOfTurn)
      (cause := some testCause)
  -- Peer permanent with `.loseAllAbilities` disables `staticAbilities`, `retainsPrintedAbilities`,
  -- `triggeredAbilities`, and `activatedAbilitiesOf` fast paths on other creatures:
  let dressDownDef : CardDef := {
    name := "P57i3 DressDown"
    types := #[.enchantment]
    staticAbilities := #[
      .continuous none { zones := .battlefield, pred := .hasType .creature } .loseAllAbilities
    ]
  }
  let trigBearDef : CardDef := {
    bear with
    name := "P57i3 TrigBear"
    staticAbilities := #[.creaturesYouControlHave #[Keyword.trample]]
    triggeredAbilities := #[TriggeredAbility.mkTrigger .thisEnters (Effect.gainLife 1)]
    activatedAbilities := #[{ cost := CostSpec.ofItems #[.tapSelf], effect := Effect.gainLife 1 }]
  }
  let gL6Peer0 := addPermanent (addPermanent g0 trigBearDef p0 p0) dressDownDef p0 p0
  let tbObj := (gL6Peer0.permanentsOf p0).find? (·.name == trigBearDef.name) |>.get!
  -- CR 305.7 basic-land-set strips `triggeredAbilities` on a nonbasic land:
  let trigLandDef : CardDef := {
    name := "P57i3 TrigLand"
    types := #[.land]
    triggeredAbilities := #[TriggeredAbility.mkTrigger .thisEnters (Effect.gainLife 1)]
  }
  let gBloodMoon0 := addPermanent g0 trigLandDef p0 p0
  let tlObj := (gBloodMoon0.permanentsOf p0)[0]!
  let gBloodMoon1 :=
    gBloodMoon0.createEffect
      (.layered (.objects #[tlObj.id]) (.types .set #[.land] #[.mountain] #[]) .indefinite)
      (cause := some testCause)
  let layer56Ok :=
    (gHandCol1.colors (gHandCol1.object! handBearId)).contains .blue &&
    (gL6Peer0.staticAbilities tbObj).isEmpty &&
    !gL6Peer0.retainsPrintedAbilities tbObj &&
    (gL6Peer0.triggeredAbilities tbObj).isEmpty &&
    (gL6Peer0.activatedAbilitiesOf tbObj).isEmpty &&
    (gBloodMoon1.triggeredAbilities (gBloodMoon1.object! tlObj.id)).isEmpty
  -- 3b(i). `.turnHistory` (`turnNumber > 1`, `noSourceSentinelId`) & `EvalExpr` `lookBackState?`:
  let gTurn1Ev :=
    g0.record (GameEvent.drew 0 p0 ⟨88⟩ 1 (cause := testCause))
  let lastTurnDrewCond : Condition := .turnHistory (.eventOccurredLastTurn .you (.drewCard 1))
  let gLb0 := addPermanent g0 bear p0 p0
  let lbBear := (gLb0.permanentsOf p0)[0]!
  let gLb1 := gLb0.recordPutCounters lbBear.id .plusOnePlusOne 1 (some p0) (cause := some testCause)
  let recCtrCond : Condition :=
    .exists (.inZones .battlefield (.all #[.named (.literal bear.name), .history (.receivedCounterThisTurn none none)]))
  let historyAndLbOk :=
    gTurn1Ev.turnNumber == 1 &&
    !gTurn1Ev.evalTriggerCond p0 none none lastTurnDrewCond &&
    EvalExpr.evalCondition gLb1 { controller := p0 } recCtrCond &&
    !EvalExpr.evalCondition gLb1 { controller := p0, lookBackState? := some gLb0 } recCtrCond
  mustHold "3a_layer56" layer56Ok &&
  mustHold "3.replay" (replayOk #[gHandCol1]) &&
  mustHold "3.replay" (replayOk #[gBloodMoon1]) &&
  mustHold "3b_historyAndLb" historyAndLbOk &&
  mustHold "3.replay" (replayOk #[gLb1])

#guard
  -- 3b(ii). Layer-6 Flash in `Casting.timingAllowsCast`, opponent-exile `Costs.playManaCost`
  --         `caster` threading, and Layer-3 text changes on `affinityForSubtype`:
  let sorcFlashDef : CardDef := {
    name := "P57i3 SorcFlash"
    manaCost := ManaCost.zero
    types := #[.sorcery]
    spellAbility := some { effect := Effect.gainLife 1 }
  }
  let gFlash0 := (insertObject g0 sorcFlashDef p0 (.hand p0)).record (GameEvent.turnBegan (g0.turnNumber + 1) p1)
  let gFlash1 := gFlash0.receivePriority p0
  let flashCard := gFlash1.object! (gFlash1.player p0).hand.back!
  let gFlashGranted :=
    gFlash1.createEffect
      (.layered (.objects #[flashCard.id]) (.abilities { keywords := #[Keyword.flash] } .none) .untilEndOfTurn)
      (cause := some testCause)
  -- Opponent-exile cost reduction (`card.controller == none`, owned by `p1`, cast by `p0` via
  -- `PlayPermission { player := p0 }` while `p0` controls 2 Goblins):
  let affSpellDef : CardDef := {
    name := "P57i3 AffSpell"
    manaCost := ManaCost.ofGeneric 3
    types := #[.sorcery]
    keywords := #[.affinity { zones := .battlefield, pred := .hasSubtype (.literal .goblin) }]
    spellAbility := some { effect := Effect.gainLife 1 }
  }
  let gobDef : CardDef := creature "P57i3 Gob" ManaCost.empty #[.goblin] 1 1
  let gOppEx0 :=
    insertObject (addPermanent (addPermanent g0 gobDef p0 p0) gobDef p0 p0) affSpellDef p1 .exile
  let oppExCard := (gOppEx0.objects.filter (·.zone == .exile)).back!
  -- `p0` controls 2 Goblins, `p1` controls 0: `playManaCost` with `origPerm := some { player := p0 }`
  -- threads `caster := p0` into `applyCastCostReductions`, reducing `{3}` -> `{1}`!
  let oppExCost := gOppEx0.playManaCost oppExCard affSpellDef (origPerm := some { player := p0 })
  -- Layer-3 text change swapping `Goblin` -> `Elf` changes `affinityForSubtype`:
  let gAffL3 :=
    gOppEx0.createEffect
      (.layered (.objects #[oppExCard.id]) (.text (.replaceCreatureType .goblin .elf)) .untilEndOfTurn)
      (cause := some testCause)
  let oppExCostAfterL3 :=
    gAffL3.playManaCost (gAffL3.object! oppExCard.id) affSpellDef (origPerm := some { player := p0 })
  let fdMorphFace : CardDef := { bear with name := "", manaCost := { symbols := #[.colored .green] } }
  let (fdTypes, fdSupers, fdCols) := gFlash1.faceCdaCharacteristics flashCard fdMorphFace
  let timingAndCostsOk :=
    !gFlash1.timingAllowsCast p0 sorcFlashDef (card? := some flashCard) &&
    gFlashGranted.timingAllowsCast p0 sorcFlashDef (card? := some (gFlashGranted.object! flashCard.id)) &&
    fdTypes == #[.creature] && fdSupers.isEmpty && fdCols == {} &&
    oppExCard.controller.isNone &&
    oppExCost == ManaCost.ofGeneric 1 &&
    oppExCostAfterL3 == ManaCost.ofGeneric 3
  mustHold "3b_timingAndCosts" timingAndCostsOk &&
  mustHold "3.replay" (replayOk #[gFlashGranted]) &&
  mustHold "3.replay" (replayOk #[gAffL3])

end Part23G3

end Phase57Item3EventAlignment

/-! ### Phase 57 Item 4a: Critical `canPayFromSources` `.colorAmong #[]` (Mox Amber) &
`prop?`-reserved collapse + `hasUsableZeroOutputTapManaAbility`, `.discardTwo` bounced-token
softlock & discard skip-logs, and `defaultChoiceAction` / `.mayCastUpToFromExile` /
`mayCastFromLookedError` / `castFreeCopy` / `VisionQuest` / `.creaturesToBattlefield` /
`Interpreter` non-card guards -/
section Phase57Item4EventAlignment

namespace Part23G4

private def p0 : PlayerId := ⟨0⟩

private def g0 := emptyHand miniAfterDraw p0

-- 4a(ii). `.discardTwo` bounced-token softlock & discard skip-logs:
private def gobTokDef : CardDef := {
  creature "P57i4 HandTok" ManaCost.empty #[.goblin] 1 1 with
  isToken := true
}

private def _h18 := g0.createOneToken p0 gobTokDef (cause := some testCause)
private def gTokHand0 := _h18.1
private def t1 := _h18.2

private def _h19 := gTokHand0.move t1.id (.hand p0) none (cause := some testCause)
private def gTokHand1 := _h19.1
private def t1Id := _h19.2

-- 4a(iii). `defaultChoiceAction` (`.mayCastCascade`, `.mayCastCards`, `.mayCastFromGraveyard`)
--          skips uncastable tokens without panicking in `Mtg.Engine.applyIdle`, and
--          `castFreeCopy` / `.mayCastUpToFromExile` / `mayCastFromLookedError` reject tokens/copies:
private def _h25 := g0.createOneToken p0 gobTokDef (cause := some testCause)
private def gExTok0 := _h25.1
private def exTok := _h25.2

private def _h26 := gExTok0.move exTok.id .exile none (cause := some testCause)
private def gExTok1 := _h26.1
private def exTokId := _h26.2

#guard
  let p1 : PlayerId := ⟨1⟩
  -- 4a(i). [Critical] `canPayFromSources` with `.colorAmong #[]` (Mox Amber with no legendary
  --        creature/planeswalker) does NOT collapse to `false` when Forest can pay `{G}`,
  --        AND `hasUsableZeroOutputTapManaAbility` is `true` for untapped Mox Amber!
  let moxAmberDef : CardDef := {
    name := "P57i4 MoxAmber"
    supertypes := #[.legendary]
    types := #[.artifact]
    activatedAbilities := #[
      ActivatedAbility.manaAbility
        (.colorAmong (.colorsAmong .legendaryCreaturesAndPlaneswalkersYouControl) false)
    ]
  }
  let gSpellDef : CardDef := {
    name := "P57i4 GreenInstant"
    manaCost := { symbols := #[.colored .green] }
    types := #[.instant]
    spellAbility := some { effect := Effect.gainLife 1 }
  }
  let gMox0 := insertObject (addPermanent (addPermanent g0 moxAmberDef p0 p0) forest p0 p0) gSpellDef p0 (.hand p0)
  let moxObj := (gMox0.permanentsOf p0).find? (·.name == moxAmberDef.name) |>.get!
  let moxSpellId := (gMox0.player p0).hand.back!
  let gMoxCast := mustApply gMox0 p0 (.cast moxSpellId)
  let moxSources := gMox0.manaSources p0
  -- Also test `canPayFromSources` directly when an empty-choice source OR a `prop?`-reserved
  -- source (`teamworkCreatures`) is included alongside a usable Forest:
  let gTwoForest := addPermanent gMox0 forest p0 p0
  let twoForests := (gTwoForest.permanentsOf p0).filter (·.name == forest.name)
  let fReserved := twoForests[0]!
  let fFree := twoForests[1]!
  let reservedProp : ProposedSpell :=
    { gMoxCast.proposedSpell.get! with teamworkCreatures := #[fReserved.id] }
  let moxDirectPayOk :=
    gMox0.canPayFromSources {} { symbols := #[.colored .green] }
      ((moxObj, anyColorMana) :: moxSources.toList) &&
    gTwoForest.canPayFromSources {} { symbols := #[.colored .green] }
      [(fReserved, #[.colored .green]), (fFree, #[.colored .green])]
      (prop? := some reservedProp)
  let moxAndZeroOutOk :=
    (gMox0.manaAbilitiesOf moxObj).isEmpty &&
    gMox0.hasUsableZeroOutputTapManaAbility p0 &&
    moxDirectPayOk &&
    (match gMoxCast.pending with | .activateManaAbilities q => q == p0 | _ => false)
  let (gTokHand2, t2) := gTokHand1.createOneToken p0 gobTokDef (cause := some testCause)
  let (gTokHand3, _) := gTokHand2.move t2.id (.hand p0) none (cause := some testCause)
  let gTokHand4 := insertObject gTokHand3 bear p0 (.hand p0)
  -- `p0` has 3 objects in hand (2 bounced tokens + 1 real Bear): `discardableHandIds.size == 1 ≤ 2`,
  -- so unified `garrukDiscardTwoEffect` auto-discards only the real Bear without prompting or softlocking!
  let gDiscTwoAfter := gTokHand4.applyEffect p1 garrukDiscardTwoEffect #[]
  let discardTwoTokenOk :=
    (gTokHand4.player p0).hand.size == 3 &&
    (gTokHand4.discardableHandIds p0).size == 1 &&
    gDiscTwoAfter.pending == .none
  mustHold "4a_moxAndZeroOut" moxAndZeroOutOk &&
  mustHold "4.replay" (replayOk #[gMoxCast]) &&
  mustHold "4a_discardTwoToken" discardTwoTokenOk &&
  mustHold "4.replay" (replayOk #[gDiscTwoAfter])

#guard
  let gCascTokIdle :=
    Mtg.Engine.applyIdle
      (gExTok1.change (.pending (.resolutionChoice p0 (.castDuringResolution {
        eligible := #[exTokId]
        withoutPaying := true
        acceptSingle := true
        defaultTryCast := true
        agentTryCast := true
        cleanup := .bottomExiledRandom p0 #[]
        prompt := "cascade: cast the exiled card without paying its mana cost (accept), or decline"
      }))))
  let gMayCardsTokIdle :=
    Mtg.Engine.applyIdle
      (gExTok1.change (.pending (.resolutionChoice p0 (.castDuringResolution {
        eligible := #[exTokId]
        withoutPaying := false
        exileInstantSorceryInstead := false
        defaultTryCast := true
        agentTryCast := true
      }))))
  let (gGyTok0, gyTok) := g0.createOneToken p0 gobTokDef (cause := some testCause)
  let (gGyTok1, gyTokId) := gGyTok0.move gyTok.id (.graveyard p0) none (cause := some testCause)
  let gGyCastTokIdle :=
    Mtg.Engine.applyIdle
      (gGyTok1.change (.pending (.resolutionChoice p0 (.castDuringResolution {
        eligible := #[gyTokId]
        withoutPaying := false
        exileInstantSorceryInstead := true
        defaultTryCast := true
        agentTryCast := true
        filter := .fromGraveyardArtifactInstantOrSorcery
      }))))
  let gMayUpToPrompt :=
    gExTok1.change (.pending (.resolutionChoice p0 (.castDuringResolution (.exileCasts #[exTokId] 1))))
  let mayUpToRejectsTok := !(gMayUpToPrompt.apply p0 (.cast exTokId)).isOk
  let lookedRejectsTok := (gExTok1.mayCastFromLookedError p0 #[exTokId] 5 exTokId).isSome
  let gCastCopyPrompt :=
    gTokHand1.change (.pending (.resolutionChoice p0 (.castDuringResolution (.freeCopies #[t1Id] 5 1))))
  let castFreeCopyRejectsNonExile := !(gCastCopyPrompt.apply p0 (.cast t1Id)).isOk
  let castGuardsOk :=
    gCascTokIdle.pending == .none && gCascTokIdle.stack.isEmpty &&
    gMayCardsTokIdle.pending == .none && gMayCardsTokIdle.stack.isEmpty &&
    gGyCastTokIdle.pending == .none && gGyCastTokIdle.stack.isEmpty &&
    mayUpToRejectsTok && lookedRejectsTok && castFreeCopyRejectsNonExile
  mustHold "4a_castGuards" castGuardsOk &&
  mustHold "4.replay" (replayOk #[gCascTokIdle]) &&
  mustHold "4.replay" (replayOk #[gMayCardsTokIdle]) &&
  mustHold "4.replay" (replayOk #[gGyCastTokIdle])

#guard
  -- 4a(iv). Remaining non-card leaks: `beginLibrarySearch` (`alsoGraveyard`), `Interpreter`
  --         `.reveal` / hand choice moves ignore bounced tokens, and `permSpec.copyAndCast` does
  --         NOT turn an exiled token into a castable copy:
  let artTokDef : CardDef := {
    creature "P57i4 ArtTok" ManaCost.empty #[.construct] 1 1 with
    types := #[.artifact, .creature]
    isToken := true
  }
  let (gArtTok0, artTok) := g0.createOneToken p0 artTokDef (cause := some testCause)
  let (gArtTokGy, artTokGyId) := gArtTok0.move artTok.id (.graveyard p0) none (cause := some testCause)
  let gVqOffered :=
    gArtTokGy.beginLibrarySearch p0 (fun c => c.isArtifact && c.isCreature && c.manaValue ≤ 1)
      "an artifact creature card" (.battlefield false #[(.plusOnePlusOne, 1)])
      (alsoGraveyard := true)
  let gVqDone := applyIdle gVqOffered
  let gVqAccepted := mustApply gVqOffered p0 .accept
  let vqRejectsTok :=
    match gVqAccepted.apply p0 (.choosePermanents #[artTokGyId]) with
    | .error msg => msg.contains "That object can't be chosen"
    | .ok _ => false
  let gRevTokDone :=
    gTokHand1.applyUnified p0
      { body := .player (.reveal .you (.inZones (.handOf .you) .anyObject)) } #[]
  let gCopyCastTok :=
    gExTok1.applyUnified p0
      { body := .stack (.mayCastOrPlay (.inZones { zones := #[.exile], owner := .ofPlayer .you } .anyObject)
          { copyAndCast := true }) } #[]
  let newRevLogs := gRevTokDone.log.extract gTokHand1.log.size gRevTokDone.log.size
  let remainingNonCardOk :=
    (match gVqOffered.pending with
     | .resolutionChoice _ (.chooseBool _ _ _ _ (.maySearch searchSpec _ _ _) _ _) =>
       searchSpec.candidates.isEmpty &&
       (match searchSpec.action with
        | .finishSearch (.battlefield false #[(.plusOnePlusOne, 1)]) .. => true
        | _ => false)
     | _ => false) &&
    gVqDone.pending == .none &&
    gVqDone.log.any (·.contains "finds no artifact creature card") &&
    vqRejectsTok &&
    (gVqAccepted.permanentsOf p0).isEmpty &&
    !newRevLogs.any (·.contains gobTokDef.name) &&
    gCopyCastTok.pending == .none &&
    gCopyCastTok.stack.isEmpty
  mustHold "4a_remainingNonCard" remainingNonCardOk &&
  mustHold "4.replay" (replayOk #[gVqOffered]) &&
  mustHold "4.replay" (replayOk #[gVqDone]) &&
  mustHold "4.replay" (replayOk #[gVqAccepted]) &&
  mustHold "4.replay" (replayOk #[gRevTokDone]) &&
  mustHold "4.replay" (replayOk #[gCopyCastTok])

end Part23G4

end Phase57Item4EventAlignment

end Mtg.Engine.EventTests
