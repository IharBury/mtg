import Mtg.Engine.Tests.Builders
import Mtg.Engine.Tests.Events.Common

namespace Mtg.Engine.EventTests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

/-! ### Phase 37 Item 3: `reconcileControlAfterTransition` CR 800.4c exile, CR 506.4 combat removal, `.ringBearer` loss, paused `phaseOutPermanents` / `.teferi` / `completeTurnFaceUp`, and accurate CR 800.4b/c logs -/
section Phase37Item3EventAlignment

namespace Part7G7

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def p3 : PlayerId := ⟨3⟩

private def g4 :=
  (miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })).change
    (.addPlayer { id := p3, name := "Jace" })

private def leyADef : CardDef := { name := "P37i3 LeyA", types := #[.enchantment] }

private def leyBDef : CardDef := { name := "P37i3 LeyB", types := #[.enchantment] }

-- Helper: `p3`-owned `p1Bear0` put onto `.battlefield` under `p1`'s control (`defaultController = some p1`),
-- stolen by `p0` before `p1` leaves so `p1Bear0` stays on `.battlefield` until `p0`'s control effect ends (CR 800.4c):
private def auraDef : CardDef := { name := "P37i3 Anchor", types := #[.enchantment] }

private def tokDef : CardDef := { bear with name := "P37i3 Token", isToken := true }

private def gBase0 :=
  addPermanent (addPermanent (addPermanent g4 bear p3 p1) auraDef p0 p0) tokDef p0 p0

private def p1Bear0 := (gBase0.permanentsOf p1)[0]!

private def p0Anchor := (gBase0.permanentsOf p0).find? (·.name == auraDef.name) |>.get!

private def teferiDef : CardDef := {
  name := "P37i3 Protection", manaCost := ManaCost.empty, types := #[.instant]
  spellAbility := some { effect := {
    targets := .player
    body := .seq #[
      .installEffect (.applyRule (.untilNextTurnOf (.target 0))
        (.all #[
          .player (.protectionFrom (PlayerFilter.ofExpr (.target 0)) .everything),
          .player (.lifeTotalCantChange (PlayerFilter.ofExpr (.target 0)))])),
      .permanent (.phaseOut
        (.inZones .battlefield (.all #[
          .controlledBy (PlayerFilter.ofExpr (.target 0)),
          .not (.hasType .land)]))
        (some (.target 0))),
      .installEffect (.applyReplacement .untilEndOfTurn .exileOnLeaveStack)]
  } }
}

#guard
  let p0Tok := (gBase0.permanentsOf p0).find? (·.name == tokDef.name) |>.get!
  -- 3a(i). `Attachments.ceaseToExist` (token outside `.battlefield` whose `.whileInZone` control effect kept
  --        `p1Bear0` on `.battlefield`) + `.commandEmblem` expiry reconcile CR 800.4c exile, CR 506.4, and `.ringBearer`:
  let gTokAnchored :=
    (gBase0.createEffect (.layered (.objects #[p1Bear0.id]) (.control p0) (.whileSourceOnBattlefield p0Anchor.id))
      (cause := some testCause)).concede p1
  let (gTokMoved, tokInGyId) := gTokAnchored.move p0Tok.id (.graveyard p0) (cause := some testCause)
  let gTokWithGyCtrl :=
    gTokMoved.createEffect (.layered (.objects #[p1Bear0.id]) (.control p0) (.whileInZone tokInGyId (.graveyard p0)))
      (cause := some testCause)
  let (gTokAnchorGone, _) := gTokWithGyCtrl.move p0Anchor.id .exile (cause := some testCause)
  -- Now `p1Bear0` is controlled ONLY by `.whileInZone tokInGyId (.graveyard p0)`! Mark it attacking & ring-bearer:
  let gTokCombat :=
    (gTokAnchorGone.record (GameEvent.becameAttacking gTokAnchorGone.turnNumber
      (gTokAnchorGone.snapshot (gTokAnchorGone.object! p1Bear0.id)) (.player p2) (cause := testCause))).record
      (GameEvent.ringTempted gTokAnchorGone.turnNumber p0 (some p1Bear0.id) 1 (cause := some testCause))
  let gTokCeased := gTokCombat.ceaseToExist tokInGyId (cause := some (.stateBased .tokenOutsideBattlefield))
  let ceaseReconcileOk :=
    (gTokCombat.controllerOf (gTokCombat.object! p1Bear0.id)) == some p0 &&
    (gTokCeased.player p0).ringBearerId.isNone &&
    (gTokCeased.followMovedToZone? p1Bear0.id (· == .exile)).isSome &&
    gTokCeased.events.any (fun e =>
      match e.change with
      | .rules (.combat (.removedFromCombat eo)) => eo.id == some p1Bear0.id
      | _ => false)
  -- Temporary `.commandEmblem` expiry reconciling CR 800.4c exile:
  let embDef : CardDef := { name := "P37i3 Emblem", types := #[] }
  let gEmb0 := insertObject (gBase0.createEffect
    (.layered (.objects #[p1Bear0.id]) (.control p0) (.whileSourceOnBattlefield p0Anchor.id))
    (cause := some testCause) |>.concede p1) embDef p0 .command
  let embId := (gEmb0.objects.filter (fun o => o.zone == .command && o.name == embDef.name))[0]!.id
  let embEffId : EffectId := ⟨1500⟩
  let gEmb1 :=
    (gEmb0.record (GameEvent.effectCreated gEmb0.turnNumber embEffId (.commandEmblemUntilTurnOf embId p2) testCause)).createEffect
      (.layered (.objects #[p1Bear0.id]) (.control p0) (.whileInZone embId .command))
      (cause := some testCause)
  let (gEmb2, _) := gEmb1.move p0Anchor.id .exile (cause := some testCause)
  let gEmbExpired := gEmb2.expireEffectById embEffId (cause := some (.turnBased .expireAtStepBegin))
  let emblemReconcileOk :=
    (gEmbExpired.findObject? embId).isNone &&
    (gEmbExpired.followMovedToZone? p1Bear0.id (· == .exile)).isSome
  -- 3a(ii). `Phasing.phaseOut` CR 800.4c exile and `Phasing.phaseIn` combat removal + `.ringBearer` loss:
  let gPh0 :=
    (gBase0.createEffect (.layered (.objects #[p1Bear0.id]) (.control p0) (.whileSourceOnBattlefield p0Anchor.id))
      (cause := some testCause)).concede p1
  let gPhOut := gPh0.phaseOut (gPh0.object! p0Anchor.id) (cause := some testCause)
  let gPhIn0 := addPermanent (addPermanent g4 bear p2 p2) auraDef p0 p0
  let p2PhBear := (gPhIn0.permanentsOf p2)[0]!
  let p0PhSrc := (gPhIn0.permanentsOf p0)[0]!
  let gPhIn1 :=
    (gPhIn0.createEffect (.layered (.objects #[p2PhBear.id]) (.control p0) (.whileSourceOnBattlefield p0PhSrc.id))
      (cause := some testCause)).phaseOut (gPhIn0.object! p0PhSrc.id) (cause := some testCause)
  let gPhIn2 :=
    (gPhIn1.record (GameEvent.becameAttacking gPhIn1.turnNumber
      (gPhIn1.snapshot (gPhIn1.object! p2PhBear.id)) (.player p0) (cause := testCause))).record
      (GameEvent.ringTempted gPhIn1.turnNumber p2 (some p2PhBear.id) 1 (cause := some testCause))
  let gPhInDone := gPhIn2.phaseIn (gPhIn2.object! p0PhSrc.id) (cause := some testCause)
  let phaseReconcileOk :=
    (gPhOut.followMovedToZone? p1Bear0.id (· == .exile)).isSome &&
    gPhInDone.controllerOf (gPhInDone.object! p2PhBear.id) == some p0 &&
    !(gPhInDone.object! p2PhBear.id).status.attacking &&
    (gPhInDone.player p2).ringBearerId.isNone
  mustHold "3a.ceaseReconcile" ceaseReconcileOk &&
  mustHold "3.replay" (replayOk #[gTokCeased]) &&
  mustHold "3a.emblemReconcile" emblemReconcileOk &&
  mustHold "3.replay" (replayOk #[gEmbExpired]) &&
  mustHold "3a.phaseReconcile" phaseReconcileOk &&
  mustHold "3.replay" (replayOk #[gPhOut]) &&
  mustHold "3.replay" (replayOk #[gPhInDone])

#guard
  -- 3b(i). `phaseOutPermanents`, `phaseOutPermanentsLoop`, and `.exileOnLeaveStack`:
  let gPop0 :=
    addPermanent
      (addPermanent
        (addPermanent
          (addPermanent (addPermanent (addPermanent g4 bear p3 p1) forest p3 p1) auraDef p2 p2)
          bear p2 p2)
        leyADef p0 p0)
      leyBDef p0 p0
  let popP1Bear := (gPop0.permanentsOf p1).find? (·.name == bear.name) |>.get!
  let popP1Land := (gPop0.permanentsOf p1).find? (·.name == forest.name) |>.get!
  let popP2Anchor := (gPop0.permanentsOf p2).find? (·.name == auraDef.name) |>.get!
  let popP2Second := (gPop0.permanentsOf p2).find? (·.name == bear.name) |>.get!
  let gTef0 :=
    insertObject
      (gPop0.createEffect (.layered (.objects #[popP1Bear.id, popP1Land.id]) (.control p2) (.whileSourceOnBattlefield popP2Anchor.id))
        (cause := some testCause) |>.concede p1)
      teferiDef p0 (.hand p0)
  let tefCardId := (gTef0.player p0).hand.find? (fun id => (gTef0.object! id).name == teferiDef.name) |>.get!
  let gTefCast := mustApply (mustApply gTef0 p0 (.cast tefCardId)) p0 (.targets #[.player p2])
  let tefStackId := gTefCast.stack[0]!.objectId
  let gTefResolved := gTefCast.resolveTop
  -- Also verify `phaseOutPermanentsLoop` resuming after a mid-batch pause inside the same `BatchId`:
  let popPauseBid : BatchId := ⟨930⟩
  let gPopLoop0 := addPermanent (addPermanent g4 bear p2 p2) auraDef p2 p2
  let popA := (gPopLoop0.permanentsOf p2)[0]!
  let popB := (gPopLoop0.permanentsOf p2)[1]!
  let gPopLoop1 :=
    (gPopLoop0.changes #[
      .pauseBatch popPauseBid (some testCause) none (some {
        objects := gPopLoop0.objects, players := gPopLoop0.players, effects := gPopLoop0.activeEffects,
        pending := .chooseReplacement p0 #[], stack := gPopLoop0.stack }) ]).phaseOut popA (cause := some testCause)
  let gPopLoopResumed :=
    ((gPopLoop1.pushTask (.work (.closeBatch popPauseBid gPopLoop0.events.size))).pushTask
      (.work (.phaseOutPermanentsLoop #[popB.id] (some testCause)))).runUntilIdleOrPrompt 0
  let popPhasedBatches :=
    gPopLoopResumed.events.filterMap fun e =>
      match e.change with
      | .rules (.permanent (.phasedOut _ _)) => some e.batch
      | _ => none
  let teferiAndPhaseOutOk :=
    (gTefResolved.object! popP2Anchor.id).status.phasedOut &&
    (gTefResolved.object! popP2Second.id).status.phasedOut &&
    (gTefResolved.object! popP1Bear.id).status.phasedOut &&
    (gTefResolved.followMovedToZone? popP1Land.id (· == .exile)).isSome &&
    (gTefResolved.followMovedToZone? tefStackId (· == .exile)).isSome &&
    (gPopLoopResumed.object! popA.id).status.phasedOut &&
    (gPopLoopResumed.object! popB.id).status.phasedOut &&
    popPhasedBatches == #[some popPauseBid, some popPauseBid] &&
    gPopLoopResumed.currentBatch.isNone
  mustHold "3b.teferiAndPhaseOut" teferiAndPhaseOutOk &&
  mustHold "3.replay" (replayOk #[gTefResolved]) &&
  mustHold "3.replay" (replayOk #[gPopLoopResumed])

#guard
  -- Also test `.installEffect (.applyReplacement .untilEndOfTurn .exileOnLeaveStack)` directly across a paused `.chooseReplacement` via `TaskFrame.interp`:
  let gTefPause0 :=
    insertObject
      (addPermanent (addPermanent g4 leyADef p0 p0) leyBDef p0 p0)
      teferiDef p0 .stack
  let tefStackObj := (gTefPause0.objects.filter (fun o => o.zone == .stack && o.name == teferiDef.name))[0]!
  let tpLeyA := (gTefPause0.permanentsOf p0).find? (·.name == leyADef.name) |>.get!.id
  let tpLeyB := (gTefPause0.permanentsOf p0).find? (·.name == leyBDef.name) |>.get!.id
  let tpRidA : ReplacementId := { kind := .exileOppDeath, object := some tpLeyA }
  let tpRidB : ReplacementId := { kind := .exileOppDeath, object := some tpLeyB }
  let tefCont : InterpState := {
    ctx := { controller := p0, sourceId := some tefStackObj.id }
    queue := #[.installEffect (.applyReplacement .untilEndOfTurn .exileOnLeaveStack)]
    stack := #[]
  }
  let gTefPause1 :=
    gTefPause0.changes #[
      .pushStack { objectId := tefStackObj.id, controller := p0, targets := #[.player p2] },
      .pushContinuationFrame {
        resolvingSpell := some tefStackObj.id
        resolutionFinish := some (.spell { objectId := tefStackObj.id, controller := p0, targets := #[.player p2] }
          (gTefPause0.snapshot tefStackObj) false) },
      .pending (.chooseReplacement p0 #[tpRidA, tpRidB]),
      .pushTask (.interp tefCont) ]
  let gTefPostDone :=
    ((gTefPause1.change (.pending Pending.none)).runUntilIdleOrPrompt 0).completeActiveResolutions
  let teferiPostStepPausedOk :=
    (gTefPostDone.followMovedToZone? tefStackObj.id (· == .exile)).isSome
  mustHold "3b.teferiPostStepPaused" teferiPostStepPausedOk &&
  mustHold "3.replay" (replayOk #[gTefPostDone])

#guard
  -- 3b(ii). Scoped Layer 2 `.control` (`creaturesWithout Keyword.flying`) across Layer 1 `.copy`,
  --         `completeTurnFaceUp`, and `transformPermanent`:
  let flyerDef : CardDef := {
    creature "P37i3 Flyer" ManaCost.empty #[.bird] 2 2 with
    keywords := #[Keyword.flying, .morph CostSpec.empty]
  }
  let dfcDef : CardDef := {
    creature "P37i3 WalkerFront" ManaCost.empty #[.human] 2 2 with
    otherFace := some flyerDef
  }
  let gL10 := addPermanent (addPermanent g4 flyerDef p3 p1) auraDef p0 p0
  let p1Flyer := (gL10.permanentsOf p1)[0]!
  let p0L1Src := (gL10.permanentsOf p0)[0]!
  -- Face-down `p1Flyer` has NO flying in Layer 1, so `.creaturesWithout #[Keyword.flying]` gives `p0` control!
  let gL1Fd :=
    (setFaceDown gL10 p1Flyer.id true).createEffect
      (.layered (.creaturesWithout #[Keyword.flying]) (.control p0) (.whileSourceOnBattlefield p0L1Src.id))
      (cause := some testCause)
  let gL1Left := gL1Fd.concede p1
  -- Turning `p1Flyer` face up via `completeTurnFaceUp` restores `flying := true` in Layer 1, ending the scoped
  -- Layer 2 `.control p0` effect onto departed `p1` -> exiled under CR 800.4c AND priority granted to `p0`!
  let gL1TurnedUp := gL1Left.completeTurnFaceUp p0 p1Flyer.id
  -- `transformPermanent` into back face `flyerDef` (`flying := true`) also ends `.creaturesWithout #[Keyword.flying]` control!
  let gTr0 := addPermanent (addPermanent g4 dfcDef p3 p1) auraDef p0 p0
  let trDfcId := (gTr0.permanentsOf p1)[0]!.id
  let trSrcId := (gTr0.permanentsOf p0)[0]!.id
  let gTrLeft :=
    (gTr0.createEffect (.layered (.creaturesWithout #[Keyword.flying]) (.control p0) (.whileSourceOnBattlefield trSrcId))
      (cause := some testCause)).concede p1
  let gTrDone := gTrLeft.transformPermanent p0 (some trDfcId) (cause := some testCause)
  -- Layer 1 `.copy` granting flying to `p3`-owned, `p1`-defaultControlled non-flying `bear`:
  let gCpSetup := addPermanent (addPermanent g4 bear p3 p1) auraDef p0 p0
  let cpBearId := (gCpSetup.permanentsOf p1)[0]!.id
  let cpSrcId := (gCpSetup.permanentsOf p0)[0]!.id
  let gCp0 :=
    (gCpSetup.createEffect
      (.layered (.creaturesWithout #[Keyword.flying]) (.control p0) (.whileSourceOnBattlefield cpSrcId))
      (cause := some testCause)).concede p1
  let gCpCopied := gCp0.createEffect (.copy cpBearId flyerDef (untilEot := true)) (cause := some testCause)
  -- Layer 1 `.copy` EXPIRY restoring `flying` on `p3`-owned, `p1`-defaultControlled flyer:
  let gCpExp0 := addPermanent (addPermanent g4 flyerDef p3 p1) auraDef p0 p0
  let expFlyerId := (gCpExp0.permanentsOf p1)[0]!.id
  let expSrcId := (gCpExp0.permanentsOf p0)[0]!.id
  let gCpExp1 :=
    ((gCpExp0.createEffect (.copy expFlyerId bear (untilEot := true)) (cause := some testCause)).createEffect
      (.layered (.creaturesWithout #[Keyword.flying]) (.control p0) (.whileSourceOnBattlefield expSrcId))
      (cause := some testCause)).concede p1
  let copyEffId := (gCpExp1.activeEffects.find? (fun (_, s) =>
    match s with | .layered _ (.copy _) _ => true | _ => false)).get!.1
  let gCpExpired := gCpExp1.expireEffectById copyEffId (cause := some testCause)
  let layer1ControlReconcileOk :=
    (gL1TurnedUp.followMovedToZone? p1Flyer.id (· == .exile)).isSome &&
    gL1TurnedUp.priority == p0 &&
    (gTrDone.followMovedToZone? trDfcId (· == .exile)).isSome &&
    (gCpCopied.followMovedToZone? cpBearId (· == .exile)).isSome &&
    (gCpExpired.followMovedToZone? expFlyerId (· == .exile)).isSome
  mustHold "3b.layer1ControlReconcile" layer1ControlReconcileOk &&
  mustHold "3.replay" (replayOk #[gL1TurnedUp]) &&
  mustHold "3.replay" (replayOk #[gTrDone]) &&
  mustHold "3.replay" (replayOk #[gCpCopied]) &&
  mustHold "3.replay" (replayOk #[gCpExpired])

#guard
  -- 3c. `restoreControlUntilSourceLeaves`: no false `"does not change control (CR 800.4b)"` log when fallback left,
  --     `.ringBearer` cleared on both singleton and non-singleton arms, and `endControlExileLoop` suppresses
  --     `"is exiled (CR 800.4c)"` log if target already left before its deferred step runs:
  let gRc0 :=
    ((gBase0.createEffect (.layered (.objects #[p1Bear0.id]) (.control p0) (.untilSourceLeaves p0Anchor.id))
      (cause := some testCause)).concede p1).record
      (GameEvent.ringTempted gBase0.turnNumber p0 (some p1Bear0.id) 1 (cause := some testCause))
  let (gRcMoved, _) := gRc0.move p0Anchor.id .exile (cause := some testCause)
  let gNs0 := addPermanent (addPermanent g4 bear p2 p2) auraDef p0 p0
  let nsBear := (gNs0.permanentsOf p2)[0]!
  let nsSrc := (gNs0.permanentsOf p0)[0]!
  let gNs1 :=
    (gNs0.createEffect (.layered (.creaturesWithout #[Keyword.flying]) (.control p0) (.whileSourceOnBattlefield nsSrc.id))
      (cause := some testCause)).record
      (GameEvent.ringTempted gNs0.turnNumber p0 (some nsBear.id) 1 (cause := some testCause))
  let gNsRestored := gNs1.restoreControlUntilSourceLeaves nsSrc.id (cause := some testCause)
  let gNoExLog :=
    g4.stepWorkStep
      (.endControlExileLoop #[] (some (.gameRule .playerLeftGame))
        (some (⟨9999⟩, "Ghost is exiled (CR 800.4c)")))
  let restoreLogsAndRingOk :=
    (gRcMoved.followMovedToZone? p1Bear0.id (· == .exile)).isSome &&
    (gRcMoved.player p0).ringBearerId.isNone &&
    !gRcMoved.log.any (fun s => (s.splitOn "CR 800.4b").length > 1) &&
    (gNsRestored.player p0).ringBearerId.isNone &&
    !gNoExLog.log.any (fun s => (s.splitOn "CR 800.4c").length > 1)
  mustHold "3c.restoreLogsAndRing" restoreLogsAndRingOk &&
  mustHold "3.replay" (replayOk #[gRcMoved]) &&
  mustHold "3.replay" (replayOk #[gNoExLog])

end Part7G7

end Phase37Item3EventAlignment

/-! ### Phase 37 Item 4: `activateFromHand` / `sourceDiscardedFromHandForCost`, paused `ManaAbilities` continuations, and mid-proposal payability / `decline` / loyalty / `completeTurnFaceUp` reversals -/
section Phase37Item4EventAlignment

namespace Part7G8

private def p0 : PlayerId := ⟨0⟩

private def p2 : PlayerId := ⟨2⟩

private def g3 := miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })

private def lmBaubleDef : CardDef := { name := "P37i4 SacBauble", types := #[.artifact] }

private def ctrlRelicDef : CardDef := { name := "P37i4 Helm", types := #[.artifact] }

#guard
  -- 4a. `payActivationExtraCosts` + `sourceStillPayable` `activateFromHand` (source stays in hand AND
  --     `sourceDiscardedFromHandForCost` across multi-pick `CostPick`):
  let keepInHandAb : ActivatedAbility := {
    activeZones := #[.hand], cost := CostSpec.ofItems #[.payLife (.const 2)], effect := Effect.gainLife 5
  }
  let selfDiscMultiAb : ActivatedAbility := {
    activeZones := #[.hand]
    cost := CostSpec.ofItems #[.payLife (.const 2), .discard (.exact 1) .hand, .tapObjects (.exact 1) (.all #[.hasType .creature, .tapped false, .controlledBy .you])]
    effect := Effect.gainLife 5
  }
  let handKeepDef : CardDef := {
    name := "P37i4 HandChannel", types := #[.creature], power := some (.fixed 2), toughness := some (.fixed 2)
    activatedAbilities := #[keepInHandAb]
  }
  let handMultiDef : CardDef := {
    name := "P37i4 HandMulti", types := #[.creature], power := some (.fixed 2), toughness := some (.fixed 2)
    activatedAbilities := #[selfDiscMultiAb]
  }
  let gFh0 :=
    insertObject
      (insertObject (addPermanent g3 bear p0 p0) handKeepDef p0 (.hand p0))
      handMultiDef p0 (.hand p0)
  let fhBear := (gFh0.permanentsOf p0)[0]!
  let fhKeepId := (gFh0.player p0).hand.find? (fun id => (gFh0.object! id).name == handKeepDef.name) |>.get!
  let fhMultiId := (gFh0.player p0).hand.find? (fun id => (gFh0.object! id).name == handMultiDef.name) |>.get!
  let gFhKeepActivated := mustApply gFh0 p0 (.activate fhKeepId 0)
  let gFhMultiStarted := mustApply gFh0 p0 (.activate fhMultiId 0)
  let gFhMultiPick0 :=
    match gFhMultiStarted.answerResolutionChoice p0 (.objects #[fhMultiId]) with
    | .ok g => g
    | .error e => panic! e
  let gFhMultiDone :=
    match gFhMultiPick0.answerResolutionChoice p0 (.objects #[fhBear.id]) with
    | .ok g => g
    | .error e => panic! e
  let activateFromHandOk :=
    (gFhKeepActivated.player p0).hand.contains fhKeepId &&
    (gFhKeepActivated.player p0).life == (18 : Int) &&
    gFhKeepActivated.stack.size == 1 &&
    gFhMultiPick0.sourceDiscardedFromHandForCost fhMultiId (some gFhMultiPick0.proposedSpell.get!.spellId) &&
    gFhMultiPick0.proposalCostPromptStillPayable p0 gFhMultiPick0.pending &&
    (gFhMultiDone.player p0).life == (18 : Int) &&
    gFhMultiDone.proposedSpell.isNone &&
    gFhMultiDone.stack.size == 1
  mustHold "4a.activateFromHand" activateFromHandOk &&
  mustHold "4.replay" (replayOk #[gFhKeepActivated]) &&
  mustHold "4.replay" (replayOk #[gFhMultiStarted]) &&
  mustHold "4.replay" (replayOk #[gFhMultiPick0]) &&
  mustHold "4.replay" (replayOk #[gFhMultiDone])

#guard
  let p1 : PlayerId := ⟨1⟩
  let leyADef : CardDef := { name := "P37i4 LeyA", types := #[.enchantment] }
  let leyBDef : CardDef := { name := "P37i4 LeyB", types := #[.enchantment] }
  -- 4b. Departed-player and `.restorePending`-validated paused `ManaAbilities` continuations:
  let painPetalDef : CardDef := {
    name := "P37i4 PainPetal", types := #[.artifact]
    activatedAbilities := #[{
      cost := CostSpec.ofItems #[.tapSelf, .sacrifice (.exact 1) .self]
      effect := Effect.addMana #[.colored .red]
    }]
  }
  -- Test 1: `p0` activates `PainPetal` at priority (`prevPending = .none`), pausing on `leyA`/`leyB`;
  --         `p0` concedes; `finishActivateManaAbilityPostSac` skips `abilityActivated`/`manaAdded` and grants priority to `p1`!
  let gMa0 :=
    addPermanent (addPermanent (addPermanent g3 painPetalDef p0 p0) leyADef p0 p0) leyBDef p0 p0
  let maPet := (gMa0.permanentsOf p0).find? (·.name == painPetalDef.name) |>.get!
  let maLeyA := (gMa0.permanentsOf p0).find? (·.name == leyADef.name) |>.get!.id
  let maLeyB := (gMa0.permanentsOf p0).find? (·.name == leyBDef.name) |>.get!.id
  let maRidA : ReplacementId := { kind := .exileOppDeath, object := some maLeyA }
  let maRidB : ReplacementId := { kind := .exileOppDeath, object := some maLeyB }
  let gMa1 :=
    (gMa0.createEffect
      (.replacement {
        id := maRidA, source := some maLeyA, controller := some p0, affectedPlayer := p0,
        kind := .exileInsteadOfGraveyard (some maPet.id) false }) (cause := some testCause)).createEffect
      (.replacement {
        id := maRidB, source := some maLeyB, controller := some p0, affectedPlayer := p0,
        kind := .exileInsteadOfGraveyard (some maPet.id) false }) (cause := some testCause)
  let gMaPaused :=
    match gMa1.activateManaAbility p0 maPet.id 0 #[.colored .red] with
    | .ok g => g
    | .error e => panic! e
  let gMaConceded := mustApply gMaPaused p0 .concede
  -- Test 2: living `p0` controls `p2`'s face-down morph creature `maMorph` ONLY via `.whileSourceOnBattlefield maPet.id`,
  --         and opens `.activateManaAbilities p0` on `.turnFaceUp` (`cost := ManaCost.ofGeneric 1`).
  --         When `p0` sacrifices `maPet` for mana (pausing on `maRidA`/`maRidB` with `prevPending = .activateManaAbilities p0`)
  --         and chooses `maRidA`, `maPet` leaves `.battlefield`, `maMorph` returns to `p2`, and `finishActivateManaAbilityPostSac`
  --         routes `prevPending` through `.restorePending`, which sees `!sourceStillPayable` and reverses cleanly!
  let maMorphDef : CardDef := {
    creature "P37i4 ManaMorph" ManaCost.empty #[.human] 3 3 with keywords := #[.morph (CostSpec.ofGeneric 1)]
  }
  let gMaVal0 := addPermanent gMa1 maMorphDef p2 p2
  let maMorphId := (gMaVal0.permanentsOf p2)[0]!.id
  let gMaVal1 :=
    (setFaceDown gMaVal0 maMorphId true).createEffect
      (.layered (.objects #[maMorphId]) (.control p0) (.whileSourceOnBattlefield maPet.id))
      (cause := some testCause)
  let maMorphObj := gMaVal1.object! maMorphId
  let maMorphProp : ProposedSpell := {
    caster := p0, cost := ManaCost.ofGeneric 1, spellId := maMorphId, sourceId := some maMorphId
    original := maMorphObj, originalSnapshot := gMaVal1.snapshot maMorphObj, kind := .turnFaceUp
  }
  let gMaValPrompt :=
    gMaVal1.changes #[
      .pushProposalScope p0 .turnFaceUp,
      .proposedSpell (some maMorphProp),
      .pending (.activateManaAbilities p0) ]
  let gMaValPaused :=
    match gMaValPrompt.activateManaAbility p0 maPet.id 0 #[.colored .red] with
    | .ok g => g
    | .error e => panic! e
  let gMaValResolved := mustApply gMaValPaused p0 (.chooseReplacement maRidA)
  let manaAbilityGuardsOk :=
    (gMaConceded.player p0).leftTheGame &&
    (gMaConceded.player p0).manaPool.total == 0 &&
    gMaConceded.priority == p1 &&
    gMaValResolved.proposedSpell.isNone &&
    gMaValResolved.pending == Pending.none &&
    (gMaValResolved.player p0).manaPool.total == 0 &&
    (gMaValResolved.permanentsOf p0).any (·.id == maPet.id) &&
    (gMaValResolved.object! maMorphId).status.faceDown
  mustHold "4b.manaAbilityGuards" manaAbilityGuardsOk &&
  mustHold "4.replay" (replayOk #[gMaPaused]) &&
  mustHold "4.replay" (replayOk #[gMaConceded]) &&
  mustHold "4.replay" (replayOk #[gMaValPaused]) &&
  mustHold "4.replay" (replayOk #[gMaValResolved])

#guard
  -- 4c. Mid-proposal `announceMode`, multi-pick `CostPick` (`sourceStillPayable` + `canPayLife`),
  --     `.discardForAdditionalCost`, `.sacrificePermanent`, `completeTurnFaceUp` (control loss vs morph-granter),
  --     post-sacrifice loyalty `becomeActivated`, and unpayable-prompt `decline`:
  -- (i) `announceMode` reverses when `sourceStillPayable` is false:
  let modalAbDef : CardDef := {
    name := "P37i4 ModalRod", types := #[.artifact]
    activatedAbilities := #[ActivatedAbility.mkModal (CostSpec.ofItems #[.tapSelf]) #[Effect.gainLife 1, Effect.gainLife 2]]
  }
  let gAm0 := addPermanent g3 modalAbDef p0 p0
  let rodId := (gAm0.permanentsOf p0)[0]!.id
  let gAmStarted := mustApply gAm0 p0 (.activate rodId 0)
  let gAmStolen := gAmStarted.createEffect (.control rodId p2) (cause := some testCause)
  let gAmReversed := mustApply gAmStolen p0 (.chooseMode 0)
  let announceModeReversalOk :=
    gAmStarted.pending == .chooseMode p0 &&
    gAmReversed.proposedSpell.isNone &&
    gAmReversed.stack.isEmpty
  -- (ii) Multi-pick `CostPick` reverses on lost `canPayLife` before pick 1, AND `ChoiceAnswer.decline` on `paid := true`
  --      reverses when `!proposalCostPromptStillPayable`:
  let lifeMultiAb : ActivatedAbility := {
    cost := CostSpec.ofItems #[.payLife (.const 5), .sacrifice (.exact 1) (.filter (.hasType .artifact)), .tapObjects (.exact 1) (.all #[.hasType .creature, .tapped false, .controlledBy .you])]
    effect := Effect.gainLife 1
  }
  let lifeMultiArtDef : CardDef := {
    name := "P37i4 LifeAltar", types := #[.artifact], activatedAbilities := #[lifeMultiAb]
  }
  let gLm0 := addPermanent (addPermanent (addPermanent g3 lifeMultiArtDef p0 p0) lmBaubleDef p0 p0) bear p0 p0
  let lmArtId := (gLm0.permanentsOf p0).find? (·.name == lifeMultiArtDef.name) |>.get!.id
  let lmBaubleId := (gLm0.permanentsOf p0).find? (·.name == lmBaubleDef.name) |>.get!.id
  let lmBearId := (gLm0.permanentsOf p0).find? (·.name == bear.name) |>.get!.id
  let gLmStarted := mustApply gLm0 p0 (.activate lmArtId 0)
  -- Pay pick 0 (`sacrificeArtifact` on `lmBaubleId`, setting `paid := true`):
  let gLmPick0 :=
    match gLmStarted.answerResolutionChoice p0 (.objects #[lmBaubleId]) with
    | .ok g => g
    | .error e => panic! e
  let gLmLowLife := gLmPick0.loseLife p0 17 (cause := some testCause)
  let gLmPick1Reversed :=
    match gLmLowLife.answerResolutionChoice p0 (.objects #[lmBearId]) with
    | .ok g => g
    | .error e => panic! e
  let gLmDeclineReversed :=
    match gLmLowLife.answerResolutionChoice p0 .decline with
    | .ok g => g
    | .error e => panic! e
  let costPickAndDeclineOk :=
    (gLmPick1Reversed.permanentsOf p0).any (·.id == lmBaubleId) &&
    gLmPick1Reversed.proposedSpell.isNone &&
    (gLmDeclineReversed.permanentsOf p0).any (·.id == lmBaubleId) &&
    gLmDeclineReversed.proposedSpell.isNone
  mustHold "4c.announceModeReversal" announceModeReversalOk &&
  mustHold "4.replay" (replayOk #[gAmStarted]) &&
  mustHold "4.replay" (replayOk #[gAmReversed]) &&
  mustHold "4c.costPickAndDecline" costPickAndDeclineOk &&
  mustHold "4.replay" (replayOk #[gLmStarted]) &&
  mustHold "4.replay" (replayOk #[gLmPick0]) &&
  mustHold "4.replay" (replayOk #[gLmPick1Reversed]) &&
  mustHold "4.replay" (replayOk #[gLmDeclineReversed])

#guard
  -- Shared `.turnFaceUp` setup for (iii) and (iv): `p0` controls `p2`'s face-down morph creature `p2MorphId`
  -- via `.whileSourceOnBattlefield p0HelmId`:
  let morphCrDef : CardDef := {
    creature "P37i4 MorphSpy" ManaCost.empty #[.human] 3 3 with keywords := #[.morph CostSpec.empty]
  }
  let gTf0 := addPermanent (addPermanent g3 morphCrDef p2 p2) ctrlRelicDef p0 p0
  let p2MorphId := (gTf0.permanentsOf p2)[0]!.id
  let p0HelmId := (gTf0.permanentsOf p0)[0]!.id
  let gTf1 :=
    (setFaceDown gTf0 p2MorphId true).createEffect
      (.layered (.objects #[p2MorphId]) (.control p0) (.whileSourceOnBattlefield p0HelmId))
      (cause := some testCause)
  let mSnapObj := gTf1.object! p2MorphId
  let tfProp : ProposedSpell := {
    caster := p0, cost := ManaCost.empty, spellId := p2MorphId, sourceId := some p2MorphId
    original := mSnapObj, originalSnapshot := gTf1.snapshot mSnapObj
    kind := .turnFaceUp, needsSacrificeOther := true
  }
  -- (iii) `.discardForAdditionalCost` and `.sacrificePermanent` reverse (on BOTH answer and `Action.decline`)
  --       when `!proposalCostPromptStillPayable`:
  let gUnpayBase :=
    (addPermanent gTf1 lmBaubleDef p0 p0).changes #[.pushProposalScope p0 .turnFaceUp, .proposedSpell (some tfProp)]
  let gUnpayStolen := gUnpayBase.createEffect (.control p2MorphId p2) (cause := some testCause)
  let gDiscUnpay := gUnpayStolen.change (.pending (.resolutionChoice p0 (.payProposalCost tfProp.spellId .discardCard)))
  let h0Id := (gDiscUnpay.player p0).hand[0]!
  let gDiscRev := mustApply gDiscUnpay p0 (.discard h0Id)
  let gDiscDeclineRev := mustApply gDiscUnpay p0 .decline
  let gSacUnpay := gUnpayStolen.change (.pending (.resolutionChoice p0 (.payProposalCost p2MorphId .sacrificeArtifactOrCreature)))
  let sacCandId := (gSacUnpay.permanentsOf p0).find? (fun (o : GameObject) => o.name == lmBaubleDef.name) |>.get!.id
  let gSacRev := mustApply gSacUnpay p0 (.sacrifice sacCandId)
  let gSacDeclineRev := mustApply gSacUnpay p0 .decline
  let discardAndSacGuardOk :=
    !gDiscUnpay.proposalCostPromptStillPayable p0 gDiscUnpay.pending &&
    !gSacUnpay.proposalCostPromptStillPayable p0 gSacUnpay.pending &&
    gDiscRev.proposedSpell.isNone &&
    (gDiscRev.player p0).hand.contains h0Id &&
    gDiscDeclineRev.proposedSpell.isNone &&
    (gDiscDeclineRev.player p0).hand.contains h0Id &&
    gSacRev.proposedSpell.isNone &&
    (gSacRev.permanentsOf p0).any (·.id == sacCandId) &&
    gSacDeclineRev.proposedSpell.isNone &&
    (gSacDeclineRev.permanentsOf p0).any (·.id == sacCandId)
  -- (iv) `completeTurnFaceUp` reverses when sacrificing the morph-cost permanent loses control of `spellId`:
  let gTfPrompt :=
    gTf1.changes #[.pushProposalScope p0 .turnFaceUp, .proposedSpell (some tfProp), .pending (.resolutionChoice p0 (.payProposalCost p2MorphId .sacrificeArtifactOrCreature))]
  -- Sacrificing `p0HelmId` returns `p2MorphId` to `p2`, so `completeTurnFaceUp` reverses (restoring `p0HelmId`
  -- to `.battlefield` and keeping `p2MorphId` face-down)!
  let gTfReversed := mustApply gTfPrompt p0 (.sacrifice p0HelmId)
  let turnFaceUpControlLossReversesOk :=
    gTfReversed.proposedSpell.isNone &&
    (gTfReversed.permanentsOf p0).any (·.id == p0HelmId) &&
    (gTfReversed.object! p2MorphId).status.faceDown
  mustHold "4c.discardAndSacGuard" discardAndSacGuardOk &&
  mustHold "4.replay" (replayOk #[gDiscRev]) &&
  mustHold "4.replay" (replayOk #[gDiscDeclineRev]) &&
  mustHold "4.replay" (replayOk #[gSacRev]) &&
  mustHold "4.replay" (replayOk #[gSacDeclineRev]) &&
  mustHold "4c.turnFaceUpControlLossReverses" turnFaceUpControlLossReversesOk &&
  mustHold "4.replay" (replayOk #[gTfReversed])

#guard
  -- (v) Post-sacrifice loyalty `becomeActivated`: sacrificing the permanent granting control of planeswalker `src`
  --     reverses via `becomeActivated` instead of activating an opponent's planeswalker!
  let pwSacAb : ActivatedAbility := {
    cost := CostSpec.ofItems #[.loyalty (.minus 2)]
    effect := Effect.gainLife 3
  }
  let pwDef : CardDef := {
    name := "P37i4 Walker", types := #[.planeswalker], loyalty := some 3
    activatedAbilities := #[pwSacAb]
  }
  let gPw0 := addPermanent (addPermanent g3 pwDef p2 p2) ctrlRelicDef p0 p0
  let pwId := (gPw0.permanentsOf p2)[0]!.id
  let pwHelmId := (gPw0.permanentsOf p0)[0]!.id
  let gPw1 :=
    (gPw0.recordPutCounters pwId .loyalty 3 (some p2) (cause := some testCause)).createEffect
      (.layered (.objects #[pwId]) (.control p0) (.whileSourceOnBattlefield pwHelmId))
      (cause := some testCause)
  let gPwCkpt := gPw1.change (.pushProposalScope p0 .activatedAbility)
  let (gPw2, pwStackAb) := gPwCkpt.putStackAbility (gPwCkpt.object! pwId) p0 (abilityEffect := some (Effect.gainLife 3))
  let pwProp : ProposedSpell := {
    caster := p0, cost := ManaCost.empty, spellId := pwStackAb.id, original := pwStackAb
    originalSnapshot := gPw2.snapshot pwStackAb, kind := .activatedAbility
    sourceId := some pwId, activation := some pwSacAb, needsSacrificeOther := true
  }
  let gPwPrompt :=
    gPw2.changes #[.proposedSpell (some pwProp), .pending (.resolutionChoice p0 (.payProposalCost pwId .sacrificeArtifactOrCreature))]
  let gPwReversed := mustApply gPwPrompt p0 (.sacrifice pwHelmId)
  -- And when `p0` sacrifices an unrelated artifact (keeping control & 3 loyalty >= 2), loyalty IS paid and ability stays on stack!
  let extraArtDef : CardDef := { name := "P37i4 Bauble", types := #[.artifact] }
  let gPwOk0 := addPermanent gPw1 extraArtDef p0 p0
  let baubleId := (gPwOk0.permanentsOf p0).find? (·.name == extraArtDef.name) |>.get!.id
  let gPwOkCkpt := gPwOk0.change (.pushProposalScope p0 .activatedAbility)
  let (gPwOk2, pwOkStackAb) := gPwOkCkpt.putStackAbility (gPwOkCkpt.object! pwId) p0 (abilityEffect := some (Effect.gainLife 3))
  let pwOkProp : ProposedSpell := {
    caster := p0, cost := ManaCost.empty, spellId := pwOkStackAb.id, original := pwOkStackAb
    originalSnapshot := gPwOk2.snapshot pwOkStackAb, kind := .activatedAbility
    sourceId := some pwId, activation := some pwSacAb, needsSacrificeOther := true
  }
  let gPwOkPrompt :=
    gPwOk2.changes #[.proposedSpell (some pwOkProp), .pending (.resolutionChoice p0 (.payProposalCost pwId .sacrificeArtifactOrCreature))]
  let gPwSucceeded := mustApply gPwOkPrompt p0 (.sacrifice baubleId)
  let loyaltyPostSacOk :=
    gPwReversed.proposedSpell.isNone &&
    gPwReversed.stack.isEmpty &&
    (gPwReversed.permanentsOf p0).any (·.id == pwHelmId) &&
    (gPwReversed.object! pwId).status.loyaltyCounters == 3 &&
    gPwSucceeded.proposedSpell.isNone &&
    gPwSucceeded.stack.size == 1 &&
    (gPwSucceeded.object! pwId).status.loyaltyCounters == 1
  mustHold "4c.loyaltyPostSac" loyaltyPostSacOk &&
  mustHold "4.replay" (replayOk #[gPwReversed]) &&
  mustHold "4.replay" (replayOk #[gPwSucceeded])

end Part7G8

end Phase37Item4EventAlignment

/-! ### Phase 38 Item 1: `Core.replayKeptStreamCore` `ObjectId`/`EffectId` collision remapping, raw-battlefield `queueUnreturnedLinked`, multi-hop `followMoved`, `g.over` finality, and mid-`.continueCheckpointReplay` departure invariants -/
section Phase38Item1EventAlignment

namespace Part7G9

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def p3 : PlayerId := ⟨3⟩

private def g4 :=
  (miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })).change
    (.addPlayer { id := p3, name := "Jace" })

private def cageDef : CardDef := { name := "P38i1 Cage", types := #[.enchantment] }

private def altarDef : CardDef := { name := "P38i1 Altar", types := #[.artifact] }

private def leyADef : CardDef := { name := "P38i1 LeyA", types := #[.enchantment] }

private def leyBDef : CardDef := { name := "P38i1 LeyB", types := #[.enchantment] }

#guard
  let tokDef : CardDef := { bear with name := "P38i1 Token", isToken := true }
  -- 1a & 1b. `Core.replayKeptStreamCore` `ObjectId` + `EffectId` collision remapping across live CR 610.3
  --          returns (`ZoneEvent.created`, multi-hop `ZoneEvent.moved` + `followMoved`, `TriggerQueueEvent.putOnStack`,
  --          `CastEvent.abilityActivated`, and `ContinuousEffectEvent.created`), plus `queueUnreturnedLinked`
  --          raw-battlefield cross-batch scoping:
  let gColBase0 :=
    insertObject
      (addPermanent
        (addPermanent (addPermanent (addPermanent g4 cageDef p1 p1) altarDef p2 p2) bear p0 p0)
        bear p3 p3)
      bear p0 (.hand p0)
  let p1Cage := (gColBase0.permanentsOf p1)[0]!
  let p2Altar := (gColBase0.permanentsOf p2)[0]!
  let p0Victim := (gColBase0.permanentsOf p0)[0]!
  let p3CloneTarget := (gColBase0.permanentsOf p3)[0]!
  let p0HandCard := (gColBase0.player p0).hand.back!
  let copyChoiceId : ReplacementId := {
    kind := .entersAsCopyCreatureUntilEot p3CloneTarget.id
    object := none
  }
  -- Give `p0`'s exiled `p0Victim` a mandatory `.entersAsCopyCreatureUntilEot p3CloneTarget.id` replacement so
  -- its live CR 610.3 return allocates BOTH a new `ObjectId` AND a new `EffectId` (`.copy ...`) at the end of `B_1`:
  let gCol0 :=
    ((((gColBase0.exileUntilSourceLeaves (some p1Cage.id) p0Victim (cause := some testCause)).phaseOut
      (gColBase0.object! p1Cage.id) (cause := some testCause)).createEffect
      (.control p2Altar.id p0) (cause := some testCause)).createEffect
      (.replacement {
        id := copyChoiceId, source := some p3CloneTarget.id, controller := some p0, affectedPlayer := p0,
        kind := .entersAsCopyCreatureUntilEot p0Victim.id p3CloneTarget.id }) (cause := some testCause))
  let exVictimId := (gCol0.objects.filter (fun o => o.zone == .exile && o.owner == p0))[0]!.id
  -- Update the replacement spec to target the actual exiled `exVictimId`:
  let copyExId : ReplacementId := {
    kind := .entersAsCopyCreatureUntilEot p3CloneTarget.id
    object := some exVictimId
  }
  let gColCkpt0 :=
    (gCol0.createEffect
      (.replacement {
        id := copyExId, source := some p3CloneTarget.id, controller := some p0, affectedPlayer := p0,
        kind := .entersAsCopyCreatureUntilEot exVictimId p3CloneTarget.id }) (cause := some testCause)).change
      (.pushProposalScope p0 .activatedAbility)
  let (gCol1, colPropAb) := gColCkpt0.putStackAbility p2Altar p0 (abilityEffect := some (Effect.gainLife 1))
  let colProp : ProposedSpell := {
    caster := p0, cost := ManaCost.empty, spellId := colPropAb.id, original := colPropAb
    originalSnapshot := gCol1.snapshot colPropAb, kind := .activatedAbility, sourceId := some p2Altar.id
  }
  let gCol2 := gCol1.changes #[.proposedSpell (some colProp), .pending (.chooseX p0)]
  -- Batch `B_1` (using `withBatchCore` so `queuedLinkedExile` is NOT flushed yet in the original stream,
  -- leaving phased-out `p1Cage` on raw `.battlefield` before `B_1` with unreturned `exVictimId` for `queueUnreturnedLinked`!):
  let depCause := some (EventCause.gameRule .playerLeftGame)
  let gColAfterB1 :=
    gCol2.withBatchCore depCause fun g =>
      let g := g.record (GameEvent.playerLeftGame g.turnNumber p1 (cause := depCause))
      g.objectLeavesTheGame (g.object! p1Cage.id) p1
  -- Clear `queuedLinkedExile` in the synthetic pre-reversal stream so `B_2` allocates the EXACT `ObjectId` and `EffectId`
  -- slots that `B_1`'s live CR 610.3 return will allocate during `replayKeptStreamCore`!
  let gColPreB2 := gColAfterB1.change .clearQueuedLinkedExile
  let gColAfterB2 :=
    gColPreB2.withBatch (some testCause) fun g =>
      -- (i) `ZoneEvent.created`: token gets raw `ObjectId` colliding with `exVictimId`'s live return!
      let (g, createdTok) := g.createOneToken p0 tokDef (cause := some testCause)
      -- (ii) Multi-hop `ZoneEvent.moved`: `p0HandCard` -> `.exile` -> `.graveyard p0`!
      let (g, hop1Id) := g.move p0HandCard .exile (cause := some testCause)
      let (g, _hop2Id) := g.move hop1Id (.graveyard p0) (cause := some testCause)
      -- (iii) `ContinuousEffectEvent.created`: allocates raw `EffectId` colliding with `.entersAsCopyCreatureUntilEot`'s effect!
      let g := g.createEffect (.layered (.objects #[createdTok.id]) (.ptModify 1 1) .untilEndOfTurn) (cause := some testCause)
      -- (iv) `TriggerQueueEvent.putOnStack`: stack a trigger whose `stackObj` collides!
      let g :=
        g.putQueuedTrigger p0 (g.object! createdTok.id)
          (TriggeredAbility.mkTrigger .thisEnters (Effect.gainLife 2)) .thisEnters (some 2) (some 2)
          (eventCause := some testCause)
      -- (v) `CastEvent.abilityActivated`: materialize and record a non-mana ability activation on `createdTok`!
      let (g, keptAbObj) := g.putStackAbility (g.object! createdTok.id) p0 (abilityEffect := some (Effect.gainLife 1))
      g.record (GameEvent.abilityActivated g.turnNumber keptAbObj.id (g.snapshot (g.object! createdTok.id)) p0
        (.nonMana none false false false none false) (cause := some testCause))
  -- Now `p2` concedes, aborting `colProp` and running `reverseToProposalCheckpoint?` across `[B_1, B_2]`!
  let gColReversed := mustApply gColAfterB2 p2 .concede
  let allObjIds := gColReversed.objects.map (·.id)
  let allEffIds := gColReversed.activeEffects.map Prod.fst
  let returnedClones :=
    gColReversed.permanentsOf p0 |>.filter (fun o => !o.printed.isToken && o.id != p0Victim.id)
  let keptTokens :=
    gColReversed.permanentsOf p0 |>.filter (fun o => o.printed.isToken && o.name == tokDef.name)
  let multiHopResolved := gColReversed.followMoved p0HandCard
  let collisionRemapOk :=
    gColReversed.proposedSpell.isNone &&
    allObjIds.toList.eraseDups.length == allObjIds.size &&
    allEffIds.toList.eraseDups.length == allEffIds.size &&
    returnedClones.size == 1 &&
    keptTokens.size == 1 &&
    -- The remapped `+1/+1` effect targets the remapped `keptTokens[0]!`, NOT `returnedClones[0]!`:
    gColReversed.power keptTokens[0]! == 3 &&
    -- Multi-hop `followMoved` resolves `p0HandCard` all the way to its final remapped `.graveyard p0` object:
    (gColReversed.findObject? multiHopResolved).any (·.zone == .graveyard p0) &&
    -- Both the remapped trigger and remapped activated ability remain on `.stack` with distinct valid objects:
    gColReversed.stack.size == 2 &&
    gColReversed.stack.all (fun se => (gColReversed.findObject? se.objectId).any (·.zone == .stack))
  mustHold "1ab.collisionRemapAndLinked" collisionRemapOk &&
  mustHold "1.replay" (replayOk #[gColReversed])

#guard
  -- 1c. `g.over == true` proposal-reversal finality (`suppressInteractiveReplay` suppresses interactive
  --     `Pending.chooseReplacement` pauses on CR 610.3 return when `reverseProposedSpell` runs at `g.over == true`):
  let g3p := miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })
  let gOver0 :=
    addPermanent
      (addPermanent
        (addPermanent (addPermanent (addPermanent g3p cageDef p1 p1) altarDef p2 p2) bear p0 p0)
        leyADef p0 p0)
      leyBDef p0 p0
  let ovCage := (gOver0.permanentsOf p1)[0]!
  let ovAltar := (gOver0.permanentsOf p2)[0]!
  let ovBear := (gOver0.permanentsOf p0).find? (·.name == bear.name) |>.get!
  let ovLeyA := (gOver0.permanentsOf p0).find? (·.name == leyADef.name) |>.get!.id
  let ovLeyB := (gOver0.permanentsOf p0).find? (·.name == leyBDef.name) |>.get!.id
  let ovRidA : ReplacementId := { kind := .entersWithExtraCounters, object := some ovLeyA, counterKind := some .plusOnePlusOne }
  let ovRidB : ReplacementId := { kind := .entersWithExtraCounters, object := some ovLeyB, counterKind := some .plusOnePlusOne }
  let gOverCkpt :=
    (((((gOver0.exileUntilSourceLeaves (some ovCage.id) ovBear (cause := some testCause)).createEffect
      (.control ovCage.id p0) (cause := some testCause)).createEffect
      (.control ovAltar.id p0) (cause := some testCause)).createEffect
      (.replacement {
        id := ovRidA, source := some ovLeyA, controller := some p0, affectedPlayer := p0,
        kind := .entersWithExtraCounters none .plusOnePlusOne 1 }) (cause := some testCause)).createEffect
      (.replacement {
        id := ovRidB, source := some ovLeyB, controller := some p0, affectedPlayer := p0,
        kind := .entersWithExtraCounters none .plusOnePlusOne 2 }) (cause := some testCause)).change
      (.pushProposalScope p0 .activatedAbility)
  let gOverAct0 := gOverCkpt.change (.beginProposalAction .costAction)
  let (gOverAct1, ovAb) := gOverAct0.putStackAbility ovAltar p0 (abilityEffect := some (Effect.gainLife 1))
  let ovSacCause := some (EventCause.costPayment .sacrifice p0 (some ovAb.id))
  let gOverSac :=
    gOverAct1.withBatch ovSacCause fun g =>
      g.sacrificeToGraveyard (g.object! ovCage.id) "sac" (cause := ovSacCause)
  let gOverRet := mustApply gOverSac p0 (.chooseReplacement ovRidA)
  let ovProp : ProposedSpell := {
    caster := p0, cost := ManaCost.empty, spellId := ovAb.id, original := ovAb
    originalSnapshot := gOverRet.snapshot ovAb, kind := .activatedAbility, sourceId := some ovAltar.id
  }
  let gOverReady :=
    (gOverRet.changes #[.proposedSpell (some ovProp), .pending (.chooseX p0)]).change .endProposalAction
  let gOverAfterP1 := mustApply gOverReady p1 .concede
  let gOverEnded :=
    (gOverAfterP1.ceaseToExist ovAb.id (cause := some testCause) (reconcileControl := false)).record
      (GameEvent.gameEnded gOverAfterP1.turnNumber (.won p0) (cause := some testCause))
  let gOverReversed := gOverEnded.afterTriggerTargetsChosen
  let gameOverFinalityOk :=
    gOverReversed.over &&
    gOverReversed.pending == Pending.none &&
    gOverReversed.proposedSpell.isNone &&
    gOverReversed.proposalCheckpoints.isEmpty &&
    (gOverReversed.permanentsOf p0).any (·.name == bear.name)
  mustHold "1c.gameOverFinality" gameOverFinalityOk &&
  mustHold "1.replay" (replayOk #[gOverReversed])

#guard
  -- 1d. Mid-`.continueCheckpointReplay` 3rd-player departure CR 104.2a / CR 726.4 / CR 800.4c invariants:
  --     (i) 5-player game (`p0..p4`, `activePlayer := p3`): `p2` is monarch and controls `p0`-owned,
  --         `p3`-defaultControlled `midOrph` via `.whileSourceOnBattlefield midAltar.id`. `p1` concedes (`B1`),
  --         then `p2` concedes (`B2`, making `activePlayer` `p3` monarch and expiring `.control p2` onto `p3`),
  --         which aborts `p0`'s proposal on `midAltar` and pauses `.continueCheckpointReplay` on `B1`'s CR 610.3
  --         return (`mRidA`/`mRidB`) BEFORE `B2` replays. During that pause, **3rd player `p3` concedes**!
  --         When `p0` answers `mRidA`, `B2` replays: `becameMonarch p3` redirects to `p4` (`nextLiving p3`, CR 726.4)
  --         and `midOrph` (now lacking any living controller) is exiled via `orphanExiles` (CR 800.4c)!
  --     (ii) 4-player game (`p0..p3`): same mid-`.continueCheckpointReplay` pause after `p1` (`B1`) + `p2` (`B2`),
  --          then **3rd player `p3` concedes during the pause**; when `p0` answers `mRidA`, replaying `B2` leaves
  --          only `p0` in the game and ends the game immediately (`gMid4Done.over == true`, CR 104.2a)!
  let p4 : PlayerId := ⟨4⟩
  let g5Base := g4.change (.addPlayer { id := p4, name := "Chandra" })
  let g5 := g5Base.record (GameEvent.turnBegan g5Base.turnNumber p3 false)
  let gMid5Base :=
    addPermanent
      (addPermanent
        (addPermanent
          (addPermanent (addPermanent (addPermanent g5 cageDef p1 p1) altarDef p2 p2) bear p0 p3)
          leyADef p0 p0)
        leyBDef p0 p0)
      bear p0 p0
  let mid5Cage := (gMid5Base.permanentsOf p1)[0]!
  let mid5Orph := (gMid5Base.permanentsOf p3).find? (·.name == bear.name) |>.get!
  let mid5Altar := (gMid5Base.permanentsOf p2)[0]!
  let mid5Vic := (gMid5Base.permanentsOf p0).find? (·.name == bear.name) |>.get!
  let mid5LeyA := (gMid5Base.permanentsOf p0).find? (·.name == leyADef.name) |>.get!.id
  let mid5LeyB := (gMid5Base.permanentsOf p0).find? (·.name == leyBDef.name) |>.get!.id
  let m5RidA : ReplacementId := { kind := .entersWithExtraCounters, object := some mid5LeyA, counterKind := some .plusOnePlusOne }
  let m5RidB : ReplacementId := { kind := .entersWithExtraCounters, object := some mid5LeyB, counterKind := some .plusOnePlusOne }
  let gMid5Ckpt :=
    (((((((gMid5Base.record (GameEvent.becameMonarch gMid5Base.turnNumber p2 none (cause := some testCause))).exileUntilSourceLeaves
      (some mid5Cage.id) mid5Vic (cause := some testCause)).createEffect
      (.layered (.objects #[mid5Orph.id]) (.control p2) (.whileSourceOnBattlefield mid5Altar.id))
      (cause := some testCause)).createEffect
      (.control mid5Cage.id p0) (cause := some testCause)).createEffect
      (.control mid5Altar.id p0) (cause := some testCause)).createEffect
      (.replacement {
        id := m5RidA, source := some mid5LeyA, controller := some p0, affectedPlayer := p0,
        kind := .entersWithExtraCounters none .plusOnePlusOne 1 }) (cause := some testCause)).createEffect
      (.replacement {
        id := m5RidB, source := some mid5LeyB, controller := some p0, affectedPlayer := p0,
        kind := .entersWithExtraCounters none .plusOnePlusOne 2 }) (cause := some testCause)).change
      (.pushProposalScope p0 .activatedAbility)
  let gMid5Act1 := gMid5Ckpt.change (.beginProposalAction .costAction)
  let (gMid5Act2, mid5Ab) := gMid5Act1.putStackAbility mid5Altar p0 (abilityEffect := some (Effect.gainLife 1))
  let sacMid5Cause := some (EventCause.costPayment .sacrifice p0 (some mid5Ab.id))
  let gMid5Sac :=
    gMid5Act2.withBatch sacMid5Cause fun g =>
      g.sacrificeToGraveyard (g.object! mid5Cage.id) "sac" (cause := sacMid5Cause)
  let gMid5Ret := mustApply gMid5Sac p0 (.chooseReplacement m5RidA)
  let mid5Prop : ProposedSpell := {
    caster := p0, cost := ManaCost.empty, spellId := mid5Ab.id, original := mid5Ab
    originalSnapshot := gMid5Ret.snapshot mid5Ab, kind := .activatedAbility, sourceId := some mid5Altar.id
  }
  let gMid5Ready :=
    (gMid5Ret.changes #[.proposedSpell (some mid5Prop), .pending (.chooseX p0)]).change .endProposalAction
  let gMid5P1 := mustApply gMid5Ready p1 .concede
  let gMid5Paused := mustApply gMid5P1 p2 .concede
  let gMid5AfterP3 := mustApply gMid5Paused p3 .concede
  let gMid5Done := mustApply gMid5AfterP3 p0 (.chooseReplacement m5RidA)
  let gMid4Base :=
    addPermanent
      (addPermanent
        (addPermanent
          (addPermanent (addPermanent g4 cageDef p1 p1) altarDef p2 p2)
          leyADef p0 p0)
        leyBDef p0 p0)
      bear p0 p0
  let mid4Cage := (gMid4Base.permanentsOf p1)[0]!
  let mid4Altar := (gMid4Base.permanentsOf p2)[0]!
  let mid4Vic := (gMid4Base.permanentsOf p0).find? (·.name == bear.name) |>.get!
  let mid4LeyA := (gMid4Base.permanentsOf p0).find? (·.name == leyADef.name) |>.get!.id
  let mid4LeyB := (gMid4Base.permanentsOf p0).find? (·.name == leyBDef.name) |>.get!.id
  let m4RidA : ReplacementId := { kind := .entersWithExtraCounters, object := some mid4LeyA, counterKind := some .plusOnePlusOne }
  let m4RidB : ReplacementId := { kind := .entersWithExtraCounters, object := some mid4LeyB, counterKind := some .plusOnePlusOne }
  let gMid4Ckpt :=
    (((((gMid4Base.exileUntilSourceLeaves (some mid4Cage.id) mid4Vic (cause := some testCause)).createEffect
      (.control mid4Cage.id p0) (cause := some testCause)).createEffect
      (.control mid4Altar.id p0) (cause := some testCause)).createEffect
      (.replacement {
        id := m4RidA, source := some mid4LeyA, controller := some p0, affectedPlayer := p0,
        kind := .entersWithExtraCounters none .plusOnePlusOne 1 }) (cause := some testCause)).createEffect
      (.replacement {
        id := m4RidB, source := some mid4LeyB, controller := some p0, affectedPlayer := p0,
        kind := .entersWithExtraCounters none .plusOnePlusOne 2 }) (cause := some testCause)).change
      (.pushProposalScope p0 .activatedAbility)
  let gMid4Act1 := gMid4Ckpt.change (.beginProposalAction .costAction)
  let (gMid4Act2, mid4Ab) := gMid4Act1.putStackAbility mid4Altar p0 (abilityEffect := some (Effect.gainLife 1))
  let sacMid4Cause := some (EventCause.costPayment .sacrifice p0 (some mid4Ab.id))
  let gMid4Sac :=
    gMid4Act2.withBatch sacMid4Cause fun g =>
      g.sacrificeToGraveyard (g.object! mid4Cage.id) "sac" (cause := sacMid4Cause)
  let gMid4Ret := mustApply gMid4Sac p0 (.chooseReplacement m4RidA)
  let mid4Prop : ProposedSpell := {
    caster := p0, cost := ManaCost.empty, spellId := mid4Ab.id, original := mid4Ab
    originalSnapshot := gMid4Ret.snapshot mid4Ab, kind := .activatedAbility, sourceId := some mid4Altar.id
  }
  let gMid4Ready :=
    (gMid4Ret.changes #[.proposedSpell (some mid4Prop), .pending (.chooseX p0)]).change .endProposalAction
  let gMid4P1 := mustApply gMid4Ready p1 .concede
  let gMid4Paused := mustApply gMid4P1 p2 .concede
  let gMid4AfterP3 := mustApply gMid4Paused p3 .concede
  let gMid4Done := mustApply gMid4AfterP3 p0 (.chooseReplacement m4RidA)
  mustHold "1d.5pPaused" gMid5Paused.sbaPaused &&
  mustHold "1d.5pPaused" !gMid5Paused.over &&
  mustHold "1d.5pPaused" !gMid5AfterP3.over &&
  mustHold "1d.5pMonarch" (!(gMid5Done.player p3).isMonarch) &&
  mustHold "1d.5pMonarch" ((gMid5Done.player p4).isMonarch) &&
  mustHold "1d.5pOrphanExiled" (gMid5Done.followMovedToZone? mid5Orph.id (· == .exile)).isSome &&
  mustHold "1.replay" (replayOk #[gMid5Paused]) &&
  mustHold "1.replay" (replayOk #[gMid5AfterP3]) &&
  mustHold "1.replay" (replayOk #[gMid5Done]) &&
  mustHold "1d.4pOver" gMid4Paused.sbaPaused &&
  mustHold "1d.4pOver" !gMid4AfterP3.over &&
  mustHold "1d.4pOver" gMid4Done.over &&
  mustHold "1d.4pOver" (gMid4Done.result == some (.won p0)) &&
  mustHold "1d.4pOver" (gMid4Done.pending == Pending.none) &&
  mustHold "1.replay" (replayOk #[gMid4Paused]) &&
  mustHold "1.replay" (replayOk #[gMid4AfterP3]) &&
  mustHold "1.replay" (replayOk #[gMid4Done])

end Part7G9

end Phase38Item1EventAlignment

end Mtg.Engine.EventTests
