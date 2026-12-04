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

/-! ### Phase 38 Item 2: `playersDepartedSinceCheckpoint` + outer `ckptPending`/pre-proposal task ordering, `Pending.chooseLegend` CR 704.5j characteristic re-validation, and `finishAndGrantPriority` / activation / face-up priority-owner checks -/
section Phase38Item2EventAlignment

private def lifeGainsSince38i2 (g : Game) (startIdx : Nat) (p : PlayerId) : Array Nat :=
  (g.events.extract startIdx g.events.size).filterMap fun e =>
    match e.change with
    | .rules (.life (.gained q amt)) => if q == p then some amt else none
    | _ => none

namespace Part7G10

private def p0 : PlayerId := ⟨0⟩

private def p2 : PlayerId := ⟨2⟩

private def p3 : PlayerId := ⟨3⟩

private def g4 :=
  (miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })).change
    (.addPlayer { id := p3, name := "Jace" })

private def morphDef : CardDef := {
  creature "P38i2 Morph" ManaCost.empty #[.human] 2 2 with keywords := #[.morph CostSpec.empty]
}

#guard
  let p1 : PlayerId := ⟨1⟩
  let auraDef : CardDef := { name := "P38i2 Aura", types := #[.enchantment] }
  -- 2a. `playersDepartedSinceCheckpoint` + outer `ckptPending` BEFORE pre-proposal tasks ordering across:
  --     (i) `Leaving.rewindAbortedProposalOnLeave`,
  --     (ii) `.restorePending` reversal after departure work, and
  --     (iii) standalone `Casting.reverseProposedSpellCore?`:
  let gOrd00 :=
    insertObject
      (addPermanent (addPermanent (addPermanent g4 bear p3 p3) auraDef p2 p2) morphDef p0 p0)
      bear p0 .exile
  let ordP3Bear := (gOrd00.permanentsOf p3)[0]!
  let ordP2Aura := (gOrd00.permanentsOf p2)[0]!
  let ordMorphId := (gOrd00.permanentsOf p0).find? (·.name == morphDef.name) |>.get!.id
  let gOrd0 := setFaceDown gOrd00 ordMorphId true
  let ordMorph := gOrd0.object! ordMorphId
  let ordExCard := (gOrd0.objects.filter (fun o => o.zone == .exile && o.owner == p0))[0]!
  let ordOuterPrompt : Pending := .resolutionChoice p0 (.castDuringResolution { eligible := #[ordExCard.id], withoutPaying := true, acceptSingle := true, filter := .fromExileNonland })
  let ordStartIdx := gOrd0.events.size
  -- `ckpt` has `pending = ordOuterPrompt` AND pre-proposal tasks `[+7, .restorePending (.scry p1 1)]` below `.proposalScope`:
  let gOrdCkpt :=
    (gOrd0.createEffect (.layered (.objects #[ordP3Bear.id]) (.control p0) (.whileSourceOnBattlefield ordP2Aura.id))
      (cause := some testCause)).changes #[
      .pushContinuationFrame {},
      .pending ordOuterPrompt,
      .pushTask (.work (.gainLife p0 7 (some testCause))),
      .pushTask (.work (.restorePending (.scry p1 1))),
      .pushProposalScope p0 .activatedAbility ]
  -- Path (i): `Leaving.rewindAbortedProposalOnLeave` (`p1` concedes first, then `p2` concedes aborting `ordAb`):
  let (gLeave1, ordAb) := gOrdCkpt.putStackAbility ordP3Bear p0 (abilityEffect := some (Effect.gainLife 1))
  let leaveProp : ProposedSpell := {
    caster := p0, cost := ManaCost.empty, spellId := ordAb.id, original := ordAb
    originalSnapshot := gLeave1.snapshot ordAb, kind := .activatedAbility
    sourceId := some ordP3Bear.id, resolutionCast := true
  }
  let gLeaveReady := gLeave1.changes #[.proposedSpell (some leaveProp), .pending (.chooseX p0)]
  let gLeaveAfterP1 := mustApply gLeaveReady p1 .concede
  let gLeaveRewound := mustApply gLeaveAfterP1 p2 .concede
  let leaveBeforeDeclineOk :=
    mustHold "2a.i.prePend" (gLeaveRewound.pending == ordOuterPrompt) &&
    mustHold s!"2a.i.preLife:{reprStr (lifeGainsSince38i2 gLeaveRewound ordStartIdx p0)}"
      (lifeGainsSince38i2 gLeaveRewound ordStartIdx p0 == #[])
  let gLeaveDrained := (mustApply gLeaveRewound p0 .decline).runUntilIdleOrPrompt 0
  -- Path (ii): `.restorePending` reversal (`p1` already departed since `ckpt`, while `.restorePending` only passes `departed := #[p3]`!):
  let popProp : ProposedSpell := {
    caster := p0, cost := ManaCost.empty, spellId := ordMorph.id, original := ordMorph
    originalSnapshot := gOrdCkpt.snapshot ordMorph, kind := .turnFaceUp
    sourceId := some ordMorph.id, resolutionCast := true
  }
  let gPopSteal :=
    (((gOrdCkpt.changes #[
      .proposedSpell (some popProp),
      .pending .none ]).record
      (GameEvent.playerLeftGame gOrdCkpt.turnNumber p1 (cause := some (.gameRule .playerLeftGame)))).record
      (GameEvent.playerLeftGame gOrdCkpt.turnNumber p3 (cause := some (.gameRule .playerLeftGame)))).createEffect
      (.control ordMorph.id p2) (cause := some testCause)
  let gPopRewound :=
    (gPopSteal.changes #[
      .pushTask (.work (.restorePending (.resolutionChoice p0 (.payProposalCost ordMorph.id (.costPicks #[.custom CostSpec.tapUntappedCreature.items[0]!] false))) none #[p3])),
      .pushTask (.work (.gainLife p0 4 (some testCause))) ]).runUntilIdleOrPrompt 0
  let popBeforeDeclineOk :=
    mustHold "2a.ii.prePend" (gPopRewound.pending == ordOuterPrompt) &&
    mustHold s!"2a.ii.preLife:{reprStr (lifeGainsSince38i2 gPopRewound ordStartIdx p0)}"
      (lifeGainsSince38i2 gPopRewound ordStartIdx p0 == #[4])
  let gPopDrained := (mustApply gPopRewound p0 .decline).runUntilIdleOrPrompt 0
  -- Path (iii): Standalone `Casting.reverseProposedSpellCore?` (`p1` departed mid-proposal, then `p0` reverses standalone via `pay` with `{1}` unpaid!):
  let standProp : ProposedSpell := {
    caster := p0, cost := ManaCost.ofGeneric 1, spellId := ordMorph.id, original := ordMorph
    originalSnapshot := gOrdCkpt.snapshot ordMorph, kind := .turnFaceUp
    sourceId := some ordMorph.id, resolutionCast := true
  }
  let gStandAfterP1 :=
    mustApply (gOrdCkpt.changes #[.proposedSpell (some standProp), .pending (.activateManaAbilities p0)]) p1 .concede
  let gStandRewound := mustApply gStandAfterP1 p0 .pay
  let standBeforeDeclineOk :=
    mustHold "2a.iii.prePend" (gStandRewound.pending == ordOuterPrompt) &&
    mustHold s!"2a.iii.preLife:{reprStr (lifeGainsSince38i2 gStandRewound ordStartIdx p0)}"
      (lifeGainsSince38i2 gStandRewound ordStartIdx p0 == #[])
  let gStandDrained := (mustApply gStandRewound p0 .decline).runUntilIdleOrPrompt 0
  -- Also verify `reverseProposedSpellCore?` departure reconciliation clears departed `p1`'s `afterRandom := .draw p1 1`:
  let gArCkpt :=
    gOrd0.changes #[
      .pushContinuationFrame { afterRandom := .gainLife p1 1 },
      .pending (.resolveRandom (.shuffleLibrary p1)),
      .pushProposalScope p0 .turnFaceUp ]
  let gArPostLeave :=
    (gArCkpt.record (GameEvent.playerLeftGame gArCkpt.turnNumber p1 (cause := some (.gameRule .playerLeftGame)))).changes #[
      .proposedSpell (some standProp),
      .pending (.activateManaAbilities p0) ]
  let gArScrubbed := mustApply gArPostLeave p0 .pay
  mustHold "2a.ckptDepartedAndOrdering" leaveBeforeDeclineOk &&
  mustHold "2a.ckptDepartedAndOrdering" (mustHold s!"2a.i.postLife:{reprStr (lifeGainsSince38i2 gLeaveDrained ordStartIdx p0)}"
      (lifeGainsSince38i2 gLeaveDrained ordStartIdx p0 == #[7])) &&
  mustHold "2.replay" (replayOk #[gLeaveRewound]) &&
  mustHold "2.replay" (replayOk #[gLeaveDrained]) &&
  mustHold "2a.ckptDepartedAndOrdering" popBeforeDeclineOk &&
  mustHold "2a.ckptDepartedAndOrdering" (mustHold s!"2a.ii.postLife:{reprStr (lifeGainsSince38i2 gPopDrained ordStartIdx p0)}"
      (lifeGainsSince38i2 gPopDrained ordStartIdx p0 == #[4, 7])) &&
  mustHold "2.replay" (replayOk #[gPopRewound]) &&
  mustHold "2.replay" (replayOk #[gPopDrained]) &&
  mustHold "2a.ckptDepartedAndOrdering" standBeforeDeclineOk &&
  mustHold "2a.ckptDepartedAndOrdering" (mustHold s!"2a.iii.postLife:{reprStr (lifeGainsSince38i2 gStandDrained ordStartIdx p0)}"
      (lifeGainsSince38i2 gStandDrained ordStartIdx p0 == #[7])) &&
  mustHold "2.replay" (replayOk #[gStandRewound]) &&
  mustHold "2.replay" (replayOk #[gStandDrained]) &&
  mustHold "2a.ckptDepartedAndOrdering" (mustHold "2a.ar" (gArScrubbed.afterRandom == .none)) &&
  mustHold "2.replay" (replayOk #[gArScrubbed])

#guard
  -- 2b. `Pending.chooseLegend` CR 704.5j characteristic re-validation across `Leaving`,
  --     `Continuations.stepWorkStep` (`.restorePending`), `StateBasedActions.checkSBACounted`, and `Decisions.keepLegend`:
  let gLeg0 := addPermanent (addPermanent (addPermanent g4 bear p0 p0) bear p0 p0) bear p0 p0
  let bIds := (gLeg0.permanentsOf p0).map (·.id)
  let gLegAll :=
    gLeg0.createEffect (.layered (.objects bIds) (.types .add #[] #[] #[.legendary]) .indefinite)
      (cause := some testCause)
  let legEffId := gLegAll.activeEffects.back!.1
  -- Rename `bIds[2]!` so only `bIds[0]!` and `bIds[1]!` match `bear.name`:
  let renamedDef : CardDef := { bear with name := "Renamed Cub", supertypes := #[.legendary] }
  let gLegTwoMatch :=
    (gLegAll.createEffect (.copy bIds[2]! renamedDef) (cause := some testCause)).change
      (.pending (.chooseLegend p0 bear.name bIds))
  -- Pre-`sbaPaused` `checkSBACounted` narrows `bIds` (size 3 -> size 2) and returns `(g, false)`:
  let (gLegNarrowed, sbaDidNarrow) := gLegTwoMatch.checkSBACounted
  -- `keepLegend` rejects keeping non-matching `bIds[2]!`, and keeping `bIds[0]!` buries ONLY `bIds[1]!` (leaving `bIds[2]!` on `.battlefield`!):
  let keepNonMatchRejected :=
    match gLegTwoMatch.keepLegend p0 bIds[2]! with
    | .error _ => true
    | .ok _ => false
  let gLegKept := mustApply gLegTwoMatch p0 (.keepLegend bIds[0]!)
  -- Now expire `legEffId` AFTER `checkSBA` opened `.chooseLegend` (even with `currentBatch.isSome`!):
  let gSbaLegendOpen := (gLeg0.createEffect
    (.layered (.objects #[bIds[0]!, bIds[1]!]) (.types .add #[] #[] #[.legendary]) .indefinite)
    (cause := some testCause)).checkSBA
  let openLegEffId := gSbaLegendOpen.activeEffects.back!.1
  let gSbaLegendExpired := gSbaLegendOpen.expireEffectById openLegEffId (cause := some testCause)
  -- `keepLegend` sees post-prompt effect expiry -> `liveIds.size == 0 < 2` -> dismisses prompt without burying either bear!
  let gSbaLegendDismissed := mustApply gSbaLegendExpired p0 (.keepLegend bIds[0]!)
  -- And on unbatched `gUnbatchedStale`, `batchPausePromptValid`, `redirectPendingAfterLeave`, `.restorePending`, and `checkSBACounted` all clear it:
  let gUnbatchedStale :=
    (gLegAll.expireEffectById legEffId (cause := some testCause)).change
      (.pending (.chooseLegend p0 bear.name #[bIds[0]!, bIds[1]!]))
  let (_, redirOut) := gUnbatchedStale.redirectPendingAfterLeave p3 (pending := gUnbatchedStale.pending)
  let gRestoreStale :=
    (gUnbatchedStale.change (.pending .none)).stepWorkStep
      (.restorePending (.chooseLegend p0 bear.name #[bIds[0]!, bIds[1]!]))
  let (gSbaClearedStale, _) := gUnbatchedStale.checkSBACounted
  let chooseLegendRevalidationOk :=
    !sbaDidNarrow &&
    gLegNarrowed.pending == .chooseLegend p0 bear.name #[bIds[0]!, bIds[1]!] &&
    keepNonMatchRejected &&
    (gLegKept.permanentsOf p0).any (·.id == bIds[0]!) &&
    !(gLegKept.permanentsOf p0).any (·.id == bIds[1]!) &&
    (gLegKept.permanentsOf p0).any (·.id == bIds[2]!) &&
    (gSbaLegendDismissed.permanentsOf p0).size == 3 &&
    gSbaLegendDismissed.pending == Pending.none &&
    !gUnbatchedStale.batchPausePromptValid gUnbatchedStale.pending &&
    redirOut == Pending.none &&
    gRestoreStale.pending == Pending.none &&
    gSbaClearedStale.pending == Pending.none
  mustHold "2b.chooseLegendRevalidation" chooseLegendRevalidationOk &&
  mustHold "2.replay" (replayOk #[gLegNarrowed]) &&
  mustHold "2.replay" (replayOk #[gLegKept]) &&
  mustHold "2.replay" (replayOk #[gSbaLegendOpen]) &&
  mustHold "2.replay" (replayOk #[gSbaLegendDismissed]) &&
  mustHold "2.replay" (replayOk #[gRestoreStale]) &&
  mustHold "2.replay" (replayOk #[gSbaClearedStale])

#guard
  -- 2c. `finishAndGrantPriority` default `queuedPriorityRecipient?` fallback + runtime priority-owner
  --     behavior for activation / face-up `WorkStep`s (standalone vs. enclosing `.driver (.receivePriority p0)`):
  let gDefPrio := (g4.pushTask (.driver (.receivePriority p2))).finishAndGrantPriority
  let gP2Morph0 := addPermanent g4 morphDef p2 p2
  let p2MorphId := (gP2Morph0.permanentsOf p2)[0]!.id
  let gP2MorphFd := setFaceDown gP2Morph0 p2MorphId true
  let (gCaStack, caAb) := (gP2Morph0.change (.pushProposalScope p2 .activatedAbility)).putStackAbility
    (gP2Morph0.object! p2MorphId) p2 (abilityEffect := some (Effect.gainLife 1))
  let caProp : ProposedSpell := {
    caster := p2, cost := ManaCost.empty, spellId := caAb.id, original := caAb
    originalSnapshot := gCaStack.snapshot caAb, kind := .activatedAbility, sourceId := some p2MorphId
  }
  let gCaBase := gCaStack.change (.proposedSpell (some caProp))
  let gCaStand := (gCaBase.pushTask (.work .completeActivation)).runUntilIdleOrPrompt 0
  let gCaEncl :=
    ((gCaBase.change (.insertTask 0 (.driver (.receivePriority p0)))).pushTask (.work .completeActivation)).runUntilIdleOrPrompt 0
  let gActStand :=
    (g4.pushTask (.work (.finishBecomeActivated p2 "Src" none none none none none))).runUntilIdleOrPrompt 0
  let gActEncl :=
    ((g4.pushTask (.driver (.receivePriority p0))).pushTask
      (.work (.finishBecomeActivated p2 "Src" none none none none none))).runUntilIdleOrPrompt 0
  let gLoyStand :=
    (g4.pushTask (.work (.finishPostLoyaltyActivated p2 "Src" none none none none none))).runUntilIdleOrPrompt 0
  let gLoyEncl :=
    ((g4.pushTask (.driver (.receivePriority p0))).pushTask
      (.work (.finishPostLoyaltyActivated p2 "Src" none none none none none))).runUntilIdleOrPrompt 0
  let gTfStand :=
    (gP2MorphFd.pushTask (.work (.finishTurnFaceUp p2 p2MorphId))).runUntilIdleOrPrompt 0
  let gTfEncl :=
    ((gP2MorphFd.pushTask (.driver (.receivePriority p0))).pushTask
      (.work (.finishTurnFaceUp p2 p2MorphId))).runUntilIdleOrPrompt 0
  let endsWithPrioArmsOk :=
    gDefPrio.priority == p2 &&
    !(TaskFrame.work .completeActivation).isControlOwner &&
    !(TaskFrame.work (.finishBecomeActivated p2 "Src" none none none none none)).isControlOwner &&
    !(TaskFrame.work (.finishPostLoyaltyActivated p2 "Src" none none none none none)).isControlOwner &&
    !(TaskFrame.work (.finishTurnFaceUp p2 p2MorphId)).isControlOwner &&
    (TaskFrame.driver (.receivePriority p2)).isControlOwner &&
    gCaStand.priority == p2 && gCaEncl.priority == p0 &&
    gActStand.priority == p2 && gActEncl.priority == p0 &&
    gLoyStand.priority == p2 && gLoyEncl.priority == p0 &&
    !(gTfStand.object! p2MorphId).status.faceDown && gTfStand.priority == p2 &&
    !(gTfEncl.object! p2MorphId).status.faceDown && gTfEncl.priority == p0
  mustHold "2c.endsWithPrioArms" endsWithPrioArmsOk &&
  mustHold "2.replay" (replayOk #[gDefPrio]) &&
  mustHold "2.replay" (replayOk #[gCaStand]) &&
  mustHold "2.replay" (replayOk #[gCaEncl]) &&
  mustHold "2.replay" (replayOk #[gActStand]) &&
  mustHold "2.replay" (replayOk #[gActEncl]) &&
  mustHold "2.replay" (replayOk #[gLoyStand]) &&
  mustHold "2.replay" (replayOk #[gLoyEncl]) &&
  mustHold "2.replay" (replayOk #[gTfStand]) &&
  mustHold "2.replay" (replayOk #[gTfEncl])

end Part7G10

end Phase38Item2EventAlignment

/-! ### Phase 38 Item 3: Pre-mutation `pre` control snapshots, phased-out Layer 1/2 scopes + CR 502.1 `phaseInControlled` & `phaseInControlledLoop`, `flushQueuedLinkedExileFwd`, and pause-safe `afterTriggerTargetsChosen` / `finishOneResolution` -/
section Phase38Item3EventAlignment

namespace Part7G11

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def p3 : PlayerId := ⟨3⟩

private def g4 :=
  (miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })).change
    (.addPlayer { id := p3, name := "Jace" })

private def hostDef : CardDef := { name := "P38i3 Host", types := #[.artifact] }

private def flyerDef : CardDef := {
  creature "P38i3 Flyer" ManaCost.empty #[.bird] 2 2 with keywords := #[Keyword.flying]
}

-- 3c. `flushQueuedLinkedExileFwd` after `Phasing.phaseOut`, `Core.createEffects`, and `Leaving.removeAllCountersFrom`:
private def mkLinkedOrphan : Game × ObjectId × ObjectId :=
  let g0 := addPermanent (addPermanent (addPermanent g4 bear p3 p1) bear p0 p0) hostDef p0 p0
  let jail := (g0.permanentsOf p1)[0]!
  let vic := (g0.permanentsOf p0).find? (·.name == bear.name) |>.get!
  let anchor := (g0.permanentsOf p0).find? (·.name == hostDef.name) |>.get!
  let g1 := g0.exileUntilSourceLeaves (some jail.id) vic (cause := some testCause)
  (g1, jail.id, anchor.id)

private def _h59 := mkLinkedOrphan
private def gFlBase := _h59.1
private def flJailId := _h59.2.1
private def flAnchorId := _h59.2.2

#guard
  -- 3a. Pre-mutation `pre` snapshots on:
  --     (i) `recordRemoveCounters` (`1 -> 0` `.whileSourceHasCounter` exiles CR 800.4c permanent & removes from combat),
  --     (ii) `recordPutCounters` (`0 -> 1` `.whileSourceHasCounter` steals attacking creature & removes from combat),
  --     (iii) `addPlusOnePlusOneTo` (`0 -> 1` `.whileSourceHasCounter` steals attacking creature & removes from combat),
  --     (iv) `Movement.move` (moving card out of `.graveyard` ends `.whileInZone` control -> CR 800.4c exile), and
  --     (v) `objectLeavesTheGame` (`p2` conceding removes card in `.graveyard p2`, ending `.whileInZone` -> CR 800.4c exile):
  let gPre0 :=
    insertObject
      (insertObject
        (addPermanent (addPermanent (addPermanent (addPermanent g4 bear p3 p1) bear p2 p2) hostDef p0 p0) hostDef p0 p0)
        bear p0 (.graveyard p0))
      bear p2 (.graveyard p2)
  let p1Orph := (gPre0.permanentsOf p1)[0]!
  let p2Atk := (gPre0.permanentsOf p2)[0]!
  let p0Hosts := (gPre0.permanentsOf p0).filter (·.name == hostDef.name)
  let hostA := p0Hosts[0]!
  let hostB := p0Hosts[1]!
  let p0GyId := (gPre0.player p0).graveyard.back!
  let p2GyId := (gPre0.player p2).graveyard.back!
  -- (i) `recordRemoveCounters`:
  let gRem0 :=
    (((gPre0.recordPutCounters hostA.id .plusOnePlusOne 1 (some p0) (cause := some testCause)).createEffect
      (.layered (.objects #[p1Orph.id]) (.control p0) (.whileSourceHasCounter hostA.id .plusOnePlusOne))
      (cause := some testCause)).concede p1).record
      (GameEvent.becameAttacking gPre0.turnNumber (gPre0.snapshot p1Orph) (.player p2) (cause := testCause))
  let gRemDone := gRem0.recordRemoveCounters hostA.id .plusOnePlusOne 1 (byPlayer := some p0) (cause := some testCause)
  -- (ii) `recordPutCounters` (`0 -> 1`):
  let gPut0 :=
    (gPre0.createEffect
      (.layered (.objects #[p2Atk.id]) (.control p0) (.whileSourceHasCounter hostA.id .charge))
      (cause := some testCause)).record
      (GameEvent.becameAttacking gPre0.turnNumber (gPre0.snapshot p2Atk) (.player p0) (cause := testCause))
  let gPutDone := gPut0.recordPutCounters hostA.id .charge 1 (some p0) (cause := some testCause)
  -- (iii) `addPlusOnePlusOneTo` (`0 -> 1`):
  let gAddP10 :=
    (gPre0.createEffect
      (.layered (.objects #[p2Atk.id]) (.control p0) (.whileSourceHasCounter hostB.id .plusOnePlusOne))
      (cause := some testCause)).record
      (GameEvent.becameAttacking gPre0.turnNumber (gPre0.snapshot p2Atk) (.player p0) (cause := testCause))
  let gAddP1Done := gAddP10.addPlusOnePlusOneTo (gAddP10.object! hostB.id) 1 (cause := some testCause)
  -- (iv) `Movement.move`:
  let gMv0 :=
    (gPre0.createEffect
      (.layered (.objects #[p1Orph.id]) (.control p0) (.whileInZone p0GyId (.graveyard p0)))
      (cause := some testCause)).concede p1
  let (gMvDone, _) := gMv0.move p0GyId .exile (cause := some testCause)
  -- (v) `objectLeavesTheGame`:
  let gOlg0 :=
    (gPre0.createEffect
      (.layered (.objects #[p1Orph.id]) (.control p0) (.whileInZone p2GyId (.graveyard p2)))
      (cause := some testCause)).concede p1
  let gOlgDone := gOlg0.concede p2
  let preSnapshotsOk :=
    (gRemDone.followMovedToZone? p1Orph.id (· == .exile)).isSome &&
    gRemDone.events.any (fun e =>
      match e.change with | .rules (.combat (.removedFromCombat eo)) => eo.id == some p1Orph.id | _ => false) &&
    gPutDone.controllerOf (gPutDone.object! p2Atk.id) == some p0 &&
    !(gPutDone.object! p2Atk.id).status.attacking &&
    gAddP1Done.controllerOf (gAddP1Done.object! p2Atk.id) == some p0 &&
    !(gAddP1Done.object! p2Atk.id).status.attacking &&
    (gMvDone.followMovedToZone? p1Orph.id (· == .exile)).isSome &&
    (gOlgDone.followMovedToZone? p1Orph.id (· == .exile)).isSome
  -- 3b. Phased-out Layer 1/2 scope preservation (`scopeMatchesL1`/`scopeMatchesL2` keep `.creaturesWithout #[Keyword.flying]`
  --     `.control p0` active on phased-out `p1Orph` so it isn't exiled!), CR 502.1 `phaseInControlled` phase-out controller lookup,
  --     and pause-safe `phaseInControlledLoop`:
  let gPhScope0 :=
    (gPre0.createEffect (.layered (.creaturesWithout #[Keyword.flying]) (.control p0) .indefinite)
      (cause := some testCause)).concede p1
  let gPhScopedOut := gPhScope0.phaseOut (gPhScope0.object! p1Orph.id) (cause := some testCause)
  -- CR 502.1: `p2Atk` is stolen by `p0` `.untilEndOfTurn`, phases out under `p0`'s control, then `.untilEndOfTurn` expires:
  let gCr502Steal :=
    gPre0.createEffect (.layered (.objects #[p2Atk.id]) (.control p0) .untilEndOfTurn) (cause := some testCause)
  let cr502EffId := gCr502Steal.activeEffects.back!.1
  let gCr5020 :=
    (gCr502Steal.phaseOut (gCr502Steal.object! p2Atk.id) (cause := some testCause)).expireEffectById
      cr502EffId (cause := some testCause)
  let gAfterP2PhaseIn := gCr5020.phaseInControlled p2
  let gAfterP0PhaseIn := gAfterP2PhaseIn.phaseInControlled p0
  mustHold "3a.preSnapshots" preSnapshotsOk &&
  mustHold "3.replay" (replayOk #[gRemDone]) &&
  mustHold "3.replay" (replayOk #[gPutDone]) &&
  mustHold "3.replay" (replayOk #[gAddP1Done]) &&
  mustHold "3.replay" (replayOk #[gMvDone]) &&
  mustHold "3.replay" (replayOk #[gOlgDone]) &&
  mustHold "3b.phasingAndLoop" ((gPhScopedOut.object! p1Orph.id).status.phasedOut) &&
  mustHold "3b.phasingAndLoop" (gPhScopedOut.controllerOf (gPhScopedOut.object! p1Orph.id) == some p0) &&
  mustHold "3.replay" (replayOk #[gPhScopedOut]) &&
  mustHold "3b.phasingAndLoop" ((gCr5020.controllerOf (gCr5020.object! p2Atk.id)) == some p2) &&
  mustHold "3b.phasingAndLoop" ((gAfterP2PhaseIn.object! p2Atk.id).status.phasedOut) &&
  mustHold "3b.phasingAndLoop" (!(gAfterP0PhaseIn.object! p2Atk.id).status.phasedOut) &&
  mustHold "3.replay" (replayOk #[gAfterP2PhaseIn]) &&
  mustHold "3.replay" (replayOk #[gAfterP0PhaseIn])

#guard
  let leyADef : CardDef := { name := "P38i3 LeyA", types := #[.enchantment] }
  let leyBDef : CardDef := { name := "P38i3 LeyB", types := #[.enchantment] }
  -- Pause-safe `phaseInControlledLoop`: `ph1` and `ph2` both phase in for `p0`; `ph1` phasing in activates
  -- `.whileSourceOnBattlefield ph1.id` granting flying to `p1Jail`, ending `.creaturesWithout #[Keyword.flying]`
  -- `.control p0` on `p1Jail` (exiled under CR 800.4c), whose `linkedExile` returns `p0`'s bear into `leyA`/`leyB`
  -- (`Pending.chooseReplacement`), deferring `ph2`'s phase-in via `.phaseInControlledLoop` until chosen!
  let gLoopBase :=
    addPermanent
      (addPermanent
        (addPermanent
          (addPermanent (addPermanent (addPermanent g4 bear p3 p1) bear p0 p0) hostDef p0 p0)
          hostDef p0 p0)
        leyADef p0 p0)
      leyBDef p0 p0
  let lpJail := (gLoopBase.permanentsOf p1)[0]!
  let lpVic := (gLoopBase.permanentsOf p0).find? (·.name == bear.name) |>.get!
  let lpPhs := (gLoopBase.permanentsOf p0).filter (·.name == hostDef.name)
  let ph1 := lpPhs[0]!
  let ph2 := lpPhs[1]!
  let lpLeyA := (gLoopBase.permanentsOf p0).find? (·.name == leyADef.name) |>.get!.id
  let lpLeyB := (gLoopBase.permanentsOf p0).find? (·.name == leyBDef.name) |>.get!.id
  let lpRidA : ReplacementId := { kind := .entersWithExtraCounters, object := some lpLeyA, counterKind := some .plusOnePlusOne }
  let lpRidB : ReplacementId := { kind := .entersWithExtraCounters, object := some lpLeyB, counterKind := some .plusOnePlusOne }
  let gLoop0 :=
    (((((((gLoopBase.exileUntilSourceLeaves (some lpJail.id) lpVic (cause := some testCause)).createEffect
      (.layered (.creaturesWithout #[Keyword.flying]) (.control p0) .indefinite)
      (cause := some testCause)).concede p1).phaseOut ph1 (cause := some testCause)).phaseOut
      ph2 (cause := some testCause)).createEffect
      (.layered (.objects #[lpJail.id]) (.copy flyerDef) (.whileSourceOnBattlefield ph1.id))
      (cause := some testCause)).createEffect
      (.replacement {
        id := lpRidA, source := some lpLeyA, controller := some p0, affectedPlayer := p0,
        kind := .entersWithExtraCounters none .plusOnePlusOne 1 }) (cause := some testCause)).createEffect
      (.replacement {
        id := lpRidB, source := some lpLeyB, controller := some p0, affectedPlayer := p0,
        kind := .entersWithExtraCounters none .plusOnePlusOne 2 }) (cause := some testCause)
  let gLoopPaused := gLoop0.phaseInControlled p0
  let gLoopDone := (mustApply gLoopPaused p0 (.chooseReplacement lpRidA)).drainPendingContinuations
  -- Also verify `WorkStep.phaseInControlledLoop` resuming inside the enclosing `BatchId` across a mid-batch pause:
  let pinPauseBid : BatchId := ⟨981⟩
  let gPinLoop0 := ((addPermanent (addPermanent g4 hostDef p0 p0) hostDef p0 p0))
  let pinA := (gPinLoop0.permanentsOf p0)[0]!
  let pinB := (gPinLoop0.permanentsOf p0)[1]!
  let gPinOut := (gPinLoop0.phaseOut pinA (cause := some testCause)).phaseOut pinB (cause := some testCause)
  let pinStartIdx := gPinOut.events.size
  let gPinLoop1 :=
    (gPinOut.changes #[
      .pauseBatch pinPauseBid (some (.turnBased .phaseInOut)) none (some {
        objects := gPinOut.objects, players := gPinOut.players, effects := gPinOut.activeEffects,
        pending := .chooseReplacement p0 #[], stack := gPinOut.stack }) ]).phaseIn (gPinOut.object! pinA.id) (cause := some (.turnBased .phaseInOut))
  let gPinLoopResumed :=
    ((gPinLoop1.pushTask (.work (.closeBatch pinPauseBid pinStartIdx))).pushTask
      (.work (.phaseInControlledLoop #[pinB.id] (some (.turnBased .phaseInOut))))).runUntilIdleOrPrompt 0
  let pinBatches :=
    (gPinLoopResumed.events.extract pinStartIdx gPinLoopResumed.events.size).filterMap fun e =>
      match e.change with
      | .rules (.permanent (.phasedIn _ _)) => some e.batch
      | _ => none
  mustHold "3b.phasingAndLoop" gLoopPaused.sbaPaused &&
  mustHold "3b.phasingAndLoop" (!(gLoopPaused.object! ph1.id).status.phasedOut) &&
  mustHold "3b.phasingAndLoop" (!(gLoopPaused.object! ph2.id).status.phasedOut) &&
  mustHold "3b.phasingAndLoop" ((gLoopDone.permanentsOf p0).any (fun o => o.name == bear.name && o.status.plusOnePlusOne == 3)) &&
  mustHold "3.replay" (replayOk #[gLoopPaused]) &&
  mustHold "3.replay" (replayOk #[gLoopDone]) &&
  mustHold "3b.phasingAndLoop" (!(gPinLoopResumed.object! pinA.id).status.phasedOut) &&
  mustHold "3b.phasingAndLoop" (!(gPinLoopResumed.object! pinB.id).status.phasedOut) &&
  mustHold "3b.phasingAndLoop" (pinBatches == #[some pinPauseBid, some pinPauseBid]) &&
  mustHold "3b.phasingAndLoop" gPinLoopResumed.currentBatch.isNone &&
  mustHold "3.replay" (replayOk #[gPinLoopResumed])

#guard
  -- (i) `Phasing.phaseOut`:
  let gFlPhOut :=
    ((gFlBase.createEffect (.layered (.objects #[flJailId]) (.control p0) (.whileSourceOnBattlefield flAnchorId))
      (cause := some testCause)).concede p1).phaseOut (gFlBase.object! flAnchorId) (cause := some testCause)
  -- (ii) `Core.createEffects` (`effs.size > 1`):
  let gFlCe0 :=
    (gFlBase.createEffect (.layered (.creaturesWithout #[Keyword.flying]) (.control p0) .indefinite)
      (cause := some testCause)).concede p1
  let gFlCeDone :=
    gFlCe0.createEffects #[
      .copy flJailId flyerDef (untilEot := true),
      .layered (.objects #[flAnchorId]) (.types .add #[.creature] #[] #[]) .untilEndOfTurn
    ] (cause := some testCause)
  -- (iii) `Leaving.recordRemoveCountersMulti`:
  let gFlRc0 :=
    (((gFlBase.recordPutCounters flAnchorId .plusOnePlusOne 2 (some p0) (cause := some testCause)).createEffect
      (.layered (.objects #[flJailId]) (.control p0) (.whileSourceHasCounter flAnchorId .plusOnePlusOne))
      (cause := some testCause)).concede p1)
  let gFlRcDone := gFlRc0.recordRemoveCountersMulti flAnchorId (gFlRc0.object! flAnchorId).status.toCounterBag (cause := some testCause)
  let flushLinkedExileOk :=
    gFlPhOut.queuedLinkedExile.isEmpty &&
    (gFlPhOut.permanentsOf p0).any (·.name == bear.name) &&
    gFlCeDone.queuedLinkedExile.isEmpty &&
    (gFlCeDone.permanentsOf p0).any (·.name == bear.name) &&
    gFlRcDone.queuedLinkedExile.isEmpty &&
    (gFlRcDone.permanentsOf p0).any (·.name == bear.name)
  mustHold "3c.flushLinkedExile" flushLinkedExileOk &&
  mustHold "3.replay" (replayOk #[gFlPhOut]) &&
  mustHold "3.replay" (replayOk #[gFlCeDone]) &&
  mustHold "3.replay" (replayOk #[gFlRcDone])

#guard
  -- 3d. Pause-safe `Entering.finishOneResolution` (`.ability`), `PostStep.afterTriggerTargetsChosen`,
  --     and game-over `completeActiveResolutions` quiet `ceaseToExist`:
  let gFin0 :=
    (gFlBase.createEffect
      (.replacement {
        id := { kind := .entersWithExtraCounters, object := some flAnchorId, counterKind := some .plusOnePlusOne }
        source := some flAnchorId, controller := some p0, affectedPlayer := p0
        kind := .entersWithExtraCounters none .plusOnePlusOne 1 }) (cause := some testCause)).createEffect
      (.replacement {
        id := { kind := .extraCounterOnPermanents, object := some flAnchorId, counterKind := some .plusOnePlusOne }
        source := some flAnchorId, controller := some p0, affectedPlayer := p0
        kind := .entersWithExtraCounters none .plusOnePlusOne 2 }) (cause := some testCause)
  let (gFin1, finAbObj) := gFin0.putStackAbility (gFin0.object! flAnchorId) p0 (abilityEffect := some (Effect.gainLife 1))
  let gFin2 :=
    (gFin1.createEffect (.layered (.objects #[flJailId]) (.control p0) (.whileInZone finAbObj.id .stack))
      (cause := some testCause)).concede p1
  let finSnap := gFin2.snapshot (gFin2.object! finAbObj.id)
  let gFinPaused := gFin2.finishOneResolution (.ability finAbObj.id finSnap p0 (some flAnchorId) none)
  let notResolvedYet :=
    !gFinPaused.events.any (fun e =>
      match e.change with | .rules (.stackObject (.resolved eo ..)) => eo.id == some finAbObj.id | _ => false)
  let finFirstChoice :=
    match gFinPaused.pending with
    | .chooseReplacement _ chs => chs[0]!
    | _ => panic! "expected chooseReplacement"
  let gFinCompleted := (mustApply gFinPaused p0 (.chooseReplacement finFirstChoice)).drainPendingContinuations
  -- Pause-safe `afterTriggerTargetsChosen` (`PostStep.afterTriggerTargetsChosen`):
  let gAttcPaused :=
    (gFinPaused.putQueuedTrigger p0 (gFinPaused.object! flAnchorId)
      (TriggeredAbility.mkTrigger .thisEnters (Effect.dealDamage 1)) .thisEnters (some 1) (some 1)
      (eventCause := some testCause)).afterTriggerTargetsChosen
  let gAttcResumed := (mustApply gAttcPaused p0 (.chooseReplacement finFirstChoice)).drainPendingContinuations
  -- Game-over `completeActiveResolutions` quiet `ceaseToExist` (`reconcileControl := false` when `g.over`):
  let gGoRes0 :=
    (gFin2.changes #[
      .pushContinuationFrame {
        resolvingAbility := some finAbObj.id
        resolutionFinish := some (.ability finAbObj.id finSnap p0 (some flAnchorId) none) }
    ]).record (GameEvent.gameEnded gFin2.turnNumber (.won p0) (cause := some testCause))
  let gGoResDone := gGoRes0.completeActiveResolutions
  let pauseResolutionAndGameOverOk :=
    gFinPaused.sbaPaused &&
    notResolvedYet &&
    gFinCompleted.events.any (fun e =>
      match e.change with | .rules (.stackObject (.resolved eo ..)) => eo.id == some finAbObj.id | _ => false) &&
    gAttcPaused.sbaPaused &&
    gAttcResumed.pending == .chooseTargets p0 &&
    gGoResDone.over &&
    gGoResDone.pending == Pending.none &&
    gGoResDone.continuations.isEmpty &&
    (gGoResDone.findObject? finAbObj.id).isNone
  mustHold "3d.pauseResolutionAndGameOver" pauseResolutionAndGameOverOk &&
  mustHold "3.replay" (replayOk #[gFinPaused]) &&
  mustHold "3.replay" (replayOk #[gFinCompleted]) &&
  mustHold "3.replay" (replayOk #[gAttcPaused]) &&
  mustHold "3.replay" (replayOk #[gAttcResumed]) &&
  mustHold "3.replay" (replayOk #[gGoResDone])

end Part7G11

end Phase38Item3EventAlignment

/-! ### Phase 38 Item 4: Pre-sacrifice `payLoyaltyCost` + `ProposedSpell.loyaltyPaid` + `!exileSource` guards, live `proposedSpell` across final cost replacement pauses, departed `ManaAbilities` continuations, and `.crew`/`.zemoBoastExile`/`payTeamworkCreatures`/`.chooseMode` reversals -/
section Phase38Item4EventAlignment

namespace Part7G12

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def g3 := miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })

private def leyADef : CardDef := { name := "P38i4 LeyA", types := #[.enchantment] }

private def leyBDef : CardDef := { name := "P38i4 LeyB", types := #[.enchantment] }

private def baubleDef : CardDef := { name := "P38i4 Bauble", types := #[.artifact] }

#guard
  -- 4a. Upstream `payLoyaltyCost` pre-sacrifice loyalty payment (including `.stunAndSacrifice` replacement pause),
  --     `ProposedSpell.loyaltyPaid` `[0]`/`[-0]` tracking + `[+X]` payability, and `!exileSource` graveyard/hand guards:
  let pwPlusStunSacAb : ActivatedAbility := {
    cost := CostSpec.ofItems #[.loyalty (.plus 2), .putCounters (.const 1) .stun .self, .sacrifice (.exact 1) .self]
    effect := Effect.gainLife 4
  }
  let pwZeroMultiPickAb : ActivatedAbility := {
    cost := CostSpec.ofItems #[.loyalty .zero, .sacrifice (.exact 1) (.filter (.hasType .artifact)), .sacrifice (.exact 1) (.filter (.all #[.otherThan .this, .hasType .artifact]))]
    effect := Effect.gainLife 2
  }
  let pwMinusZeroSacAb : ActivatedAbility := {
    cost := CostSpec.ofItems #[.loyalty (.minus 0), .sacrifice (.exact 1) .self]
    effect := Effect.gainLife 1
  }
  let pwPlusXAb : ActivatedAbility := {
    cost := CostSpec.ofItems #[.loyalty .plusX, .sacrifice (.exact 1) (.filter (.all #[.otherThan .this, .any #[.hasType .creature, .hasType .artifact]]))]
    effect := Effect.gainLife 1
  }
  let pwDef : CardDef := {
    name := "P38i4 Walker", types := #[.artifact, .planeswalker], loyalty := some 3
    activatedAbilities := #[pwPlusStunSacAb, pwZeroMultiPickAb, pwMinusZeroSacAb, pwPlusXAb]
  }
  let gPw0 :=
    addPermanent
      (addPermanent (addPermanent (addPermanent (addPermanent g3 pwDef p0 p0) baubleDef p0 p0) baubleDef p0 p0) leyADef p0 p0)
      leyBDef p0 p0
  let pwId := (gPw0.permanentsOf p0).find? (·.name == pwDef.name) |>.get!.id
  let pwBaubleIds := (gPw0.permanentsOf p0).filter (·.name == baubleDef.name) |>.map (·.id)
  let pwLeyA := (gPw0.permanentsOf p0).find? (·.name == leyADef.name) |>.get!.id
  let pwLeyB := (gPw0.permanentsOf p0).find? (·.name == leyBDef.name) |>.get!.id
  let cAddId : ReplacementId := { kind := .extraCounterOnPermanents, object := some pwLeyA }
  let cMulId : ReplacementId := { kind := .multiplyCountersPut, object := some pwLeyB }
  let gPwRepl :=
    ((gPw0.recordPutCounters pwId .loyalty 3 (some p0) (cause := some testCause)).createEffect
      (.replacement {
        id := cAddId, source := some pwLeyA, controller := some p0, affectedPlayer := p0,
        kind := .modifyCountersPut (some pwId) none (add := 1) (mult := 1) }) (cause := some testCause)).createEffect
      (.replacement {
        id := cMulId, source := some pwLeyB, controller := some p0, affectedPlayer := p0,
        kind := .modifyCountersPut (some pwId) none (add := 0) (mult := 2) }) (cause := some testCause)
  -- Activate `[+2]` + stun + sacrificeSource: pauses on loyalty counter replacement first, then stun replacement, then sacrifices!
  let gPwPause1 := mustApply gPwRepl p0 (.activate pwId 0)
  let pwStillOnBfDuringLoyalty := (gPwPause1.findObject? pwId).any (·.isOnBattlefield)
  let gPwPause2 := mustApply gPwPause1 p0 (.chooseReplacement cAddId)
  let pwStillOnBfDuringStun :=
    (gPwPause2.findObject? pwId).any (fun o =>
      o.isOnBattlefield && o.status.loyaltyCounters == (gPwRepl.object! pwId).status.loyaltyCounters + 6) &&
    gPwPause2.proposedSpell.any (·.loyaltyPaid)
  let gPwSacDone := mustApply gPwPause2 p0 (.chooseReplacement cAddId)
  -- `[0]` loyalty (`pwZeroMultiPickAb`): sacrificing `pwId` itself on pick 1 (`sacrificeArtifact`) sets
  -- `ProposedSpell.loyaltyPaid == true` (while `sourceCounterCostPaidFor == false` per CR 118.11), keeping
  -- `sourceStillPayable`, `proposalCostPromptStillPayable`, and `becomeActivated` valid across pick 2 (`sacrificeAnotherArtifact`)!
  let gPwZero0 := gPw0.recordPutCounters pwId .loyalty 3 (some p0) (cause := some testCause)
  let gPwZeroStarted := mustApply (mustApply gPwZero0 p0 (.activate pwId 1)) p0 (.choosePermanents #[pwId])
  let zeroSpellId := gPwZeroStarted.proposedSpell.get!.spellId
  let zeroNoCounterEv := !gPwZeroStarted.sourceCounterCostPaidFor pwId (some zeroSpellId) .loyalty
  let zeroStillPayable :=
    gPwZeroStarted.sourceStillPayable gPwZeroStarted.proposedSpell.get! &&
    gPwZeroStarted.proposalCostPromptStillPayable p0 gPwZeroStarted.pending
  let gPwZeroFinished := mustApply gPwZeroStarted p0 (.choosePermanents #[pwBaubleIds[0]!])
  -- `[-0]` + `sacrificeSource` (`pwMinusZeroSacAb`) and `[+X]` (`pwPlusXAb` with `chosenX = 10 > loyaltyCounters`):
  let gPwMinusZeroDone := mustApply gPwZero0 p0 (.activate pwId 2)
  let (gPxStack, pxAb) := gPw0.putStackAbility (gPw0.object! pwId) p0 (abilityEffect := some (Effect.gainLife 1))
  let gPxAnnounced :=
    gPxStack.record (GameEvent.announced gPxStack.turnNumber pxAb.id #[] (some 10) #[] (cause := some testCause))
  let pxAbObj := gPxAnnounced.object! pxAb.id
  let pxProp : ProposedSpell := {
    caster := p0, cost := ManaCost.empty, spellId := pxAb.id, original := pxAbObj
    originalSnapshot := gPxAnnounced.snapshot pxAbObj, kind := .activatedAbility
    sourceId := some pwId, activation := some pwPlusXAb
  }
  let gPxSet := gPxAnnounced.change (.proposedSpell (some pxProp))
  let plusXPayableOk :=
    gPxSet.sourceStillPayable pxProp &&
    gPxSet.proposalCostPromptStillPayable p0 (.resolutionChoice p0 (.payProposalCost pwId .sacrificeArtifactOrCreature))
  mustHold "4a.loyaltyAndExileGuards" (mustHold "4a.pwPause1" pwStillOnBfDuringLoyalty) &&
  mustHold "4a.loyaltyAndExileGuards" (mustHold "4a.pwPause2" pwStillOnBfDuringStun) &&
  mustHold "4a.loyaltyAndExileGuards" (mustHold "4a.pwSacDone"
      ((gPwSacDone.followMovedToZone? pwId (· == .graveyard p0)).isSome &&
       gPwSacDone.proposedSpell.isNone && gPwSacDone.stack.size == 1)) &&
  mustHold "4.replay" (replayOk #[gPwPause1]) &&
  mustHold "4.replay" (replayOk #[gPwPause2]) &&
  mustHold "4.replay" (replayOk #[gPwSacDone]) &&
  mustHold "4a.loyaltyAndExileGuards" (mustHold "4a.zeroPick1"
      (gPwZeroStarted.proposedSpell.any (·.loyaltyPaid) && zeroNoCounterEv && zeroStillPayable)) &&
  mustHold "4a.loyaltyAndExileGuards" (mustHold "4a.zeroDone" (gPwZeroFinished.proposedSpell.isNone && gPwZeroFinished.stack.size == 1)) &&
  mustHold "4.replay" (replayOk #[gPwZeroStarted]) &&
  mustHold "4.replay" (replayOk #[gPwZeroFinished]) &&
  mustHold "4a.loyaltyAndExileGuards" (mustHold "4a.minusZeroDone" (gPwMinusZeroDone.proposedSpell.isNone && gPwMinusZeroDone.stack.size == 1)) &&
  mustHold "4.replay" (replayOk #[gPwMinusZeroDone]) &&
  mustHold "4a.loyaltyAndExileGuards" (mustHold "4a.plusX" plusXPayableOk)

#guard
  -- `!exileSource` graveyard/hand guards:
  let badGyExileAb : ActivatedAbility := {
    activeZones := #[.graveyard], cost := CostSpec.ofItems #[.exile (.exact 1) .battlefield .self], effect := Effect.gainLife 1
  }
  let badHandExileAb : ActivatedAbility := {
    activeZones := #[.hand], cost := CostSpec.ofItems #[.exile (.exact 1) .battlefield .self], effect := Effect.gainLife 1
  }
  let gExGuard0 := insertObject (insertObject g3 bear p0 (.graveyard p0)) bear p0 (.hand p0)
  let badGyCard := gExGuard0.object! (gExGuard0.player p0).graveyard.back!
  let badHandCard := gExGuard0.object! (gExGuard0.player p0).hand.back!
  let badGyProp : ProposedSpell := {
    caster := p0, cost := ManaCost.empty, spellId := badGyCard.id, original := badGyCard
    originalSnapshot := gExGuard0.snapshot badGyCard, kind := .activatedAbility
    sourceId := some badGyCard.id, activation := some badGyExileAb
  }
  let badHandProp : ProposedSpell := {
    caster := p0, cost := ManaCost.empty, spellId := badHandCard.id, original := badHandCard
    originalSnapshot := gExGuard0.snapshot badHandCard, kind := .activatedAbility
    sourceId := some badHandCard.id, activation := some badHandExileAb
  }
  let gyPayErr :=
    match gExGuard0.payActivationExtraCosts p0 badGyCard.id false false 0 false (some badGyExileAb) 0 with
    | .error _ => true | .ok _ => false
  let handPayErr :=
    match gExGuard0.payActivationExtraCosts p0 badHandCard.id false false 0 false (some badHandExileAb) 0 with
    | .error _ => true | .ok _ => false
  mustHold "4a.loyaltyAndExileGuards" (mustHold "4a.exileGuards"
      (!gExGuard0.sourceStillPayable badGyProp && !gExGuard0.sourceStillPayable badHandProp &&
       gyPayErr && handPayErr))

#guard
  -- 4b. Live `proposedSpell` retention across final cost-payment replacement pauses into `becomeCast` /
  --     `finishPostLoyaltyActivated` (card/control owner `p2` OR caster `p0` conceding during final sacrifice
  --     replacement pause aborts and rewinds the proposal cleanly without emitting `spellCast` / `abilityActivated`!):
  let sacBoltDef : CardDef := {
    name := "P38i4 SacBolt", manaCost := ManaCost.empty, types := #[.sorcery]
    spellAbility := some { effect := Effect.dealDamage 3, additionalCosts := #[AdditionalCostSpec.mandatory CostSpec.sacrificeArtifactOrCreature] }
  }
  let sacPingArtDef : CardDef := {
    name := "P38i4 SacCannon", types := #[.artifact]
    activatedAbilities := #[{
      cost := CostSpec.ofItems #[.sacrifice (.exact 1) .self]
      effect := Effect.dealDamage 2
    }]
  }
  let p2GrantAuraDef : CardDef := { name := "P38i4 GrantAura", types := #[.enchantment] }
  let gRet0 :=
    insertObject
      (addPermanent
        (addPermanent (addPermanent (addPermanent (addPermanent g3 sacPingArtDef p1 p1) p2GrantAuraDef p2 p2) baubleDef p0 p0) leyADef p0 p0)
        leyBDef p0 p0)
      sacBoltDef p2 .exile
  let retCannonId := (gRet0.permanentsOf p1).find? (·.name == sacPingArtDef.name) |>.get!.id
  let retP2AuraId := (gRet0.permanentsOf p2).find? (·.name == p2GrantAuraDef.name) |>.get!.id
  let retBaubleId := (gRet0.permanentsOf p0).find? (·.name == baubleDef.name) |>.get!.id
  let retLeyA := (gRet0.permanentsOf p0).find? (·.name == leyADef.name) |>.get!.id
  let retLeyB := (gRet0.permanentsOf p0).find? (·.name == leyBDef.name) |>.get!.id
  let retBoltId := (gRet0.objects.filter (fun o => o.zone == .exile && o.name == sacBoltDef.name))[0]!.id
  let sRidA : ReplacementId := { kind := .exileOppDeath, object := some retLeyA }
  let sRidB : ReplacementId := { kind := .exileOppDeath, object := some retLeyB }
  let gRet1 :=
    ((((gRet0.createEffect
      (.permission (some p0) (.playFromExile retBoltId { player := p0 }) .untilEndOfTurn)
      (cause := some testCause)).createEffect
      (.layered (.objects #[retCannonId]) (.control p0) (.whileSourceOnBattlefield retP2AuraId))
      (cause := some testCause)).createEffect
      (.replacement {
        id := sRidA, source := some retLeyA, controller := some p0, affectedPlayer := p0,
        kind := .exileInsteadOfGraveyard none false }) (cause := some testCause)).createEffect
      (.replacement {
        id := sRidB, source := some retLeyB, controller := some p0, affectedPlayer := p0,
        kind := .exileInsteadOfGraveyard none false }) (cause := some testCause))
  -- Spell cast: `p0` casts `p2`-owned `retBoltId` targeting `p1`, `.pay`, sacrifices `retBaubleId` ->
  -- pauses on `sRidA`/`sRidB` with `proposedSpell.isSome`!
  let gSpPause :=
    mustApply (mustApply (mustApply (mustApply gRet1 p0 (.cast retBoltId)) p0 (.targets #[.player p1])) p0 .pay) p0 (.sacrifice retBaubleId)
  let spellPropRetainedAtPause := gSpPause.proposedSpell.isSome && gSpPause.hasProposalScope
  let gSpTargetConceded := mustApply gSpPause p2 .concede
  let gSpAfterChoice :=
    match gSpTargetConceded.pending with
    | .chooseReplacement q chs => mustApply gSpTargetConceded q (.chooseReplacement chs[0]!)
    | _ => gSpTargetConceded
  let gSpCasterConceded := mustApply gSpPause p0 .concede
  -- Activated ability: `p0` activates `p1`-owned `retCannonId` (controlled via `p2`'s `retP2AuraId`) targeting `p1`,
  -- sacrificing `retCannonId` pauses on `sRidA`/`sRidB` with `proposedSpell.isSome`!
  let gAbPause :=
    mustApply (mustApply gRet1 p0 (.activate retCannonId 0)) p0 (.targets #[.player p1])
  let abPropRetainedAtPause := gAbPause.proposedSpell.isSome && gAbPause.hasProposalScope
  let gAbTargetConceded := mustApply gAbPause p2 .concede
  let gAbAfterChoice :=
    match gAbTargetConceded.pending with
    | .chooseReplacement q chs => mustApply gAbTargetConceded q (.chooseReplacement chs[0]!)
    | _ => gAbTargetConceded
  let gAbCasterConceded := mustApply gAbPause p0 .concede
  let hasSpellCastEv (g : Game) : Bool :=
    g.events.any (fun e => match e.change with | .rules (.cast (.spellCast ..)) => true | _ => false)
  let hasAbActEv (g : Game) : Bool :=
    g.events.any (fun e => match e.change with | .rules (.cast (.abilityActivated ..)) => true | _ => false)
  let liveProposedRetentionOk :=
    spellPropRetainedAtPause &&
    gSpAfterChoice.proposedSpell.isNone &&
    (gSpAfterChoice.permanentsOf p0).any (·.id == retBaubleId) &&
    !hasSpellCastEv gSpAfterChoice &&
    gSpCasterConceded.proposedSpell.isNone &&
    !hasSpellCastEv gSpCasterConceded &&
    abPropRetainedAtPause &&
    gAbAfterChoice.proposedSpell.isNone &&
    (gAbAfterChoice.permanentsOf p1).any (·.id == retCannonId) &&
    !hasAbActEv gAbAfterChoice &&
    gAbCasterConceded.proposedSpell.isNone &&
    !hasAbActEv gAbCasterConceded
  mustHold "4b.liveProposedRetention" liveProposedRetentionOk &&
  mustHold "4.replay" (replayOk #[gSpPause]) &&
  mustHold "4.replay" (replayOk #[gSpTargetConceded]) &&
  mustHold "4.replay" (replayOk #[gSpAfterChoice]) &&
  mustHold "4.replay" (replayOk #[gSpCasterConceded]) &&
  mustHold "4.replay" (replayOk #[gAbPause]) &&
  mustHold "4.replay" (replayOk #[gAbTargetConceded]) &&
  mustHold "4.replay" (replayOk #[gAbAfterChoice]) &&
  mustHold "4.replay" (replayOk #[gAbCasterConceded])

#guard
  -- 4c. Departed-player `finishManaAbilityMountainTrigger` & `abortDepartedManaAbilityCont` priority handoff:
  let painMtnDef : CardDef := {
    name := "P38i4 PainPeak", types := #[.land], subtypes := #[.mountain]
    activatedAbilities := #[ActivatedAbility.manaAbility
      (.oneOf (.explicit #[.colored .red, .colored .green]) (.const 1)) (damageYou := 1)]
  }
  let gPm0 :=
    (addPermanent (addPermanent (addPermanent g3 painMtnDef p0 p0) leyADef p0 p0) leyBDef p0 p0).createEffect
      (.mountainExtraRedThisTurn p0 1) (cause := some testCause)
  let pmId := (gPm0.permanentsOf p0).find? (·.name == painMtnDef.name) |>.get!.id
  let pmLeyA := (gPm0.permanentsOf p0).find? (·.name == leyADef.name) |>.get!.id
  let pmLeyB := (gPm0.permanentsOf p0).find? (·.name == leyBDef.name) |>.get!.id
  let dRidA : ReplacementId := { kind := .addNoncombatDamage, object := some pmLeyA }
  let dRidB : ReplacementId := { kind := .multiplyDamage, object := some pmLeyB }
  let gPm1 :=
    (gPm0.createEffect
      (.replacement {
        id := dRidA, source := some pmLeyA, controller := some p0, affectedPlayer := p0,
        kind := .addNoncombatDamage none 1 }) (cause := some testCause)).createEffect
      (.replacement {
        id := dRidB, source := some pmLeyB, controller := some p0, affectedPlayer := p0,
        kind := .multiplyDamage none 2 }) (cause := some testCause)
  let pmIdx := (gPm1.manaAbilityDefs (gPm1.object! pmId)).findIdx? (fun d => d.damageYou > 0) |>.get!
  let gPmPaused :=
    match gPm1.activateManaAbility p0 pmId pmIdx #[.colored .red] with
    | .ok g => g
    | .error e => panic! e
  let gPmConceded := mustApply gPmPaused p0 .concede
  -- `abortDepartedManaAbilityCont`: `prevPending = .mayPayGeneric p0 1` belongs to `p0`; when `p0` sacrifices
  -- a mana artifact (`sRidA`/`sRidB` pause) and concedes, `.restorePending` clears `.mayPayGeneric p0 1` to `.none`
  -- and the fall-through `g.receivePriority p0` grants priority to `p1`!
  let sacManaDef : CardDef := { name := "P38i4 ManaLotus", types := #[.artifact], activatedAbilities := #[ActivatedAbility.manaTapSacrificeAnyColor] }
  let gAbMaBase := addPermanent (addPermanent (addPermanent g3 sacManaDef p0 p0) leyADef p0 p0) leyBDef p0 p0
  let abMaLeyA := (gAbMaBase.permanentsOf p0).find? (·.name == leyADef.name) |>.get!.id
  let abMaLeyB := (gAbMaBase.permanentsOf p0).find? (·.name == leyBDef.name) |>.get!.id
  let mSRidA : ReplacementId := { kind := .exileOppDeath, object := some abMaLeyA }
  let mSRidB : ReplacementId := { kind := .exileOppDeath, object := some abMaLeyB }
  let gAbMa0 :=
    (((gAbMaBase.createEffect
      (.replacement {
        id := mSRidA, source := some abMaLeyA, controller := some p0, affectedPlayer := p0,
        kind := .exileInsteadOfGraveyard none false }) (cause := some testCause)).createEffect
      (.replacement {
        id := mSRidB, source := some abMaLeyB, controller := some p0, affectedPlayer := p0,
        kind := .exileInsteadOfGraveyard none false }) (cause := some testCause)).change
      (.pending (.resolutionChoice p0 (.chooseBool "may pay" (some (CostSpec.ofGeneric 1))))))
  let lotusId := (gAbMa0.permanentsOf p0).find? (·.name == sacManaDef.name) |>.get!.id
  let gAbMaPaused :=
    match gAbMa0.activateManaAbility p0 lotusId 0 #[.colored .red] with
    | .ok g => g
    | .error e => panic! e
  let gAbMaConceded := mustApply gAbMaPaused p0 .concede
  let manaDepartedEdgeOk :=
    mustHold "4c.pmPaused" gPmPaused.sbaPaused &&
    mustHold "4c.pmConceded"
      ((gPmConceded.player p0).leftTheGame && (gPmConceded.player p0).manaPool.total == 0 &&
       gPmConceded.priority == p1) &&
    mustHold "4c.abMaConceded"
      ((gAbMaConceded.player p0).leftTheGame && gAbMaConceded.pending == Pending.none &&
       gAbMaConceded.priority == p1)
  mustHold "4c.manaDepartedEdge" manaDepartedEdgeOk &&
  mustHold "4.replay" (replayOk #[gPmPaused]) &&
  mustHold "4.replay" (replayOk #[gPmConceded]) &&
  mustHold "4.replay" (replayOk #[gAbMaPaused]) &&
  mustHold "4.replay" (replayOk #[gAbMaConceded])

#guard
  -- 4d. Mid-proposal payability reversals on `.crew`, `.zemoBoastExile`, `payTeamworkCreatures` (`canPayLife`),
  --     and `.chooseMode` `decline`:
  let vehDef : CardDef := {
    name := "P38i4 Skiff", types := #[.artifact], subtypes := #[.vehicle]
    power := some (.fixed 4), toughness := some (.fixed 4), keywords := #[.crew 2]
  }
  let blackFuelDef : CardDef := {
    bear with name := "P38i4 BlackFuel", manaCost := { symbols := Array.replicate 15 (.colored .black) }
  }
  let zemoDef : CardDef := {
    creature "P38i4 Zemo" ManaCost.empty #[.human, .villain] 3 3 with
    activatedAbilities := #[ActivatedAbility.zemoBoastAbility]
  }
  let twLifeSpellDef : CardDef := {
    name := "P38i4 TeamStrike", manaCost := ManaCost.empty, types := #[.sorcery]
    keywords := #[.teamwork 2], spellAbility := some { effect := Effect.gainLife 3 }
  }
  let modalRodDef : CardDef := {
    name := "P38i4 ModalRod", types := #[.artifact]
    activatedAbilities := #[ActivatedAbility.mkModal (CostSpec.ofItems #[.tapSelf]) #[Effect.gainLife 1, Effect.gainLife 2]]
  }
  let gMidRev0 :=
    insertObject
      (insertObject
        (addPermanent
          (addPermanent (addPermanent (addPermanent g3 vehDef p0 p0) zemoDef p0 p0) modalRodDef p0 p0)
          bear p0 p0)
        blackFuelDef p0 (.graveyard p0))
      twLifeSpellDef p0 (.hand p0)
  let skiffId := (gMidRev0.permanentsOf p0).find? (·.name == vehDef.name) |>.get!.id
  let zemoId := (gMidRev0.permanentsOf p0).find? (·.name == zemoDef.name) |>.get!.id
  let mRodId := (gMidRev0.permanentsOf p0).find? (·.name == modalRodDef.name) |>.get!.id
  let crewBearId := (gMidRev0.permanentsOf p0).find? (·.name == bear.name) |>.get!.id
  let fuelGyId := (gMidRev0.player p0).graveyard.back!
  let twSpellId := (gMidRev0.player p0).hand.find? (fun id => (gMidRev0.object! id).name == twLifeSpellDef.name) |>.get!
  -- (i) `.crew` reverses without tapping `crewBearId` when `skiffId` was stolen:
  let (gCrStack, crAb) := (gMidRev0.change (.pushProposalScope p0 .activatedAbility)).putStackAbility (gMidRev0.object! skiffId) p0
    (abilityEffect := some (Effect.gainLife 1))
  let crProp : ProposedSpell := {
    caster := p0, cost := ManaCost.empty, spellId := crAb.id, original := crAb
    originalSnapshot := gCrStack.snapshot crAb, kind := .activatedAbility, sourceId := some skiffId
  }
  let gCrStolen :=
    (gCrStack.changes #[.proposedSpell (some crProp), .pending (.resolutionChoice p0 (.payProposalCost skiffId (.crew crAb.id 2)))]).createEffect
      (.control skiffId p2) (cause := some testCause)
  let gCrReversed := mustApply gCrStolen p0 (.choosePermanents #[crewBearId])
  -- (ii) `.zemoBoastExile` reverses without exiling `fuelGyId` when `zemoId` was stolen:
  let (gZmStack, zmAb) := (gMidRev0.change (.pushProposalScope p0 .activatedAbility)).putStackAbility (gMidRev0.object! zemoId) p0
    (abilityEffect := some ActivatedAbility.zemoBoastAbility.effect)
  let zmProp : ProposedSpell := {
    caster := p0, cost := ManaCost.empty, spellId := zmAb.id, original := zmAb
    originalSnapshot := gZmStack.snapshot zmAb, kind := .activatedAbility
    sourceId := some zemoId, activation := some ActivatedAbility.zemoBoastAbility
  }
  let gZmStolen :=
    (gZmStack.changes #[.proposedSpell (some zmProp), .pending (.resolutionChoice p0 (.payProposalCost zemoId (.zemoBoastExile zmAb.id)))]).createEffect
      (.control zemoId p2) (cause := some testCause)
  let gZmReversed := mustApply gZmStolen p0 (.choosePermanents #[fuelGyId])
  -- (iii) `payTeamworkCreatures` reverses without tapping `crewBearId` when `!canPayLife`:
  let gTwStarted :=
    ((mustApply (mustApply gMidRev0 p0 (.cast twSpellId)) p0 (.announceTeamwork true)).changeProposal (.payLife 5)).loseLife
      p0 17 (cause := some testCause)
  let gTwAnswerRev := mustApply gTwStarted p0 (.choosePermanents #[crewBearId])
  let gTwDeclineRev := mustApply gTwStarted p0 .decline
  -- (iv) `.chooseMode` `decline` reverses when `!sourceStillPayable`:
  let gModeStarted := mustApply gMidRev0 p0 (.activate mRodId 0)
  let gModeStolen := gModeStarted.createEffect (.control mRodId p2) (cause := some testCause)
  let gModeDeclineRev := mustApply gModeStolen p0 .decline
  let midProposalReversalsOk :=
    gCrReversed.proposedSpell.isNone &&
    !(gCrReversed.object! crewBearId).status.tapped &&
    gZmReversed.proposedSpell.isNone &&
    (gZmReversed.player p0).graveyard.contains fuelGyId &&
    gTwAnswerRev.proposedSpell.isNone &&
    !(gTwAnswerRev.object! crewBearId).status.tapped &&
    gTwDeclineRev.proposedSpell.isNone &&
    gModeDeclineRev.proposedSpell.isNone &&
    gModeDeclineRev.stack.isEmpty
  mustHold "4d.midProposalReversals" midProposalReversalsOk &&
  mustHold "4.replay" (replayOk #[gCrReversed]) &&
  mustHold "4.replay" (replayOk #[gZmReversed]) &&
  mustHold "4.replay" (replayOk #[gTwAnswerRev]) &&
  mustHold "4.replay" (replayOk #[gTwDeclineRev]) &&
  mustHold "4.replay" (replayOk #[gModeDeclineRev])

end Part7G12

end Phase38Item4EventAlignment

end Mtg.Engine.EventTests
