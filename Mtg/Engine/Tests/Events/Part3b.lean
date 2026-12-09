import Mtg.Engine.Catalog.RealityFractureCommander
import Mtg.Engine.Tests.Builders
import Mtg.Engine.Tests.Events.Common

namespace Mtg.Engine.EventTests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

/-! ### Phase 18 Event Alignment Isolation Tests (CR 111.8 / 115.3 / 115.7d / 303.4f–g / 500.4 / 506.5 / 509.1g / 514.2 / 603.2d / 603.3c–d / 603.4 / 603.12 / 608.2b,h / 610.3 / 611.2a–b / 614.12 / 700.2 / 701.54 / 702.26b,d,f / 707.2 / 707.10c / 724.5 / 726.4 / 734.1 / 800.4)

1. Nested-batch `currentBatch` cause isolation, 0-event pause replay parity, and single-writer `PermanentEvent.designation _ .ringBearer false` on zone departure & `ceasedToExist`.
2. `outerPendingReplacements` / `endsWithPriorityGrant` priority deferral, `runLinkedExileBatch` Pass 2, `shuffleSourceIntoLibrary` replacement pause-safety, and reflexive-sacrifice pause-safety.
3. CR 734.1 `.crew` & `.zemoBoastExile` proposal reversal / `.costAction` batching, and `reverseToProposalCheckpoint?` scaffolding, interleaved-engine batch grouping, `.lookedAt` filtering, & `queuedLinkedExile` flush.
4. CR 603.2d / 603.3c–d sequential multi-copy modal trigger announcement, mandatory `count`-mode removal (`noLegalMode`), `tapOrUntapNonland` & `hawkeyeModes` stack-placement announcement, and `combineTriggerModes` `allowsZeroTargets` / `maxTargets`.
5. CR 506.5 `attacksAlonePlus2Indestructible` declared-attacker check, CR 603.4 / 608.2h `evalTriggerCond` LKI fallback, CR 702.26b `attachedEquipmentAtResolution` phased-out `0`, and CR 707.2 `.copySelfNonlegendary` `eo.copiable`.
6. CR 707.10c / 115.3 / 115.7d `.copyCauseSpell` & `.venserSpell` retargeting, cross-slot `[A, B] -> [B, A]` swaps (`.twoPlayers` & `.twoNonlandsSharingType` revert), and CR 608.2b multi-target per-slot legality.
7. CR 303.4f–g / 111.8 Aura entry & token-copy non-return, pre-batch host snapshots, and two-pass `createPermanentCopyTokens` simultaneous batching.
8. CR 800.4 / 726.4 / 509.1g / 724.5 multiplayer combat-damage departure safety, empty `defendingPlayers` blocker-skip, monarch succession, third-party leave prompt revalidation, blocker-retention, and `playerControl`.
9. CR 500.4 `beginTurn` turn-start expiry, CR 611.2a–b / 702.26f `durationActive` & counter/zone expiry, CR 800.4c,i,m phased-out control-expiry exile & departed-player `PlayerRule` / `.untilEndOfNextTurnOf` expiry, and CR 614.12 Arwen `preBfOk`. -/
section Phase18EventAlignment

private def opp18 : PlayerId := ⟨1⟩

private def mkThreePlayer18 (_seed : UInt64 := 0) : Game := miniThreePlayer

-- 1. Nested-batch `currentBatch` cause isolation, 0-event pause replay parity, & single-writer `.ringBearer` clear.
#guard
  -- 1a. Outer `withBatch none` wrapping inner `withBatch (some innerCause)` restores `none` after inner batch finishes!
  let g0 : Game := addPermanent (addPermanent miniAfterDraw bear me me) hero me me
  let bId := (g0.battlefield.filter (·.name == bear.name))[0]!.id
  let hId := (g0.battlefield.filter (·.name == hero.name))[0]!.id
  let innerCause : EventCause := .oneShotEffect (some ⟨77⟩) (some bId) (some me)
  let fallbackCause : EventCause := .oneShotEffect (some ⟨88⟩) (some hId) (some me)
  let preIdx := g0.events.size
  let gIso : Game :=
    g0.withBatch none fun g =>
      let g := g.withBatch (some innerCause) fun g =>
        g.becomeTapped (g.object! bId)
      g.becomeTapped (g.object! hId) (cause := some fallbackCause)
  let tappedCauses := (gIso.events.extract preIdx gIso.events.size).filterMap fun e =>
    match e.change with
    | .rules (.permanent (.tapped eo _)) => eo.id.map (·, e.cause?)
    | _ => none
  let nestedCauseIsoOk : Bool :=
    tappedCauses == #[(bId, some innerCause), (hId, some fallbackCause)] &&
    gIso.currentBatch.isNone

  -- 1b. 0-event pause replay parity (`withBatch` pausing on `chooseReplacement` before recording any `RulesEvent`):
  let idDrawA : ReplacementId := { kind := .drawTwoExceptFirstDrawStep, object := some bId }
  let idDrawB : ReplacementId := { kind := .replaceDraw, object := some hId }
  let gDr0 : Game :=
    (g0.createEffect
      (.replacement { id := idDrawA, source := some bId, controller := some me, affectedPlayer := me,
                      kind := .replaceDraw me 2 false }) (cause := some testCause)).createEffect
      (.replacement { id := idDrawB, source := some hId, controller := some me, affectedPlayer := me,
                      kind := .replaceDraw me 3 false }) (cause := some testCause)
  let preZeroIdx := gDr0.events.size
  let gZeroPaused : Game :=
    gDr0.withBatch (some testCause) fun g =>
      g.draw me 1 (cause := some testCause)
  let zeroRulesInSlice :=
    !(gZeroPaused.events.extract preZeroIdx gZeroPaused.events.size).any (fun e =>
      match e.change with | .rules _ => true | _ => false)
  let zeroPauseOk : Bool :=
    zeroRulesInSlice &&
    gZeroPaused.currentBatch.isSome &&
    (match gZeroPaused.pending with | .chooseReplacement p cs => p == me && cs.size == 2 | _ => false) &&
    Game.replayEvents gZeroPaused.events == gZeroPaused
  let gZeroResumed : Game :=
    let g1 := mustApply gZeroPaused me (.chooseReplacement idDrawA)
    match g1.pending with
    | .chooseReplacement _ cs => mustApply g1 me (.chooseReplacement cs[0]!)
    | _ => g1
  let zeroResumedOk : Bool :=
    gZeroResumed.pending == .none &&
    gZeroResumed.currentBatch.isNone

  -- 1c. Single-writer `PermanentEvent.designation _ .ringBearer false` on zone departure & token `ceasedToExist`:
  let gRb0 : Game := g0.setRingBearer me (some bId) (cause := some testCause)
  let rbPreMoveIdx := gRb0.events.size
  let (gRbMoved, _) := gRb0.move bId (.graveyard me) none (verb := some .destroy) (cause := some testCause)
  let rbClearCountMove := (gRbMoved.events.extract rbPreMoveIdx gRbMoved.events.size).filter (fun e =>
    match e.change with
    | .rules (.permanent (.designation eo .ringBearer false)) => eo.id == some bId
    | _ => false) |>.size
  let gTok0 : Game := (g0.createToken me bear (cause := some testCause)).1
  let tokId := (gTok0.battlefield.filter (·.printed.isToken))[0]!.id
  let gTokRb : Game := gTok0.setRingBearer me (some tokId) (cause := some testCause)
  let tokPreCeaseIdx := gTokRb.events.size
  let gTokCeased : Game := gTokRb.ceaseToExist tokId (cause := some (.stateBased .tokenOutsideBattlefield))
  let rbClearCountCease := (gTokCeased.events.extract tokPreCeaseIdx gTokCeased.events.size).filter (fun e =>
    match e.change with
    | .rules (.permanent (.designation eo .ringBearer false)) => eo.id == some tokId
    | _ => false) |>.size
  let ringBearerSingleWriterOk : Bool :=
    rbClearCountMove == 1 && (gRbMoved.player me).ringBearerId.isNone &&
    rbClearCountCease == 1 && (gTokCeased.player me).ringBearerId.isNone

  mustHold "1a.nestedCauseIsoOk" nestedCauseIsoOk &&
  mustHold "1b.zeroPauseOk" zeroPauseOk &&
  mustHold "1b.zeroResumedOk" zeroResumedOk &&
  mustHold "1c.ringBearerSingleWriterOk" ringBearerSingleWriterOk &&
  mustHold "1.replay" ([gIso, gZeroPaused, gZeroResumed, gRbMoved, gTokCeased].all (fun g =>
    Game.replayEvents g.events == g && allRulesEventsClassified g))

-- 2. `outerPendingReplacements` / `endsWithPriorityGrant`, `runLinkedExileBatch` Pass 2, `shuffleSourceIntoLibrary`, & reflexive-sacrifice pause-safety.
namespace Part3G21

-- 2a. Existing `.driver (.receivePriority opp18)` on `tasks`: inner `finishAndGrantPriority` defers priority grant!
private def gOut0 : Game :=
  miniAfterDrawFrame.change
    (.pushTask (.driver (.receivePriority opp18)))

private def idCnt1 : ReplacementId := { kind := .extraCounterOnPermanents, object := some ⟨500⟩, counterKind := some .plusOnePlusOne }

private def idCnt2 : ReplacementId := { kind := .multiplyCountersPut, object := some ⟨501⟩ }

private def gOutB__s3 : Game := addPermanent gOut0 bear me me

private def outBear := (gOutB__s3.battlefield.filter (·.name == bear.name))[0]!.id

private def gOutB : Game :=
  (gOutB__s3.createEffect (.replacement { id := idCnt1, affectedPlayer := me, kind := .modifyCountersPut none (some .plusOnePlusOne) 1 1 }) (cause := some testCause)).createEffect
    (.replacement { id := idCnt2, affectedPlayer := me, kind := .modifyCountersPut none (some .plusOnePlusOne) 0 3 }) (cause := some testCause)

private def gOutPaused : Game :=
  (gOutB.addPlusOnePlusOneTo (gOutB.object! outBear) 1 (cause := some testCause)).finishAndGrantPriority me

private def gOutDone : Game :=
  let g1 := mustApply gOutPaused me (.chooseReplacement idCnt1)
  match g1.pending with
  | .chooseReplacement _ cs => mustApply g1 me (.chooseReplacement cs[0]!)
  | _ => g1

-- Non-granting work frame (`[0] = .gainLife`) + priority-granting control driver (`[1]`) or chained `.receivePriority`:
-- `finishAndGrantPriority` must still see the existing control owner and not append a duplicate `.receivePriority`.
private def gNewerOuter0 : Game :=
  (miniAfterDrawFrame.change
    (.pushTask (.work (.gainLife me 1 (some testCause))))).change
    (.pushTask (.driver (.receivePriority opp18)))

private def gNewerOuterB__s10 : Game := addPermanent gNewerOuter0 bear me me

private def newerBear := (gNewerOuterB__s10.battlefield.filter (·.name == bear.name))[0]!.id

private def gNewerOuterB : Game :=
  (gNewerOuterB__s10.createEffect (.replacement { id := idCnt1, affectedPlayer := me, kind := .modifyCountersPut none (some .plusOnePlusOne) 1 1 }) (cause := some testCause)).createEffect
    (.replacement { id := idCnt2, affectedPlayer := me, kind := .modifyCountersPut none (some .plusOnePlusOne) 0 3 }) (cause := some testCause)

private def gNewerOuterPaused : Game :=
  (gNewerOuterB.addPlusOnePlusOneTo (gNewerOuterB.object! newerBear) 1 (cause := some testCause)).finishAndGrantPriority me

private def gNewerOuterDone : Game :=
  let g1 := mustApply gNewerOuterPaused me (.chooseReplacement idCnt1)
  match g1.pending with
  | .chooseReplacement _ cs => mustApply g1 me (.chooseReplacement cs[0]!)
  | _ => g1

private def gInnerGrants0 : Game :=
  miniAfterDrawFrame.change
    (.pushTask (.work (.gainLife me 1 (some testCause))))

private def gInnerGrantsB__s17 : Game := addPermanent gInnerGrants0 bear me me

private def innerBear := (gInnerGrantsB__s17.battlefield.filter (·.name == bear.name))[0]!.id

private def gInnerGrantsB : Game :=
  (gInnerGrantsB__s17.createEffect (.replacement { id := idCnt1, affectedPlayer := me, kind := .modifyCountersPut none (some .plusOnePlusOne) 1 1 }) (cause := some testCause)).createEffect
    (.replacement { id := idCnt2, affectedPlayer := me, kind := .modifyCountersPut none (some .plusOnePlusOne) 0 3 }) (cause := some testCause)

private def gInnerGrantsPaused0 : Game :=
  (gInnerGrantsB.addPlusOnePlusOneTo (gInnerGrantsB.object! innerBear) 1 (cause := some testCause)).chainTask (.driver (.receivePriority opp18))

private def gInnerGrantsPaused : Game := gInnerGrantsPaused0.finishAndGrantPriority me

-- 2b. `runLinkedExileBatch` Pass 2: returning a permanent with an ETB trigger via `linkedExile` runs Pass 2!
private def etbBearDef : CardDef := { bear with name := "Phase18 Linked ETB Bear", triggeredAbilities := #[.onEnterDraw 1] }

private def gLk0 : Game := addPermanent (insertObject miniAfterDraw etbBearDef me .exile) hero me me

private def exBearId := (gLk0.objects.filter (fun o => o.name == "Phase18 Linked ETB Bear" && o.zone == .exile))[0]!.id

private def hostId := (gLk0.battlefield.filter (·.name == hero.name))[0]!.id

private def gLk1 : Game := gLk0.changeObject hostId (.linkedExile #[exBearId])

private def _h29 := gLk1.move hostId (.graveyard me) none (verb := some .destroy) (cause := some testCause)
private def gLk2 := _h29.1

-- 2c. Unified owner-based shuffle + draw continuation:
private def gSh0 : Game := addPermanent miniAfterDraw bear opp18 me

private def shBear := (gSh0.battlefield.filter (·.name == bear.name))[0]!.id

private def gShDone : Game := gSh0.withBatch (some testCause) fun g =>
  g.applyAbilityEffect me
    { body := .seq #[
        .moveZone .this (.library .owner .shuffledIn) .shuffleIntoLibrary {},
        Instruction.drawFixed 1 (.ownerOf .this)
      ] } #[] (some shBear)

-- 2d. Reflexive-sacrifice (`TriggeredAbilities.applySacrifice` + `queueReflexive`) pauses on `chooseReplacement` BEFORE `putReflexiveTrigger`!
private def idDieA : ReplacementId := { kind := .finalityCounterExile, object := some ⟨601⟩ }

private def idDieB : ReplacementId := { kind := .exileOppDeath, object := some ⟨602⟩ }

private def planDef18 : CardDef := { name := "The Plan", types := #[.enchantment] }

private def gSac0__s39 : Game := addPermanent (addPermanent miniAfterDraw bear me me) planDef18 me me

private def sacPlanObj := (gSac0__s39.battlefield.filter (·.name == "The Plan"))[0]!

private def sacPlan := sacPlanObj.id

private def gSac0 : Game :=
  (gSac0__s39.createEffect (.replacement { id := idDieA, affectedPlayer := me, kind := .exileInsteadOfGraveyard (some sacPlan) false }) (cause := some testCause)).createEffect
    (.replacement { id := idDieB, affectedPlayer := me, kind := .exileInsteadOfGraveyard (some sacPlan) true }) (cause := some testCause)

private def gSacStacked : Game :=
  gSac0.putTriggeredAbilityOnStack me sacPlanObj .onFourthPlanIndestructible "fourth" (eventCause := some testCause)

private def gSacChosen : Game := gSacStacked.resolveTop

private def gSacAfterRep : Game := mustApply gSacChosen me (.chooseReplacement idDieA)

#guard
  let endsCheckOk : Bool :=
    TaskFrame.isControlOwner (.driver (.receivePriority opp18)) &&
    !TaskFrame.isControlOwner (.work (.gainLife me 1 none))
  let newerPausedNoDup : Bool :=
    (gNewerOuterPaused.tasks.filter TaskFrame.isControlOwner).size == 1
  let innerNoDup : Bool :=
    gInnerGrantsPaused.tasks == gInnerGrantsPaused0.tasks
  let outerDeferPriorityOk : Bool :=
    endsCheckOk && gOutDone.priority == opp18 &&
    newerPausedNoDup && gNewerOuterDone.priority == opp18 &&
    innerNoDup
  let linkedPass2Ok : Bool :=
    (gLk2.permanentsOf me).any (·.name == "Phase18 Linked ETB Bear") &&
    gLk2.waitingTriggers.any (fun wt => wt.source.name == "Phase18 Linked ETB Bear")
  mustHold "2a.outerDeferPriorityOk" outerDeferPriorityOk &&
  mustHold "2b.linkedPass2Ok" linkedPass2Ok

#guard
  let gShAfter : Game := mustApply gShDone opp18 (.supplyOrder #[])
  let shuffleOwnerDrawOk : Bool :=
    gShDone.pending == .resolveRandom (.shuffleLibrary opp18) &&
    (gShDone.player opp18).library.any (fun id => (gShDone.object! id).name == bear.name) &&
    (gShAfter.player opp18).hand.size == (gSh0.player opp18).hand.size + 1
  let preRefIdx := gSacStacked.events.size
  let sacPausedBeforeReflexive : Bool :=
    (match gSacChosen.pending with | .chooseReplacement p cs => p == me && cs.size == 2 | _ => false) &&
    gSacChosen.waitingTriggers.isEmpty &&
    !(gSacChosen.events.extract preRefIdx gSacChosen.events.size).any (fun e =>
      match e.change with | .rules (.triggerQueue (.triggered ..)) => true | _ => false)
  let sacQueuedAfterRep : Bool :=
    gSacAfterRep.pending == .chooseTargets me &&
    gSacAfterRep.stack.size == 1
  mustHold "2c.shuffleOwnerDrawOk" shuffleOwnerDrawOk &&
  mustHold "2d.sacPausedBeforeReflexive" sacPausedBeforeReflexive &&
  mustHold "2d.sacQueuedAfterRep" sacQueuedAfterRep

#guard
  mustHold "2.replay" ([gOutPaused, gOutDone, gNewerOuterPaused, gNewerOuterDone, gInnerGrantsPaused, gLk2, gShDone, gSacChosen, gSacAfterRep].all (fun g =>
    Game.replayEvents g.events == g && allRulesEventsClassified g))

end Part3G21

-- 3. CR 734.1 `.crew` / `.zemoBoastExile` & `reverseToProposalCheckpoint?` batch/linkedExile/lookedAt fidelity.
namespace Part3G22

private def boat18 : CardDef := {
  name := "Phase18 Skiff"
  types := #[.artifact]
  subtypes := #[.vehicle]
  power := some (.fixed 4)
  toughness := some (.fixed 4)
  keywords := #[.crew 2]
}

private def gCr0 : Game := addPermanent (addPermanent miniAfterDraw boat18 me me) bear me me

private def skiffId := (gCr0.battlefield.filter (·.name == "Phase18 Skiff"))[0]!.id

private def pilotId := (gCr0.battlefield.filter (·.name == bear.name))[0]!.id

-- 3a. Accepting `.crew` taps `pilotId` inside a `.costAction` `EventCause.costPayment .tap` batch; declining reverses cleanly!
private def gCrAsk : Game := mustApply gCr0 me (.activate skiffId 0)

private def gCrPaid : Game := mustApply gCrAsk me (.choosePermanents #[pilotId])

private def gCrDec : Game := mustApply (gCrAsk.becomeTapped (gCrAsk.object! pilotId)) me .decline

-- 3b. Accepting `.zemoBoastExile` across TWO graveyard cards exiles both in a single `BatchId`!
private def zemo18 : CardDef := {
  name := "Phase18 Zemo"
  types := #[.creature]
  power := some (.fixed 3)
  toughness := some (.fixed 3)
  activatedAbilities := #[ActivatedAbility.zemoBoastAbility]
}

private def blk8Def : CardDef := {
  name := "Phase18 Eight Black"
  manaCost := { symbols := Array.replicate 8 (.colored .black) }
  types := #[.creature]
  power := some (.fixed 1)
  toughness := some (.fixed 1)
}

private def gZm0 : Game :=
  let g := addPermanent miniAfterDraw zemo18 me me
  let g := insertObject (insertObject g blk8Def me (.graveyard me)) { blk8Def with name := "Phase18 Eight Black B" } me (.graveyard me)
  let z := (g.battlefield.filter (·.name == "Phase18 Zemo"))[0]!
  g.record (GameEvent.attacked g.turnNumber me (g.snapshot z) opp18)

private def zmId := (gZm0.battlefield.filter (·.name == "Phase18 Zemo"))[0]!.id

private def gy2 := (gZm0.player me).graveyard

private def gZmPaid : Game := mustApply (mustApply gZm0 me (.activate zmId 0)) me (.choosePermanents gy2)

#guard
  let crewPaidOk : Bool :=
    (gCrPaid.object! pilotId).status.tapped &&
    gCrPaid.stack.size == 1 &&
    gCrPaid.events.any (fun e =>
      match e.change, e.cause? with
      | .rules (.permanent (.tapped eo _)), some (.costPayment .crew p _) => eo.id == some pilotId && p == me
      | _, _ => false)
  let crewDeclineBlocked : Bool := !(gCrAsk.apply me .decline).isOk
  let crewDecOk : Bool :=
    crewDeclineBlocked &&
    gCrDec.stack.isEmpty &&
    gCrDec.proposedSpell.isNone &&
    gCrDec.nextObjectId == gCr0.nextObjectId
  let preZmIdx := gZm0.events.size
  let zmBatches := (gZmPaid.events.extract preZmIdx gZmPaid.events.size).filterMap fun e =>
    match e.change with
    | .rules (.zone (.moved _ _ (.graveyard _) .exile _ _ _ _)) => e.batch
    | _ => none
  let zemoBatchOk : Bool :=
    zmBatches.size == 2 && zmBatches[0]! == zmBatches[1]! && gZmPaid.stack.size == 1
  mustHold "3a.crewPaidOk" crewPaidOk &&
  mustHold "3a.crewDecOk" crewDecOk &&
  mustHold "3b.zemoBatchOk" zemoBatchOk

#guard
  -- 3c. `reverseToProposalCheckpoint?`: kept irreversible action with consecutive `.engine` events inside one `BatchId`,
  --     `.lookedAt` filtering of non-library `cardIds`, and `queuedLinkedExile` flush!
  let gRev0__s19 : Game := addPermanent (insertObject miniAfterDraw bear me .exile) hero me me
  let linkedCard := (gRev0__s19.objects.filter (fun o => o.name == bear.name && o.zone == .exile))[0]!.id
  let hostHero := (gRev0__s19.battlefield.filter (·.name == hero.name))[0]!.id
  let gRev0 : Game := gRev0__s19.changeObject hostHero (.linkedExile #[linkedCard])
  let liveTop := (gRev0.player me).library.back!
  let gRevCkpt : Game := gRev0.pushProposalScope me (.spell true)
  let (gRevTmp, revTmpObj) := gRevCkpt.allocObject bear me .stack (some me)
  let gIrrev : Game :=
    gRevTmp.withProposalAction (.manaAbility (some hostHero)) fun g =>
      g.withBatchCore (some (.costPayment .sacrifice me (some hostHero))) fun g =>
        let (g, _) := g.move hostHero (.graveyard me) none (verb := some .sacrifice) (actor := some me)
          (cause := some (.costPayment .sacrifice me (some hostHero)))
        let g := (g.logMsg "interleaved log 1").logMsg "interleaved log 2"
        let g := g.addMana me (.colored .red) 1 (cause := some (.costPayment .sacrifice me (some hostHero)))
        g.record (GameEvent.lookedAt g.turnNumber me #[liveTop, revTmpObj.id] (cause := some (.costPayment .sacrifice me (some hostHero))))
  let gReversed : Game :=
    match gIrrev.reverseToProposalCheckpoint? with
    | .ok g' => g'
    | .error e => panic! s!"reverse failed: {e}"
  let keptMoveAndManaBatches := (gReversed.events.extract gRev0.events.size gReversed.events.size).filterMap fun e =>
    match e.change with
    | .rules (.zone (.moved _ _ .battlefield (.graveyard _) _ _ _ _))
    | .rules (.player (.manaAdded ..)) => e.batch
    | _ => none
  let lookedFiltered := (gReversed.events.extract gRev0.events.size gReversed.events.size).any fun e =>
    match e.change with
    | .rules (.player (.lookedAt _ ids)) => ids == #[liveTop]
    | _ => false
  let revKeepOk : Bool :=
    keptMoveAndManaBatches.size == 2 &&
    keptMoveAndManaBatches[0]! == keptMoveAndManaBatches[1]! &&
    lookedFiltered &&
    gReversed.queuedLinkedExile.isEmpty &&
    (gReversed.permanentsOf me).any (·.name == bear.name)
  mustHold "3c.revKeepOk" revKeepOk &&
  mustHold "3.replay" ([gCrPaid, gCrDec, gZmPaid, gReversed].all (fun g =>
    Game.replayEvents g.events == g && allRulesEventsClassified g))

end Part3G22

-- 4. CR 603.2d / 603.3c–d multi-copy modal triggers, mandatory `count`-mode removal, `tapOrUntapNonland`, `hawkeyeModes`, & `combineTriggerModes`.
namespace Part3G23

-- 4a. Sequential multi-copy modal trigger announcement via `extraTriggerAnotherYouControl`:
private def modalEtbDef : CardDef := {
  bear with
  name := "Phase18 Modal ETB"
  triggeredAbilities := #[
    TriggeredAbility.mkModal .thisEnters #[
      { body := Instruction.gainLifeFixed 3 },
      { body := Instruction.drawFixed 1 }
    ]
  ]
}

private def doublerDef : CardDef := {
  hero with
  name := "Phase18 Trigger Doubler"
  staticAbilities := #[.extraTriggerAnotherYouControl #[] #[.creature]]
}

private def gMod0 : Game := insertObject (addPermanent miniAfterDraw doublerDef me me) modalEtbDef me (.hand me)

private def modH := (gMod0.player me).hand.back!

private def _h4 := gMod0.putOntoBattlefield modH me (cause := some testCause)
private def gMod1 := _h4.1

private def gModP1 : Game := gMod1.receivePriority me

private def gModP2 : Game := mustApply gModP1 me (.chooseMode 0)

private def gModDone : Game := ((mustApply gModP2 me (.chooseMode 1)).resolveTop).resolveTop

-- 4b. Mandatory `"choose two —"` (`chooseTriggerModes 2`) removed (`noLegalMode`) when only 1 mode is choosable!
private def oppEnchSpec : TargetSpec :=
  .ofDomain (.object .battlefield (ObjectPred.andAll #[.hasType .enchantment, .controlledBy .opponent]))

private def choose2Def : CardDef := {
  bear with
  name := "Phase18 Choose Two"
  triggeredAbilities := #[
    TriggeredAbility.mkModal .thisEnters #[
      { body := Instruction.gainLifeFixed 2 },
      { targets := .oppArtifact, body := Instruction.destroy (.target 0) },
      { targets := oppEnchSpec, body := Instruction.destroy (.target 0) }
    ] (minModes := .const 2) (maxModes := .const 2)
  ]
}

private def gCh2_0 : Game := addPermanent miniAfterDraw choose2Def me me

private def ch2Src := (gCh2_0.battlefield.filter (·.name == "Phase18 Choose Two"))[0]!

private def gCh2_1 : Game := gCh2_0.putTriggeredAbilityOnStack me ch2Src choose2Def.triggeredAbilities[0]! "enter" (eventCause := some testCause)

-- 4c. `TriggeredAbility.onEnterTapOrUntapNonland` announces mode + target ON STACK PLACEMENT (`CastEvent.announced`)!
private def tapUntapAb : TriggeredAbility := TriggeredAbility.onEnterTapOrUntapNonland

private def tapUntapDef : CardDef := { bear with name := "Phase18 Twiddler", triggeredAbilities := #[tapUntapAb] }

private def gTw0 : Game := addPermanent (addPermanent miniAfterDraw tapUntapDef me me) hero opp18 opp18

private def twSrc := (gTw0.battlefield.filter (·.name == "Phase18 Twiddler"))[0]!

private def oppHeroId := (gTw0.battlefield.filter (·.name == hero.name))[0]!.id

private def gTwStack : Game := gTw0.putTriggeredAbilityOnStack me twSrc tapUntapAb "enter" (eventCause := some testCause)

private def gTwMode0 : Game := mustApply gTwStack me (.chooseMode 0)

private def gTwTargeted : Game := mustApply gTwMode0 me (.target (.permanent oppHeroId))

private def gTwRes : Game := gTwTargeted.resolveTop

#guard
  let copy0PausedOk : Bool :=
    (match gModP1.pending with | .resolutionChoice p (.chooseOption (.mode (.stackTrigger _ 1 1 #[]) ..)) => p == me | _ => false) &&
    gModP1.stack.size == 1 &&
    gModP1.waitingTriggers.size == 1 &&
    gModP1.waitingTriggers[0]!.ordered
  let copy1PausedOk : Bool :=
    (match gModP2.pending with | .resolutionChoice p (.chooseOption (.mode (.stackTrigger _ 1 1 #[]) ..)) => p == me | _ => false) &&
    gModP2.stack.size == 2 &&
    gModP2.waitingTriggers.isEmpty
  let lifePreMod := (gMod0.player me).life
  let handPreMod := (gMod1.player me).hand.size
  let bothResolvedOk : Bool :=
    (gModDone.player me).life == lifePreMod + 3 &&
    (gModDone.player me).hand.size == handPreMod + 1
  let preCh2 := gCh2_0.events.size
  let ch2RemovedOk : Bool :=
    gCh2_1.stack.isEmpty &&
    gCh2_1.pending == .none &&
    (gCh2_1.events.extract preCh2 gCh2_1.events.size).any (fun e => e.cause? == some (.gameRule .noLegalMode))
  let twModePromptOnStack : Bool :=
    match gTwStack.pending with
    | .resolutionChoice p (.chooseOption (.mode (.stackTrigger _ 1 1 #[]) ..)) => p == me
    | _ => false
  let twTargetPromptOnStack : Bool := gTwMode0.pending == .chooseTargets me
  let twOk : Bool := twModePromptOnStack && twTargetPromptOnStack && (gTwRes.object! oppHeroId).status.tapped
  mustHold "4a.copy0PausedOk" copy0PausedOk &&
  mustHold "4a.copy1PausedOk" copy1PausedOk &&
  mustHold "4a.bothResolvedOk" bothResolvedOk &&
  mustHold "4b.ch2RemovedOk" ch2RemovedOk &&
  mustHold "4c.twOk" twOk

#guard
  -- 4d. Hawkeye Trick Arrows (`Effect.hawkeyeModeEffects` with `maxModes := .eventAmount`, `lastKnownPower := some 2`): prompts `.stackTrigger` (`0..2`) on stack placement; declining keeps 0-mode ability on stack!
  let gHk0 : Game := addPermanent (addPermanent miniAfterDraw bear me me) hero opp18 opp18
  let hkSrc := (gHk0.battlefield.filter (·.name == bear.name))[0]!
  let gHkStack : Game :=
    gHk0.putReflexiveTrigger me (some hkSrc.id)
      { body := .chooseModes { minModes := .const 0, maxModes := .eventAmount, modes := Effect.hawkeyeModeEffects } }
      (lastKnownPower := some 2)
  let hkPromptOnStack : Bool :=
    match gHkStack.pending with
    | .resolutionChoice p (.chooseOption (.mode (.stackTrigger _ 0 2 #[]) ..)) => p == me
    | _ => false
  let gHkZero : Game := mustApply gHkStack me .decline
  let hkZeroStaysOnStack : Bool :=
    gHkZero.stack.size == 1 &&
    gHkZero.pending == .none &&
    gHkZero.events.any (fun e => match e.change with | .rules (.cast (.announced _ #[] none #[])) => true | _ => false)
  let gHkZeroRes : Game := gHkZero.resolveTop
  -- 4e. `combineTriggerModes`: preserves `allowsZeroTargets` & sums `maxTargetCount` across chosen modes!
  let mOpt1 : Effect := { targets := TargetSpec.creature.asUpTo 1, body := Instruction.tap (.target 0) }
  let mOpt2 : Effect := { targets := TargetSpec.opponent.asUpTo 2, body := Instruction.loseLifeFixed 1 (.target 0) }
  let mMand : Effect := { targets := .creature, body := Instruction.untap (.target 0) }
  let combBothOpt := Game.combineTriggerModes #[mOpt1, mOpt2] #[0, 1]
  let combMixed := Game.combineTriggerModes #[mOpt1, mMand] #[0, 1]
  let combineModesOk : Bool :=
    (match combBothOpt with | some e => e.allowsZeroTargets && e.maxTargetCount == 3 | none => false) &&
    (match combMixed with | some e => !e.allowsZeroTargets && e.maxTargetCount == 2 | none => false)
  mustHold "4d.hkPromptOnStack" hkPromptOnStack &&
  mustHold "4d.hkZeroStaysOnStack" hkZeroStaysOnStack &&
  mustHold "4e.combineModesOk" combineModesOk &&
  mustHold "4.replay" ([gModP1, gModP2, gModDone, gCh2_1, gTwStack, gTwTargeted, gTwRes, gHkStack, gHkZero, gHkZeroRes].all (fun g =>
    Game.replayEvents g.events == g && allRulesEventsClassified g))

end Part3G23

-- 5. CR 506.5 `attacksAlonePlus2Indestructible`, CR 603.4 / 608.2h `evalTriggerCond` LKI, CR 702.26b `attachedEquipmentAtResolution`, & CR 707.2 `.copySelfNonlegendary`.
#guard
  -- 5a. CR 506.5: `attacksAlonePlus2Indestructible` checks declared attacker count (`decls.size == 1`)!
  let lonerAb : TriggeredAbility := TriggeredAbility.onThisAttack Effect.thisAttackAttacksAlonePlus2Indestructible
  let lonerDef : CardDef := { bear with name := "Phase18 Loner", triggeredAbilities := #[lonerAb] }
  let gLn0 : Game := addPermanent (addPermanent miniAfterDraw lonerDef me me) hero me me
  let lnId := (gLn0.battlefield.filter (·.name == "Phase18 Loner"))[0]!.id
  let hrId := (gLn0.battlefield.filter (·.name == hero.name))[0]!.id
  let gLnTwo : Game :=
    let g1 := gLn0.beginStep .beginningOfCombat
    let g1 := mustApply (mustApply g1 me .pass) opp18 .pass
    mustApply g1 me (.declareAttackers #[lnId, hrId] none #[] #[])
  let gLnOne : Game :=
    let g1 := gLn0.beginStep .beginningOfCombat
    let g1 := mustApply (mustApply g1 me .pass) opp18 .pass
    (mustApply g1 me (.declareAttackers #[lnId] none #[] #[])).resolveTop
  let lonerOk : Bool :=
    gLnTwo.stack.isEmpty &&
    gLnOne.power (gLnOne.object! lnId) == 4 &&
    gLnOne.hasIndestructible (gLnOne.object! lnId)

  -- 5b. CR 603.4 / 608.2h `evalTriggerCond` LKI fallback when `source` left `.battlefield`:
  let gLki0 : Game := addPermanent miniAfterDraw bear me me
  let lkiId := (gLki0.battlefield.filter (·.name == bear.name))[0]!.id
  let gLki1 : Game := gLki0.recordPutCounters lkiId .plusOnePlusOne 1 (some me) (cause := some testCause)
  let snapWithCounter := gLki1.object! lkiId
  let (gLkiGone, _) := gLki1.move lkiId (.graveyard me) none (verb := some .destroy) (cause := some testCause)
  let (gLkiGoneNoCtr, _) := gLki0.move lkiId (.graveyard me) none (verb := some .destroy) (cause := some testCause)
  let lkiCondOk : Bool :=
    gLkiGone.evalTriggerCond me (some snapWithCounter) none TriggeredAbility.condSourceHasCounters &&
    gLkiGone.evalTriggerCond me (some (gLki0.object! lkiId)) none TriggeredAbility.condSourceHasCounters &&
    !gLkiGone.evalTriggerCond me (some { gLki0.object! lkiId with isLkiSnapshot := true }) none TriggeredAbility.condSourceHasCounters &&
    !gLkiGoneNoCtr.evalTriggerCond me (some (gLki0.object! lkiId)) none TriggeredAbility.condSourceHasCounters

  -- 5c. CR 608.2h / 702.26b,g: `attachedEquipmentAtResolution` returns `1` via co-phased
  -- `PermanentEvent.phasedOut` LKI when the creature and its attached Equipment phase out together (not `lastKnownPower` 4)!
  let eqDef18 : CardDef := { name := "Phase18 Blade", manaCost := ManaCost.empty, types := #[.artifact], subtypes := #[.equipment] }
  let gEq0 : Game := addPermanent (addPermanent miniAfterDraw { bear with name := "Phase18 Wielder", power := some (.fixed 4) } me me) eqDef18 me me
  let wldId := (gEq0.battlefield.filter (·.name == "Phase18 Wielder"))[0]!.id
  let bldId := (gEq0.battlefield.filter (·.name == "Phase18 Blade"))[0]!.id
  let gEq1 : Game := gEq0.record (GameEvent.attached gEq0.turnNumber (gEq0.snapshot (gEq0.object! bldId)) wldId (cause := testCause))
  let gEqPhased : Game := gEq1.phaseOut (gEq1.object! wldId) (cause := some testCause)
  let eqCountExpr : ValueExpr :=
    .count (.inZones .battlefield (.all #[.hasSubtype (.literal .equipment), .attachedTo .this]))
  let eqEnv : EvalEnv := { controller := me, sourceId := some wldId }
  let eqPhasedZeroOk : Bool :=
    EvalExpr.evalValue gEq1 eqEnv eqCountExpr == 1 &&
    EvalExpr.evalValue gEqPhased eqEnv eqCountExpr == 1

  -- 5d. CR 707.2 `.copySelfNonlegendary`: uses `eo.copiable.getD eo.toCardDef` when source became a copy and left `.battlefield`!
  let selfCopyAb : TriggeredAbility := TriggeredAbility.onEnterIfNotTokenCopySelf
  let templateHeroDef : CardDef := {
    hero with
    name := "Phase18 Legendary Template"
    supertypes := #[.legendary]
    power := some (.fixed 5)
    toughness := some (.fixed 6)
    triggeredAbilities := #[selfCopyAb]
  }
  let gCp0 : Game := addPermanent (addPermanent miniAfterDraw bear me me) templateHeroDef me me
  let origBear := (gCp0.battlefield.filter (·.name == bear.name))[0]!.id
  let tmplId := (gCp0.battlefield.filter (·.name == "Phase18 Legendary Template"))[0]!.id
  let gCp1 : Game := gCp0.withBatch (some testCause) fun g =>
    g.applyUnified me
      { targets := { slots := #[{ domain := .object .battlefield .anyObject }, { domain := .object .battlefield .anyObject }] }
        body := .installEffect (.applyContinuous .indefinite (.target 0) (.becomeCopyOf (.target 1) #[])) }
      #[.permanent origBear, .permanent tmplId]
  let gCpStack : Game := gCp1.putTriggeredAbilityOnStack me (gCp1.object! origBear) selfCopyAb "enter" (eventCause := some testCause)
  let (gCpGone, _) := gCpStack.move origBear (.graveyard me) none (verb := some .destroy) (cause := some testCause)
  let gCpRes : Game := gCpGone.resolveTop
  let cpTokens := (gCpRes.permanentsOf me).filter (fun o => o.printed.isToken && o.name == "Phase18 Legendary Template")
  let copyCopiableLkiOk : Bool :=
    cpTokens.size == 2 &&
    cpTokens.all (fun t => gCpRes.power t == 5 && gCpRes.toughness t == 6 && !(gCpRes.supertypes t).contains .legendary)

  mustHold "5a.lonerOk" lonerOk &&
  mustHold "5b.lkiCondOk" lkiCondOk &&
  mustHold "5c.eqPhasedZeroOk" eqPhasedZeroOk &&
  mustHold "5d.copyCopiableLkiOk" copyCopiableLkiOk &&
  mustHold "5.replay" ([gLnTwo, gLnOne, gLkiGone, gEqPhased, gCpRes].all (fun g =>
    Game.replayEvents g.events == g && allRulesEventsClassified g))

-- 6. CR 707.10c / 115.3 / 115.7d `.copyCauseSpell` & `.venserSpell` retargeting, cross-slot `[A, B] -> [B, A]` swaps, & CR 608.2b multi-target legality.
#guard
  let pingDef18 : CardDef := { lightningBolt with name := "Phase18 Bolt", manaCost := ManaCost.empty }
  let gRt0 : Game := addPermanent (addPermanent miniAfterDraw bear opp18 opp18) hero opp18 opp18
  let tBear := (gRt0.battlefield.filter (·.name == bear.name))[0]!.id
  let tHero := (gRt0.battlefield.filter (·.name == hero.name))[0]!.id
  let gRt0 : Game := insertObject gRt0 pingDef18 opp18 (.hand opp18)
  let boltH := (gRt0.player opp18).hand.back!
  let gRtCast : Game := mustApply (mustApply (gRt0.change (.priority opp18)) opp18 (.cast boltH)) opp18 (.target (.permanent tBear))
  let boltStackId := gRtCast.stack.back!.objectId

  -- 6a. Venser spell-copy mode copies opponent's targeted spell twice and prompts `.newTargetsForCopies #[c1, c2]`!
  let venserEff : Effect := venserFerventForger.triggeredAbilities[0]!.modeEffects[0]!
  let gVenPrompt : Game := gRtCast.applyAbilityEffect me venserEff #[Target.card boltStackId]
  let venCopiesPromptOk : Bool :=
    match gVenPrompt.pending with
    | .resolutionChoice p (.retargetStackObjects cs ..) => p == me && cs.size == 2
    | _ => false
  let gVenRetargeted : Game :=
    let g1 := mustApply gVenPrompt me (.choosePermanents #[tHero])
    mustApply g1 me .decline

  -- Copy-cause-spell also prompts `.retargetStackObjects #[copyId]`!
  let copyCauseEff : Effect := { body := .stack (.copyStackObject .triggerSubject (.const 1) true) }
  let abId : ObjectId := ⟨gRtCast.nextObjectId⟩
  let gCauseStacked : Game :=
    gRtCast.record (GameEvent.triggerPutOnStack gRtCast.turnNumber abId (gRtCast.snapshot (gRtCast.object! tBear)) me
      (spec := { abilityEffect := some copyCauseEff, sourceId := some tBear, triggerCauseId := some boltStackId })
      (cause := testCause))
  let gCausePrompt : Game := gCauseStacked.resolveTop
  let copyCausePromptOk : Bool :=
    match gCausePrompt.pending with
    | .resolutionChoice p (.retargetStackObjects cs ..) => p == me && cs.size == 1
    | _ => false
  let gCauseDone : Game := mustApply gCausePrompt me .decline

  -- 6b. Cross-slot `[A, B] -> [B, A]` swap on `.twoNonlandsSharingType`, plus revert when slot 1 is declined on incompatible type!
  let exchSpellDef : CardDef := {
    name := "Phase18 Swap Control"
    manaCost := ManaCost.empty
    types := #[.sorcery]
    spellAbility := some { effect := {
      targets := .twoNonlandsSharingType
      body := .installEffect (.applyContinuous .indefinite (.target 0) (.exchangeControl (.target 1)))
    } }
  }
  let relicOnlyDef : CardDef := { name := "Phase18 Pure Relic", manaCost := ManaCost.empty, types := #[.artifact] }
  let relicTwoDef : CardDef := { name := "Phase18 Pure Relic 2", manaCost := ManaCost.empty, types := #[.artifact] }
  let gSw0 : Game :=
    insertObject (addPermanent (addPermanent (addPermanent (addPermanent miniAfterDraw bear me me) hero opp18 opp18)
      relicOnlyDef me me) relicTwoDef opp18 opp18) exchSpellDef me (.hand me)
  let swBear := (gSw0.battlefield.filter (·.name == bear.name))[0]!.id
  let swHero := (gSw0.battlefield.filter (·.name == hero.name))[0]!.id
  let swRel1 := (gSw0.battlefield.filter (·.name == "Phase18 Pure Relic"))[0]!.id
  let swRel2 := (gSw0.battlefield.filter (·.name == "Phase18 Pure Relic 2"))[0]!.id
  let swCard := (gSw0.player me).hand.back!
  let gSwCast : Game :=
    mustApply (mustApply gSw0 me (.cast swCard)) me (.targets #[.permanent swBear, .permanent swHero])
  let swSpellId := gSwCast.stack.back!.objectId
  -- Swap `[swBear, swHero]` -> `[swHero, swBear]` via `.retargetStackObjects`:
  let gSwPrompt : Game := gSwCast.beginResolutionChoice me (.retargetStackObjects #[swSpellId]) "retarget"
  let gSwSwapped : Game :=
    mustApply (mustApply gSwPrompt me (.choosePermanents #[swHero])) me (.choosePermanents #[swBear])
  let swapTargetsOk : Bool :=
    (gSwSwapped.stackEntry? swSpellId).map (·.targets) == some #[Target.permanent swHero, Target.permanent swBear]
  -- Incomplete edit: pick `swRel1` (artifact only) for slot 0, then `.decline` slot 1 (`swBear` is creature only) => reverts to `[swHero, swBear]`!
  let gSwInc0 : Game := gSwSwapped.beginResolutionChoice me (.retargetStackObjects #[swSpellId]) "retarget incomplete"
  let gSwReverted : Game :=
    mustApply (mustApply gSwInc0 me (.choosePermanents #[swRel1])) me .decline
  let revertIncompleteOk : Bool :=
    (gSwReverted.stackEntry? swSpellId).map (·.targets) == some #[Target.permanent swHero, Target.permanent swBear]
  -- Valid switch to `[swRel1, swRel2]` works:
  let gSwValidArt : Game :=
    let g1 := gSwReverted.beginResolutionChoice me (.retargetStackObjects #[swSpellId]) "retarget artifacts"
    mustApply (mustApply g1 me (.choosePermanents #[swRel1])) me (.choosePermanents #[swRel2])
  let validArtRetargetOk : Bool :=
    (gSwValidArt.stackEntry? swSpellId).map (·.targets) == some #[Target.permanent swRel1, Target.permanent swRel2]

  -- 6c. CR 608.2b multi-target per-slot legality: destroy-all-targets skips target that gained hexproof while destroying remaining legal target!
  let destroyTwoEff : Effect := {
    targets := (.ofDomain .oppCreatureOrPlaneswalker (.exact 2))
    body := Instruction.destroy .allTargets
  }
  let gMt0 : Game := addPermanent (addPermanent miniAfterDraw bear opp18 opp18) hero opp18 opp18
  let mtBear := (gMt0.battlefield.filter (·.name == bear.name))[0]!.id
  let mtHero := (gMt0.battlefield.filter (·.name == hero.name))[0]!.id
  let gMtHex : Game := gMt0.createEffect (.keywordsUntilEot mtBear #[Keyword.hexproof]) (cause := some testCause)
  let gMtRes : Game := gMtHex.applyEffect me destroyTwoEff #[Target.permanent mtBear, Target.permanent mtHero]
  let multiTargetPerSlotOk : Bool :=
    (gMtRes.findObject? mtBear).any (·.isOnBattlefield) &&
    !(gMtRes.findObject? mtHero).any (·.isOnBattlefield)

  mustHold "6a.venCopiesPromptOk" venCopiesPromptOk &&
  mustHold "6a.copyCausePromptOk" copyCausePromptOk &&
  mustHold "6b.swapTargetsOk" swapTargetsOk &&
  mustHold "6b.revertIncompleteOk" revertIncompleteOk &&
  mustHold "6b.validArtRetargetOk" validArtRetargetOk &&
  mustHold "6c.multiTargetPerSlotOk" multiTargetPerSlotOk &&
  mustHold "6.replay" ([gVenPrompt, gVenRetargeted, gCauseDone, gSwSwapped, gSwReverted, gSwValidArt, gMtRes].all (fun g =>
    Game.replayEvents g.events == g && allRulesEventsClassified g))

-- 7. CR 303.4f–g / 111.8 Aura entry & token-copy non-return, pre-batch host snapshots, & two-pass `createPermanentCopyTokens`.
#guard
  let aura18Def : CardDef := aura "Phase18 Aura" ManaCost.empty "Enchant creature"
  -- 7a1. Casting an Aura whose target leaves `.battlefield` before resolution fizzles (`removedOnResolution`), never entering unattached!
  let gAu0 : Game := insertObject (addPermanent miniAfterDraw bear me me) aura18Def me (.hand me)
  let auHost := (gAu0.battlefield.filter (·.name == bear.name))[0]!.id
  let auCard := (gAu0.player me).hand.back!
  let gAuCast : Game := mustApply (mustApply gAu0 me (.cast auCard)) me (.target (.permanent auHost))
  let (gAuHostGone, _) := gAuCast.move auHost .exile none (cause := some testCause)
  let preAuRes := gAuHostGone.events.size
  let gAuFizzled : Game := gAuHostGone.resolveTop
  let auraFizzleOk : Bool :=
    !(gAuFizzled.permanentsOf me).any (·.name == "Phase18 Aura") &&
    (gAuFizzled.player me).graveyard.any (fun id => (gAuFizzled.object! id).name == "Phase18 Aura") &&
    (gAuFizzled.events.extract preAuRes gAuFizzled.events.size).any (fun e =>
      match e.change with | .rules (.stackObject (.removedOnResolution ..)) => true | _ => false)

  -- 7a2. CR 303.4f/g: unified copy-token creation on an Aura template when NO creature is on `.battlefield` creates 0 tokens!
  let copyTwoHasteSac : Effect := {
    body := .create (.tokens .you (.const 2)
      (.copyOf (.inZones (.graveyardOf .you) .anyObject) #[])
      { grantKeywordsUntilEot := #[Keyword.haste], delayedAction? := some .sacrificeAtEndStep })
  }
  let gAuTokEmpty : Game := (insertObject miniAfterDraw aura18Def me (.graveyard me)).applyUnified me copyTwoHasteSac #[]
  let auraTokenNoHostOk : Bool :=
    !(gAuTokEmpty.permanentsOf me).any (·.name == "Phase18 Aura")

  -- 7a3. CR 111.8: token `isCopy := true` exiled by `exileThenReturnYouControl` ceases to exist and does NOT return to `.battlefield`!
  let (gTk0, tokCopyObj) := miniAfterDraw.createToken me bear (cause := some testCause)
  let gTkFlicker : Game :=
    gTk0.applyUnified me
      { targets := .creatureYouControl
        body := Effect.exileThenReturnYouControl.body }
      #[Target.permanent tokCopyObj.id]
  let gTkChecked : Game := gTkFlicker.checkSBA
  let tokenCopyNoReturnOk : Bool :=
    !(gTkChecked.permanentsOf me).any (·.name == bear.name)

  -- 7c. Unified two-copy token creation (`count == 2`): both tokens enter in the same batch before haste + delayed sacrifice,
  --     and temporary `ContinuationFrame` is popped cleanly!
  let anotherEntersWatcherDef : CardDef := {
    hero with
    name := "Phase18 Co-Enter Copy"
    triggeredAbilities := #[
      TriggeredAbility.mkTrigger .anotherCreatureYouControlEnters
        { body := Instruction.gainLifeFixed 1 }
    ]
  }
  let gTwoBase := insertObject miniAfterDraw anotherEntersWatcherDef me (.graveyard me)
  let preContSize := gTwoBase.continuations.size
  let preCpBatchIdx := gTwoBase.events.size
  let gTwoPass : Game := gTwoBase.applyUnified me copyTwoHasteSac #[]
  let createdBatches := (gTwoPass.events.extract preCpBatchIdx gTwoPass.events.size).filterMap fun e =>
    match e.change with
    | .rules (.zone (.created ..)) => e.batch
    | _ => none
  -- Both copies entered simultaneously in Pass 1, so each sees the OTHER enter (`waitingTriggers.size == 2`), both have haste, and 2 delayed triggers!
  let twoPassCopies := (gTwoPass.permanentsOf me).filter (·.name == "Phase18 Co-Enter Copy")
  let twoPassCopyOk : Bool :=
    gTwoPass.continuations.size == preContSize &&
    createdBatches.size == 2 && createdBatches[0]! == createdBatches[1]! &&
    twoPassCopies.size == 2 &&
    twoPassCopies.all (gTwoPass.hasHaste ·) &&
    gTwoPass.delayedTriggers.size == 2 &&
    gTwoPass.waitingTriggers.size == 2

  mustHold "7a1.auraFizzleOk" auraFizzleOk &&
  mustHold "7a2.auraTokenNoHostOk" auraTokenNoHostOk &&
  mustHold "7a3.tokenCopyNoReturnOk" tokenCopyNoReturnOk &&
  mustHold "7c.twoPassCopyOk" twoPassCopyOk &&
  mustHold "7.replay" ([gAuFizzled, gAuTokEmpty, gTkChecked, gTwoPass].all (fun g =>
    Game.replayEvents g.events == g && allRulesEventsClassified g))

-- 8. CR 800.4 / 726.4 / 509.1g / 724.5 multiplayer combat, monarch, prompt-revalidation, blocker-retention, & `playerControl`.
namespace Part3G27

private def g3Base : Game := mkThreePlayer18 28

-- 8a. `dealAssignedCombatDamage` survives a blocker's controller conceding during `Pending.assignCombatDamage _ false`!
private def multiBlkDef18 : CardDef := { bear with name := "Phase18 Multi Blocker", power := some (.fixed 3), toughness := some (.fixed 5) }

private def gCd0 : Game :=
  addPermanent (addPermanent (addPermanent (addPermanent g3Base bear ⟨0⟩ ⟨0⟩) hero ⟨0⟩ ⟨0⟩)
    multiBlkDef18 ⟨1⟩ ⟨1⟩) { bear with name := "Atk vs P2" } ⟨0⟩ ⟨0⟩

private def ca1 := (gCd0.battlefield.filter (·.name == bear.name))[0]!.id

private def ca2 := (gCd0.battlefield.filter (·.name == hero.name))[0]!.id

private def ca3 := (gCd0.battlefield.filter (·.name == "Atk vs P2"))[0]!.id

private def cmb := (gCd0.battlefield.filter (·.name == "Phase18 Multi Blocker"))[0]!.id

private def gCd1 : Game :=
  let g1 := gCd0.beginStep .beginningOfCombat
  let g1 := mustApply (mustApply (mustApply g1 ⟨0⟩ .pass) ⟨1⟩ .pass) ⟨2⟩ .pass
  let g1 := mustApply g1 ⟨0⟩ (.declareAttackers #[ca1, ca2, ca3] none #[some ⟨1⟩, some ⟨1⟩, some ⟨2⟩] #[])
  let g1 := mustApply (mustApply (mustApply g1 ⟨0⟩ .pass) ⟨1⟩ .pass) ⟨2⟩ .pass
  let g1 := mustApply g1 ⟨1⟩ (.declareBlockers #[(cmb, ca1), (cmb, ca2)])
  let g1 := mustApply g1 ⟨2⟩ (.declareBlockers #[])
  mustApply (mustApply (mustApply g1 ⟨0⟩ .pass) ⟨1⟩ .pass) ⟨2⟩ .pass

private def gCdConcede : Game := gCd1.concede ⟨1⟩

-- 8b. `beginStep .declareBlockers` when attacked player `⟨1⟩` conceded before `.declareBlockers`: skips `Pending.declareBlockers`!
private def gDb0 : Game := addPermanent g3Base bear ⟨0⟩ ⟨0⟩

private def dbAtk := (gDb0.battlefield.filter (·.name == bear.name))[0]!.id

private def gDb1 : Game :=
  let g1 := gDb0.beginStep .beginningOfCombat
  let g1 := mustApply (mustApply (mustApply g1 ⟨0⟩ .pass) ⟨1⟩ .pass) ⟨2⟩ .pass
  mustApply g1 ⟨0⟩ (.declareAttackers #[dbAtk] none #[some ⟨1⟩] #[])

private def gDbConceded : Game := gDb1.concede ⟨1⟩

private def gDbStep : Game := mustApply (mustApply gDbConceded ⟨0⟩ .pass) ⟨2⟩ .pass

-- 8c. CR 726.4 monarch succession on departure:
-- (i) `⟨0⟩` active, `⟨1⟩` monarch -> `⟨1⟩` concedes => `⟨0⟩` (`activePlayer`) becomes monarch!
private def gMonA : Game := (g3Base.becomeMonarch ⟨1⟩).concede ⟨1⟩

-- (ii) `⟨0⟩` active AND monarch -> `⟨0⟩` concedes => `⟨1⟩` (`nextLiving ⟨0⟩`) becomes monarch!
private def gMonB : Game := (g3Base.becomeMonarch ⟨0⟩).concede ⟨0⟩

-- 8d. Prompt revalidation on third-party departure (`redirectPendingAfterLeave` & `announceGift`):
private def giftSpellDef : CardDef := {
  name := "Phase18 Gift Card"
  manaCost := ManaCost.empty
  types := #[.instant]
  keywords := #[.gift .treasure]
  spellAbility := some { effect := { body := Instruction.drawFixed 1 } }
}

private def gGf0 : Game := (insertObject g3Base giftSpellDef ⟨0⟩ (.hand ⟨0⟩)).concede ⟨1⟩

private def gfH := (gGf0.player ⟨0⟩).hand.back!

private def gGfAsk : Game := mustApply gGf0 ⟨0⟩ (.cast gfH)

-- Stacked trigger waiting on `.chooseTargets ⟨0⟩` whose only legal target belonged to `⟨1⟩` is removed when `⟨1⟩` concedes!
private def killOppCrAb : TriggeredAbility :=
  TriggeredAbility.mkTrigger .thisEnters { targets := .oppCreature, body := Instruction.destroy (.target 0) }

private def gTg0 : Game := addPermanent (addPermanent g3Base { bear with name := "Phase18 Hunter", triggeredAbilities := #[killOppCrAb] } ⟨0⟩ ⟨0⟩) bear ⟨1⟩ ⟨1⟩

private def hntObj := (gTg0.battlefield.filter (·.name == "Phase18 Hunter"))[0]!

private def gTgPrompt : Game := (gTg0.putTriggeredAbilityOnStack ⟨0⟩ hntObj killOppCrAb "enter" (eventCause := some testCause)).promptTriggerTargetsIfNeeded

private def gTgConceded : Game := gTgPrompt.concede ⟨1⟩

#guard
  -- `gCd1.pending == .assignCombatDamage ⟨1⟩ false`; now `⟨1⟩` concedes!
  let p2LifePre := (gCd1.player ⟨2⟩).life
  let combatDepartSafeOk : Bool :=
    gCd1.pending == .assignCombatDamage ⟨1⟩ false &&
    gCdConcede.pending == .none &&
    (gCdConcede.player ⟨2⟩).life == p2LifePre - 2
  let skipBlockersEmptyDefOk : Bool :=
    gDbStep.step == .declareBlockers &&
    gDbStep.pending == .none &&
    gDbStep.blockersQueue.isEmpty
  let monarchSuccessionOk : Bool :=
    (gMonA.player ⟨0⟩).isMonarch && !(gMonA.player ⟨1⟩).isMonarch &&
    (gMonB.player ⟨1⟩).isMonarch && !(gMonB.player ⟨0⟩).isMonarch
  let departedGiftRejected : Bool := !(gGfAsk.applyAction ⟨0⟩ (.announceGift (some ⟨1⟩))).isOk
  let triggerTargetLeaveClearedOk : Bool :=
    gTgPrompt.pending == .chooseTargets ⟨0⟩ &&
    gTgConceded.pending == .none &&
    gTgConceded.stack.isEmpty
  mustHold "8a.combatDepartSafeOk" combatDepartSafeOk &&
  mustHold "8b.skipBlockersEmptyDefOk" skipBlockersEmptyDefOk &&
  mustHold "8c.monarchSuccessionOk" monarchSuccessionOk &&
  mustHold "8d.departedGiftRejected" departedGiftRejected &&
  mustHold "8d.triggerTargetLeaveClearedOk" triggerTargetLeaveClearedOk

#guard
  let gGfValid : Game := mustApply gGfAsk ⟨0⟩ (.announceGift (some ⟨2⟩))
  -- 8e. CR 509.1g blocker-retention: after `blk` blocks `atk` and `atk` leaves combat, `!blk.status.blocking.isEmpty && (g.creaturesBlockedBy blk).isEmpty`!
  let gBr0 : Game := addPermanent (addPermanent miniAfterDraw bear me me) hero opp18 opp18
  let brAtk := (gBr0.battlefield.filter (·.name == bear.name))[0]!.id
  let brBlk := (gBr0.battlefield.filter (·.name == hero.name))[0]!.id
  let gBr1 : Game :=
    let g1 := gBr0.beginStep .beginningOfCombat
    let g1 := mustApply (mustApply g1 me .pass) opp18 .pass
    let g1 := mustApply g1 me (.declareAttackers #[brAtk] none #[] #[])
    let g1 := mustApply (mustApply g1 me .pass) opp18 .pass
    mustApply g1 opp18 (.declareBlockers #[(brBlk, brAtk)])
  let (gBrExiled, _) := gBr1.move brAtk .exile none (cause := some testCause)
  let blkObj := gBrExiled.object! brBlk
  let blockerRetentionOk : Bool :=
    !blkObj.status.blocking.isEmpty &&
    (gBrExiled.creaturesBlockedBy blkObj).isEmpty &&
    (gBrExiled.blockersOf brAtk).isEmpty
  -- 8f. CR 724.5 `playerControl`: `⟨0⟩` controlling `⟨1⟩` makes `⟨1⟩`'s priority/choice decisions, while only `⟨1⟩` (`rawActor`) may concede `⟨1⟩`!
  let gPc0 : Game := (g3Base.createEffect (.playerControl ⟨0⟩ ⟨1⟩ false) (cause := some testCause)).change (.priority ⟨1⟩)
  let controlledActorOk : Bool :=
    gPc0.actor == some ⟨0⟩ &&
    gPc0.rawActor == some ⟨1⟩ &&
    !(gPc0.applyAction ⟨1⟩ .pass).isOk &&
    (gPc0.applyAction ⟨0⟩ .concede).isOk
  let gPcPassedByController : Game := mustApply gPc0 ⟨0⟩ .pass
  let gPcControlledConcedes : Game := mustApply gPc0 ⟨1⟩ .concede
  let playerControlOk : Bool :=
    controlledActorOk &&
    (gPcControlledConcedes.player ⟨1⟩).leftTheGame &&
    !(gPcControlledConcedes.player ⟨0⟩).leftTheGame
  mustHold "8e.blockerRetentionOk" blockerRetentionOk &&
  mustHold "8f.playerControlOk" playerControlOk &&
  mustHold "8.replay" ([gCdConcede, gDbStep, gMonA, gMonB, gGfValid, gTgConceded, gBrExiled, gPcPassedByController, gPcControlledConcedes].all (fun g =>
    Game.replayEvents g.events == g && allRulesEventsClassified g))

end Part3G27

-- 9. CR 500.4 `beginTurn` turn-start expiry, CR 611.2a–b / 702.26f `durationActive` & counter/zone expiry, CR 800.4c,i,m phased-out control-expiry exile, & CR 614.12 Arwen `preBfOk`.
namespace Part3G28

-- 9a. CR 500.4: `.commandEmblemUntilTurnOf` and `goaded` expire in `beginTurn` BEFORE `phaseBegan .beginning`!
private def embCard : CardDef := { name := "Phase18 Sculptor Emblem", types := #[] }

private def gBt0 : Game := addPermanent (insertObject miniAfterDraw embCard me .command) bear opp18 opp18

private def embId := (gBt0.objects.filter (fun o => o.name == "Phase18 Sculptor Emblem" && o.zone == .command))[0]!.id

private def goadBear := (gBt0.battlefield.filter (·.name == bear.name))[0]!.id

private def gBt1 : Game :=
  (gBt0.createEffect (.commandEmblemUntilTurnOf embId opp18) (cause := some testCause)).record
    (GameEvent.designation gBt0.turnNumber (gBt0.snapshot (gBt0.object! goadBear)) (.goaded opp18) true (cause := testCause))

private def gBt2 : Game := gBt1.startNextTurnAndBegin

-- 9b. CR 611.2b / 702.26f `durationActive` + `.whileSourceHasCounter` & `.whileInZone` expiration events:
private def gDu0 : Game := addPermanent (addPermanent (insertObject miniAfterDraw lightningBolt me .exile) bear me me) hero opp18 opp18

private def duSrc := (gDu0.battlefield.filter (·.name == bear.name))[0]!.id

private def duTgt := (gDu0.battlefield.filter (·.name == hero.name))[0]!.id

private def duExCard := (gDu0.objects.filter (fun o => o.name == lightningBolt.name && o.zone == .exile))[0]!.id

private def gDu1__s16 : Game := gDu0.recordPutCounters duSrc .plusOnePlusOne 1 (some me) (cause := some testCause)

private def gDu1 : Game :=
  ((gDu1__s16.createEffect (.cantUntapWhileSource duTgt duSrc) (cause := some testCause)).createEffect
    (.layered (.objects #[duTgt]) (.ptModify 2 2) (.whileSourceHasCounter duSrc .plusOnePlusOne)) (cause := some testCause)).createEffect
    (.permission (some me) (.flashback duExCard) (.whileInZone duExCard .exile)) (cause := some testCause)

private def gDuPhased : Game := gDu1.record (GameEvent.phasedOut gDu1.turnNumber (gDu1.snapshot (gDu1.object! duSrc)) false (cause := testCause))

private def gDuPhasedIn : Game := gDuPhased.record (GameEvent.phasedIn gDuPhased.turnNumber (gDuPhased.snapshot (gDuPhased.object! duSrc)) (cause := testCause))

private def gDuCounterRemoved : Game := gDuPhasedIn.recordRemoveCounters duSrc .plusOnePlusOne 1 (some me) (cause := some testCause)

private def _h23 := gDuCounterRemoved.move duExCard (.graveyard me) none (cause := some testCause)
private def gDuExMoved := _h23.1

private def _h24 := gDuExMoved.move duSrc (.graveyard me) none (verb := some .destroy) (cause := some testCause)
private def gDuSrcMoved := _h24.1

-- 9c. CR 800.4c,i,m & CR 702.26d: phased-out stolen permanent whose owner left is exiled at `clearEOT`,
--     and departed player's `.untilEndOfTurn` `PlayerRule`s + `.untilEndOfNextTurnOf` copy effects expire!
private def g3Ph : Game := mkThreePlayer18 39

private def g3Ph0 : Game := addPermanent (addPermanent g3Ph bear ⟨0⟩ ⟨2⟩) hero ⟨0⟩ ⟨0⟩

private def p2Bear := (g3Ph0.battlefield.filter (·.name == bear.name))[0]!.id

private def p0Hero := (g3Ph0.battlefield.filter (·.name == hero.name))[0]!.id

private def g3Ph1 : Game :=
  (((g3Ph0.changeControl (g3Ph0.object! p2Bear) ⟨1⟩ (untilEot := true) (cause := some testCause)).createEffect
    (.playerRule ⟨2⟩ (.additionalLands 1) .untilEndOfTurn) (cause := some testCause)).createEffect
    (.layered (.objects #[p0Hero]) (.copy bear) (.untilEndOfNextTurnOf ⟨2⟩)) (cause := some testCause))

private def g3Ph2 : Game := g3Ph1.concede ⟨2⟩

-- Phase out `p2Bear` under `⟨1⟩`'s temporary control, then run `clearEOT` AND `expireUntilNextTurnEffects ⟨2⟩`:
private def g3Ph3 : Game := g3Ph2.record (GameEvent.phasedOut g3Ph2.turnNumber (g3Ph2.snapshot (g3Ph2.object! p2Bear)) false (cause := testCause))

private def g3PhEot : Game := g3Ph3.clearEOT

private def g3PhNext : Game := g3PhEot.expireUntilNextTurnEffects ⟨2⟩

-- 9d. CR 614.12 Arwen (`othersEnterWithPlusOneEqualToughness`) simultaneous batch vs subsequent entry:
private def arwen18 : CardDef := { bear with name := "Phase18 Arwen", toughness := some (.fixed 3), staticAbilities := #[.othersEnterWithPlusOneEqualToughness] }

private def gArw0 : Game := insertObject (insertObject (insertObject miniAfterDraw arwen18 me (.hand me)) bear me (.hand me))
  { bear with name := "Phase18 Later Bear" } me (.hand me)

private def hIds := (gArw0.player me).hand

private def laterId := hIds.back!

private def simBearId := hIds[hIds.size - 2]!

private def arwId := hIds[hIds.size - 3]!

private def gArwSim : Game :=
  gArw0.withBatch (some testCause) fun g =>
    let (g, _) := g.putOntoBattlefield arwId me (cause := some testCause)
    (g.putOntoBattlefield simBearId me (cause := some testCause)).1

private def _h43 := gArwSim.putOntoBattlefield laterId me (cause := some testCause)
private def gArwSeq := _h43.1

-- 9e. CR 102.2 / 508.4c / 810.7 Two-Headed Giant with no living opponents: entering-attacking, `markAttacking`, `.leastPower`, and stamped player `AttackTarget`s never attack or damage self/teammate!
private def g2hgConceded : Game := (mkTwoHeadedGiant18.concede ⟨2⟩).concede ⟨3⟩

private def g2hgNoOpp : Game :=
  match Start.start {
    seats := #[
      { name := "Chandra", deck := testRedDeck, teammate := some ⟨1⟩ },
      { name := "Nissa", deck := testGreenDeck, teammate := some ⟨0⟩ }
    ]
    format := .constructed
    seed := 180
    startingPlayer := some 0
  } with
  | .ok g => (keepOpeningHands g 20).advanceStep
  | .error e => panic! e

private def _h49 := g2hgNoOpp.createOneToken ⟨0⟩ bear (attacking := true) (cause := some testCause)
private def g2hgTokCreated := _h49.1
private def createdTok2hg := _h49.2

private def g2hgHand1 : Game := insertObject g2hgTokCreated hero ⟨1⟩ (.hand ⟨1⟩)

private def h1CardId := (g2hgHand1.player ⟨1⟩).hand.back!

private def _h52 := g2hgHand1.move h1CardId .battlefield (some ⟨1⟩) (attacking := true) (cause := some testCause)
private def g2hgPutAtk := _h52.1
private def putId2hg := _h52.2

private def g2hgMarked : Game := g2hgPutAtk.markAttacking putId2hg (cause := some testCause)

private def g2hgPrompted : Game :=
  g2hgMarked.promptEnteringAttackItems #[.token ⟨0⟩ ((Game.tokenPrinted? .spirit).getD Game.bearToken) false (g2hgMarked.legalEnteringAttackTargets ⟨0⟩)] (cause := some testCause)

private def g2hgSacStacked : Game :=
  g2hgPrompted.putTriggeredAbilityOnStack ⟨0⟩ (g2hgPrompted.object! createdTok2hg.id)
    (TriggeredAbility.mkTrigger .thisAttacks Effect.triggerDefenderSacsLeastPower) "attack" (eventCause := some testCause)

private def g2hgAfterLeastSac : Game := g2hgSacStacked.resolveTop

private def atk2hgNone : ObjectId := ⟨g2hgNoOpp.nextObjectId⟩

private def tokObjNone : GameObject := {
  id := atk2hgNone
  printed := { bear with isToken := true }
  owner := ⟨0⟩
  controller := some ⟨0⟩
  defaultController := some ⟨0⟩
  zone := .battlefield
  status := { summoningSick := true, attackingTarget := none }
  timestamp := g2hgNoOpp.timestamp + 1
}

private def g2hgUntargetedAtk : Game :=
  g2hgNoOpp.record (GameEvent.created g2hgNoOpp.turnNumber ⟨0⟩ (g2hgNoOpp.snapshot tokObjNone) (cause := testCause))

private def atk2hgSelf : ObjectId := ⟨g2hgUntargetedAtk.nextObjectId⟩

private def tokObjSelf : GameObject := {
  tokObjNone with
  id := atk2hgSelf
  status := { summoningSick := true, attackingTarget := some (.player ⟨0⟩) }
  timestamp := g2hgUntargetedAtk.timestamp + 1
}

private def g2hgStampedSelf : Game :=
  g2hgUntargetedAtk.record (GameEvent.created g2hgUntargetedAtk.turnNumber ⟨0⟩ (g2hgUntargetedAtk.snapshot tokObjSelf) (cause := testCause))

private def atk2hgMate : ObjectId := ⟨g2hgStampedSelf.nextObjectId⟩

private def tokObjMate : GameObject := {
  tokObjNone with
  id := atk2hgMate
  status := { summoningSick := true, attackingTarget := some (.player ⟨1⟩) }
  timestamp := g2hgStampedSelf.timestamp + 1
}

private def g2hgStampedBoth : Game :=
  g2hgStampedSelf.record (GameEvent.created g2hgStampedSelf.turnNumber ⟨0⟩ (g2hgStampedSelf.snapshot tokObjMate) (cause := testCause))

private def g2hgBlockStep : Game := g2hgStampedBoth.beginStep .declareBlockers

private def g2hgCombatStep : Game := g2hgBlockStep.beginStep .combatDamage

#guard
  let preBtIdx := gBt1.events.size
  let btSlice := gBt2.events.extract preBtIdx gBt2.events.size
  let ceaseIdx? := btSlice.findIdx? (fun e => match e.change with | .rules (.zone (.ceasedToExist eo)) => eo.id == some embId | _ => false)
  let goadClearIdx? := btSlice.findIdx? (fun e => match e.change with | .rules (.permanent (.designation _ (.goaded p) false)) => p == opp18 | _ => false)
  let phaseBeganIdx? := btSlice.findIdx? (fun e => match e.change with | .rules (.turn (.phaseBegan .beginning)) => true | _ => false)
  let turnStartBeforePhaseOk : Bool :=
    match ceaseIdx?, goadClearIdx?, phaseBeganIdx? with
    | some ci, some gi, some pi => ci < pi && gi < pi && (gBt2.findObject? embId).isNone
    | _, _, _ => false
  let activePrePhase := gDu1.hostCantBecomeUntapped (gDu1.object! duTgt) && gDu1.power (gDu1.object! duTgt) == 4
  let inactiveWhilePhased := !gDuPhased.hostCantBecomeUntapped (gDuPhased.object! duTgt) && gDuPhased.power (gDuPhased.object! duTgt) == 2
  let durationAndExpiryOk : Bool :=
    activePrePhase &&
    inactiveWhilePhased &&
    gDuCounterRemoved.power (gDuCounterRemoved.object! duTgt) == 2 &&
    gDuSrcMoved.activeEffects.isEmpty
  let phasedControlAndDepartedRulesOk : Bool :=
    (g3PhEot.object! (g3PhEot.followMoved p2Bear)).zone == .exile &&
    !g3PhNext.activeEffects.any (fun (_, s) =>
      match s with
      | .playerRule q _ _ => q == ⟨2⟩
      | .layered _ (.copy ..) (.untilEndOfNextTurnOf q) => q == ⟨2⟩
      | _ => false) &&
    (g3PhNext.object! p0Hero).name == hero.name
  mustHold "9a.turnStartBeforePhaseOk" turnStartBeforePhaseOk &&
  mustHold "9b.durationAndExpiryOk" durationAndExpiryOk &&
  mustHold "9c.phasedControlAndDepartedRulesOk" phasedControlAndDepartedRulesOk

#guard
  let simBearPerm := (gArwSeq.permanentsOf me).filter (·.name == bear.name)
  let laterBearPerm := (gArwSeq.permanentsOf me).filter (·.name == "Phase18 Later Bear")
  let arwenPreBfOk : Bool :=
    simBearPerm.size == 1 && simBearPerm[0]!.status.plusOnePlusOne == 0 &&
    laterBearPerm.size == 1 && laterBearPerm[0]!.status.plusOnePlusOne == 3
  mustHold "9d.arwenPreBfOk" arwenPreBfOk

#guard
  let noOppEnteringSafeOk : Bool :=
    g2hgConceded.over &&
    g2hgConceded.beginStep .declareBlockers == g2hgConceded &&
    !g2hgNoOpp.over &&
    (g2hgNoOpp.livingOpponents ⟨0⟩).isEmpty &&
    (g2hgNoOpp.livingOpponents ⟨1⟩).isEmpty &&
    (g2hgNoOpp.legalEnteringAttackTargets ⟨0⟩).isEmpty &&
    (g2hgNoOpp.legalEnteringAttackTargets ⟨1⟩).isEmpty &&
    !(g2hgTokCreated.object! createdTok2hg.id).status.attacking &&
    (g2hgTokCreated.object! createdTok2hg.id).status.attackingTarget.isNone &&
    !(g2hgPutAtk.object! putId2hg).status.attacking &&
    (g2hgPutAtk.object! putId2hg).status.attackingTarget.isNone &&
    !(g2hgMarked.object! putId2hg).status.attacking &&
    !g2hgPrompted.battlefield.any (·.status.attacking) &&
    (g2hgAfterLeastSac.permanentsOf ⟨0⟩).size == (g2hgPrompted.permanentsOf ⟨0⟩).size &&
    (g2hgAfterLeastSac.permanentsOf ⟨1⟩).size == (g2hgPrompted.permanentsOf ⟨1⟩).size
  let p0LifePre := (g2hgStampedBoth.player ⟨0⟩).life
  let p1LifePre := (g2hgStampedBoth.player ⟨1⟩).life
  let twoHeadedNoOppSafeOk : Bool :=
    noOppEnteringSafeOk &&
    g2hgNoOpp.opponent ⟨0⟩ == ⟨0⟩ &&
    g2hgNoOpp.opponent ⟨1⟩ == ⟨1⟩ &&
    !(g2hgNoOpp.resolveAttackDestination ⟨0⟩ none).isOk &&
    !(g2hgNoOpp.resolveAttackDestination ⟨1⟩ none).isOk &&
    g2hgUntargetedAtk.defendingPlayer == ⟨0⟩ &&
    !g2hgStampedBoth.hasLiveAttackDestination (g2hgStampedBoth.object! atk2hgNone) &&
    !g2hgStampedBoth.hasLiveAttackDestination (g2hgStampedBoth.object! atk2hgSelf) &&
    !g2hgStampedBoth.hasLiveAttackDestination (g2hgStampedBoth.object! atk2hgMate) &&
    g2hgBlockStep.step == .declareBlockers &&
    g2hgBlockStep.blockersQueue.isEmpty &&
    g2hgBlockStep.pending == .none &&
    g2hgBlockStep.priority == ⟨0⟩ &&
    (g2hgCombatStep.player ⟨0⟩).life == p0LifePre &&
    (g2hgCombatStep.player ⟨1⟩).life == p1LifePre
  mustHold "9e.twoHeadedNoOppSafeOk" twoHeadedNoOppSafeOk

#guard
  mustHold "9.replay" ([gBt2, gDuPhased, gDuCounterRemoved, gDuSrcMoved, g3PhEot, g3PhNext, gArwSim, gArwSeq, g2hgConceded, g2hgNoOpp, g2hgTokCreated, g2hgMarked, g2hgPrompted, g2hgAfterLeastSac, g2hgStampedBoth, g2hgBlockStep, g2hgCombatStep].all (fun g =>
    Game.replayEvents g.events == g && allRulesEventsClassified g))

end Part3G28

end Phase18EventAlignment

end Mtg.Engine.EventTests
