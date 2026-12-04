import Mtg.Engine.Agent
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
      | .rules (.permanent (.tapped eo _)), some (.costPayment .tap p _) => eo.id == some pilotId && p == me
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

section Phase19EventAlignment

def opp19 : PlayerId := ⟨1⟩

private def mkThreePlayer19 (_seed : UInt64 := 0) : Game := miniThreePlayer

private def mkTwoHeadedGiant19 (_seed : UInt64 := 0) : Game := miniTwoHeadedGiant

-- 1. `Damage.gainLife` 3-replacement pause/resume ordering & phased-out Ring-bearer retention.
#guard
  -- 1a. CR 616.1f–g: 3 competing `.modifyLifeGain` effects (`+ 3`, `* 2`, `* 4`) on gaining 2 life:
  --     picking `* 2` first (`2 * 2 = 4`, leaving non-commuting `{+ 3, * 4}`), then `+ 3` (`4 + 3 = 7`),
  --     then auto-applying `* 4` (`7 * 4 = 28`) yields `20 + 28 = 48` life without re-applying `* 2` or restarting from `2`!
  let idAdd3 : ReplacementId := { kind := .addLifeGain, object := some ⟨901⟩ }
  let idMul2 : ReplacementId := { kind := .multiplyLifeGain, object := some ⟨902⟩ }
  let idMul4 : ReplacementId := { kind := .multiplyLifeGain, object := some ⟨903⟩ }
  let gGl0 : Game :=
    ((miniAfterDraw.createEffect
      (.replacement { id := idAdd3, affectedPlayer := me, kind := .modifyLifeGain me 3 1 })
      (cause := some testCause)).createEffect
      (.replacement { id := idMul2, affectedPlayer := me, kind := .modifyLifeGain me 0 2 })
      (cause := some testCause)).createEffect
      (.replacement { id := idMul4, affectedPlayer := me, kind := .modifyLifeGain me 0 4 })
      (cause := some testCause)
  let gGlPause1 : Game := gGl0.gainLife me 2 (cause := some testCause)
  let gGlPause2 : Game := mustApply gGlPause1 me (.chooseReplacement idMul2)
  let gGlDone : Game := mustApply gGlPause2 me (.chooseReplacement idAdd3)
  let gainLifeOrderOk : Bool :=
    (match gGlPause1.pending with | .chooseReplacement p cs => p == me && cs.size == 3 | _ => false) &&
    (match gGlPause2.pending with | .chooseReplacement p cs => p == me && cs.size == 2 && !cs.contains idMul2 | _ => false) &&
    gGlDone.pending == .none &&
    (gGlDone.player me).life == 48

  -- 1b. CR 702.26b,g / 701.54a: phasing out a Ring-bearer keeps `ringBearerId` without emitting
  --     `PermanentEvent.designation _ .ringBearer false`, treats `isRingBearer` as `false` while phased out,
  --     and restores `isRingBearer == true` once phased in!
  let gRb0 : Game := addPermanent miniAfterDraw bear me me
  let rbId := (gRb0.battlefield.filter (·.name == bear.name))[0]!.id
  let gRb1 : Game := gRb0.setRingBearer me (some rbId) (cause := some testCause)
  let prePhaseIdx := gRb1.events.size
  let gRbPhased : Game :=
    gRb1.withBatch (some testCause) fun g =>
      g.record (GameEvent.phasedOut g.turnNumber (g.snapshot (g.object! rbId)) false (cause := testCause))
  let hadClearOnPhaseOut := (gRbPhased.events.extract prePhaseIdx gRbPhased.events.size).any fun e =>
    match e.change with
    | .rules (.permanent (.designation _ .ringBearer false)) => true
    | _ => false
  let gRbPhasedIn : Game :=
    gRbPhased.withBatch (some testCause) fun g =>
      g.record (GameEvent.phasedIn g.turnNumber (g.snapshot (g.object! rbId)) (cause := testCause))
  let phasedRingBearerOk : Bool :=
    gRb1.isRingBearer me (gRb1.object! rbId) &&
    !hadClearOnPhaseOut &&
    (gRbPhased.player me).ringBearerId == some rbId &&
    !gRbPhased.isRingBearer me (gRbPhased.object! rbId) &&
    (gRbPhasedIn.player me).ringBearerId == some rbId &&
    gRbPhasedIn.isRingBearer me (gRbPhasedIn.object! rbId)

  mustHold "1a.gainLifeOrderOk" gainLifeOrderOk &&
  mustHold "1b.phasedRingBearerOk" phasedRingBearerOk &&
  mustHold "1.replay" ([gGlPause1, gGlPause2, gGlDone, gRbPhased, gRbPhasedIn].all (fun g =>
    Game.replayEvents g.events == g && allRulesEventsClassified g))

-- 2. Pause-safety of `applyRiddlesPiles`, `returnLinkedExileToHand`, multiplayer idle-priority `concede`, & `.payWard` decline.
namespace Part3G30

-- 2a. `applyRiddlesPiles` pauses cleanly per card on competing graveyard->exile replacements without dropping remaining cards!
private def idExA : ReplacementId := { kind := .exileOppDeath, object := some ⟨910⟩ }

private def idExB : ReplacementId := { kind := .exileOppDeath, object := some ⟨911⟩ }

private def gRid0 : Game :=
  (miniAfterDraw.createEffect
    (.replacement { id := idExA, affectedPlayer := me, kind := .exileInsteadOfGraveyard none false })
    (cause := some testCause)).createEffect
    (.replacement { id := idExB, affectedPlayer := me, kind := .exileInsteadOfGraveyard none false })
    (cause := some testCause)

private def lib := (gRid0.player me).library

private def c1 := lib[lib.size - 1]!

private def c2 := lib[lib.size - 2]!

private def c3 := lib[lib.size - 3]!

private def gRidP1 : Game := gRid0.applyRiddlesPiles me #[c1, c2] #[c3] true

private def gRidP2 : Game := mustApply gRidP1 me (.chooseReplacement idExA)

private def gRidDone : Game := mustApply gRidP2 me (.chooseReplacement idExB)

-- 2b. `returnLinkedExileToHand` clears `linkedExile` across `Pending.chooseReplacement` only after arrival,
--     and preserves `linkedExile` when an exiled token cannot move out of exile (CR 111.8)!
private def sagaDummy : CardDef := { name := "Phase19 Link Saga", manaCost := ManaCost.empty, types := #[.enchantment] }

private def gLk0 : Game := addPermanent (insertObject miniAfterDraw bear me .exile) sagaDummy me me

private def sagaId := (gLk0.battlefield.filter (·.name == "Phase19 Link Saga"))[0]!.id

private def exCardId := (gLk0.objects.filter (fun o => o.name == bear.name && o.zone == .exile))[0]!.id

private def gLk1 : Game := gLk0.change (.object sagaId (.pushLinkedExile exCardId))

private def gLkReturned : Game := gLk1.applyEffect me Effect.chapterReturnLinkedExileToHand #[] (sourceId := some sagaId)

-- Exiled token (`CR 111.8`): `move` leaves it in exile, so `linkedExile` is not falsely cleared or logged returned!
private def _h17 := (addPermanent miniAfterDraw sagaDummy me me).createOneToken me { bear with name := "Phase19 Link Tok" }
  (cause := some testCause)
private def gTokLk0 := _h17.1
private def tokLk := _h17.2

private def sagaTokId := (gTokLk0.battlefield.filter (·.name == "Phase19 Link Saga"))[0]!.id

private def _h19 := gTokLk0.move tokLk.id .exile none (cause := some testCause)
private def gTokLk1 := _h19.1
private def exTokId := _h19.2

private def gTokLk2 : Game := gTokLk1.change (.object sagaTokId (.pushLinkedExile exTokId))

private def gTokLkBlocked : Game := gTokLk2.applyEffect me Effect.chapterReturnLinkedExileToHand #[] (sourceId := some sagaTokId)

-- 2c. Multiplayer idle-priority `concede`:
--     (i) when `⟨0⟩` & `⟨1⟩` already passed (`consecutivePasses == 2`) and `⟨2⟩` concedes, step advances cleanly;
--     (ii) when `⟨2⟩` controlled a legendary permanent owned by `⟨1⟩` and `⟨1⟩` already controls an identical legend,
--          `concede ⟨2⟩` pauses on `chooseLegend` instead of advancing the step early!
private def g3Idle0 : Game := mkThreePlayer19 42

private def g3Passed2 : Game := mustApply (mustApply g3Idle0 ⟨0⟩ .pass) ⟨1⟩ .pass

private def g3ConcedeAdv : Game := g3Passed2.concede ⟨2⟩

private def legDef19 : CardDef := { bear with name := "Phase19 Legend", supertypes := #[.legendary] }

private def g3Leg0 : Game := addPermanent (addPermanent (mkThreePlayer19 43) legDef19 ⟨1⟩ ⟨1⟩) legDef19 ⟨1⟩ ⟨1⟩

private def legIds := (g3Leg0.battlefield.filter (·.name == "Phase19 Legend")).map (·.id)

private def g3Leg1 : Game := g3Leg0.changeControl (g3Leg0.object! legIds[1]!) ⟨2⟩ (untilEot := true) (cause := some testCause)

private def g3LegPassed : Game := mustApply (mustApply g3Leg1 ⟨0⟩ .pass) ⟨1⟩ .pass

private def g3LegPaused : Game := g3LegPassed.concede ⟨2⟩

private def g3LegResolved : Game := mustApply g3LegPaused ⟨1⟩ (.keepLegend legIds[0]!)

#guard
  let riddlesPauseOk : Bool :=
    (match gRidP1.pending with | .chooseReplacement p cs => p == me && cs.size == 2 | _ => false) &&
    (gRidP1.object! c2).zone == .library me &&
    (match gRidP2.pending with | .chooseReplacement p cs => p == me && cs.size == 2 | _ => false) &&
    gRidDone.pending == .none &&
    (gRidDone.followMovedToZone? c1 (· == .exile)).isSome &&
    (gRidDone.followMovedToZone? c2 (· == .exile)).isSome &&
    (gRidDone.followMovedToZone? c3 (· == .hand me)).isSome
  let linkedReturnOk : Bool :=
    (gLkReturned.object! sagaId).linkedExile.isEmpty &&
    (gLkReturned.followMovedToZone? exCardId (· == .hand me)).isSome &&
    (gTokLkBlocked.object! sagaTokId).linkedExile == #[exTokId] &&
    (gTokLkBlocked.object! exTokId).zone == .exile
  let stepBefore := g3Idle0.step
  let concedeIdleOk : Bool :=
    g3ConcedeAdv.step != stepBefore &&
    g3LegPaused.step == g3LegPassed.step &&
    g3LegPaused.legendChoicePending? &&
    g3LegResolved.pending == .none
  mustHold "2a.riddlesPauseOk" riddlesPauseOk &&
  mustHold "2b.linkedReturnOk" linkedReturnOk &&
  mustHold "2c.concedeIdleOk" concedeIdleOk

#guard
  -- 2d. `Decisions.decline` on `.payWard` clears `g.pending` and runs outer `pendingReplacement`!
  let gWd0 : Game := addPermanent (insertObject miniAfterDraw lightningBolt me (.hand me)) bear opp19 opp19
  let boltId := (gWd0.player me).hand.back!
  let wardSrcId := (gWd0.battlefield.filter (·.name == bear.name))[0]!.id
  let (gWd1, boltStackId) := gWd0.move boltId .stack (some me) (verb := some .cast) (actor := some me)
    (cause := some (.gameRule .spellCast))
  let gWd1 : Game :=
    gWd1.change (.pushStack { objectId := boltStackId, controller := me, targets := #[Target.permanent wardSrcId], targetsAnnounced := true })
  let gWd2 : Game :=
    gWd1.changes #[
      .priority opp19,
      .pending (.payWard me boltStackId (CostSpec.ofGeneric 2)),
      .pushTask (.driver (.receivePriority me))]
  let gWdDeclined : Game := mustApply gWd2 me .decline
  let wardDeclineOk : Bool :=
    gWdDeclined.pending == .none &&
    gWdDeclined.stack.isEmpty &&
    gWdDeclined.priority == me
  mustHold "2d.wardDeclineOk" wardDeclineOk &&
  mustHold "2.replay" ([gRidP1, gRidP2, gRidDone, gLkReturned, gTokLkBlocked, g3ConcedeAdv, g3LegPaused, g3LegResolved, gWdDeclined].all (fun g =>
    Game.replayEvents g.events == g && allRulesEventsClassified g))

end Part3G30

-- 3. `Damage.markDamageOn` non-creature planeswalker damage, clamped loyalty removal, & lifelink provenance.
#guard
  -- 3a. Non-creature planeswalker dealt 2 damage loses 2 loyalty WITHOUT `DamageEvent.marked`, so animating into
  --     a 2/2 creature later in the turn does NOT destroy it via CR 704.5g!
  let pwDef19 : CardDef := {
    name := "Phase19 Walker"
    manaCost := ManaCost.empty
    supertypes := #[.legendary]
    types := #[.planeswalker]
    subtypes := #[.jace]
    loyalty := some 5
  }
  let gPw0 : Game := addPermanent miniAfterDraw pwDef19 me me
  let pwId := (gPw0.battlefield.filter (·.name == "Phase19 Walker"))[0]!.id
  let gPw0 : Game := gPw0.recordPutCounters pwId .loyalty 5 (some me) (cause := some testCause)
  let gPwDmg : Game := gPw0.markDamageOn (gPw0.object! pwId) 2 "2 dmg to walker" (cause := some testCause)
  let gPwAnim : Game :=
    (gPwDmg.setUntilEotForm (gPwDmg.object! pwId) (2, 2) (#[] : Array KeywordAbility) "becomes 2/2 creature"
      (additionalCreature := true)).checkSBA
  -- 3b. Clamped loyalty removal: 2 loyalty dealt 5 damage removes 2 (not 5); 0 loyalty dealt 3 damage emits 0 counter events!
  let gPwClamp0 : Game := addPermanent miniAfterDraw pwDef19 me me
  let pwClampId := (gPwClamp0.battlefield.filter (·.name == "Phase19 Walker"))[0]!.id
  let gPwClamp1 : Game := gPwClamp0.recordPutCounters pwClampId .loyalty 2 (some me) (cause := some testCause)
  let preClampIdx := gPwClamp1.events.size
  let gPwClamp2 : Game := gPwClamp1.markDamageOn (gPwClamp1.object! pwClampId) 5 "5 dmg to 2-loyalty walker" (cause := some testCause)
  let removedAmts := (gPwClamp2.events.extract preClampIdx gPwClamp2.events.size).filterMap fun e =>
    match e.change with
    | .rules (.permanent (.counters _ .loyalty (.removed k) _)) => some k
    | _ => none
  let preZeroLoyIdx := gPwClamp2.events.size
  let gPwZeroLoy : Game := gPwClamp2.markDamageOn (gPwClamp2.object! pwClampId) 3 "3 dmg at 0 loyalty" (cause := some testCause)
  let zeroLoyEvents := (gPwZeroLoy.events.extract preZeroLoyIdx gPwZeroLoy.events.size).filter fun e =>
    match e.change with
    | .rules (.permanent (.counters _ .loyalty (.removed _) _)) => true
    | _ => false
  let pwDamageAndLoyaltyOk : Bool :=
    (gPwDmg.object! pwId).status.counterCount .loyalty == 3 &&
    (gPwDmg.object! pwId).status.damage == 0 &&
    gPwAnim.battlefield.any (·.id == pwId) &&
    removedAmts == #[2] &&
    zeroLoyEvents.isEmpty

  -- 3c. Lifelink noncombat damage under `.multiplyDamage` passes `rep.cause` (`EventCause.replaced`) into `gainLife`!
  let llDef19 : CardDef := { bear with name := "Phase19 Lifelinker", keywords := #[Keyword.lifelink] }
  let gLl0 : Game := addPermanent miniAfterDraw llDef19 me me
  let llId := (gLl0.battlefield.filter (·.name == "Phase19 Lifelinker"))[0]!.id
  let idMulDmg : ReplacementId := { kind := .multiplyDamage, object := some llId }
  let gLl1 : Game :=
    gLl0.createEffect (.replacement { id := idMulDmg, source := some llId, controller := some me,
                                      affectedPlayer := opp19, kind := .multiplyDamage (some llId) 2 })
      (cause := some testCause)
  let preLlIdx := gLl1.events.size
  let gLlDone : Game :=
    gLl1.dealDamageToPlayer opp19 2 (source := some (gLl1.object! llId)) (cause := some testCause)
  let gainedReplaced := (gLlDone.events.extract preLlIdx gLlDone.events.size).any fun e =>
    match e.change, e.cause? with
    | .rules (.life (.gained p 4)), some (.replaced r _) => p == me && r == idMulDmg
    | _, _ => false

  mustHold "3ab.pwDamageAndLoyaltyOk" pwDamageAndLoyaltyOk &&
  mustHold "3c.gainedReplaced" gainedReplaced &&
  mustHold "3.replay" ([gPwDmg, gPwAnim, gPwClamp2, gPwZeroLoy, gLlDone].all (fun g =>
    Game.replayEvents g.events == g && allRulesEventsClassified g))

-- 4. CR 118.9 `payLifeEqualManaValue`, CR 119.4b/8 `canPayLife` & `payLifeCost`, `forObject`, & `.library`/`.command` `fromZone`.
namespace Part3G32

-- 4a. CR 118.9 / 601.2g: 0-MV exiled spell with `payLifeEqualManaValue` casts for 0 life;
--     2-MV exiled spell with `payLifeEqualManaValue` and 0 mana in pool proposes cleanly, opens
--     `.activateManaAbilities me`, and pays 2 life with `forObject == some spellId` on `.pay`!
private def mv2Bear : CardDef := creature "Phase19 2MV Bear" (ManaCost.ofGeneric 2) #[.bear] 2 2

private def gPl0 : Game := insertObject (insertObject miniAfterDraw bear me .exile) mv2Bear me .exile

private def exZeroId := (gPl0.objects.filter (fun o => o.name == bear.name && o.zone == .exile))[0]!.id

private def exTwoId := (gPl0.objects.filter (fun o => o.name == "Phase19 2MV Bear" && o.zone == .exile))[0]!.id

private def gPl1 : Game :=
  (gPl0.createEffect
    (.playPermission exZeroId { player := me, whileExiled := true, payLifeEqualManaValue := true })
    (cause := some testCause)).createEffect
    (.playPermission exTwoId { player := me, whileExiled := true, payLifeEqualManaValue := true })
    (cause := some testCause)

private def gCastZero : Game := mustApply gPl1 me (.cast exZeroId)

private def gCastTwoProp : Game := mustApply gPl1 me (.cast exTwoId)

private def gCastTwoPaid : Game := mustApply gCastTwoProp me .pay

-- 4b. CR 119.4b / 119.8: `canPayLife` & `payLifeCost` forbid `n > 0` under `lifeCantChange` / `lifeLocked` while allowing `0`!
private def gLc : Game := miniAfterDraw.createEffect (.lifeCantChange me) (cause := some testCause)

-- 4c. `offerMayPayPick` with `sourceId := none` never leaks `noSourceSentinelId` into `forObject`;
--     `activateManaAbility` on a `tapPayLifeAddOneOf` land stamps `forObject := some landId`!
private def painLand19 : CardDef := {
  name := "Phase19 Pain Land"
  manaCost := ManaCost.empty
  types := #[.land]
  activatedAbilities := #[ActivatedAbility.manaAbility
    (.oneOf (.explicit #[.colored .red, .colored .green]) (.const 1))
    (CostSpec.ofItems #[.tapSelf, .payLife (.const 1)])]
}

private def gMp0 : Game := addPermanent miniAfterDraw painLand19 me me

private def landId := (gMp0.battlefield.filter (·.name == "Phase19 Pain Land"))[0]!.id

private def gLandPaid : Game := mustApply gMp0 me (.activateManaAbility landId 0 #[.colored .red] #[])

private def discId := (miniAfterDraw.player me).hand.back!

private def gSourceless0 : Game :=
  miniAfterDrawFrame.beginResolutionChoice me (.chooseObjects {
    candidates := (miniAfterDraw.player me).hand
    prompt := "may discard a card, or decline"
    policy := .costPick .discardACard none true
    action := .payPickThen .discardACard .noop none
    acceptDiscardAlias := true
  }) "Discard a card?"

private def gSourcelessPaid : Game := mustApply gSourceless0 me (.choosePermanents #[discId])

#guard
  let twoStackId := gCastTwoProp.stack.back!.objectId
  let preAcceptIdx := gCastTwoProp.events.size
  let paidForSpell := (gCastTwoPaid.events.extract preAcceptIdx gCastTwoPaid.events.size).any fun e =>
    match e.change, e.cause? with
    | .rules (.life (.lost p 2 false)), some (.costPayment .life payer (some oid)) =>
      p == me && payer == me && oid == twoStackId
    | _, _ => false
  let payLifeMvOk : Bool :=
    gCastZero.pending == .none &&
    (gCastZero.player me).life == 20 &&
    gCastZero.stack.size == 1 &&
    gCastTwoProp.pending == .activateManaAbilities me &&
    (gCastTwoPaid.player me).life == 18 &&
    paidForSpell
  let lifeLockCostOk : Bool :=
    gLc.canPayLife me 0 &&
    !gLc.canPayLife me 1 &&
    (gLc.payLifeCost me 0).isOk &&
    !(gLc.payLifeCost me 1).isOk
  let preLandIdx := gMp0.events.size
  let landForObjOk := (gLandPaid.events.extract preLandIdx gLandPaid.events.size).any fun e =>
    match e.change, e.cause? with
    | .rules (.life (.lost _ 1 false)), some (.costPayment .life _ (some oid)) => oid == landId
    | _, _ => false
  let preSlIdx := gSourceless0.events.size
  let sourcelessForObjOk := (gSourcelessPaid.events.extract preSlIdx gSourcelessPaid.events.size).any fun e =>
    match e.change, e.cause? with
    | .rules (.zone (.moved _ _ (.hand _) (.graveyard _) ..)), some (.costPayment .discard _ forObj) => forObj == none
    | _, _ => false
  mustHold "4a.payLifeMvOk" payLifeMvOk &&
  mustHold "4b.lifeLockCostOk" lifeLockCostOk &&
  mustHold "4c.forObjOk" landForObjOk &&
  mustHold "4c.forObjOk" sourcelessForObjOk

#guard
  -- 4d. `CastEvent.spellCast` records actual `.library` `fromZone` when casting from top of library!
  let topCasterDef : CardDef := { bear with name := "Phase19 Top Caster", staticAbilities := #[.mayCastCreaturesFromTop] }
  let gLib0 : Game := insertObject (addPermanent miniAfterDraw topCasterDef me me) bear me (.library me)
  let topBearId := (gLib0.player me).library.back!
  let preLibCastIdx := gLib0.events.size
  let gLibCast : Game := mustApply gLib0 me (.cast topBearId)
  let libFromZoneOk := (gLibCast.events.extract preLibCastIdx gLibCast.events.size).any fun e =>
    match e.change with
    | .rules (.cast (.spellCast _ p z)) => p == me && z == .library me
    | _ => false
  mustHold "4d.libFromZoneOk" libFromZoneOk &&
  mustHold "4.replay" ([gCastZero, gCastTwoProp, gCastTwoPaid, gLc, gLandPaid, gSourcelessPaid, gLibCast].all (fun g =>
    Game.replayEvents g.events == g && allRulesEventsClassified g))

end Part3G32

-- 5. CR 603.3b–d per-trigger target prompting, departed-token `.stackTriggerUnusedMode`, 0-mode `announced`,
--    `stepHydeChoose` Mode 1 on non-`+1/+1` counters, departed-opponent noncombat damage, & `.gainLifePlusOnes` protection.
namespace Part3G33

-- 5a. Ordered `putTriggerBatch` where trigger 1 requires a target and trigger 2 is untargeted:
--     trigger 1 is placed on `g.stack` and prompts `chooseTargets me` BEFORE trigger 2 enters `g.stack`,
--     and answering the target places trigger 2 without re-prompting `chooseTriggerToStack`!
private def tgtPingTrig : TriggeredAbility :=
  TriggeredAbility.mkTrigger .thisEnters {
    targets := .opponent
    body := Instruction.dealDamageFixed (.targetSlot 0) 1
  }

private def drawTrig : TriggeredAbility := .onEnterDraw 1

private def dualEnterDef : CardDef := {
  bear with
  name := "Phase19 Dual Enter"
  triggeredAbilities := #[tgtPingTrig, drawTrig]
}

private def gTb0 : Game := insertObject miniAfterDraw dualEnterDef me (.hand me)

private def deHandId := (gTb0.player me).hand.back!

private def gTbCast : Game := mustApply gTb0 me (.cast deHandId)

private def gTbOrderPrompt : Game := mustApply (mustApply gTbCast me .pass) opp19 .pass

private def gTbAfterOrder : Game := mustApply gTbOrderPrompt me (.stackTriggers #[0, 1])

private def gTbAfterTarget : Game := mustApply gTbAfterOrder me (.target (Target.player opp19))

-- 5b. Departed-token `.stackTriggerUnusedMode` records `TriggerQueueEvent.modeChosen` even after `ceaseToExist`,
--     and 0-mode `.chooseUpToXModes` (`chosenX := 0`) + `.upToTriggerModes` `.decline` emit `CastEvent.announced #[]`!
private def unusedAb : TriggeredAbility := TriggeredAbility.mkTrigger (.gainLife .you) Effect.triggerGollumMode

private def _h11 := miniAfterDraw.createOneToken me { bear with name := "Phase19 Mode Token", triggeredAbilities := #[unusedAb] }
  (cause := some testCause)
private def gTokU0 := _h11.1
private def tokU := _h11.2

private def gTokU1 : Game := gTokU0.ceaseToExist tokU.id (cause := some testCause)

private def gTokU2 : Game := gTokU1.putTriggeredAbilityOnStack me tokU unusedAb "triggers" (eventCause := some testCause)

private def gTokUModeChosen : Game := mustApply gTokU2 me (.chooseMode 0)

private def upToAb : TriggeredAbility := TriggeredAbility.mkTrigger .thisEnters Effect.enterChooseUpToXModes

private def xZeroSrc : GameObject := { (miniAfterDraw.object! (miniAfterDraw.player me).library[0]!) with chosenX := some 0 }

private def gX0 : Game := miniAfterDraw.putTriggeredAbilityOnStack me xZeroSrc upToAb "enters" (eventCause := some testCause)

private def xOneSrc : GameObject := { xZeroSrc with chosenX := some 1 }

private def gX1 : Game := miniAfterDraw.putTriggeredAbilityOnStack me xOneSrc upToAb "enters" (eventCause := some testCause)

private def gX1Declined : Game := mustApply gX1 me .decline

-- 5c. `stepHydeChoose` Mode 1 removes a non-`+1/+1` counter (`.shield`) from a creature and draws 1 card!
private def gHy0 : Game := addPermanent miniAfterDraw bear me me

private def hyBear := (gHy0.battlefield.filter (·.name == bear.name))[0]!.id

private def gHy1 : Game := gHy0.recordPutCounters hyBear .shield 1 (some me) (cause := some testCause)

private def gHyPrompt : Game :=
  gHy1.applyTriggeredAbility me (.onStep Effect.stepHydeChoose) (some hyBear) #[Target.permanent hyBear]

private def gHyDone : Game := mustApply gHyPrompt me (.chooseMode 1)

-- 5d. CR 800.4i departed-opponent `condOpponentDealtNoncombatDamageLastTurn` & `.gainLifePlusOnes` `sourceId` protection!
private def g3Nc0 : Game := mkThreePlayer19 44

private def g3Nc1 : Game := g3Nc0.dealDamageToPlayer ⟨1⟩ 2 (cause := some testCause)

private def g3Nc2 : Game := (g3Nc1.concede ⟨1⟩).startNextTurnAndBegin

#guard
  let perTriggerBatchOk : Bool :=
    gTbOrderPrompt.pending == .chooseTriggerToStack me &&
    gTbAfterOrder.pending == .chooseTargets me &&
    gTbAfterOrder.stack.size == 1 &&
    gTbAfterOrder.waitingTriggers.size == 1 &&
    gTbAfterOrder.waitingTriggers[0]!.ordered &&
    gTbAfterTarget.pending == .none &&
    gTbAfterTarget.stack.size == 2 &&
    gTbAfterTarget.waitingTriggers.isEmpty
  let preUnusedIdx := gTokU2.events.size
  let unusedModeRecorded := (gTokUModeChosen.events.extract preUnusedIdx gTokUModeChosen.events.size).any fun e =>
    match e.change with
    | .rules (.triggerQueue (.modeChosen sid 0 true)) => sid == tokU.id
    | _ => false
  let preX0Idx := miniAfterDraw.events.size
  let x0Announced := (gX0.events.extract preX0Idx gX0.events.size).any fun e =>
    match e.change with
    | .rules (.cast (.announced _ #[] _ _)) => true
    | _ => false
  let preDeclineIdx := gX1.events.size
  let x1DeclineAnnounced := (gX1Declined.events.extract preDeclineIdx gX1Declined.events.size).any fun e =>
    match e.change with
    | .rules (.cast (.announced _ #[] _ _)) => true
    | _ => false
  let handBeforeHy := (gHy1.player me).hand.size
  let hydeShieldOk : Bool :=
    (gHyDone.object! hyBear).status.shield == 0 &&
    (gHyDone.player me).hand.size == handBeforeHy + 1
  let depOppHeld := g3Nc2.evalTriggerCond ⟨0⟩ none none TriggeredAbility.condOpponentDealtNoncombatDamageLastTurn
  mustHold "5a.perTriggerBatchOk" perTriggerBatchOk &&
  mustHold "5b.modesAndAnnouncedOk" unusedModeRecorded &&
  mustHold "5b.modesAndAnnouncedOk" x0Announced &&
  mustHold "5b.modesAndAnnouncedOk" x1DeclineAnnounced &&
  mustHold "5c.hydeShieldOk" hydeShieldOk &&
  mustHold "5d.depOppAndProtOk" depOppHeld

#guard
  let proWhiteBear : CardDef := { bear with name := "Phase19 ProWhite Bear", keywords := #[.protection (.color (.literal .white))] }
  let whiteWatcher : CardDef := {
    bear with
    name := "Phase19 White Watcher"
    manaCost := ManaCost.ofColor .white
    triggeredAbilities := #[TriggeredAbility.mkTrigger (.gainLife .you) Effect.resourceGainLifePlusOnes]
  }
  let gPwProt0 : Game := addPermanent (addPermanent miniAfterDraw proWhiteBear me me) whiteWatcher me me
  let pwBearId := (gPwProt0.battlefield.filter (·.name == "Phase19 ProWhite Bear"))[0]!.id
  let wSrc := gPwProt0.battlefield.filter (·.name == "Phase19 White Watcher") |>.getD 0 default
  let protTargetingOk : Bool :=
    !(gPwProt0.legalTriggerTargets me wSrc.printed.triggeredAbilities[0]! (some wSrc.id)).contains (Target.permanent pwBearId)
  mustHold "5d.depOppAndProtOk" protTargetingOk &&
  mustHold "5.replay" ([gTbOrderPrompt, gTbAfterOrder, gTbAfterTarget, gTokUModeChosen, gX0, gX1Declined, gHyDone, g3Nc2].all (fun g =>
    Game.replayEvents g.events == g && allRulesEventsClassified g))

end Part3G33

-- 6. CR 707.10c / 800.4d copy-retarget guards & CR 608.2b multi-target / shared-constraint legality.
#guard
  -- 6a. `execStack` `.copyStackObject`: untargeted spell skips `.retargetStackObjects`; `lost` controller skips `.retargetStackObjects`;
  --     and a copy whose original target became hexproof may `.decline` to keep its illegal target (CR 707.10c)!
  let copyCastEff : Effect := { body := .stack (.copyStackObject .triggerSubject (.const 1) true) }
  let untargetedSorcery : CardDef := {
    name := "Phase19 Untargeted Draw"
    manaCost := ManaCost.empty
    types := #[.sorcery]
    spellAbility := some { effect := { body := Instruction.drawFixed 1 } }
  }
  let gCp0 : Game := addPermanent (insertObject miniAfterDraw untargetedSorcery me (.hand me)) bear me me
  let cpSrc := (gCp0.battlefield.filter (·.name == bear.name))[0]!
  let uId := (gCp0.player me).hand.back!
  let (gCp1, uStackId) := gCp0.move uId .stack (some me) (verb := some .cast) (actor := some me) (cause := some testCause)
  let gCp1 : Game := gCp1.putStackEntry me uStackId
  let gCp1 : Game := gCp1.putTriggeredAbilityOnStack me cpSrc (.onEnterDraw 1) "cast"
    (cause := some (gCp1.object! uStackId)) (eventCause := some testCause)
  let gCp1 : Game := gCp1.changes #[.pushContinuationFrame {}, .resolvingAbility (some gCp1.stack.back!.objectId)]
  let gCpUntargeted : Game := gCp1.applyUnifiedAbility me copyCastEff #[]
  -- Targeted spell copied while original target gained hexproof: `.decline` keeps unchanged target!
  let gCpT0 : Game := addPermanent (addPermanent (insertObject miniAfterDraw lightningBolt me (.hand me)) bear opp19 opp19) hero me me
  let cpTSrc := (gCpT0.battlefield.filter (·.name == hero.name))[0]!
  let bHand := (gCpT0.player me).hand.back!
  let oppBear := (gCpT0.battlefield.filter (·.name == bear.name))[0]!.id
  let (gCpT1, bStackId) := gCpT0.move bHand .stack (some me) (verb := some .cast) (actor := some me) (cause := some testCause)
  let gCpT1 : Game :=
    gCpT1.change (.pushStack { objectId := bStackId, controller := me, targets := #[Target.permanent oppBear], targetsAnnounced := true })
  let gCpT1 : Game := gCpT1.createEffect (.keywordsUntilEot oppBear #[Keyword.hexproof]) (cause := some testCause)
  let gCpT2 : Game := gCpT1.putTriggeredAbilityOnStack me cpTSrc (.onEnterDraw 1) "cast"
    (cause := some (gCpT1.object! bStackId)) (eventCause := some testCause)
  let gCpT2 : Game := gCpT2.changes #[.pushContinuationFrame {}, .resolvingAbility (some gCpT2.stack.back!.objectId)]
  let gCpTPrompt : Game := gCpT2.applyUnifiedAbility me copyCastEff #[]
  let gCpTDeclined : Game := mustApply gCpTPrompt me .decline
  -- `lost` controller skips `.retargetStackObjects` (CR 800.4d):
  let gCpLost : Game :=
    (gCpT2.record (GameEvent.playerLost gCpT2.turnNumber me .conceded (cause := some testCause))).applyUnifiedAbility me copyCastEff #[]
  let copyGuardsOk : Bool :=
    gCpUntargeted.pending == Pending.none &&
    gCpUntargeted.stack.size == 3 &&
    (match gCpTPrompt.pending with | .resolutionChoice p (.retargetStackObjects ..) => p == me | _ => false) &&
    gCpTDeclined.pending == Pending.none &&
    gCpLost.pending == Pending.none

  -- 6b. CR 608.2b shared-constraint legality (`targetsAllIllegalForSpec` on `.twoNonlandsSharingType` &
  --     `.upToTwoCreaturesTotalMvAtMost 3`) + `putPalantirInfluence` player legality!
  let enchDef19 : CardDef := { name := "Phase19 Enchantment", manaCost := ManaCost.empty, types := #[.enchantment] }
  let gSh0 : Game := addPermanent (addPermanent (addPermanent miniAfterDraw bear me me) hero me me) enchDef19 me me
  let shBear := (gSh0.battlefield.filter (·.name == bear.name))[0]!.id
  let shHero := (gSh0.battlefield.filter (·.name == hero.name))[0]!.id
  let shEnch := (gSh0.battlefield.filter (·.name == "Phase19 Enchantment"))[0]!.id
  let (gShOneLeft, _) := gSh0.move shHero (.graveyard me) none (cause := some testCause)
  let twoMvA : CardDef := creature "Phase19 2MV A" (ManaCost.ofGeneric 2) #[.bear] 2 2
  let twoMvB : CardDef := creature "Phase19 2MV B" (ManaCost.ofGeneric 2) #[.bear] 2 2
  let gMv0 : Game := addPermanent (addPermanent miniAfterDraw twoMvA opp19 opp19) twoMvB opp19 opp19
  let mvAId := (gMv0.battlefield.filter (·.name == "Phase19 2MV A"))[0]!.id
  let mvBId := (gMv0.battlefield.filter (·.name == "Phase19 2MV B"))[0]!.id
  let gPal0 : Game := (addPermanent miniAfterDraw { enchDef19 with name := "Phase19 Palantir" } me me).createEffect
    (.protectionFromEverything opp19) (cause := some testCause)
  let palId := (gPal0.battlefield.filter (·.name == "Phase19 Palantir"))[0]!.id
  let (gPalRefused, palRes) := gPal0.putPalantirInfluence palId (some opp19)
  let sharedLegalityOk : Bool :=
    !gSh0.targetsAllIllegalForSpec me .twoNonlandsSharingType #[Target.permanent shBear, Target.permanent shHero] &&
    gSh0.targetsAllIllegalForSpec me .twoNonlandsSharingType #[Target.permanent shBear, Target.permanent shEnch] &&
    !gShOneLeft.targetsAllIllegalForSpec me .twoNonlandsSharingType #[Target.permanent shBear, Target.permanent shHero] &&
    gMv0.targetsAllIllegalForSpec me (.upToTwoCreaturesTotalMvAtMost 3) #[Target.permanent mvAId, Target.permanent mvBId] &&
    !gMv0.targetsAllIllegalForSpec me (.upToTwoCreaturesTotalMvAtMost 4) #[Target.permanent mvAId, Target.permanent mvBId] &&
    palRes.isNone

  mustHold "6a.copyGuardsOk" copyGuardsOk &&
  mustHold "6b.sharedLegalityOk" sharedLegalityOk &&
  mustHold "6.replay" ([gCpUntargeted, gCpTPrompt, gCpTDeclined, gCpLost, gShOneLeft, gPalRefused].all (fun g =>
    Game.replayEvents g.events == g && allRulesEventsClassified g))

-- 7. CR 704.5e off-stack copy zone moves, CR 303.4f–g non-cast Aura `putOntoBattlefield`, & batched `Pumps`.
#guard
  -- 7a. CR 704.5e / 707.10f / 707.12:
  --     (i) permanent spell copy resolving onto `.battlefield` becomes a token (`isToken == true`) and survives `checkSBA`;
  --     (ii) countered spell copy moved again (`.graveyard` -> `.hand`) before `checkSBA` keeps `isCopy == true` and ceases to exist in `checkSBA`!
  let gSc0 : Game := insertObject miniAfterDraw bear me (.hand me)
  let bCardId := (gSc0.player me).hand.back!
  let gScCast : Game := mustApply gSc0 me (.cast bCardId)
  let origSpellObj := gScCast.object! gScCast.stack.back!.objectId
  let (gScCopied, _) := gScCast.copyStackSpellWithId origSpellObj me
  let gScPermResolved : Game := (gScCopied.resolveTop).checkSBA
  -- Countered copy moved `.stack` -> `.graveyard` -> `.hand` before SBAs:
  let (gScCopied2, gyCopyOpt) := gScCast.copyStackSpellWithId origSpellObj me
  let gyCopyId := gyCopyOpt.getD ⟨0⟩
  let (gCopyGy, gyArrId) := gScCopied2.move gyCopyId (.graveyard me) none (cause := some testCause)
  let (gCopyHand, handArrId) := gCopyGy.move gyArrId (.hand me) none (cause := some testCause)
  let gCopySba : Game := gCopyHand.checkSBA
  let offStackCopyOk : Bool :=
    gyCopyOpt.isSome &&
    (gScPermResolved.permanentsOf me).any (fun o => o.name == bear.name && o.printed.isToken) &&
    (gCopyGy.object! gyArrId).isCopy &&
    (gCopyHand.object! handArrId).isCopy &&
    (gCopySba.findObject? handArrId).isNone &&
    !(gCopySba.player me).hand.contains handArrId

  -- 7b. CR 303.4f–g single-card non-cast Aura `putOntoBattlefield`:
  --     0 hosts -> stays in graveyard; 1 hexproof opponent host -> attaches without targeting; 2 hosts -> prompts `.asEntersAttachAura`!
  let testAura19 : CardDef := aura "Phase19 Aura" (ManaCost.ofColor .green) "Enchant creature"
  let hexBear19 : CardDef := { bear with name := "Phase19 Hex Host", keywords := #[Keyword.hexproof] }
  let gAuZero0 : Game := insertObject miniAfterDraw testAura19 me (.graveyard me)
  let auZeroId := (gAuZero0.player me).graveyard.back!
  let (gAuZeroDone, _) := gAuZero0.putOntoBattlefield auZeroId me (cause := some testCause)
  let gAuOne0 : Game := addPermanent (insertObject miniAfterDraw testAura19 me (.graveyard me)) hexBear19 opp19 opp19
  let auOneId := (gAuOne0.player me).graveyard.back!
  let hexHostId := (gAuOne0.battlefield.filter (·.name == "Phase19 Hex Host"))[0]!.id
  let (gAuOneDone, auEnteredId) := gAuOne0.putOntoBattlefield auOneId me (cause := some testCause)
  let gAuTwo0 : Game := addPermanent (insertObject gAuOne0 testAura19 me (.graveyard me)) bear me me
  let myHostId := (gAuTwo0.battlefield.filter (·.name == bear.name))[0]!.id
  let auTwoCardId := (gAuTwo0.player me).graveyard.back!
  let (gAuTwoPrompt, _) := gAuTwo0.putOntoBattlefield auTwoCardId me (cause := some testCause)
  let gAuTwoDone : Game :=
    match gAuTwoPrompt.pending with
    | .chooseReplacement _ cs =>
      let pick := cs.find? (fun r => r.kind == .asEntersAttachAura myHostId) |>.getD cs[0]!
      mustApply gAuTwoPrompt me (.chooseReplacement pick)
    | _ => gAuTwoPrompt
  let singleAuraPutOk : Bool :=
    (gAuZeroDone.object! auZeroId).zone == .graveyard me &&
    (gAuOneDone.object! auEnteredId).isOnBattlefield &&
    (gAuOneDone.object! auEnteredId).attachedTo == some hexHostId &&
    (match gAuTwoPrompt.pending with | .chooseReplacement p cs => p == me && cs.size == 2 | _ => false) &&
    gAuTwoDone.pending == .none &&
    gAuTwoDone.battlefield.any (fun o => o.name == "Phase19 Aura" && o.attachedTo == some myHostId)

  -- 7c. Batched `Pumps.pumpPermanent` (`trample := true`) & `Pumps.grantUntilEotKeywords` share one `BatchId`!
  let gPm0 : Game := addPermanent miniAfterDraw bear me me
  let pmBear := (gPm0.battlefield.filter (·.name == bear.name))[0]!.id
  let prePmIdx := gPm0.events.size
  let gPm1 : Game := gPm0.pumpPermanent (gPm0.object! pmBear) 2 2 (trample := true)
  let pmBatches := (gPm1.events.extract prePmIdx gPm1.events.size).filterMap fun e =>
    match e.change with
    | .rules (.continuousEffect (.created ..)) => some e.batch
    | _ => none
  let preKwIdx := gPm1.events.size
  let gPm2 : Game := gPm1.grantUntilEotKeywords (gPm1.object! pmBear) [Keyword.flying, Keyword.vigilance]
  let kwBatches := (gPm2.events.extract preKwIdx gPm2.events.size).filterMap fun e =>
    match e.change with
    | .rules (.continuousEffect (.created ..)) => some e.batch
    | _ => none
  let batchedPumpsOk : Bool :=
    pmBatches.size == 2 && pmBatches[0]!.isSome && pmBatches[0]! == pmBatches[1]! &&
    kwBatches.size == 2 && kwBatches[0]!.isSome && kwBatches[0]! == kwBatches[1]!

  mustHold "7a.offStackCopyOk" offStackCopyOk &&
  mustHold "7b.singleAuraPutOk" singleAuraPutOk &&
  mustHold "7c.batchedPumpsOk" batchedPumpsOk &&
  mustHold "7.replay" ([gScPermResolved, gCopyGy, gCopyHand, gCopySba, gAuZeroDone, gAuOneDone, gAuTwoPrompt, gAuTwoDone, gPm1, gPm2].all (fun g =>
    Game.replayEvents g.events == g && allRulesEventsClassified g))

-- 8. CR 701.15b goad & `leftoverFlyingRestriction`, CR 508.8 combat step-skip fidelity,
--    CR 810 Two-Headed Giant Hexproof/Ward, CR 724.1 `playerControl` window/expiry, & `hasActiveEffect` `durationActive`.
namespace Part3G36

-- 8a. CR 701.15b goad non-goader player attacks & `leftoverFlyingRestriction`:
--     in a 3-player game (`⟨0⟩` active, `⟨1⟩` goader with planeswalker `pw1`, `⟨2⟩` other opponent),
--     a creature goaded by `⟨1⟩` MUST attack `⟨2⟩` (attacking `pw1` or `⟨1⟩` is illegal while attacking `⟨2⟩` is legal)!
private def pwGoadDef : CardDef := {
  name := "Phase19 Goader PW"
  manaCost := ManaCost.empty
  supertypes := #[.legendary]
  types := #[.planeswalker]
  subtypes := #[.jace]
  loyalty := some 3
}

private def gGd0__s1 : Game := addPermanent (addPermanent (mkThreePlayer19 45) { bear with keywords := #[Keyword.haste] } ⟨0⟩ ⟨0⟩) pwGoadDef ⟨1⟩ ⟨1⟩

private def gdAtk := (gGd0__s1.battlefield.filter (·.name == bear.name))[0]!.id

private def gdPw := (gGd0__s1.battlefield.filter (·.name == "Phase19 Goader PW"))[0]!.id

private def gGd0 : Game :=
  (gGd0__s1.recordPutCounters gdPw .loyalty 3 (some ⟨1⟩) (cause := some testCause)).record
    (GameEvent.designation gGd0__s1.turnNumber (gGd0__s1.snapshot (gGd0__s1.object! gdAtk)) (.goaded ⟨1⟩ true) true (cause := testCause))

private def gGd1__s5 : Game := gGd0.beginStep .beginningOfCombat

private def gGd1 : Game := mustApply (mustApply (mustApply gGd1__s5 ⟨0⟩ .pass) ⟨1⟩ .pass) ⟨2⟩ .pass

private def gGdAttackP2 : Game := mustApply gGd1 ⟨0⟩ (.declareAttackers #[gdAtk] (some ⟨2⟩) #[] #[none])

-- `leftoverFlyingRestriction`: flying `.attacksEachCombatIfAble` creature is NOT forced to attack `opp` who has `.flyingCantAttackYouOrBlockYours`,
-- unless `opp` controls a planeswalker (or when `opp` controls no planeswalker, `declareAttackers #[]` succeeds)!
private def moatLikeDef : CardDef := {
  name := "Phase19 AntiFlyer"
  manaCost := ManaCost.empty
  types := #[.enchantment]
  staticAbilities := #[.flyingCantAttackYouOrBlockYours]
}

private def mustFlyerDef : CardDef := {
  bear with
  name := "Phase19 Must Flyer"
  keywords := #[Keyword.flying, Keyword.haste]
  staticAbilities := #[.attacksEachCombatIfAble]
}

private def gFl0 : Game := addPermanent (addPermanent miniAfterDraw mustFlyerDef me me) moatLikeDef opp19 opp19

private def gFl1 : Game := mustApply (mustApply (gFl0.beginStep .beginningOfCombat) me .pass) opp19 .pass

private def gFlNoAtk : Game := mustApply gFl1 me (.declareAttackers #[] none #[] #[])

-- 8b. CR 508.8 / 509.1 / 510.1 combat step-skip fidelity:
--     0 attackers declared skips to `.endOfCombat`, whereas 1 attacker declared then exiled during `.declareAttackers`
--     priority still enters `.declareBlockers` and `.combatDamage` (with NO empty `CombatEvent.damageAssigned`)!
private def gSkZero : Game := mustApply (mustApply gFlNoAtk me .pass) opp19 .pass

private def gSk0 : Game := addPermanent miniAfterDraw { bear with keywords := #[Keyword.haste] } me me

private def skAtk := (gSk0.battlefield.filter (·.name == bear.name))[0]!.id

private def gSk1 : Game := mustApply (mustApply (gSk0.beginStep .beginningOfCombat) me .pass) opp19 .pass

private def gSk2 : Game := mustApply gSk1 me (.declareAttackers #[skAtk] none #[] #[])

private def _h21 := gSk2.move skAtk .exile none (cause := some testCause)
private def gSk3 := _h21.1

private def gSkBlk : Game := mustApply (mustApply gSk3 me .pass) opp19 .pass

private def gSkDmg : Game := mustApply (mustApply gSkBlk me .pass) opp19 .pass

-- 8c. CR 810 Two-Headed Giant Hexproof / Ward teammate vs opponent checks!
private def wardBear19 : CardDef := { bear with name := "Phase19 Ward Bear", keywords := #[.ward (CostSpec.ofGeneric 2)] }

private def hexBear2hg : CardDef := { bear with name := "Phase19 2HG Hex", keywords := #[Keyword.hexproof] }

private def freePing19 : CardDef := { lightningBolt with name := "Phase19 Free Ping", manaCost := ManaCost.empty }

private def g2h0 : Game := addPermanent (addPermanent mkTwoHeadedGiant19 wardBear19 ⟨1⟩ ⟨1⟩) hexBear2hg ⟨2⟩ ⟨2⟩

private def wbId := (g2h0.battlefield.filter (·.name == "Phase19 Ward Bear"))[0]!.id

private def g2hBoltMate0 : Game := insertObject g2h0 freePing19 ⟨0⟩ (.hand ⟨0⟩)

private def bMateCard := (g2hBoltMate0.player ⟨0⟩).hand.back!

private def g2hMateCast : Game := mustApply (mustApply g2hBoltMate0 ⟨0⟩ (.cast bMateCard)) ⟨0⟩ (.target (Target.permanent wbId))

private def g2hBoltOpp0 : Game := (insertObject g2h0 freePing19 ⟨2⟩ (.hand ⟨2⟩)).change (.priority ⟨2⟩)

private def bOppCard := (g2hBoltOpp0.player ⟨2⟩).hand.back!

private def g2hOppCast : Game := mustApply (mustApply g2hBoltOpp0 ⟨2⟩ (.cast bOppCard)) ⟨2⟩ (.target (Target.permanent wbId))

#guard
  let attackPwRejected := !(gGd1.apply ⟨0⟩ (.declareAttackers #[gdAtk] (some ⟨1⟩) #[] #[some gdPw])).isOk
  let attackGoaderRejected := !(gGd1.apply ⟨0⟩ (.declareAttackers #[gdAtk] (some ⟨1⟩) #[] #[none])).isOk
  let goadAndFlyerOk : Bool :=
    attackPwRejected && attackGoaderRejected &&
    (gGdAttackP2.object! gdAtk).status.attackingTarget == some (.player ⟨2⟩) &&
    gFlNoAtk.pending == .none
  let preDmgStepIdx := gSkBlk.events.size
  let hadEmptyDmgAssigned := (gSkDmg.events.extract preDmgStepIdx gSkDmg.events.size).any fun e =>
    match e.change with
    | .rules (.combat (.damageAssigned ..)) => true
    | _ => false
  let combatSkipFidelityOk : Bool :=
    gSkZero.step == .endOfCombat &&
    gSkBlk.step == .declareBlockers &&
    gSkBlk.pending == .none &&
    gSkDmg.step == .combatDamage &&
    gSkDmg.pending == .none &&
    !hadEmptyDmgAssigned
  let hbId := (g2h0.battlefield.filter (·.name == "Phase19 2HG Hex"))[0]!.id
  let twoHeadedHexWardOk : Bool :=
    !g2h0.canBeTargetedBy ⟨0⟩ (g2h0.object! hbId) &&
    !g2h0.canBeTargetedBy ⟨1⟩ (g2h0.object! hbId) &&
    g2h0.canBeTargetedBy ⟨3⟩ (g2h0.object! hbId) &&
    g2hMateCast.pending == .none &&
    g2hMateCast.stack.size == 1 &&
    g2hOppCast.pending == .none &&
    g2hOppCast.stack.size == 2
  mustHold "8a.goadAndFlyerOk" goadAndFlyerOk &&
  mustHold "8b.combatSkipFidelityOk" combatSkipFidelityOk &&
  mustHold "8c.twoHeadedHexWardOk" twoHeadedHexWardOk

#guard
  -- 8d. CR 724.1 `playerControl` (`onNextTurn == true` vs `false`) & `Core.hasActiveEffect` `durationActive`!
  let gPcNext0 : Game := miniAfterDraw.createEffect (.playerControl me opp19 true) (cause := some testCause)
  let gPcNextOpp : Game := gPcNext0.startNextTurnAndBegin
  let gPcNextAfter : Game := gPcNextOpp.startNextTurnAndBegin
  let gPcNow0 : Game := miniAfterDraw.createEffect (.playerControl me opp19 false) (cause := some testCause)
  let gPcNowEot : Game := gPcNow0.clearEOT
  let gHa0 : Game := addPermanent miniAfterDraw bear me me
  let haSrc := (gHa0.battlefield.filter (·.name == bear.name))[0]!.id
  let addLandSpec : ContinuousEffectSpec := .playerRule me (.additionalLands 1) (.whileSourceOnBattlefield haSrc)
  let gHa1 : Game := gHa0.createEffect addLandSpec (cause := some testCause)
  let gHaPhased : Game := gHa1.record (GameEvent.phasedOut gHa1.turnNumber (gHa1.snapshot (gHa1.object! haSrc)) false (cause := testCause))
  let gHaPhasedIn : Game := gHaPhased.record (GameEvent.phasedIn gHaPhased.turnNumber (gHaPhased.snapshot (gHaPhased.object! haSrc)) (cause := testCause))
  let ctrlAndDurationActiveOk : Bool :=
    !gPcNext0.controlsPlayer me opp19 &&
    !gPcNext0.controlOnNextTakenTurn.isEmpty &&
    gPcNextOpp.controlsPlayer me opp19 &&
    !gPcNextAfter.controlsPlayer me opp19 &&
    gPcNextAfter.controlOnNextTakenTurn.isEmpty &&
    gPcNow0.controlsPlayer me opp19 &&
    !gPcNowEot.controlsPlayer me opp19 &&
    gHa1.hasActiveEffect addLandSpec &&
    !gHaPhased.hasActiveEffect addLandSpec &&
    gHaPhasedIn.hasActiveEffect addLandSpec
  mustHold "8d.ctrlAndDurationActiveOk" ctrlAndDurationActiveOk &&
  mustHold "8.replay" ([gGdAttackP2, gFlNoAtk, gSkZero, gSkBlk, gSkDmg, g2hMateCast, g2hOppCast, gPcNext0, gPcNextOpp, gPcNextAfter, gPcNow0, gPcNowEot, gHa1, gHaPhased, gHaPhasedIn].all (fun g =>
    Game.replayEvents g.events == g && allRulesEventsClassified g))

end Part3G36

end Phase19EventAlignment

section Phase20EventAlignment

def opp20 : PlayerId := ⟨1⟩

private def mkThreePlayer20 (_seed : UInt64 := 0) : Game := miniThreePlayer

private def mkTwoHeadedGiant20 (_seed : UInt64 := 0) : Game := miniTwoHeadedGiant

-- 1. Unified CR 303.4f–g,i `.asEntersAttachAura` across multi-card (`returnLinkedExile`),
--    token (`createToken`), CR 616.1c–d (`entersAsCopy` / `entersBackFaceUp`) Aura entries,
--    and Adventure spell copies (`obj.isCopy` ceasing to exist on `.stack` without `.playPermission`, CR 704.5e / 707.10 / 716.3d).
namespace Part3G37

private def testAura20 : CardDef := aura "Phase20 Aura" (ManaCost.ofColor .green) "Enchant creature"

private def auraTokenDef20 : CardDef := { testAura20 with name := "Phase20 Aura Token", isToken := true }

-- 1a. Multi-card `returnLinkedExile`: returning an Aura + a creature simultaneously when 2 hosts exist prompts `.asEntersAttachAura`!
private def gRet0 : Game :=
  addPermanent (addPermanent (addPermanent miniAfterDraw bear me me) hero opp20 opp20)
    { bear with name := "Phase20 Jailer" } me me

private def hostA := (gRet0.battlefield.filter (·.name == bear.name))[0]!.id

private def hostB := (gRet0.battlefield.filter (·.name == hero.name))[0]!.id

private def jailerId := (gRet0.battlefield.filter (·.name == "Phase20 Jailer"))[0]!.id

private def gRet1 : Game := insertObject (insertObject gRet0 testAura20 me .exile) { bear with name := "Phase20 Returned Bear" } me .exile

private def exAuraId := (gRet1.objects.filter (fun o => o.name == "Phase20 Aura" && o.zone == .exile))[0]!.id

private def exBearId := (gRet1.objects.filter (fun o => o.name == "Phase20 Returned Bear" && o.zone == .exile))[0]!.id

private def gRet2 : Game := gRet1.changeObject jailerId (.linkedExile #[exAuraId, exBearId])

private def gRetPrompt : Game := gRet2.returnLinkedExileMoves (gRet2.object! jailerId).linkedExile

private def gRetDone : Game :=
  match gRetPrompt.pending with
  | .chooseReplacement _ cs =>
    let pick := cs.find? (fun r => r.kind == .asEntersAttachAura hostB) |>.getD cs[0]!
    mustApply gRetPrompt me (.chooseReplacement pick)
  | _ => gRetPrompt

-- 1b. Token Aura via `createToken`: 0 hosts -> does NOT enter `.battlefield`; 2 hosts -> prompts `.asEntersAttachAura`!
private def _h14 := miniAfterDraw.createToken me auraTokenDef20 (cause := some testCause)
private def gTokZero := _h14.1

private def gTokTwo0 : Game := addPermanent (addPermanent miniAfterDraw bear me me) hero opp20 opp20

private def tokHostB := (gTokTwo0.battlefield.filter (·.name == hero.name))[0]!.id

private def _h17 := gTokTwo0.createToken me auraTokenDef20 (cause := some testCause)
private def gTokPrompt := _h17.1

private def gTokDone : Game :=
  match gTokPrompt.pending with
  | .chooseReplacement _ cs =>
    let pick := cs.find? (fun r => r.kind == .asEntersAttachAura tokHostB) |>.getD cs[0]!
    mustApply gTokPrompt me (.chooseReplacement pick)
  | _ => gTokPrompt

-- 1c. CR 616.1c–d: non-Aura entering as a copy of `testAura20` (and DFC entering back-face-up as Aura) prompts `.asEntersAttachAura`!
private def gCopyAura0 : Game :=
  (insertObject gTokTwo0 bear me (.hand me)).createEffect
    (.replacement { id := { kind := .entersAsCopy }, affectedPlayer := me, kind := .entersAsCopy none testAura20 } .untilEndOfTurn)
    (cause := some testCause)

private def handBearId := (gCopyAura0.player me).hand.back!

private def _h22 := gCopyAura0.putOntoBattlefield handBearId me (cause := some testCause)
private def gCopyAuraPrompt := _h22.1

private def gCopyAuraDone : Game :=
  match gCopyAuraPrompt.pending with
  | .chooseReplacement _ cs =>
    let pick := cs.find? (fun r => r.kind == .asEntersAttachAura hostA) |>.orElse
      (fun _ => cs.find? (fun r => r.kind == .asEntersAttachAura tokHostB)) |>.getD cs[0]!
    mustApply gCopyAuraPrompt me (.chooseReplacement pick)
  | _ => gCopyAuraPrompt

private def dfcBackAura : CardDef := { bear with name := "Phase20 Front Creature", otherFace := some testAura20 }

private def gBackZero0 : Game :=
  (insertObject miniAfterDraw dfcBackAura me (.graveyard me)).createEffect
    (.replacement { id := { kind := .entersBackFaceUp }, affectedPlayer := me, kind := .entersBackFaceUp none } .untilEndOfTurn)
    (cause := some testCause)

private def backGyId := (gBackZero0.player me).graveyard.back!

private def _h27 := gBackZero0.putOntoBattlefield backGyId me (cause := some testCause)
private def gBackZeroDone := _h27.1

#guard
  let retPromptOk :=
    match gRetPrompt.pending with
    | .chooseReplacement p cs =>
      p == me && cs.any (fun r => r.kind == .asEntersAttachAura hostB)
    | _ => false
  let multiReturnAuraOk : Bool :=
    retPromptOk &&
    gRetDone.pending == .none &&
    gRetDone.battlefield.any (fun o => o.name == "Phase20 Aura" && o.attachedTo == some hostB) &&
    gRetDone.battlefield.any (fun o => o.name == "Phase20 Returned Bear")
  let tokenAuraOk : Bool :=
    !gTokZero.battlefield.any (·.name == "Phase20 Aura Token") &&
    (match gTokPrompt.pending with | .chooseReplacement p cs => p == me && cs.size == 2 | _ => false) &&
    gTokDone.battlefield.any (fun o => o.name == "Phase20 Aura Token" && o.attachedTo == some tokHostB)
  let copyAndBackAuraOk : Bool :=
    (match gCopyAuraPrompt.pending with | .chooseReplacement p cs => p == me && cs.size == 2 | _ => false) &&
    gCopyAuraDone.battlefield.any (fun o => o.name == "Phase20 Aura" && o.attachedTo.isSome) &&
    (gBackZeroDone.object! backGyId).zone == .graveyard me &&
    !gBackZeroDone.battlefield.any (·.name == "Phase20 Aura")
  mustHold "1a.multiReturnAuraOk" multiReturnAuraOk &&
  mustHold "1b.tokenAuraOk" tokenAuraOk &&
  mustHold "1c.copyAndBackAuraOk" copyAndBackAuraOk

#guard
  -- 1d. Adventure spell copy (`obj.isCopy == true`) resolving ceases to exist on `.stack` without `.playPermission` (CR 704.5e / 707.10 / 716.3d)!
  let advSpellFace : SubFace := {
    kind := .adventure
    name := "Phase20 Adv Instant"
    manaCost := ManaCost.empty
    types := #[.instant]
    spellAbility := some { effect := { body := Instruction.drawFixed 1 } }
  }
  let advCardDef : CardDef := { bear with name := "Phase20 Adventurer", subFaces := #[advSpellFace] }
  let gAdv0 : Game := insertObject miniAfterDraw advCardDef me (.hand me)
  let advHandId := (gAdv0.player me).hand.back!
  let gAdvCast : Game := mustApply gAdv0 me (.castAdventure advHandId)
  let origAdvObj := gAdvCast.object! gAdvCast.stack.back!.objectId
  let (gAdvCopied, copyAdvId?) := gAdvCast.copyStackSpellWithId origAdvObj me
  let copyAdvId := copyAdvId?.getD ⟨0⟩
  let preCopyResEffects := gAdvCopied.activeEffects.size
  let gAdvCopyResolved : Game := gAdvCopied.resolveTop
  let gAdvOrigResolved : Game := gAdvCopyResolved.resolveTop
  let adventureCopyOk : Bool :=
    copyAdvId?.isSome &&
    (gAdvCopyResolved.findObject? copyAdvId).isNone &&
    gAdvCopyResolved.activeEffects.size == preCopyResEffects &&
    gAdvOrigResolved.objects.any (fun o => o.name == "Phase20 Adventurer" && o.zone == .exile && (gAdvOrigResolved.playPermission o).isSome)
  mustHold "1d.adventureCopyOk" adventureCopyOk &&
  mustHold "1.replay" ([gRetPrompt, gRetDone, gTokZero, gTokPrompt, gTokDone, gCopyAuraPrompt, gCopyAuraDone, gBackZeroDone, gAdvCopied, gAdvCopyResolved, gAdvOrigResolved].all (fun g =>
    Game.replayEvents g.events == g && allRulesEventsClassified g))

end Part3G37

-- 2. CR 607.2a `leaveTriggerExile` vs CR 610.3 `linkedExile` (`exileSearchedLinkedLoop`),
--    departed-source LKI on `onLeaveReturnExiled`, `returnLinkedExileToHand`, and Currency Converter `.currencyReturn`.
#guard
  -- 2a. `exileSearchedLinkedLoop` stores `leaveTriggerExile` (NOT `linkedExile`), so source departure does NOT auto-return onto `.battlefield`!
  let gEx0 : Game := addPermanent (insertObject miniAfterDraw plains me (.library me)) { name := "Phase20 Saga Box", types := #[.enchantment] } me me
  let sagaSrcId := (gEx0.battlefield.filter (·.name == "Phase20 Saga Box"))[0]!.id
  let libPlainsId := (gEx0.player me).library.back!
  let gEx1 : Game := gEx0.exileSearchedLinkedLoop me #[libPlainsId] (some sagaSrcId) (cause := some testCause)
  let exPlainsId := (gEx1.objects.filter (fun o => o.name == plains.name && o.zone == .exile))[0]!.id
  let sagaObj1 := gEx1.object! sagaSrcId
  let (gSagaGone, _) := gEx1.move sagaSrcId (.graveyard me) none (verb := some .destroy) (cause := some testCause)
  let leaveTriggerVsLinkedOk : Bool :=
    sagaObj1.leaveTriggerExile == #[exPlainsId] &&
    sagaObj1.linkedExile.isEmpty &&
    (gSagaGone.object! exPlainsId).zone == .exile &&
    !gSagaGone.battlefield.any (·.name == plains.name)

  -- 2b. Departed-source LKI: `returnLinkedExileToHand (some sagaSrcId)` & Currency Converter `.currencyReturn` find exiled cards after source departed!
  let gHandAfterDepart : Game := gSagaGone.applyEffect me Effect.chapterReturnLinkedExileToHand #[] (sourceId := some sagaSrcId)
  let gCur0 : Game := addPermanent (insertObject miniAfterDraw plains me (.graveyard me)) { name := "Phase20 Currency Box", types := #[.artifact] } me me
  let curSrcId := (gCur0.battlefield.filter (·.name == "Phase20 Currency Box"))[0]!.id
  let gyPlainsId := (gCur0.player me).graveyard.back!
  let gCur1 : Game := gCur0.exileSearchedLinkedLoop me #[gyPlainsId] (some curSrcId) (cause := some testCause)
  let curExId := (gCur1.objects.filter (fun o => o.name == plains.name && o.zone == .exile))[0]!.id
  let (gCurDeparted, _) := gCur1.move curSrcId (.graveyard me) none (verb := some .destroy) (cause := some testCause)
  let gCurResolved : Game :=
    gCurDeparted.withResolvingContext (some curSrcId) me fun g =>
      g.applyAbilityEffect me currencyConverter.activatedAbilities[1]!.effect #[] (some curSrcId)
  let departedSagaAndCurrencyOk : Bool :=
    (gHandAfterDepart.player me).hand.any (fun id => (gHandAfterDepart.object! id).name == plains.name) &&
    !(gCurResolved.objects.any (fun o => o.id == curExId && o.zone == .exile)) &&
    gCurResolved.battlefield.any (fun o => gCurResolved.hasSubtype o .treasure)

  -- 2c. `onLeaveReturnExiled` reconstructs `leaveTriggerExile` via LKI when `sourceId` has already moved to `.graveyard`!
  let gFh0 : Game := addPermanent (addPermanent miniAfterDraw { bear with name := "Phase20 Hunter" } me me) hero opp20 opp20
  let hunterId := (gFh0.battlefield.filter (·.name == "Phase20 Hunter"))[0]!.id
  let huntedObj := (gFh0.battlefield.filter (·.name == hero.name))[0]!
  let gFh1 : Game := gFh0.exileSearchedLinkedLoop me #[huntedObj.id] (some hunterId) (cause := some testCause)
  let (gFhDead, _) := gFh1.move hunterId (.graveyard me) none (verb := some .destroy) (cause := some testCause)
  let gFhReturned : Game :=
    gFhDead.withResolvingContext (some hunterId) me fun g =>
      g.applyTriggeredAbility me .onLeaveReturnExiled (some hunterId)
  let departedHunterLkiOk : Bool :=
    !gFhDead.battlefield.any (·.name == hero.name) &&
    gFhReturned.battlefield.any (fun o => o.name == hero.name && o.controller == some opp20)

  mustHold "2a.leaveTriggerVsLinkedOk" leaveTriggerVsLinkedOk &&
  mustHold "2b.departedSagaAndCurrencyOk" departedSagaAndCurrencyOk &&
  mustHold "2c.departedHunterLkiOk" departedHunterLkiOk &&
  mustHold "2.replay" ([gEx1, gSagaGone, gHandAfterDepart, gCur1, gCurDeparted, gCurResolved, gFh1, gFhDead, gFhReturned].all (fun g =>
    Game.replayEvents g.events == g && allRulesEventsClassified g))

-- 3. `finishConcedePriority` `hasWaitingTriggers` & active-prompt preservation across `concede`,
--    `afterWardResolved` post-ward continuation chaining, and CR 122.1c SBA shield-counter destruction & CR 800.4a departure guards.
#guard
  -- 3a. Active prompt (`Pending.scry`) on `⟨0⟩` is preserved when `⟨1⟩` concedes in 3-player game,
  --     and a `WaitingTrigger` queued on `⟨0⟩` when `⟨2⟩` concedes is flushed onto `g.stack` by `finishConcedePriority`!
  let g3p0 : Game := mkThreePlayer20 301
  let g3pScry : Game := g3p0.beginScry ⟨0⟩ 1
  let g3pAfterConcedePrompt : Game := g3pScry.concede ⟨1⟩
  let promptPreservedOk : Bool :=
    match g3pAfterConcedePrompt.pending with
    | .scry p _ _ => p == ⟨0⟩
    | _ => false
  let diesWatcher : CardDef := {
    bear with
    name := "Phase20 Dies Watcher"
    triggeredAbilities := #[.onEnterDraw 1]
  }
  let g3pTrig0 : Game := addPermanent (addPermanent (mkThreePlayer20 302) diesWatcher ⟨0⟩ ⟨0⟩) bear ⟨0⟩ ⟨2⟩
  -- Give `⟨2⟩` priority and queue a waiting trigger before `⟨2⟩` concedes so `finishConcedePriority` sees `hasWaitingTriggers`:
  let watcherObj := (g3pTrig0.battlefield.filter (·.name == "Phase20 Dies Watcher"))[0]!
  let wtConcede : WaitingTrigger := {
    controller := ⟨0⟩
    source := watcherObj
    ability := .onEnterDraw 1
    pattern := .thisLeaves
    checked := true
    eventCause := testCause
  }
  let g3pTrig1 : Game := (g3pTrig0.change (.priority ⟨2⟩)).recordReflexiveTrigger wtConcede
  let g3pTrigConceded : Game := g3pTrig1.concede ⟨2⟩
  let concedeFlushedTriggersOk : Bool :=
    !g3pTrigConceded.hasWaitingTriggers &&
    g3pTrigConceded.stack.size == 1

  -- 3b. `afterWardResolved` / `finishWardAndDrain`: declining `.payWard` drains an outer `pendingReplacement` continuation!
  let wardTargetDef : CardDef := { bear with name := "Phase20 Ward Host", keywords := #[.ward (CostSpec.ofGeneric 2)] }
  let gWd0 : Game := addPermanent (insertObject miniAfterDraw { lightningBolt with manaCost := ManaCost.empty } me (.hand me)) wardTargetDef opp20 opp20
  let wdHostId := (gWd0.battlefield.filter (·.name == "Phase20 Ward Host"))[0]!.id
  let wdBoltId := (gWd0.player me).hand.back!
  let gWdCast : Game := mustApply (mustApply gWd0 me (.cast wdBoltId)) me (.target (Target.permanent wdHostId))
  let wdTrigEntry := gWdCast.stack.back!
  let gWdPrompt0 : Game := gWdCast.resolveTop
  -- Push a post-ward log continuation into `outerPendingReplacements` and verify declining ward drains it!
  let gWdPrompt : Game := gWdPrompt0.change (.pushTask (.work (.logMessage "Phase20 post-ward continuation ran")))
  let gWdDeclined : Game := mustApply gWdPrompt me .decline
  let wardContinuationOk : Bool :=
    (gWdCast.object! wdTrigEntry.objectId).triggeredAbility.isSome &&
    gWdDeclined.pending == .none &&
    gWdDeclined.tasks.isEmpty &&
    gWdDeclined.log.any (·.contains "Phase20 post-ward continuation ran")

  -- 3c. CR 122.1c SBA shield-counter destruction & CR 800.4a damage/life departure guards!
  let gSh0 : Game := addPermanent miniAfterDraw bear me me
  let shBearId := (gSh0.battlefield.filter (·.name == bear.name))[0]!.id
  let gSh1 : Game :=
    (gSh0.recordPutCounters shBearId .shield 1 (some me) (cause := some testCause)).record
      (GameEvent.damageMarked gSh0.turnNumber shBearId 2 (cause := testCause))
  let preSbaIdx := gSh1.events.size
  let gShAfterSba : Game := gSh1.checkSBA
  let sbaSlice := gShAfterSba.events.extract preSbaIdx gShAfterSba.events.size
  let shieldRemovedIdx? := sbaSlice.findIdx? fun e =>
    match e.change with
    | .rules (.permanent (.counters _ .shield (.removed 1) _)) => true
    | _ => false
  let destroyedIdx? := sbaSlice.findIdx? fun e =>
    match e.change with
    | .rules (.zone (.moved before _ .battlefield (.graveyard _) .destroy _ _ _)) => before.id == some shBearId
    | _ => false
  -- Departure guards on `gainLife`, `loseLife`, `setLife`, `dealDamageToPlayer`:
  let gDep0 : Game := (mkThreePlayer20 303).concede ⟨2⟩
  let preDepEvs := gDep0.events.size
  let gDepAfter : Game :=
    (((gDep0.gainLife ⟨2⟩ 5 (cause := some testCause)).loseLife ⟨2⟩ 3 (cause := some testCause)).setLife
      ⟨2⟩ 10 "set departed" (cause := some testCause)).dealDamageToPlayer ⟨2⟩ 4 (cause := some testCause)
  let sbaShieldAndDepartedLifeOk : Bool :=
    (match shieldRemovedIdx?, destroyedIdx? with | some si, some di => si < di | _, _ => false) &&
    gShAfterSba.log.any (·.contains "A shield counter is removed") &&
    gDepAfter.events.size == preDepEvs

  mustHold "3a.promptPreservedOk" promptPreservedOk &&
  mustHold "3a.concedeFlushedTriggersOk" concedeFlushedTriggersOk &&
  mustHold "3b.wardContinuationOk" wardContinuationOk &&
  mustHold "3c.sbaShieldAndDepartedLifeOk" sbaShieldAndDepartedLifeOk &&
  mustHold "3.replay" ([g3pAfterConcedePrompt, g3pTrigConceded, gWdDeclined, gShAfterSba, gDepAfter].all (fun g =>
    Game.replayEvents g.events == g && allRulesEventsClassified g))

-- 4. CR 601.2b,f,g pre-stack zone cost calculation (`announceX`), `payLife > 0` mana-ability window,
--    `Casting.canCast` (`payLifeEqualManaValue` & `cosmicAwarenessFlash`), and `forObject` provenance.
#guard
  -- 4a. Casting an `{X}{R}` spell from `.exile` while controlling `costReductionNotFromHand := 2`:
  --     `announceX` with `X = 2` evaluates `applyCastCostReductions` against `prop.original.zone == .exile` so `{2}{R}` reduces to `{R}`!
  let reducerDef : CardDef := { bear with name := "Phase20 Exile Reducer", staticAbilities := #[.costReductionNotFromHand 2] }
  let xBurnDef : CardDef := {
    name := "Phase20 X Burn"
    manaCost := { symbols := #[.x, .colored .red] }
    types := #[.sorcery]
    spellAbility := some { effect := { body := Instruction.drawFixed 1 } }
  }
  let gExX0 : Game :=
    (addPermanent (insertObject miniAfterDraw xBurnDef me .exile) reducerDef me me).addMana
      me (.colored .red) 1 (cause := some testCause)
  let exBurnId := (gExX0.objects.filter (fun o => o.name == "Phase20 X Burn" && o.zone == .exile))[0]!.id
  let gExX1 : Game := gExX0.createEffect (.playPermission exBurnId { player := me } 1) (cause := some testCause)
  let gExXCast : Game := mustApply gExX1 me (.cast exBurnId)
  let gExXChosen : Game := mustApply gExXCast me (.chooseX 2)
  let gExXPaid : Game := mustApply gExXChosen me .pay
  let preStackZoneCostOk : Bool :=
    gExXPaid.pending == .none &&
    gExXPaid.stack.size == 1 &&
    (gExXPaid.object! gExXPaid.stack.back!.objectId).chosenX == some 2

  -- 4b. `payLifeEqualManaValue` (`canCast` respects `lifeLocked` / `life < mv`; targeted cast opens `.activateManaAbilities` window and records `forObject`)
  --     & `cosmicAwarenessFlash` checks departed opponents while excluding 2HG teammates!
  let twoMvPingDef : CardDef := {
    lightningBolt with
    name := "Phase20 TwoMV Ping"
    manaCost := ManaCost.ofGeneric 2
  }
  let gLifeCast0 : Game := insertObject miniAfterDraw twoMvPingDef me .exile
  let lifePingId := (gLifeCast0.objects.filter (fun o => o.name == "Phase20 TwoMV Ping" && o.zone == .exile))[0]!.id
  let gLifeCast1 : Game := gLifeCast0.createEffect (.playPermission lifePingId { player := me, payLifeEqualManaValue := true } 1) (cause := some testCause)
  let gLifeLocked : Game := gLifeCast1.createEffect (.lifeCantChange me) (cause := some testCause)
  let gLifeTarget : Game := mustApply (mustApply gLifeCast1 me (.cast lifePingId)) me (.target (Target.player opp20))
  let openedPayWindow := gLifeTarget.pending == .activateManaAbilities me
  let stackedPingId := gLifeTarget.proposedSpell.map (·.spellId) |>.getD ⟨0⟩
  let gLifePaid : Game := mustApply gLifeTarget me .pay
  let lifeCostHasForObj := gLifePaid.events.any fun e =>
    match e.change, e.cause? with
    | .rules (.life (.lost p 2 false false)), some (.costPayment .life q (some oid)) =>
      p == me && q == me && oid == stackedPingId
    | _, _ => false
  -- `cosmicAwarenessFlash`:
  let flashGrantDef : CardDef := {
    name := "Phase20 Cosmic Grant"
    types := #[.enchantment]
    staticAbilities := #[StaticAbility.flashIfOpponentCastThisTurn]
  }
  let gFlash2hg0 : Game := addPermanent mkTwoHeadedGiant20 flashGrantDef ⟨0⟩ ⟨0⟩
  let gFlash2hgMateCast : Game :=
    let g := insertObject gFlash2hg0 { lightningBolt with manaCost := ManaCost.empty } ⟨1⟩ (.hand ⟨1⟩)
    let cid := (g.player ⟨1⟩).hand.back!
    mustApply (mustApply (g.change (.priority ⟨1⟩)) ⟨1⟩ (.cast cid)) ⟨1⟩ (.target (Target.player ⟨2⟩))
  let gFlash3p0 : Game := addPermanent (mkThreePlayer20 402) flashGrantDef ⟨0⟩ ⟨0⟩
  let gFlash3pOppCast : Game :=
    let g := insertObject gFlash3p0 { lightningBolt with manaCost := ManaCost.empty } ⟨2⟩ (.hand ⟨2⟩)
    let cid := (g.player ⟨2⟩).hand.back!
    (mustApply (mustApply (g.change (.priority ⟨2⟩)) ⟨2⟩ (.cast cid)) ⟨2⟩ (.target (Target.player ⟨1⟩))).concede ⟨2⟩
  let lifeCastAndFlashOk : Bool :=
    gLifeCast1.canCast me (gLifeCast1.object! lifePingId) &&
    !gLifeLocked.canCast me (gLifeLocked.object! lifePingId) &&
    openedPayWindow &&
    lifeCostHasForObj &&
    !gFlash2hgMateCast.cosmicAwarenessFlash ⟨0⟩ &&
    gFlash3pOppCast.cosmicAwarenessFlash ⟨0⟩

  -- 4c. Optional mana payment in `ResolutionChoices` (`chooseBool` with mana cost) threads `forObject := some srcId`!
  let gMayPay0 : Game :=
    (addPermanent miniAfterDraw hero me me).addMana me (.colored .red) 1 (cause := some testCause)
  let mpHeroId := (gMayPay0.battlefield.filter (·.name == hero.name))[0]!.id
  let preMpEvs := gMayPay0.events.size
  let gMayPayDone : Game :=
    gMayPay0.withResolvingContext (some mpHeroId) me fun g =>
      let gPrompt := (g.chainTask (.interp {
        ctx := { controller := me, sourceId := some mpHeroId }
        queue := #[]
        stack := #[.onBoolChoice (Instruction.gainLifeFixed 1) .noop] })).change
        (.pending (.resolutionChoice me (.chooseBool "may pay {R}"
          (cost? := some (CostSpec.ofMana ⟨#[.colored .red]⟩))
          (sourceId := some mpHeroId))))
      match gPrompt.answerResolutionChoice me .accept with
      | .ok g' => g'
      | .error e => panic! e
  let manaSpentForObjOk := (gMayPayDone.events.extract preMpEvs gMayPayDone.events.size).any fun e =>
    match e.change, e.cause? with
    | .rules (.player (.manaSpent p _ (some oid))), some (.costPayment .mana q (some oid2)) =>
      p == me && q == me && oid == mpHeroId && oid2 == mpHeroId
    | _, _ => false

  mustHold "4a.preStackZoneCostOk" preStackZoneCostOk &&
  mustHold "4b.lifeCastAndFlashOk" lifeCastAndFlashOk &&
  mustHold "4c.manaSpentForObjOk" manaSpentForObjOk &&
  mustHold "4.replay" ([gExXPaid, gLifeLocked, gLifeTarget, gLifePaid, gFlash2hgMateCast, gFlash3pOppCast, gMayPayDone].all (fun g =>
    Game.replayEvents g.events == g && allRulesEventsClassified g))

-- 5. Modal `.activatedAbility` `CastEvent.announced`, non-ability modal spell `resolvingModes` cleanup,
--    and `!wt.checked` multi-copy (`prowessTriggers`) `TriggerQueueEvent.triggered`.
#guard
  -- 5a. Modal activated ability emits exactly one `CastEvent.announced` with `modes := #[1]` and respects `sourceId` protection in `modeIsChoosable`!
  let modalActDef : CardDef := {
    name := "Phase20 Modal Rod"
    manaCost := ManaCost.ofColor .red
    types := #[.artifact]
    activatedAbilities := #[ActivatedAbility.mkModal CostSpec.empty #[
      {
        targets := .creature
        body := Instruction.tap (.target 0)
      },
      {
        body := Instruction.drawFixed 1
      }
    ]]
  }
  let protRedBear : CardDef := {
    bear with
    name := "Phase20 ProtRed Bear"
    keywords := #[.protection (.color (.literal .red))]
  }
  -- Only creature on battlefield has protection from red, so Mode 0 is unchoosable for `modalActDef` (`sourceId`), while Mode 1 is choosable!
  let gModAct0 : Game := addPermanent (addPermanent miniAfterDraw modalActDef me me) protRedBear opp20 opp20
  let rodId := (gModAct0.battlefield.filter (·.name == "Phase20 Modal Rod"))[0]!.id
  let preActIdx := gModAct0.events.size
  let gModAct1 : Game := mustApply gModAct0 me (.activate rodId 0)
  let mode0Rejected := !(gModAct1.apply me (.chooseMode 0)).isOk
  let gModActChosen : Game := mustApply gModAct1 me (.chooseMode 1)
  let actAnnouncedModes := (gModActChosen.events.extract preActIdx gModActChosen.events.size).filterMap fun e =>
    match e.change with
    | .rules (.cast (.announced _ ms _ _)) => some ms
    | _ => none
  let modalActivatedOk : Bool :=
    mode0Rejected &&
    actAnnouncedModes == #[#[1]] &&
    gModActChosen.stack.size == 1

  -- 5b. Non-ability modal spell clears `g.resolvingModes` after resolution!
  let modalSorcery20 : CardDef := {
    name := "Phase20 Modal Sorcery"
    manaCost := ManaCost.empty
    types := #[.sorcery]
    spellAbility := some {
      effect := { body := .chooseModes { modes := #[
        { body := Instruction.drawFixed 1 },
        { body := Instruction.gainLifeFixed 2 }
      ] } }
    }
  }
  let gModSp0 : Game := insertObject miniAfterDraw modalSorcery20 me (.hand me)
  let modSpId := (gModSp0.player me).hand.back!
  let gModSpStacked : Game := mustApply (mustApply gModSp0 me (.cast modSpId)) me (.chooseMode 0)
  let gModSpResolved : Game := gModSpStacked.resolveTop
  let resolvingModesClearedOk : Bool :=
    gModSpResolved.resolvingModes.isNone &&
    gModSpResolved.stack.isEmpty

  -- 5c. Double prowess (`prowessInstances := 2`) emits 2 `TriggerQueueEvent.triggered` events!
  let dblProwessDef : CardDef := {
    (creature "Phase20 Twin Monk" ManaCost.empty #[.monk] 1 2 (keywords := #[Keyword.prowess])) with
    keywords := #[Keyword.prowess, Keyword.prowess]
  }
  let gProw0 : Game := addPermanent (insertObject miniAfterDraw modalSorcery20 me (.hand me)) dblProwessDef me me
  let monkId := (gProw0.battlefield.filter (·.name == "Phase20 Twin Monk"))[0]!.id
  let prowSpId := (gProw0.player me).hand.back!
  let preProwIdx := gProw0.events.size
  let gProwCast : Game := mustApply (mustApply gProw0 me (.cast prowSpId)) me (.chooseMode 1)
  let prowTriggeredCount := (gProwCast.events.extract preProwIdx gProwCast.events.size).filter (fun e =>
    match e.change with
    | .rules (.triggerQueue (.triggered s _ _ _)) => s.id == some monkId
    | _ => false) |>.size
  let doubleProwessTriggeredOk : Bool := prowTriggeredCount == 2

  mustHold "5a.modalActivatedOk" modalActivatedOk &&
  mustHold "5b.resolvingModesClearedOk" resolvingModesClearedOk &&
  mustHold "5c.doubleProwessTriggeredOk" doubleProwessTriggeredOk &&
  mustHold "5.replay" ([gModActChosen, gModSpStacked, gModSpResolved, gProwCast].all (fun g =>
    Game.replayEvents g.events == g && allRulesEventsClassified g))

-- 6. CR 707.10c `.copySourceSpellXTimes`, `.damageUpToOneAndPlayer` skipped-slot indexing,
--    `Targeting.spellPaidTeamwork` isolation, and CR 701.14b fight/target legality.
#guard
  -- 6a. `copyThisSpellXTimesThenDamage` cast with `X = 2` creates 2 stack copies and offers `.newTargetsForCopies` for both!
  let pbbDef20 : CardDef := {
    name := "Phase20 Barrage"
    manaCost := { symbols := #[.x, .colored .red, .colored .red] }
    types := #[.sorcery]
    triggeredAbilities := #[.onCastCopyThisSpellXTimes]
    spellAbility := some { effect := Effect.dealDamageToCreature 1 }
  }
  let gPbb0 : Game :=
    (addPermanent (addPermanent (insertObject miniAfterDraw pbbDef20 me (.hand me)) bear opp20 opp20) hero opp20 opp20).addMana
      me (.colored .red) 4 (cause := some testCause)
  let pbbHandId := (gPbb0.player me).hand.back!
  let oppBearId := (gPbb0.battlefield.filter (fun o => o.name == bear.name && gPbb0.controlledBy o opp20))[0]!.id
  let oppHeroId := (gPbb0.battlefield.filter (fun o => o.name == hero.name && gPbb0.controlledBy o opp20))[0]!.id
  let gPbbCast : Game :=
    mustApply (mustApply (mustApply (mustApply gPbb0 me (.cast pbbHandId)) me (.chooseX 2)) me (.target (Target.permanent oppBearId))) me .pay
  let gPbbTrigRes : Game := gPbbCast.resolveTop
  let gPbbRetargeted : Game :=
    mustApply (mustApply gPbbTrigRes me (.choosePermanents #[oppHeroId])) me .decline
  let copyXTimesOk : Bool :=
    (match gPbbTrigRes.pending with
     | .resolutionChoice p (.retargetStackObjects cs ..) => p == me && cs.size == 2
     | _ => false) &&
    gPbbRetargeted.pending == .none &&
    gPbbRetargeted.stack.size == 3

  -- 6b. Up-to-one + player damage with slot `0` skipped (`resolvingSkippedSlots := #[0]`) deals 2 damage to `opp20`!
  let upToOneAndPlEff : Effect := {
    targets := (.ofSlots #[
      { domain := .creatureOrPlaneswalker, count := .upTo 1 },
      .of .anyPlayer
    ])
    body := Instruction.dealDamageFixed (.both (.target 0) (.target 1)) 2
  }
  let gSkip0 : Game := addPermanent miniAfterDraw bear me me
  let skipSrcId := (gSkip0.battlefield.filter (·.name == bear.name))[0]!.id
  let oppPreLife := (gSkip0.player opp20).life
  let gSkip1 : Game :=
    gSkip0.withResolvingContext (some skipSrcId) me fun g =>
      (g.change (.resolvingSkippedSlots #[0])).applyAbilityEffect
        me upToOneAndPlEff #[Target.player opp20] (some skipSrcId)
  let skippedSlotDamageOk : Bool := (gSkip1.player opp20).life == oppPreLife - 2

  -- 6c. `Targeting.spellPaidTeamwork` returns `false` when an unrelated teamwork spell sits on `g.stack`, and `true` when retargeting a teamwork copy!
  let gTw0 : Game := insertObject miniAfterDraw bear me .stack (some me)
  let twSpId := (gTw0.objects.filter (fun o => o.name == bear.name && o.zone == .stack))[0]!.id
  let gTw1 : Game :=
    (gTw0.putStackEntry me twSpId).record
      (GameEvent.announced gTw0.turnNumber twSpId (costs := #[.teamwork #[⟨10⟩, ⟨11⟩]]))
  let gTwCopyPrompt : Game := gTw1.change (.pending (.resolutionChoice me (.retargetStackObjects #[twSpId])))
  let teamworkIsolationOk : Bool :=
    !gTw1.spellPaidTeamwork &&
    gTwCopyPrompt.spellPaidTeamwork

  -- 6d. CR 701.14b fight legality: non-creature artifact or hexproof opponent creature cannot fight!
  let nonCreatureArt : CardDef := { name := "Phase20 Relic", manaCost := ManaCost.empty, types := #[.artifact] }
  let hexOppDef : CardDef := { bear with name := "Phase20 Hex Fighter", keywords := #[Keyword.hexproof] }
  let gFg0 : Game := addPermanent (addPermanent (addPermanent miniAfterDraw bear me me) nonCreatureArt opp20 opp20) hexOppDef opp20 opp20
  let myFighterId := (gFg0.battlefield.filter (fun o => o.name == bear.name && gFg0.controlledBy o me))[0]!.id
  let relicId := (gFg0.battlefield.filter (·.name == "Phase20 Relic"))[0]!.id
  let hexFighterId := (gFg0.battlefield.filter (·.name == "Phase20 Hex Fighter"))[0]!.id
  let fightEff : Effect := { targets := .creature, body := .damage (.fight .this (.target 0)) }
  let gFgRelic : Game := gFg0.applyAbilityEffect me fightEff #[Target.permanent relicId] (some myFighterId)
  let gFgHex : Game := gFg0.applyAbilityEffect me fightEff #[Target.permanent hexFighterId] (some myFighterId)
  let fightLegalityOk : Bool :=
    (gFgRelic.object! myFighterId).status.damage == 0 &&
    gFgRelic.log.back? == some "The target is no longer legal" &&
    (gFgHex.object! myFighterId).status.damage == 0 &&
    gFgHex.log.back? == some "The target is no longer legal"

  mustHold "6a.copyXTimesOk" copyXTimesOk &&
  mustHold "6b.skippedSlotDamageOk" skippedSlotDamageOk &&
  mustHold "6c.teamworkIsolationOk" teamworkIsolationOk &&
  mustHold "6d.fightLegalityOk" fightLegalityOk &&
  mustHold "6.replay" ([gPbbCast, gPbbTrigRes, gPbbRetargeted, gSkip1, gTw1, gTwCopyPrompt, gFgRelic, gFgHex].all (fun g =>
    Game.replayEvents g.events == g && allRulesEventsClassified g))

-- 7. CR 508.8 combat-phase bound, empty-assigner `beginCombatDamageAssignment`,
--    player-only `attackTaxPerCreature`, `Agent.choose` `mustAttackIfAble`, and CR 506.5 / 810.7f `attackingAlone`.
namespace Part3G43

-- 7a. CR 508.8: token created attacking in `.beginningOfCombat` advances into `.declareBlockers` even when `declareAttackers #[]` declares 0;
--     and an extra `.combat` phase after a prior combat with attackers skips `.declareBlockers` when 0 attack in the extra combat!
private def gBoc0 : Game := miniAfterDraw.beginStep .beginningOfCombat

private def _h1 := gBoc0.createOneToken me bear (attacking := true) (cause := some testCause)
private def gBoc1 := _h1.1
private def bocTok := _h1.2

private def gBocExiled : Game := (gBoc1.move bocTok.id .exile none (cause := some testCause)).1

private def gBocDecl : Game := mustApply (mustApply gBocExiled me .pass) opp20 .pass

private def gBocZeroDecl : Game := mustApply gBocDecl me (.declareAttackers #[] none #[] #[])

private def gBocAfterDecl : Game := mustApply (mustApply gBocZeroDecl me .pass) opp20 .pass

-- Extra combat phase after a combat where `skBear` attacked (and was exiled before extra combat):
private def gExCb0 : Game := addPermanent miniAfterDraw { bear with keywords := #[Keyword.haste] } me me

private def exCbAtk := (gExCb0.battlefield.filter (·.name == bear.name))[0]!.id

private def gExCb1 : Game := mustApply (mustApply (gExCb0.beginStep .beginningOfCombat) me .pass) opp20 .pass

private def gExCb2 : Game := mustApply gExCb1 me (.declareAttackers #[exCbAtk] none #[] #[])

private def gExCb3 : Game := ((gExCb2.move exCbAtk .exile none (cause := some testCause)).1).record
  (GameEvent.extraPhaseAdded gExCb2.turnNumber .combat .current (cause := testCause))

-- Advance out of first combat into postcombat / extra combat `.declareAttackers`:
private def gExCbBlk : Game := mustApply (mustApply gExCb3 me .pass) opp20 .pass

private def gExCbDmg : Game := mustApply (mustApply gExCbBlk me .pass) opp20 .pass

private def gExCbEoc : Game := mustApply (mustApply gExCbDmg me .pass) opp20 .pass

private def gExCb2Boc : Game := mustApply (mustApply gExCbEoc me .pass) opp20 .pass

private def gExCb2Decl : Game := mustApply (mustApply gExCb2Boc me .pass) opp20 .pass

private def gExCb2Zero : Game := mustApply gExCb2Decl me (.declareAttackers #[] none #[] #[])

private def gExCb2After : Game := mustApply (mustApply gExCb2Zero me .pass) opp20 .pass

-- 7b. First-strike attacker (with no regular-damage assigners) deals damage in FS step and regular `.combatDamage` step grants priority without prompting!
private def fsHeroDef : CardDef := { bear with name := "Phase20 FS Hero", keywords := #[Keyword.firstStrike, Keyword.haste] }

private def gFs0 : Game := addPermanent miniAfterDraw fsHeroDef me me

private def fsId := (gFs0.battlefield.filter (·.name == "Phase20 FS Hero"))[0]!.id

private def gFs1 : Game := mustApply (mustApply (gFs0.beginStep .beginningOfCombat) me .pass) opp20 .pass

private def gFs2 : Game := mustApply gFs1 me (.declareAttackers #[fsId] none #[] #[])

private def gFsBlk : Game := mustApply (mustApply gFs2 me .pass) opp20 .pass

private def gFsBlkDone : Game := mustApply gFsBlk opp20 (.declareBlockers #[])

private def gFsDmg1 : Game := mustApply (mustApply gFsBlkDone me .pass) opp20 .pass

private def gFsDmg2 : Game := mustApply (mustApply gFsDmg1 me .pass) opp20 .pass

-- 7c. Player-only `attackTaxPerCreature` (attacking planeswalker is untaxed) & `Agent.choose` prioritizes `mustAttackIfAble`!
private def taxEnchDef : CardDef := {
  name := "Phase20 Tax Ench"
  types := #[.enchantment]
  staticAbilities := #[.creaturesCantAttackYouUnlessPayIfEnduringStory 2]
}

private def pwDef20 : CardDef := {
  name := "Phase20 Target PW"
  types := #[.planeswalker]
  loyalty := some 3
}

private def mustBearDef : CardDef := {
  bear with
  name := "Phase20 Must Bear"
  keywords := #[Keyword.haste]
  staticAbilities := #[.attacksEachCombatIfAble]
}

private def gTax0__s32 : Game :=
  (addPermanent (addPermanent (addPermanent (addPermanent miniAfterDraw { bear with keywords := #[Keyword.haste] } me me) mustBearDef me me) taxEnchDef opp20 opp20) pwDef20 opp20 opp20).record
    (GameEvent.gainedDesignation miniAfterDraw.turnNumber opp20 .enduringStory (cause := some testCause))

private def optAtkId := (gTax0__s32.battlefield.filter (fun o => o.name == bear.name && gTax0__s32.controlledBy o me))[0]!.id

private def mustAtkId := (gTax0__s32.battlefield.filter (·.name == "Phase20 Must Bear"))[0]!.id

private def oppPwId := (gTax0__s32.battlefield.filter (·.name == "Phase20 Target PW"))[0]!.id

private def gTax0 : Game := gTax0__s32.recordPutCounters oppPwId .loyalty 3 (some opp20) (cause := some testCause)

private def gTaxDecl : Game := mustApply (mustApply (gTax0.beginStep .beginningOfCombat) me .pass) opp20 .pass

private def gPwUntaxed : Game := mustApply gTaxDecl me (.declareAttackers #[optAtkId, mustAtkId] (some opp20) #[] #[some oppPwId, some oppPwId])

-- With Tomik (`planeswalkersAttackedByOneAtMost`) limiting `oppPwId` to 1 attacker and 0 mana in pool,
-- `Agent.choose` prioritizes `mustAtkId` (which `mustAttackIfAble`) over `optAtkId`!
private def tomikDef : CardDef := { bear with name := "Phase20 Tomik", staticAbilities := #[.planeswalkersAttackedByOneAtMost] }

private def gTomikDecl : Game := addPermanent gTaxDecl tomikDef opp20 opp20

-- 7d. CR 506.5 / 810.7f `attackingAlone`: in 2HG, when both `⟨0⟩` and teammate `⟨1⟩` control 1 attacking creature, neither attacks alone!
private def gAlone0 : Game := addPermanent (addPermanent mkTwoHeadedGiant20 { bear with keywords := #[Keyword.haste] } ⟨0⟩ ⟨0⟩) { hero with keywords := #[Keyword.haste] } ⟨1⟩ ⟨1⟩

private def a0 := (gAlone0.battlefield.filter (·.name == bear.name))[0]!.id

private def a1 := (gAlone0.battlefield.filter (·.name == hero.name))[0]!.id

private def gAloneOne : Game := gAlone0.markAttacking a0 (cause := some testCause)

private def gAloneBoth : Game := gAloneOne.markAttacking a1 (cause := some testCause)

#guard
  let combatPhaseBoundOk : Bool :=
    gBocAfterDecl.step == .declareBlockers &&
    gExCb2Boc.step.phase == .combat &&
    gExCb2Boc.step == .beginningOfCombat &&
    gExCb2After.step == .endOfCombat
  let fsEmptySecondStepOk : Bool :=
    gFsDmg1.step == .combatDamage &&
    gFsDmg1.pending == .none &&
    (gFsDmg1.player opp20).life == (gFs0.player opp20).life - 2 &&
    gFsDmg2.step == .combatDamage &&
    gFsDmg2.pending == .none &&
    (gFsDmg2.player opp20).life == (gFs0.player opp20).life - 2
  mustHold "7a.combatPhaseBoundOk" combatPhaseBoundOk &&
  mustHold "7b.fsEmptySecondStepOk" fsEmptySecondStepOk

#guard
  -- With 0 mana: attacking `opp20` directly fails, while attacking `oppPwId` with both creatures succeeds without paying tax!
  let directPlayerTaxed := !(gTaxDecl.apply me (.declareAttackers #[mustAtkId] (some opp20) #[] #[none])).isOk
  let agentPickedMust : Bool :=
    match Agent.choose gTomikDecl me with
    | some act =>
      match gTomikDecl.apply me act with
      | .ok gAfter => (gAfter.object! mustAtkId).status.attacking && !(gAfter.object! optAtkId).status.attacking
      | .error _ => false
    | none => false
  let taxAndAgentOk : Bool :=
    gTaxDecl.attackTaxPerCreature opp20 == 2 &&
    directPlayerTaxed &&
    (gPwUntaxed.object! mustAtkId).status.attackingPlaneswalker? == some oppPwId &&
    agentPickedMust
  let gDeclOne : Game :=
    match (gAlone0.beginStep .declareAttackers).declareAttackers ⟨0⟩ #[a0] with
    | .ok g => g
    | .error e => panic! e
  let isAlone (g : Game) (ctrl : PlayerId) (id : ObjectId) : Bool :=
    EvalExpr.evalObjectPred g { controller := ctrl } (.live (g.object! id)) (.combatRole .attackingAlone)
  let attackingAlone2hgOk : Bool :=
    isAlone gAloneOne ⟨0⟩ a0 &&
    isAlone gDeclOne ⟨0⟩ a0 &&
    !isAlone gAloneBoth ⟨0⟩ a0 &&
    !isAlone gAloneBoth ⟨1⟩ a1
  mustHold "7c.taxAndAgentOk" taxAndAgentOk &&
  mustHold "7d.attackingAlone2hgOk" attackingAlone2hgOk

#guard
  mustHold "7.replay" ([gBocAfterDecl, gExCb2After, gFsDmg1, gFsDmg2, gPwUntaxed, gTomikDecl, gAloneOne, gAloneBoth].all (fun g =>
    Game.replayEvents g.events == g && allRulesEventsClassified g))

end Part3G43

-- 8. CR 810 Two-Headed Giant win/loss/teammate & CR 800.4i departed-opponent queries,
--    CR 724.1 / 810.5 `playerControl` & self-control limits, and batched `createEffects` / multi-effect helpers.
#guard
  -- 8a. CR 810 Two-Headed Giant:
  --     - Opponent's `opponentsCantWin := true` blocks `.winTheGame` on `⟨0⟩`'s team;
  --     - Teammate's `.opponentsCantCastOnYourTurn` allows teammate `⟨1⟩` to cast while blocking opponent `⟨2⟩`;
  --     - `corruptedToxicLifelink` ignores teammate poison (`>= 3`) and activates on opponent poison (`>= 3`);
  --     - Departed opponent's `loggedNoncombatDamage` still grants `.flyingHasteIfOpponentDealtNoncombat` (CR 800.4i)!
  let cantWinDef : CardDef := { bear with name := "Phase20 NoWin Angel", staticAbilities := #[.cantLoseAndOpponentsCantWin] }
  let abolisherDef : CardDef := { bear with name := "Phase20 Teammate Abolisher", staticAbilities := #[.opponentsCantCastOnYourTurn] }
  let corruptedDef : CardDef := { bear with name := "Phase20 Corrupted Bear", keywords := #[.toxic 1], staticAbilities := #[.corruptedToxicLifelink] }
  let freeInstant20 : CardDef := { name := "Phase20 Free Opt", manaCost := ManaCost.empty, types := #[.instant], spellAbility := some { effect := { body := Instruction.gainLifeFixed 1 } }}
  let g2hWin0 : Game := addPermanent (addPermanent (addPermanent mkTwoHeadedGiant20 cantWinDef ⟨2⟩ ⟨2⟩) abolisherDef ⟨0⟩ ⟨0⟩) corruptedDef ⟨0⟩ ⟨0⟩
  let corId := (g2hWin0.battlefield.filter (·.name == "Phase20 Corrupted Bear"))[0]!.id
  let g2hTryWin : Game :=
    g2hWin0.withResolvingContext none ⟨0⟩ fun g =>
      g.applyTriggeredAbility ⟨0⟩ (TriggeredAbility.mkTrigger .thisEnters { body := .player (.setStatus .you .winGame) }) none
  let g2hMateSpell0 : Game := (insertObject g2hWin0 freeInstant20 ⟨1⟩ (.hand ⟨1⟩)).change (.priority ⟨1⟩)
  let mateSpId := (g2hMateSpell0.player ⟨1⟩).hand.back!
  let g2hMateCastOk : Game := mustApply g2hMateSpell0 ⟨1⟩ (.cast mateSpId)
  let g2hOppSpell0 : Game := (insertObject g2hWin0 freeInstant20 ⟨2⟩ (.hand ⟨2⟩)).change (.priority ⟨2⟩)
  let oppSpId := (g2hOppSpell0.player ⟨2⟩).hand.back!
  let oppCastBlocked := !(g2hOppSpell0.apply ⟨2⟩ (.cast oppSpId)).isOk
  let g2hMatePoison : Game := g2hWin0.record (GameEvent.poisoned g2hWin0.turnNumber ⟨1⟩ 3 (cause := testCause))
  let g2hOppPoison : Game := g2hMatePoison.record (GameEvent.poisoned g2hMatePoison.turnNumber ⟨2⟩ 3 (cause := testCause))
  -- CR 800.4i departed-opponent `loggedNoncombatDamage`:
  let noncombatFlierDef : CardDef := {
    bear with
    name := "Phase20 Noncombat Flier"
    staticAbilities := #[.flyingHasteIfOpponentDealtNoncombat]
  }
  let gDepDmg0 : Game := addPermanent (mkThreePlayer20 801) noncombatFlierDef ⟨0⟩ ⟨0⟩
  let flierId := (gDepDmg0.battlefield.filter (·.name == "Phase20 Noncombat Flier"))[0]!.id
  let gDepDmg1 : Game := (gDepDmg0.dealDamageToPlayer ⟨2⟩ 1 (cause := some testCause)).concede ⟨2⟩
  let twoHeadedAndDepartedOk : Bool :=
    !g2hTryWin.over &&
    g2hMateCastOk.stack.size == 1 &&
    oppCastBlocked &&
    !g2hMatePoison.hasLifelink (g2hMatePoison.object! corId) &&
    g2hOppPoison.hasLifelink (g2hOppPoison.object! corId) &&
    gDepDmg1.hasFlying (gDepDmg1.object! flierId) &&
    gDepDmg1.hasHaste (gDepDmg1.object! flierId)

  -- 8b. CR 724.1 / 805.4 / 810.2,5 2HG shared-turn `playerControl` expiry, departed-teammate skip,
  --     extra-turn single-turn expiry, & self-control limits (`canChooseOutsideGame`, `canMakeTournamentDecision`)!
  let g2hCtrl0 : Game := mkTwoHeadedGiant20 802
  let g2hCtrl1 : Game :=
    g2hCtrl0.withResolvingContext none ⟨0⟩ fun g =>
      g.setPlayerControl ⟨0⟩ ⟨3⟩ (onNextTurn := true)
  -- `startNextTurnAndBegin` advances `⟨0⟩ -> ⟨1⟩` (still team 0/1), `⟨1⟩ -> ⟨2⟩` (teammate of `⟨3⟩`),
  -- `⟨2⟩ -> ⟨3⟩` (`⟨3⟩`'s own half of that shared turn), and `⟨3⟩ -> ⟨0⟩` (next opposing turn):
  let g2hCtrlMateTurn : Game := g2hCtrl1.startNextTurnAndBegin
  let g2hCtrlTeamSeat1 : Game := g2hCtrlMateTurn.startNextTurnAndBegin
  let g2hCtrlTeamSeat2 : Game := g2hCtrlTeamSeat1.startNextTurnAndBegin
  let g2hCtrlAfterTeamTurn : Game := g2hCtrlTeamSeat2.startNextTurnAndBegin
  -- Skipping a departed teammate `⟨2⟩` keeps `onNextTurn` control of still-living `⟨3⟩` for `⟨3⟩`'s turn:
  let g2hDepMate0 : Game := g2hCtrl1.playerLeavesGame ⟨2⟩
  let g2hDepMateTurn1 : Game := g2hDepMate0.startNextTurnAndBegin
  let g2hDepMateTargetTurn : Game := g2hDepMateTurn1.startNextTurnAndBegin
  let g2hDepMateAfter : Game := g2hDepMateTargetTurn.startNextTurnAndBegin
  -- Consecutive turns of the same non-teammate player (extra turn -> regular turn) still expire after 1 turn:
  let gExCtrl0 : Game :=
    (miniAfterDraw.record (GameEvent.extraTurnAdded miniAfterDraw.turnNumber opp20 .current (cause := testCause))).withResolvingContext none me fun g =>
      g.setPlayerControl me opp20 (onNextTurn := true)
  let gExCtrlTurn1 : Game := gExCtrl0.startNextTurnAndBegin
  let gExCtrlTurn2 : Game := gExCtrlTurn1.startNextTurnAndBegin
  let twoHeadedCtrlAndSelfOk : Bool :=
    g2hCtrl1.log.any (·.contains "Two-Headed Giant team") &&
    !g2hCtrlMateTurn.controlsPlayer ⟨0⟩ ⟨3⟩ &&
    g2hCtrlTeamSeat1.activePlayer == ⟨2⟩ &&
    g2hCtrlTeamSeat1.controlsPlayer ⟨0⟩ ⟨3⟩ &&
    g2hCtrlTeamSeat1.controlsPlayer ⟨0⟩ ⟨2⟩ &&
    g2hCtrlTeamSeat2.activePlayer == ⟨3⟩ &&
    g2hCtrlTeamSeat2.controlsPlayer ⟨0⟩ ⟨3⟩ &&
    g2hCtrlTeamSeat2.controlsPlayer ⟨0⟩ ⟨2⟩ &&
    g2hCtrlAfterTeamTurn.activePlayer == ⟨0⟩ &&
    !g2hCtrlAfterTeamTurn.controlsPlayer ⟨0⟩ ⟨3⟩ &&
    !g2hCtrlAfterTeamTurn.controlsPlayer ⟨0⟩ ⟨2⟩ &&
    g2hCtrlAfterTeamTurn.controlOnNextTakenTurn.isEmpty &&
    !g2hDepMateTurn1.controlsPlayer ⟨0⟩ ⟨3⟩ &&
    g2hDepMateTargetTurn.activePlayer == ⟨3⟩ &&
    g2hDepMateTargetTurn.controlsPlayer ⟨0⟩ ⟨3⟩ &&
    !g2hDepMateAfter.controlsPlayer ⟨0⟩ ⟨3⟩ &&
    gExCtrlTurn1.controlsPlayer me opp20 &&
    !gExCtrlTurn2.controlsPlayer me opp20 &&
    gExCtrlTurn2.controlOnNextTakenTurn.isEmpty &&
    g2hCtrlTeamSeat1.canChooseOutsideGame ⟨0⟩ ⟨0⟩ &&
    !g2hCtrlTeamSeat1.canChooseOutsideGame ⟨0⟩ ⟨3⟩ &&
    g2hCtrlTeamSeat1.canMakeTournamentDecision ⟨0⟩ ⟨0⟩ &&
    !g2hCtrlTeamSeat1.canMakeTournamentDecision ⟨0⟩ ⟨3⟩

  -- 8c. `createEffects` with `effs.size > 1` stamps all created continuous effects with one shared `BatchId`!
  let gBatchEff0 : Game := addPermanent miniAfterDraw bear me me
  let beId := (gBatchEff0.battlefield.filter (·.name == bear.name))[0]!.id
  let preBeIdx := gBatchEff0.events.size
  let gBatchEff1 : Game := gBatchEff0.createEffects #[
    .pump beId 1 1,
    .keywordsUntilEot beId #[Keyword.flying]
  ] (cause := some testCause)
  let beBatches := (gBatchEff1.events.extract preBeIdx gBatchEff1.events.size).filterMap fun e =>
    match e.change with
    | .rules (.continuousEffect (.created ..)) => some e.batch
    | _ => none
  let batchedCreateEffectsOk : Bool :=
    beBatches.size == 2 && beBatches[0]!.isSome && beBatches[0]! == beBatches[1]!

  mustHold "8a.twoHeadedAndDepartedOk" twoHeadedAndDepartedOk &&
  mustHold "8b.twoHeadedCtrlAndSelfOk" twoHeadedCtrlAndSelfOk &&
  mustHold "8c.batchedCreateEffectsOk" batchedCreateEffectsOk &&
  mustHold "8.replay" ([g2hTryWin, g2hMateCastOk, g2hMatePoison, g2hOppPoison, gDepDmg1, g2hCtrl1, g2hCtrlMateTurn, g2hCtrlTeamSeat1, g2hCtrlTeamSeat2, g2hCtrlAfterTeamTurn, g2hDepMate0, g2hDepMateTurn1, g2hDepMateTargetTurn, g2hDepMateAfter, gExCtrl0, gExCtrlTurn1, gExCtrlTurn2, gBatchEff1].all (fun g =>
    Game.replayEvents g.events == g && allRulesEventsClassified g))

end Phase20EventAlignment

end Mtg.Engine.EventTests
