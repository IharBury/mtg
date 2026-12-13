import Mtg.Engine.Agent
import Mtg.Engine.Tests.Builders
import Mtg.Engine.Tests.Events.Common

-- Merged from Part11.lean
namespace Mtg.Engine.EventTests.Shard1
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

section Phase45Item1EventAlignment

namespace Part11G1

private def p0 : PlayerId := ⟨0⟩

private def p2 : PlayerId := ⟨2⟩

private def p3 : PlayerId := ⟨3⟩

private def g4 :=
  (miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })).change
    (.addPlayer { id := p3, name := "Jace" })

private def legBearDef : CardDef := { bear with supertypes := #[.legendary] }

private def legHeroDef : CardDef := { hero with supertypes := #[.legendary] }

private def p2AnchorDef : CardDef := { name := "P45i1 P2Anchor", types := #[.artifact] }

#guard
  -- 1a(i). Multi-group legend invalidation with `checkSBACountedWithLeaves` preserves
  --        LIFO post-batch task ordering (30 -> 40 -> 47):
  let gTwoGrp0 :=
    addPermanent
      (addPermanent
        (addPermanent (addPermanent g4 legBearDef p0 p0) legBearDef p0 p0)
        legHeroDef p0 p0)
      legHeroDef p0 p0
  let gTwoPaused0 := gTwoGrp0.checkSBA
  let oldBid1 := (gTwoPaused0.currentBatch.map Prod.fst).get!
  let closePrefixTasks :=
    match gTwoPaused0.indexBelowCloseBatch? oldBid1 with
    | some idx => gTwoPaused0.tasks.extract idx gTwoPaused0.tasks.size
    | none => gTwoPaused0.tasks
  let grp1CopyId := match gTwoPaused0.pending with | .chooseLegend _ _ ids => ids[0]! | _ => ⟨999999⟩
  let o0Cont : WorkStep := .setLife p0 30 "o0" (some testCause)
  let tailCont : WorkStep := .setLife p0 40 "tail" (some testCause)
  let oCallerCont : WorkStep := .gainLife p0 7 (some testCause)
  let (gOrd1Inv, _) :=
    (gTwoPaused0.change (.setTasks
      (#[.work oCallerCont, .work tailCont, .work o0Cont, .sbaFixpoint {}] ++ closePrefixTasks))).move
        grp1CopyId .exile none (cause := some testCause) (suppressInteractive := true)
  let (gOrd1Mid, _, _) := gOrd1Inv.checkSBACountedWithLeaves
  let grp2KeepId := match gOrd1Mid.pending with | .chooseLegend _ _ ids => ids[0]! | _ => ⟨999998⟩
  let gOrd1Done := (mustApply gOrd1Mid p0 (.keepLegend grp2KeepId)).drainPendingContinuations
  mustHold "1a.continuationOrderAndOpenBatchGuards" (mustHold "1a_i" ((gOrd1Done.player p0).life == 47)) &&
  mustHold "1.replay" (replayOk #[gOrd1Done])

#guard
  let leyADef : CardDef := { name := "P45i1 LeyA", types := #[.enchantment] }
  let leyBDef : CardDef := { name := "P45i1 LeyB", types := #[.enchantment] }
  -- 1a(ii). Multi-card `queuedLinkedExile` return re-pausing in `newBid` after `oldBid2` flushes
  --         sequences `ret2 enters -> 40 -> 47`:
  let gInner0 :=
    addPermanent
      (addPermanent
        (addPermanent
          (addPermanent (addPermanent g4 legBearDef p0 p0) legBearDef p0 p0)
          leyADef p0 p0)
        leyBDef p0 p0)
      bear p0 p0
  let inLeyA := (gInner0.permanentsOf p0).find? (·.name == leyADef.name) |>.get!.id
  let inLeyB := (gInner0.permanentsOf p0).find? (·.name == leyBDef.name) |>.get!.id
  let inRidA : ReplacementId :=
    { kind := .entersWithExtraCounters, object := some inLeyA, counterKind := some .plusOnePlusOne }
  let inRidB : ReplacementId :=
    { kind := .entersWithExtraCounters, object := some inLeyB, counterKind := some .plusOnePlusOne }
  let gInner1 :=
    insertObject
      (insertObject
        ((gInner0.createEffect
          (.replacement {
            id := inRidA, source := some inLeyA, controller := some p0, affectedPlayer := p0,
            kind := .entersWithExtraCounters none .plusOnePlusOne 1 }) (cause := some testCause)).createEffect
          (.replacement {
            id := inRidB, source := some inLeyB, controller := some p0, affectedPlayer := p0,
            kind := .entersWithExtraCounters none .plusOnePlusOne 2 }) (cause := some testCause))
        bear p0 .exile)
      hero p0 .exile
  let exRetIds := (gInner1.objects.filter (·.zone == .exile)).map (·.id)
  let ret1Id := exRetIds[0]!
  let ret2Id := exRetIds[1]!
  let gInnerPaused := gInner1.checkSBA
  let oldBid2 := (gInnerPaused.currentBatch.map Prod.fst).get!
  let closeOld2Tasks :=
    match gInnerPaused.indexBelowCloseBatch? oldBid2 with
    | some idx => gInnerPaused.tasks.extract idx gInnerPaused.tasks.size
    | none => gInnerPaused.tasks
  let inGrpCopy := match gInnerPaused.pending with | .chooseLegend _ _ ids => ids[0]! | _ => ⟨999997⟩
  let (gInnerInv, _) :=
    (gInnerPaused.changes #[
      .queueLinkedExile #[ret1Id, ret2Id],
      .setTasks
        (#[.work (.gainLife p0 7 (some testCause)),
           .work (.setLife p0 40 "o0_2" (some testCause)),
           .sbaFixpoint {}] ++ closeOld2Tasks) ]).move inGrpCopy .exile none (cause := some testCause)
        (suppressInteractive := true)
  let (gInnerMid, _, _) := gInnerInv.checkSBACountedWithLeaves
  let gInnerAfter1 := mustApply gInnerMid p0 (.chooseReplacement inRidA)
  let gInnerAfter2 := (mustApply gInnerAfter1 p0 (.chooseReplacement inRidA)).drainPendingContinuations
  let ret2MovedIdx? := gInnerAfter2.events.findIdx? fun ev =>
    match ev.change with
    | .rules (.zone (.moved before _ .exile .battlefield ..)) => before.id == some ret2Id
    | _ => false
  let o0Life40Idx? := gInnerAfter2.events.findIdx? fun ev =>
    ev.change == .engine (.logMsg "o0_2")
  mustHold "1a.continuationOrderAndOpenBatchGuards" (mustHold "1a_ii"
      ((gInnerAfter2.player p0).life == 47 &&
       (match ret2MovedIdx?, o0Life40Idx? with | some rIdx, some oIdx => rIdx < oIdx | _, _ => false))) &&
  mustHold "1.replay" (replayOk #[gInnerAfter2])

#guard
  -- 1a(iii). `checkSBACountedWithLeaves` flushing a non-SBA batch ahead of outer tasks (`30 -> 35`),
  --          plus direct `checkSBACountedWithLeaves (savedIn := some (.mayPayGeneric p0 2))`:
  let oldFlushBid : BatchId := ⟨9451⟩
  let gNonSba0 :=
    insertObject
      (insertObject (addPermanent (addPermanent g4 legHeroDef p0 p0) legHeroDef p0 p0) bear p0 .exile)
      bear p0 .exile
  let deadPromptIds := (gNonSba0.objects.filter (·.zone == .exile)).map (·.id)
  let gNonSbaOpen :=
    gNonSba0.changes #[
      .pauseBatch oldFlushBid (some testCause) none (some {
        objects := gNonSba0.objects, players := gNonSba0.players, effects := gNonSba0.activeEffects,
        pending := .chooseLegend p0 bear.name deadPromptIds, stack := gNonSba0.stack }),
      .pushContinuationFrame {},
      .pushTask (.work (.gainLife p0 5 (some testCause))),
      .pushTask (.work (.setLife p0 30 "nonSbaPr" (some testCause))),
      .pushTask (.work (.closeBatch oldFlushBid gNonSba0.events.size)) ]
  let (gNonSbaPaused, _, _) := gNonSbaOpen.checkSBACountedWithLeaves
  let nonSbaHeroKeep := match gNonSbaPaused.pending with | .chooseLegend _ _ ids => ids[0]! | _ => ⟨999996⟩
  let gNonSbaDone := (mustApply gNonSbaPaused p0 (.keepLegend nonSbaHeroKeep)).drainPendingContinuations
  let payGen2 (q : PlayerId) : Pending :=
    .resolutionChoice q (.chooseBool "may pay {2}"
      (cost? := some (CostSpec.ofGeneric 2))
      (defaultAns := .payManaForAgent) (kind := .interp true none))
  let (gDirectSba, _, _) := g4.checkSBACountedWithLeaves (savedIn := some (payGen2 p0))
  let gDirectDrained := gDirectSba.drainPendingContinuations
  mustHold "1a.continuationOrderAndOpenBatchGuards" (mustHold "1a_iii"
      ((gNonSbaDone.player p0).life == 35 && gDirectDrained.pending == payGen2 p0)) &&
  mustHold "1.replay" (replayOk #[gNonSbaDone]) &&
  mustHold "1.replay" (replayOk #[gDirectDrained])

#guard
  -- 1a(iv). `openBatchAwaitedPausePrompt` protects an open resolving batch `preCkptBid` across
  --         both seats of a 2HG team concede (`p2` + `p3`), preventing premature `.closeBatch`
  --         and CR 704.3 mid-resolution SBA sweeps after `p2` unwinds `.proposalScope`:
  let cfg2hg1 : StartConfig := {
    seats := #[
      { name := "A0", deck := testRedDeck, teammate := some ⟨1⟩ },
      { name := "A1", deck := testGreenDeck, teammate := some ⟨0⟩ },
      { name := "B0", deck := testRedDeck, teammate := some ⟨3⟩ },
      { name := "B1", deck := testGreenDeck, teammate := some ⟨2⟩ },
      { name := "C0", deck := testRedDeck, teammate := some ⟨5⟩ },
      { name := "C1", deck := testGreenDeck, teammate := some ⟨4⟩ }
    ]
    format := .constructed
    seed := 451
    startingPlayer := some 0
  }
  let g2hgBase : Game :=
    match Start.start cfg2hg1 with
    | .ok g => (keepOpeningHands g 30).advanceStep
    | .error e => panic! e
  let zeroToughDef : CardDef := creature "P45i1 ZeroWisp" ManaCost.empty #[.spirit] 0 0
  let g2hgRes0 :=
    addPermanent
      (addPermanent (addPermanent g2hgBase zeroToughDef ⟨0⟩ ⟨0⟩) bear ⟨4⟩ ⟨4⟩)
      p2AnchorDef ⟨2⟩ ⟨2⟩
  let wispId := (g2hgRes0.permanentsOf ⟨0⟩).find? (·.name == zeroToughDef.name) |>.get!.id
  let c0Bear := (g2hgRes0.permanentsOf ⟨4⟩)[0]!
  let b0Anc := (g2hgRes0.permanentsOf ⟨2⟩)[0]!
  let g2hgRes1 :=
    g2hgRes0.createEffect
      (.layered (.objects #[c0Bear.id]) (.control ⟨0⟩) (.whileSourceOnBattlefield b0Anc.id))
      (cause := some testCause)
  let resBid : BatchId := ⟨9452⟩
  let g2hgResOpen :=
    g2hgRes1.changes #[
      .pauseBatch resBid (some testCause) none (some {
        objects := g2hgRes1.objects, players := g2hgRes1.players, effects := g2hgRes1.activeEffects,
        pending := .none, stack := g2hgRes1.stack }),
      .pushContinuationFrame {},
      .pushTask (.work (.closeBatch resBid g2hgRes1.events.size)),
      .pushTask (.work (.gainLife ⟨0⟩ 6 (some testCause))),
      .pushProposalScope ⟨0⟩ .activatedAbility ]
  let (g2hgRes2, resAb) := g2hgResOpen.putStackAbility c0Bear ⟨0⟩ (abilityEffect := some (Effect.gainLife 1))
  let resProp : ProposedSpell := {
    caster := ⟨0⟩, cost := ManaCost.empty, spellId := resAb.id, original := resAb
    originalSnapshot := g2hgRes2.snapshot resAb, kind := .activatedAbility
    sourceId := some c0Bear.id, resolutionCast := true
  }
  let g2hgProposed := g2hgRes2.changes #[.proposedSpell (some resProp), .pending (.chooseX ⟨0⟩)]
  let preConcedeIdx := g2hgProposed.events.size
  let g2hgAfterTeamB := mustApply g2hgProposed ⟨2⟩ .concede
  let postConcedeSlice := g2hgAfterTeamB.events.extract preConcedeIdx g2hgAfterTeamB.events.size
  let p3LeftPos? := postConcedeSlice.findIdx? fun ev =>
    ev.change == .rules (.player (.leftGame ⟨3⟩))
  let gain6Pos? := postConcedeSlice.findIdx? fun ev =>
    ev.change == .rules (.life (.gained ⟨0⟩ 6)) && ev.batch == some resBid
  let wispMovePos? := postConcedeSlice.findIdx? fun ev =>
    match ev.change with
    | .rules (.zone (.moved before _ .battlefield _ ..)) => before.id == some wispId
    | _ => false
  let resBidProtectedAcrossTeamB : Bool :=
    (match p3LeftPos?, gain6Pos? with | some lPos, some gPos => decide (lPos < gPos) | _, _ => false) &&
    wispMovePos?.all (fun wPos => gain6Pos?.any (fun gPos => decide (gPos < wPos)))
  let wisp4pDef : CardDef := creature "P45i1 Wisp4p" ManaCost.empty #[] 0 0
  let gPriorReplBase := addPermanent g4 wisp4pDef p0 p0
  let wisp4pId := (gPriorReplBase.permanentsOf p0).back!.id
  let priorRid : ReplacementId := { kind := .entersWithExtraCounters, object := some wisp4pId, counterKind := some .plusOnePlusOne }
  let gAfterSyncRepl :=
    gPriorReplBase.changes #[
      .pending (.chooseReplacement p0 #[priorRid]),
      .pending .none ]
  let freshResBid : BatchId := ⟨9465⟩
  let gFreshRes :=
    (gAfterSyncRepl.change (.pauseBatch freshResBid (some testCause) (some gAfterSyncRepl.events.size) none)).gainLife
      p0 2 (cause := some testCause)
  let (gFreshAfterSba, _, _) := gFreshRes.checkSBACountedWithLeaves
  let freshResSkipOk : Bool :=
    !gFreshRes.openBatchAwaitedPausePrompt &&
    gFreshAfterSba.currentBatch.map Prod.fst == some freshResBid &&
    (gFreshAfterSba.findObject? wisp4pId).any (·.isOnBattlefield)
  mustHold "1a.continuationOrderAndOpenBatchGuards" (mustHold "1a_iv"
      ((g2hgAfterTeamB.player ⟨2⟩).leftTheGame &&
       (g2hgAfterTeamB.player ⟨3⟩).leftTheGame &&
       resBidProtectedAcrossTeamB &&
       freshResSkipOk)) &&
  mustHold "1.replay" (replayOk #[g2hgAfterTeamB]) &&
  mustHold "1.replay" (replayOk #[gFreshAfterSba])

#guard
  -- 1a(v). `!rewindAbortedProposal` preserves `pendingMayCastFromExile` and `pendingFreeCopies`
  --        when a third party `p2` departs and rewinds `p0`'s proposal (and does not rebuild a
  --        decremented prompt when `ckpt` did not carry that stash):
  let drawDivDef : CardDef := {
    name := "P45i1 DrawTwo"
    manaCost := ManaCost.ofGeneric 2
    types := #[.sorcery]
    spellAbility := some { effect := { body := Instruction.drawFixed 2 } }
  }
  let gMayEx0 :=
    (insertObject (insertObject g4 shock p2 .exile) drawDivDef p0 .exile).changes #[
      .pushContinuationFrame {} ]
  let p2ExId := (gMayEx0.objects.filter (fun o => o.zone == .exile && o.owner == p2))[0]!.id
  let p0ExId := (gMayEx0.objects.filter (fun o => o.zone == .exile && o.owner == p0))[0]!.id
  let gMayExPrompt :=
    gMayEx0.change (.pending (.resolutionChoice p0 (.castDuringResolution (.exileCasts #[p2ExId, p0ExId] 2))))
  let gMayExProposed := mustApply gMayExPrompt p0 (.choosePermanents #[p2ExId])
  let gMayExAfterP2 := mustApply gMayExProposed p2 .concede
  let gNoStashBase :=
    (gMayEx0.createEffect (.permission p0 (.playFromExile p2ExId { player := p0 }) .untilEndOfTurn)
      (cause := some testCause))
  let gNoStashMay :=
    (mustApply gNoStashBase p0 (.cast p2ExId)).change
      (.continuation (.pendingMayCastFromExile (some (p0, #[p2ExId, p0ExId], 1))))
  let gNoStashMayAfterP2 := mustApply gNoStashMay p2 .concede
  let gNoStashCp :=
    (mustApply gNoStashBase p0 (.cast p2ExId)).change
      (.continuation (.pendingFreeCopies (some (p0, #[p2ExId, p0ExId], 5, 1))))
  let gNoStashCpAfterP2 := mustApply gNoStashCp p2 .concede
  let gCp0 := insertObject (insertObject g4 shock p2 .exile) drawDivDef p0 .exile
  let cpP2Id := (gCp0.objects.filter (fun o => o.zone == .exile && o.owner == p2))[0]!.id
  let cpP0Id := (gCp0.objects.filter (fun o => o.zone == .exile && o.owner == p0))[0]!.id
  let gCp2 :=
    gCp0.changes #[
      .pushContinuationFrame {},
      .pending (.resolutionChoice p0 (.castDuringResolution (.freeCopies #[cpP2Id, cpP0Id] 5 1))) ]
  let gCpProposed := mustApply gCp2 p0 (.cast cpP2Id)
  let gCpAfterP2 := mustApply gCpProposed p2 .concede
  mustHold "1a.continuationOrderAndOpenBatchGuards" (mustHold "1a_v_mayEx"
      (gMayExProposed.pendingMayCastFromExile == some (p0, #[p0ExId], 1) &&
       gMayExAfterP2.pending == .resolutionChoice p0 (.castDuringResolution (.exileCasts #[p0ExId] 2)) &&
       gNoStashMayAfterP2.pending == .none)) &&
  mustHold "1.replay" (replayOk #[gMayExAfterP2]) &&
  mustHold "1.replay" (replayOk #[gNoStashMayAfterP2]) &&
  mustHold "1a.continuationOrderAndOpenBatchGuards" (mustHold "1a_v_freeCp"
      ((gCpAfterP2.findObject? cpP0Id).any (·.zone == .exile) &&
       gCpAfterP2.pending == .resolutionChoice p0 (.castDuringResolution (.freeCopies #[cpP2Id, cpP0Id] 5 1)) &&
       gNoStashCpAfterP2.pending == .none)) &&
  mustHold "1.replay" (replayOk #[gCpAfterP2]) &&
  mustHold "1.replay" (replayOk #[gNoStashCpAfterP2])

#guard
  let p1 : PlayerId := ⟨1⟩
  -- 1b. `Leaving.preBatchLegendSnapshotValid`:
  --     (i) `depBid?` excludes post-departure CR 610.3 `returnLinkedExileMoves` batch (`retBid != depBid`);
  --     (ii) `to_ != .battlefield` rejects battlefield-entering zone moves;
  --     (iii) multi-chooser `effCtrls` catches `.legendRuleOff` expiry for a second chooser `p1`:
  let gDepBoundary0 :=
    addPermanent
      (addPermanent (addPermanent (addPermanent g4 legBearDef p0 p0) legBearDef p0 p0) legBearDef p0 p0)
      p2AnchorDef p2 p2
  let p2Banisher := (gDepBoundary0.permanentsOf p2)[0]!
  let p0Banished := ((gDepBoundary0.permanentsOf p0).filter (·.name == legBearDef.name))[2]!
  let gDepBoundary1 :=
    (gDepBoundary0.exileUntilSourceLeaves (some p2Banisher.id) p0Banished (cause := some testCause)).checkSBA
  let gDepBoundaryAfterP2 := mustApply gDepBoundary1 p2 .concede
  -- Direct isolated checks on `depBid?` (`retBid1b != depBid1b` even with `to_ == .graveyard p0`)
  -- and `to_ != .battlefield` (even inside `depBid1b` with `cause == .gameRule .playerLeftGame`):
  let legBid1b := (gDepBoundary1.currentBatch.map Prod.fst).get!
  let depBid1b : BatchId := ⟨legBid1b.raw + 49⟩
  let retBid1b : BatchId := ⟨legBid1b.raw + 50⟩
  let exCard1b := (gDepBoundary1.objects.filter (·.zone == .exile))[0]!
  let eoEx1b := gDepBoundary1.snapshot exCard1b
  let gFakePostDepReturn :=
    (gDepBoundary1.replayEvent ((GameEvent.playerLeftGame gDepBoundary1.turnNumber p2).withBatch depBid1b)).replayEvent
      ((GameEvent.moved gDepBoundary1.turnNumber eoEx1b .exile (.graveyard p0)
        (after := some { eoEx1b with zone := .graveyard p0 })
        (cause := .gameRule .staticAbility)).withBatch retBid1b)
  let gFakeSameBatchBfEnter :=
    (gDepBoundary1.replayEvent ((GameEvent.playerLeftGame gDepBoundary1.turnNumber p2).withBatch depBid1b)).replayEvent
      ((GameEvent.moved gDepBoundary1.turnNumber eoEx1b .exile .battlefield
        (after := some { eoEx1b with zone := .battlefield, controller := some p0, defaultController := some p0 })
        (cause := .gameRule .playerLeftGame)).withBatch depBid1b)
  -- Multi-chooser `effCtrls` (`p0` prompted first, `p1` also recorded in-batch; `p1`'s `.legendRuleOff` expires):
  let gMultiLeg0 :=
    addPermanent
      (addPermanent
        (addPermanent
          (addPermanent (addPermanent g4 legBearDef p0 p0) legBearDef p0 p0)
          legHeroDef p1 p1)
        legHeroDef p1 p1)
      p2AnchorDef p2 p2
  let p1LegIds := ((gMultiLeg0.permanentsOf p1).filter (·.name == legHeroDef.name)).map (·.id)
  let p0LegIds := ((gMultiLeg0.permanentsOf p0).filter (·.name == legBearDef.name)).map (·.id)
  let p2MirrorSrc := (gMultiLeg0.permanentsOf p2)[0]!
  let gMultiLeg1 :=
    gMultiLeg0.createEffect
      (.playerRule p1 .legendRuleOff (.whileSourceOnBattlefield p2MirrorSrc.id))
      (cause := some testCause)
  let multiBid : BatchId := ⟨9459⟩
  let multiStartIdx := gMultiLeg1.events.size
  let gMultiLegPaused :=
    gMultiLeg1.changes #[
      .pushContinuationFrame {},
      .pauseBatch multiBid (some testCause) none (some {
        objects := gMultiLeg1.objects, players := gMultiLeg1.players, effects := gMultiLeg1.activeEffects,
        pending := .chooseLegend p0 legBearDef.name p0LegIds, stack := gMultiLeg1.stack }),
      .pushTask (.work (.closeBatch multiBid multiStartIdx)),
      .pending (.chooseLegend p1 legHeroDef.name p1LegIds),
      .pending (.chooseLegend p0 legBearDef.name p0LegIds) ]
  let gMultiAfterP2 := mustApply gMultiLegPaused p2 .concede
  let item1bOk :=
    mustHold "1b_i_retBatch"
      (gDepBoundary1.preBatchLegendSnapshotValid &&
       gDepBoundaryAfterP2.currentBatch.isSome &&
       !gDepBoundaryAfterP2.preBatchLegendSnapshotValid &&
       !gFakePostDepReturn.preBatchLegendSnapshotValid) &&
    mustHold "1b_ii_toBf"
      (!gFakeSameBatchBfEnter.preBatchLegendSnapshotValid) &&
    mustHold "1b_iii_effCtrls"
      (gMultiLegPaused.preBatchLegendSnapshotValid &&
       gMultiAfterP2.currentBatch.isSome &&
       !gMultiAfterP2.preBatchLegendSnapshotValid)
  mustHold "1b.preBatchLegendSnapshotValid" item1bOk &&
  mustHold "1.replay" (replayOk #[gDepBoundaryAfterP2]) &&
  mustHold "1.replay" (replayOk #[gMultiAfterP2])

#guard
  -- 1c. Explicit priority preservation across `finishAndGrantPriority`, `Trampoline.runUntilIdleOrPrompt`
  --     (`.finishPostCast` & `.proposalScope` unwind), `finishResolutionChoice`, and `Actions.applyAction` sacrifice:
  let gEntryExp0 :=
    (addPermanent (addPermanent g4 legBearDef p0 p0) legBearDef p0 p0).changes #[
      .pushContinuationFrame {},
      .pushTask (.driver (.receivePriority p3)) ]
  let gEntryExpPaused := gEntryExp0.finishAndGrantPriority p0
  let expBearKeep := match gEntryExpPaused.pending with | .chooseLegend _ _ ids => ids[0]! | _ => ⟨999995⟩
  let gEntryExpDone := mustApply gEntryExpPaused p0 (.keepLegend expBearKeep)
  let gPostCastExp :=
    (g4.changes #[
      .pushContinuationFrame {},
      .pushTask (.driver (.receivePriority p3)),
      .pushTask (.work (.gainLife p0 4 (some testCause))),
      .pushTask (.work (.finishPostCast p0 false)) ]).runUntilIdleOrPrompt 0
  -- Illegal resolution-cast reversal unwinding `.proposalScope`: discards speculative `.gainLife p0 9` above scope
  -- while preserving enclosing `.driver (.receivePriority p3)` below scope:
  let revSacSpellDef : CardDef := {
    name := "P45i1 UnpayableSac"
    manaCost := ManaCost.empty
    types := #[.sorcery]
    spellAbility := some { effect := { body := Instruction.gainLifeFixed 1 }, additionalCosts := #[AdditionalCostSpec.mandatory CostSpec.sacrificeCreature] }
  }
  let gRevExp0 := insertObject g4 revSacSpellDef p0 .exile
  let revSpellObj := (gRevExp0.objects.filter (·.zone == .exile))[0]!
  let gRevExpCkpt :=
    gRevExp0.changes #[
      .pushContinuationFrame {},
      .pushTask (.driver (.receivePriority p3)),
      .pushProposalScope p0 (.spell false) ]
  let (gRevExpMoved, revStackId) := gRevExpCkpt.move revSpellObj.id .stack (some p0) (verb := some .cast)
    (cause := some testCause)
  let gRevExpOnStack := gRevExpMoved.putStackEntry p0 revStackId
  let revProp : ProposedSpell := {
    caster := p0, cost := ManaCost.empty, spellId := revStackId
    original := revSpellObj, originalSnapshot := gRevExp0.snapshot revSpellObj
    needsSacrificeOther := true, resolutionCast := true
  }
  let gRevExp1 :=
    (gRevExpOnStack.changes #[
      .proposedSpell (some revProp),
      .pushTask (.work (.gainLife p0 9 (some testCause))),
      .pushTask (.work (.restorePending (.resolutionChoice p0 (.payProposalCost revStackId .sacrificeArtifactOrCreature)))) ]).runUntilIdleOrPrompt 0
  -- `finishResolutionChoice` & resolution-cast sacrifice respecting enclosing `.driver (.receivePriority p3)`:
  let gOuterFra :=
    (g4.changes #[
      .pushContinuationFrame {},
      .pushTask (.driver (.receivePriority p3)) ]).finishResolutionChoice
  let sacCastDef : CardDef := {
    name := "P45i1 AltarRite"
    manaCost := ManaCost.empty
    types := #[.sorcery]
    spellAbility := some { effect := { body := Instruction.gainLifeFixed 1 }, additionalCosts := #[AdditionalCostSpec.mandatory CostSpec.sacrificeArtifactOrCreature] }
  }
  let gSacRes0 :=
    (insertObject (addPermanent g4 bear p0 p0) sacCastDef p0 .exile).changes #[
      .pushContinuationFrame {},
      .pushTask (.driver (.receivePriority p3)) ]
  let sacFodder := (gSacRes0.permanentsOf p0)[0]!.id
  let sacExSpell := (gSacRes0.objects.filter (·.zone == .exile))[0]!.id
  let gSacRes1 := gSacRes0.castAsPartOfResolution p0 sacExSpell
  let gSacRes2 := mustApply (mustApply gSacRes1 p0 .pay) p0 (.sacrifice sacFodder)
  let item1cOk :=
    mustHold "1c_i_entryExp"
      (gEntryExpPaused.queuedPriorityRecipient? == some p3 && gEntryExpDone.priority == p3) &&
    mustHold "1c_ii_postCast"
      ((gPostCastExp.player p0).life == 24 && gPostCastExp.priority == p3) &&
    mustHold "1c_ii_revExp"
      (gRevExp1.proposedSpell.isNone &&
       (gRevExp1.player p0).life == 20 &&
       gRevExp1.priority == p3) &&
    mustHold "1c_iii_outerFraAndSac"
      (gOuterFra.priority == p3 &&
       gSacRes2.stack.size == 1 &&
       gSacRes2.priority == p3)
  mustHold "1c.explicitPriorityPreservation" item1cOk &&
  mustHold "1.replay" (replayOk #[gEntryExpDone]) &&
  mustHold "1.replay" (replayOk #[gPostCastExp]) &&
  mustHold "1.replay" (replayOk #[gRevExp1]) &&
  mustHold "1.replay" (replayOk #[gOuterFra]) &&
  mustHold "1.replay" (replayOk #[gSacRes2])

end Part11G1

end Phase45Item1EventAlignment

section Phase45Item2EventAlignment

namespace Part11G2

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def p3 : PlayerId := ⟨3⟩

private def g4 :=
  (miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })).change
    (.addPlayer { id := p3, name := "Jace" })

-- 2b. Cease-first `Core.expireWhileSourceEffects` `.commandEmblem` ordering & `skipLogIds`,
--     `pre.name` in `Attachments.ceaseEndingCommandEmblemsWhere`, and emblem-chain + exile-path `coDepartingIds`:
private def eqDef2 : CardDef := { name := "P45i2 Eq", types := #[.artifact], subtypes := #[.equipment] }

private def embDef2 : CardDef := { name := "P45i2 RawEmblem", types := #[] }

#guard
  -- 2a. `!seatsExtra` CR 500.7 regular-turn ring resumption after a departed extra-turn team
  --     AND back-to-back 2HG departed-teammate CR 800.4i expiry:
  let cfg2hg2 : StartConfig := {
    seats := #[
      { name := "A0", deck := testRedDeck, teammate := some ⟨1⟩ },
      { name := "A1", deck := testGreenDeck, teammate := some ⟨0⟩ },
      { name := "B0", deck := testRedDeck, teammate := some ⟨3⟩ },
      { name := "B1", deck := testGreenDeck, teammate := some ⟨2⟩ },
      { name := "C0", deck := testRedDeck, teammate := some ⟨5⟩ },
      { name := "C1", deck := testGreenDeck, teammate := some ⟨4⟩ }
    ]
    format := .constructed
    seed := 452
    startingPlayer := some 0
  }
  let g2hg0 : Game :=
    match Start.start cfg2hg2 with
    | .ok g => (keepOpeningHands g 30).advanceStep
    | .error e => panic! e
  let gRing0 := addPermanent (addPermanent g2hg0 bear ⟨0⟩ ⟨0⟩) hero ⟨0⟩ ⟨0⟩
  let ringBuffId := (gRing0.permanentsOf ⟨0⟩).find? (·.name == bear.name) |>.get!.id
  let ringPhasedId := (gRing0.permanentsOf ⟨0⟩).find? (·.name == hero.name) |>.get!.id
  -- Advance across Team A's regular turn (`⟨0⟩ -> ⟨1⟩`) into Team B's EXTRA turn (`⟨2⟩`, `lastRegularTurnSeat == ⟨1⟩`):
  let gTeamBExtra0 :=
    (gRing0.record (GameEvent.extraTurnAdded gRing0.turnNumber ⟨2⟩ (cause := testCause))).startNextTurnAndBegin.startNextTurnAndBegin
  let gTeamBExtra1 :=
    ((gTeamBExtra0.createEffect
        (.layered (.objects #[ringBuffId]) (.ptModify 2 2) (.untilNextTurnOf ⟨2⟩))
        (cause := some testCause)).createEffect
      (.layered (.objects #[ringPhasedId]) (.control ⟨2⟩) .indefinite)
      (cause := some testCause))
  let gTeamBExtraPhased := gTeamBExtra1.phaseOut (gTeamBExtra1.object! ringPhasedId) (cause := some testCause)
  let gTeamBGoneInExtra := mustApply gTeamBExtraPhased ⟨2⟩ .concede
  -- Resuming regular turns from `lastRegularTurnSeat == ⟨1⟩` skips departed Team B (`⟨2⟩, ⟨3⟩`) on the way to `⟨4⟩`:
  -- `!seatsExtra` ensures `.untilNextTurnOf ⟨2⟩` expires AND `ringPhasedId` phases in!
  let gAtTeamC := gTeamBGoneInExtra.startNextTurnAndBegin
  -- Back-to-back 2HG turns (`!sameShared`, Regular -> Extra) for surviving `⟨0⟩` after teammate `⟨1⟩` departed:
  let gBack0 := addPermanent g2hg0 bear ⟨0⟩ ⟨0⟩
  let backBearId := (gBack0.permanentsOf ⟨0⟩)[0]!.id
  let (gA1Gone, _, _) :=
    (gBack0.record (GameEvent.playerLost gBack0.turnNumber ⟨1⟩ .lifeZeroOrLess)).playerLeavesGameCore ⟨1⟩
  let gBack1 :=
    (gA1Gone.createEffect
      (.layered (.objects #[backBearId]) (.ptModify 3 3) (.untilNextTurnOf ⟨1⟩))
      (cause := some testCause)).record
      (GameEvent.extraTurnAdded gA1Gone.turnNumber ⟨0⟩ (cause := testCause))
  let gBackExtra := gBack1.startNextTurnAndBegin
  let item2aOk :=
    gTeamBExtra0.activePlayer == ⟨2⟩ &&
    gTeamBExtra0.lastRegularTurnSeat == ⟨1⟩ &&
    gAtTeamC.activePlayer == ⟨4⟩ &&
    !(gAtTeamC.object! ringPhasedId).status.phasedOut &&
    gAtTeamC.power (gAtTeamC.object! ringBuffId) == 2 &&
    gBackExtra.activePlayer == ⟨0⟩ &&
    gBackExtra.power (gBackExtra.object! backBearId) == 2
  mustHold "2a.seatsExtraAndBackToBack2hg" item2aOk &&
  mustHold "2.replay" (replayOk #[gAtTeamC]) &&
  mustHold "2.replay" (replayOk #[gBackExtra])

#guard
  let maskedEmbDef2 : CardDef := { name := "P45i2 MaskedEmblem", types := #[] }
  let gCeaseFirst0 :=
    insertObject (addPermanent (addPermanent g4 eqDef2 p0 p0) bear p1 p1) embDef2 p0 .command (some p0)
  let cfAnchor := (gCeaseFirst0.permanentsOf p0).find? (·.name == eqDef2.name) |>.get!
  let cfStolen := (gCeaseFirst0.permanentsOf p1)[0]!
  let cfEmb := (gCeaseFirst0.objects.filter (·.zone == .command))[0]!
  let gCeaseFirst1 :=
    ((gCeaseFirst0.createEffect
      (.gameRule (.commandEmblem cfEmb.id) (.whileSourceOnBattlefield cfAnchor.id))
      (cause := some testCause)).createEffect
      (.layered (.objects #[cfStolen.id]) (.control p0) (.whileSourceOnBattlefield cfAnchor.id))
      (cause := some testCause))
  let preCfIdx := gCeaseFirst1.events.size
  let (gCeaseFirstAfter, _) := gCeaseFirst1.move cfAnchor.id .exile none (cause := some testCause)
  let cfSlice := gCeaseFirstAfter.events.extract preCfIdx gCeaseFirstAfter.events.size
  let cfEmbCeasedPos? := cfSlice.findIdx? fun ev =>
    match ev.change with | .rules (.zone (.ceasedToExist eo)) => eo.id == some cfEmb.id | _ => false
  let cfCtrlExpPos? := cfSlice.findIdx? fun ev =>
    match ev.change with
    | .rules (.continuousEffect (.expired _ (some (.layered _ (.control _) _)))) => true
    | _ => false
  let gPreName0 := insertObject g4 embDef2 p0 .command (some p0)
  let pnEmb := (gPreName0.objects.filter (·.zone == .command))[0]!
  let gPreName1 :=
    ((gPreName0.createEffect
      (.gameRule (.commandEmblem pnEmb.id) .untilEndOfTurn) (cause := some testCause)).createEffect
      (.layered (.objects #[pnEmb.id]) (.copy maskedEmbDef2) .untilEndOfTurn)
      (cause := some testCause))
  let prePnLog := gPreName1.log.size
  let gPreNameAfter := gPreName1.clearEOT
  let pnLogs := gPreNameAfter.log.extract prePnLog gPreNameAfter.log.size
  -- Emblem-chain + exile-path `coDepartingIds`: `srcB` -> `.commandEmblem embChain` -> `.whileInZone embChain .command` on `coEqC`:
  let gP3Gone2 := mustApply g4 p3 .concede
  let anchorBDef : CardDef := { name := "P45i2 SrcHost", types := #[.creature], power := some (.fixed 2), toughness := some (.fixed 2) }
  let gChain0 :=
    insertObject
      (addPermanent (addPermanent gP3Gone2 anchorBDef p0 p3) eqDef2 p0 p3)
      embDef2 p0 .command (some p0)
  let srcB := (gChain0.objects.filter (fun o => o.zone == .battlefield && o.name == anchorBDef.name))[0]!
  let coEqC := (gChain0.objects.filter (fun o => o.zone == .battlefield && o.name == eqDef2.name))[0]!
  let embChain := (gChain0.objects.filter (·.zone == .command))[0]!
  let gChain1 :=
    (((((gChain0.createEffect
        (.layered (.objects #[srcB.id]) (.control p0) .untilEndOfTurn)
        (cause := some testCause)).createEffect
        (.gameRule (.commandEmblem embChain.id) (.whileSourceOnBattlefield srcB.id))
        (cause := some testCause)).createEffect
        (.layered (.objects #[coEqC.id]) (.control p0) (.whileInZone embChain.id .command))
        (cause := some testCause)).record
        (GameEvent.attached gChain0.turnNumber (gChain0.snapshot coEqC) srcB.id (cause := testCause))).createEffect
        (.layered (.objects #[coEqC.id]) (.copy hero) (.whileSourceOnBattlefield srcB.id))
        (cause := some testCause))
  let preChainLog := gChain1.log.size
  let gChainAfter := gChain1.clearEOT
  let chainLogs := gChainAfter.log.extract preChainLog gChainAfter.log.size
  let item2bOk :=
    mustHold "2b_i"
      (match cfEmbCeasedPos?, cfCtrlExpPos? with | some cIdx, some eIdx => cIdx < eIdx | _, _ => false) &&
    mustHold "2b_ii"
      (pnLogs.any (· == s!"{maskedEmbDef2.name} ends") &&
       !pnLogs.any (· == s!"{embDef2.name} ends")) &&
    mustHold "2b_iii"
      ((gChainAfter.followMovedToZone? srcB.id (· == .exile)).isSome &&
       (gChainAfter.followMovedToZone? coEqC.id (· == .exile)).isSome &&
       !chainLogs.any (fun s => s.contains "is no longer a copy") &&
       !chainLogs.any (fun s => s.contains "becomes unattached"))
  mustHold "2b.ceaseFirstEmblemAndCoDepartingChain" item2bOk &&
  mustHold "2.replay" (replayOk #[gCeaseFirstAfter]) &&
  mustHold "2.replay" (replayOk #[gPreNameAfter]) &&
  mustHold "2.replay" (replayOk #[gChainAfter])

#guard
  -- 2c. Owned-not-controlled `.command` emblem departure + CR 506.4 / CR 701.54a cease-pass reconciliation,
  --     CR 114.3 `"Elspeth emblem"`, and non-expired multi-entry `.playFromExile` permissions:
  let gOwnCmd0 :=
    insertObject (addPermanent g4 bear p1 p1) embDef2 p2 .command (some p0)
  let ringAtkBear := (gOwnCmd0.permanentsOf p1)[0]!
  let ownEmb := (gOwnCmd0.objects.filter (·.zone == .command))[0]!
  let gOwnCmd1 :=
    (((gOwnCmd0.createEffect
      (.layered (.objects #[ringAtkBear.id]) (.control p0) (.whileInZone ownEmb.id .command))
      (cause := some testCause)).record
      (GameEvent.attacked gOwnCmd0.turnNumber p0 (gOwnCmd0.snapshot ringAtkBear) p1)).record
      (GameEvent.ringTempted gOwnCmd0.turnNumber p0 (some ringAtkBear.id) 1 (cause := some testCause)))
  let gOwnCmdAfterP2 := mustApply gOwnCmd1 p2 .concede
  -- CR 114.3 `"Elspeth emblem"` (`types == #[]`):
  let gElsSrc := addPermanent g4 eqDef2 p0 p0
  let elspethAbSrc := (gElsSrc.permanentsOf p0).back!
  let (gEls0, _) :=
    gElsSrc.putStackAbility elspethAbSrc p0
      (abilityEffect := some {
        body := .create (.emblem .you { staticAbilities := #[StaticAbility.creaturesYouControlGetAndHave 2 2 #[Keyword.flying]] })
      })
  let gElsResolved := mustApply (mustApply (mustApply (mustApply gEls0 p0 .pass) p1 .pass) p2 .pass) p3 .pass
  let elsEmb? := gElsResolved.objects.find? (fun o => o.zone == .command && o.name == s!"{elspethAbSrc.name} Emblem")
  -- Multi-entry `.playFromExile` (`p0` free `.untilNextTurnOf p0` + later `p1` non-free `.untilEndOfTurn`):
  let gMultiPerm0 := insertObject g4 bear p1 .exile
  let sharedExId := (gMultiPerm0.objects.filter (·.zone == .exile))[0]!.id
  let gMultiPerm1 :=
    ((gMultiPerm0.createEffect
      (.permission (some p0) (.playFromExile sharedExId { player := p0, withoutManaCost := true }) (.untilNextTurnOf p0))
      (cause := some testCause)).createEffect
      (.permission (some p1) (.playFromExile sharedExId { player := p1 }) .untilEndOfTurn)
      (cause := some testCause))
  let bothPlayersPermitted :=
    gMultiPerm1.mayPlayFromExile p0 (gMultiPerm1.object! sharedExId) &&
    gMultiPerm1.mayPlayFromExile p1 (gMultiPerm1.object! sharedExId) &&
    (gMultiPerm1.playPermissionFor? p0 (gMultiPerm1.object! sharedExId)).any (·.withoutManaCost) &&
    (gMultiPerm1.playPermissionFor? p1 (gMultiPerm1.object! sharedExId)).all (!·.withoutManaCost)
  let preEotPermLog := gMultiPerm1.log.size
  let gMultiPermAfterEot := gMultiPerm1.clearEOT
  let eotPermLogs := gMultiPermAfterEot.log.extract preEotPermLog gMultiPermAfterEot.log.size
  let preNextTurnPermLog := gMultiPermAfterEot.log.size
  let gMultiPermAllExpired := gMultiPermAfterEot.expireUntilTurnCommandEffects p0
  let nextTurnPermLogs := gMultiPermAllExpired.log.extract preNextTurnPermLog gMultiPermAllExpired.log.size
  -- Off-zone `(g.findObject? id).isNone` fallback excludes `.expired` permission entries:
  let gOffPerm0 :=
    ((gMultiPerm0.createEffect
      (.permission (some p0) (.playFromExile sharedExId { player := p0, withoutManaCost := true }) .untilEndOfTurn)
      (cause := some testCause)).clearEOT).createEffect
      (.permission (some p0) (.playFromExile sharedExId { player := p0, withoutManaCost := false }) (.untilNextTurnOf p0))
      (cause := some testCause)
  let (gOffPermMoved, _) := gOffPerm0.move sharedExId (.hand p1) none (cause := some testCause)
  let item2cOk :=
    (gOwnCmdAfterP2.findObject? ownEmb.id).isNone &&
    gOwnCmdAfterP2.controllerOf (gOwnCmdAfterP2.object! ringAtkBear.id) == some p1 &&
    !(gOwnCmdAfterP2.object! ringAtkBear.id).status.attacking &&
    (gOwnCmdAfterP2.player p0).ringBearerId == none &&
    elsEmb?.any (fun emb => emb.printed.types.isEmpty && !Game.representedByCard emb) &&
    bothPlayersPermitted &&
    gMultiPermAfterEot.mayPlayFromExile p0 (gMultiPermAfterEot.object! sharedExId) &&
    !gMultiPermAfterEot.mayPlayFromExile p1 (gMultiPermAfterEot.object! sharedExId) &&
    !eotPermLogs.any (· == s!"{bear.name} can no longer be played from exile") &&
    nextTurnPermLogs.any (· == s!"{bear.name} can no longer be played from exile") &&
    (gOffPermMoved.playPermissionEntriesOf sharedExId).size == 1 &&
    (gOffPermMoved.playPermissionEntriesOf sharedExId).all (fun (_, _, perm, _) => !perm.withoutManaCost)
  mustHold "2c.ownedCommandElspethAndMultiPlayPerm" item2cOk &&
  mustHold "2.replay" (replayOk #[gOwnCmdAfterP2]) &&
  mustHold "2.replay" (replayOk #[gElsResolved]) &&
  mustHold "2.replay" (replayOk #[gMultiPermAllExpired]) &&
  mustHold "2.replay" (replayOk #[gOffPermMoved])

end Part11G2

end Phase45Item2EventAlignment

section Phase45Item3EventAlignment

namespace Part11G3

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def g3 := miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })

-- `.created` with non-token `bear` (`adjustTokenCardDef`) + `printed := none` `toCardDef` fallback:
private def _h33 := g3.createOneToken p0 bear (cause := some testCause)
private def gTokCard0 := _h33.1
private def tokFromBear := _h33.2

private def synthId : ObjectId := ⟨gTokCard0.nextObjectId + 10⟩

private def synthEo : EventObject := {
  id := some synthId
  name := "P45i3 SynthSpirit"
  owner := p0
  controller := some p0
  defaultController := some p0
  zone := .battlefield
  token := true
  types := #[.creature]
  power := some 3
  toughness := some 3
  printed := none
}

private def gSynthCreated :=
  gTokCard0.record (GameEvent.created gTokCard0.turnNumber p0 synthEo (cause := testCause))

#guard
  -- 3a. `EngineChange.materializeObject` `isInitial`:
  --     (i) unmaterialized ETB replacement lookahead `ReplacementId.object` (`⟨99999⟩`) does NOT poison later `addPermanent`;
  --     (ii) `.payWard` `.sacrificePermanents` `chosen`, `.surveilMoveLoop` `remainingGy`, and `WorkStep` task frames:
  let lookRid : ReplacementId := { kind := .entersWithExtraCounters, object := some ⟨99999⟩ }
  let gLook0 :=
    g3.changes #[
      .replacementOrder #[lookRid],
      .pending (.chooseReplacement p0 #[lookRid]),
      .pending .none,
      .replacementOrder #[] ]
  let preLookIdx := gLook0.events.size
  let gLook1 := addPermanent gLook0 bear p0 p0
  let freshAfterLookId := (gLook1.permanentsOf p0)[0]!.id
  let gWardRef0 := quiet (addPermanent g3 bear p0 p0)
  let wardObj := (gWardRef0.permanentsOf p0)[0]!
  let gWardRef1 :=
    (gWardRef0.changes #[
      .pending (.payWard p0 ⟨1⟩ (CostSpec.sacrificePermanents 2) #[wardObj.id]),
      .pending .none ]).change (.materializeObject wardObj)
  let gSurvRef0 := quiet g3
  let survLibId := (gSurvRef0.player p0).library[0]!
  let survLibObj := gSurvRef0.object! survLibId
  let gSurvRef1 :=
    (gSurvRef0.changes #[
      .pushContinuationFrame {},
      .pushTask (.work (.surveilMoveLoop p0 #[survLibId] (some testCause))),
      .popTask ]).change (.materializeObject survLibObj)
  let gMaxTs0 := quiet (addPermanent g3 bear p0 p0)
  let tsPerm := (gMaxTs0.permanentsOf p0)[0]!
  let hiTsSnapObj : GameObject := {
    id := ⟨1⟩, printed := bear, owner := p0, zone := .battlefield, timestamp := tsPerm.timestamp + 500
  }
  let gMaxTs1 :=
    (gMaxTs0.changes #[
      .pushContinuationFrame {},
      .pushTask (.work (.destroyPermanent ⟨1⟩ (some testCause) (some #[hiTsSnapObj]))),
      .popTask ]).change (.materializeObject tsPerm)
  let item3aOk :=
    gLook1.objectZoneAndPhasedOutAt? freshAfterLookId preLookIdx == none &&
    gWardRef1.objectZoneAndPhasedOutAt? wardObj.id 0 == some (.battlefield, false) &&
    gSurvRef1.objectZoneAndPhasedOutAt? survLibId 0 == some (.library p0, false) &&
    gMaxTs1.objectZoneAndPhasedOutAt? tsPerm.id 0 == some (.battlefield, false)
  -- 3b. Post-`bound` `eventObjectIsLiveSubject` guards, `EventObject.defaultController` preservation,
  --     and `.created` / `missingObjs` `adjustTokenCardDef` & `toCardDef` parity:
  let (gDeadTok0, deadTok) := g3.createOneToken p0 bear (extraCounters := #[(.plusOnePlusOne, 3)]) (cause := some testCause)
  let deadSnapWithCounters := gDeadTok0.snapshot (gDeadTok0.object! deadTok.id)
  let gDeadTokGone := gDeadTok0.ceaseToExist deadTok.id (cause := some testCause)
  let deadBoundIdx := gDeadTokGone.events.size
  let gDeadTokPostTrig :=
    gDeadTokGone.record
      (GameEvent.rules gDeadTokGone.turnNumber
        (.triggerQueue (.triggered deadSnapWithCounters p0 default ⟨1⟩))
        testCause)
  -- `EventObject.defaultController` preserved across temporary `.control p1`:
  let gDefCtrl0 := addPermanent g3 bear p0 p0
  let dcBear := (gDefCtrl0.permanentsOf p0)[0]!
  let gDefCtrlStolen :=
    gDefCtrl0.createEffect (.layered (.objects #[dcBear.id]) (.control p1) .untilEndOfTurn)
      (cause := some testCause)
  let stolenSnap := gDefCtrlStolen.snapshot (gDefCtrlStolen.object! dcBear.id)
  let (gDefCtrlExiled, _) := gDefCtrlStolen.move dcBear.id .exile none (cause := some testCause)
  let gDefCtrlAfterEot := gDefCtrlExiled.clearEOT
  let lkiAfterEotObj := Game.damageSourceObjectFromLki stolenSnap
  let replayedTokCard := Game.replayEvents gTokCard0.events
  let item3bOk :=
    gDeadTokPostTrig.objectZoneAndPhasedOutAt? deadTok.id deadBoundIdx == none &&
    gDeadTokPostTrig.objectCounterCountAt deadTok.id .plusOnePlusOne deadBoundIdx == 0 &&
    stolenSnap.controller == some p1 &&
    stolenSnap.defaultController == some p0 &&
    lkiAfterEotObj.defaultController == some p0 &&
    gDefCtrlAfterEot.controllerOf lkiAfterEotObj == some p1 &&
    gDefCtrl0.controllerOf (gDefCtrl0.object! dcBear.id) == some p0 &&
    (replayedTokCard.object! tokFromBear.id).printed.isToken &&
    (gSynthCreated.findObject? synthId).any (fun o =>
      o.name == "P45i3 SynthSpirit" && o.printed.isToken && gSynthCreated.isCreature o)
  mustHold "3a.isInitialMaterializeLookaheadAndPayloads" item3aOk &&
  mustHold "3.replay" (replayOk #[gLook1]) &&
  mustHold "3b.liveSubjectDefaultCtrlAndCreatedToken" item3bOk &&
  mustHold "3.replay" (replayOk #[gDeadTokPostTrig]) &&
  mustHold "3.replay" (replayOk #[gDefCtrlAfterEot]) &&
  mustHold "3.replay" (replayOk #[gTokCard0])

#guard
  let gSynthCeased := gSynthCreated.ceaseToExist synthId (cause := some testCause)
  -- 3c. Batch-end `Phasing.phaseOutPermanentsLoop` CR 800.4c / CR 702.26b reconciliation,
  --     hoisted general `phaseOutBatchStartIdx` across non-phasing rules events,
  --     and pre-log `.powerUpsForbidden` + inverted `extraTurns` reconstruction:
  let gP2Gone3 := mustApply g3 p2 .concede
  let srcArtDef : CardDef := { name := "P45i3 Anchor", types := #[.artifact] }
  let gPhCo0 := addPermanent (addPermanent gP2Gone3 srcArtDef p0 p0) bear p0 p2
  let phAnchorA := (gPhCo0.permanentsOf p0).find? (·.name == srcArtDef.name) |>.get!
  let phDepB := (gPhCo0.objects.filter (fun o => o.zone == .battlefield && o.name == bear.name))[0]!
  let gPhCo1 :=
    gPhCo0.createEffect
      (.layered (.objects #[phDepB.id]) (.control p0) (.whileSourceOnBattlefield phAnchorA.id))
      (cause := some testCause)
  -- Simultaneous phase-out of `[phAnchorA, phDepB]`: both stay phased out on `.battlefield`!
  let gPhBothOut :=
    gPhCo1.phaseOutPermanents #[gPhCo1.object! phAnchorA.id, gPhCo1.object! phDepB.id] (cause := some testCause)
  -- Also if `phDepB` is ALREADY phased out and `phAnchorA` leaves `.battlefield`, CR 702.26b keeps `phDepB` phased out!
  let gPhAlreadyB := gPhCo1.phaseOut (gPhCo1.object! phDepB.id) (cause := some testCause)
  let (gPhAfterAnchorExile, _) := gPhAlreadyB.move phAnchorA.id .exile none (cause := some testCause)
  -- Hoisted `phaseOutBatchStartIdx` stepping back across an earlier same-batch `.continuousEffect (.expired ..)` event:
  let gBatchIdx0 := addPermanent g3 bear p1 p1
  let biStolen := (gBatchIdx0.permanentsOf p1)[0]!
  let gBatchIdx1 :=
    gBatchIdx0.createEffect
      (.layered (.objects #[biStolen.id]) (.control p0) .untilEndOfTurn)
      (cause := some testCause)
  let ctrlEid := gBatchIdx1.activeEffects.back!.1
  let gBatchIdxOut :=
    gBatchIdx1.withBatch (some testCause) fun g =>
      let g := g.expireEffectById ctrlEid (reconcileControl := false) (cause := some testCause)
      g.phaseOut (g.object! biStolen.id) (cause := some testCause) (reconcile := false)
  let gBatchIdxAfterP1 := gBatchIdxOut.phaseInControlled p1
  let gBatchIdxAfterP0 := gBatchIdxAfterP1.phaseInControlled p0
  -- Pre-log `.powerUpsForbidden` solo extra turn + inverted `.extraTurnAdded`:
  let gSoloEx0 := addPermanent gP2Gone3 bear p0 p0
  let soloPhId := (gSoloEx0.permanentsOf p0)[0]!.id
  let gSoloEx1 :=
    ((gSoloEx0.createEffect (.layered (.objects #[soloPhId]) (.control p2) .indefinite)
        (cause := some testCause)).phaseOut (gSoloEx0.object! soloPhId) (cause := some testCause)).record
      (GameEvent.extraTurnAdded gSoloEx0.turnNumber p1
        (rule? := some (.player (.forbidAbilityActivation .any .powerUp))) (cause := testCause))
  -- Advance onto `p1`'s extra turn (`lastRegularTurnSeat == p0`, `powerUpsForbidden == true`, `extraTurns == #[]`):
  let gInP1SoloExtra := gSoloEx1.startNextTurnAndBegin
  -- Wipe pre-log events (`quiet`), add an extra turn for `p0` post-`quiet`, then end `p1`'s pre-log extra turn ->
  -- `p0` takes the post-`quiet` extra turn while `soloPhId` (`p2`-controlled) stays phased out because `p1`'s turn was EXTRA!
  let gQuietPreExtra :=
    (((quiet gInP1SoloExtra).record (GameEvent.stepBegan gInP1SoloExtra.turnNumber .precombatMain p1)).record
      (GameEvent.extraTurnAdded gInP1SoloExtra.turnNumber p0 (cause := testCause))).startNextTurnAndBegin
  -- After `p0`'s extra turn ends, regular turns resume from `lastRegularTurnSeat == p0` -> `p1`'s REGULAR turn!
  let gAfterP0ExtraToP1Reg := gQuietPreExtra.startNextTurnAndBegin
  -- After `p1`'s regular turn ends, `p1 -> p2 (departed!) -> p0` phases in `soloPhId`!
  let gAfterP1RegToP0 := gAfterP0ExtraToP1Reg.startNextTurnAndBegin
  let item3cOk :=
    (gPhBothOut.object! phAnchorA.id).status.phasedOut &&
    (gPhBothOut.object! phDepB.id).zone == .battlefield &&
    (gPhBothOut.object! phDepB.id).status.phasedOut &&
    (gPhAfterAnchorExile.object! phDepB.id).zone == .battlefield &&
    (gPhAfterAnchorExile.object! phDepB.id).status.phasedOut &&
    (gBatchIdxAfterP1.object! biStolen.id).status.phasedOut &&
    !(gBatchIdxAfterP0.object! biStolen.id).status.phasedOut &&
    gQuietPreExtra.activePlayer == p0 &&
    (gQuietPreExtra.object! soloPhId).status.phasedOut &&
    gAfterP0ExtraToP1Reg.activePlayer == p1 &&
    (gAfterP0ExtraToP1Reg.object! soloPhId).status.phasedOut &&
    gAfterP1RegToP0.activePlayer == p0 &&
    !(gAfterP1RegToP0.object! soloPhId).status.phasedOut
  mustHold "3c.batchEndPhasingAndPreLogExtraTurns" item3cOk &&
  mustHold "3.replay" (replayOk #[gPhBothOut]) &&
  mustHold "3.replay" (replayOk #[gPhAfterAnchorExile]) &&
  mustHold "3.replay" (replayOk #[gBatchIdxAfterP0]) &&
  mustHold "3.replay" (replayOk #[gInP1SoloExtra]) &&
  mustHold "3.replay" (replayOk #[gSynthCeased])

end Part11G3

end Phase45Item3EventAlignment

section Phase45Item4EventAlignment

namespace Part11G4

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def g3 := miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })

private def loneArtDef : CardDef := { name := "P45i4 LoneCog", types := #[.artifact] }

-- 4c. Disjoint combined activation costs (`needsSacrificeOther`, `.crew`, `.sacrificeEquipmentAttachedToSource`)
--     and stack-resolved `ManaSpendRestriction` parity in `Interpreter`:
private def sacComboEnchDef : CardDef := {
  name := "P45i4 DoubleSacEnch"
  types := #[.enchantment]
  activatedAbilities := #[
    { cost := CostSpec.ofItems #[.sacrifice (.exact 1) (.filter (.all #[.otherThan .this, .any #[.hasType .creature, .hasType .artifact]])), .sacrifice (.exact 1) (.filter (.all #[.otherThan .this, .hasType .creature]))]
      effect := Effect.gainLife 2 }
  ]
}

private def gDoubleSacOne := addPermanent (addPermanent g3 sacComboEnchDef p0 p0) bear p0 p0

private def dsEnchObj1 := (gDoubleSacOne.permanentsOf p0).find? (·.name == sacComboEnchDef.name) |>.get!

#guard
  -- 4a. CR 601.2h `Casting.preferredManaTap` tap-cost reservation & CR 302.6 live tap-mana partitioning:
  let dork22Def : CardDef := {
    creature "P45i4 ElfDork" ManaCost.empty #[.elf, .druid] 2 2 with
    activatedAbilities := #[ActivatedAbility.manaAbility (.sequence #[(.colored .green, .const 1)])]
  }
  let crew1ManaVehDef : CardDef := {
    name := "P45i4 ManaSkiff"
    types := #[.artifact]
    subtypes := #[.vehicle]
    power := some (.fixed 4)
    toughness := some (.fixed 4)
    activatedAbilities := #[
      { cost := CostSpec.ofItems #[.mana (ManaCost.ofGeneric 1), .tapObjects (.totalPowerAtLeast (.const 2)) (.all #[.otherThan .this, .hasType .creature, .tapped false, .controlledBy .you])], effect := Effect.gainLife 2 },
      { cost := CostSpec.ofItems #[.tapObjects (.totalPowerAtLeast (.const 2)) (.all #[.otherThan .this, .hasType .creature, .tapped false, .controlledBy .you])], effect := Effect.gainLife 1 }
    ]
  }
  -- `dork22Def` added BEFORE `forest` (`dork22Def` is first in `manaSourcesForProposed`, and SOLE crew-2 pilot):
  -- `preferredManaTap` / `Agent.choose` MUST tap `forest` so `dork22Def` remains untapped for `Crew 2`!
  let gPref0 := addPermanent (addPermanent (addPermanent g3 crew1ManaVehDef p0 p0) dork22Def p0 p0) forest p0 p0
  let prefVehId := (gPref0.permanentsOf p0).find? (·.name == crew1ManaVehDef.name) |>.get!.id
  let prefDorkId := (gPref0.permanentsOf p0).find? (·.name == dork22Def.name) |>.get!.id
  let prefForestId := (gPref0.permanentsOf p0).find? (·.name == forest.name) |>.get!.id
  let gPrefProp := mustApply gPref0 p0 (.activate prefVehId 0)
  let agentPreservesPilot :=
    match Agent.choose gPrefProp p0 with
    | some (.tapForMana id (.colored .green)) => id == prefForestId
    | _ => false
  let gPrefDone :=
    mustApply
      (mustApply (mustApply gPrefProp p0 (.tapForMana prefForestId (.colored .green))) p0 .pay)
      p0 (.choosePermanents #[prefDorkId])
  -- Summoning-sick `dork22Def` (`!canTapForPlainMana`) prioritized ahead of live `dork22Def` (`canTapForPlainMana`) for `Crew 2`:
  let gSickPart0 := addSickPermanent (addPermanent (addPermanent g3 crew1ManaVehDef p0 p0) dork22Def p0 p0) dork22Def p0 p0
  let spVehId := (gSickPart0.permanentsOf p0).find? (·.name == crew1ManaVehDef.name) |>.get!.id
  let spDorks := (gSickPart0.permanentsOf p0).filter (·.name == dork22Def.name)
  let liveDork := spDorks[0]!
  let sickDork := spDorks[1]!
  let gSickCrewProp := mustApply gSickPart0 p0 (.activate spVehId 1)
  let defaultPicksSickDork :=
    match gSickCrewProp.defaultChoiceAction p0 (.payProposalCost spVehId (.crew gSickCrewProp.proposedSpell.get!.spellId 2)) with
    | .choosePermanents ids => ids == #[sickDork.id]
    | _ => false
  let gSickCrewDone := mustApply gSickCrewProp p0 (.choosePermanents #[sickDork.id])
  -- Under-powered (`1/1` for `Crew 2`) and under-sized (`1` artifact for `.tapTwoUntappedArtifacts`) rejected by `Agent.chooseActivate`:
  let tiny11Def : CardDef := creature "P45i4 Tiny11" ManaCost.empty #[.scout] 1 1
  let tapTwoArtDef : CardDef := {
    name := "P45i4 TwoArtEngine"
    types := #[.enchantment]
    activatedAbilities := #[
      { cost := CostSpec.ofItems #[.tapObjects (.exact 2) (.all #[.hasType .artifact, .tapped false, .controlledBy .you])], effect := Effect.gainLife 2 }
    ]
  }
  let gUnderCrew := mustApply (mustApply (addPermanent (addPermanent g3 crew1ManaVehDef p0 p0) tiny11Def p0 p0) p0 .pass) p1 .pass
  let gUnderTapTwo := mustApply (mustApply (addPermanent (addPermanent g3 tapTwoArtDef p0 p0) loneArtDef p0 p0) p0 .pass) p1 .pass
  let underRejected :=
    (match Agent.choose gUnderCrew p0 with | some (.activate _ _) => false | _ => true) &&
    (match Agent.choose gUnderTapTwo p0 with | some (.activate _ _) => false | _ => true)
  let item4aOk :=
    agentPreservesPilot &&
    gPrefDone.stack.size == 1 &&
    gSickPart0.canTapForPlainMana p0 liveDork &&
    !gSickPart0.canTapForPlainMana p0 sickDork &&
    defaultPicksSickDork &&
    gSickCrewDone.stack.size == 1 &&
    underRejected
  mustHold "4a.preferredManaTapAndLiveSickPartition" item4aOk &&
  mustHold "4.replay" (replayOk #[gPrefDone]) &&
  mustHold "4.replay" (replayOk #[gSickCrewDone])

#guard
  -- 4b. Stack-resolved permanent & stack-copy `Event.castEventBound == 0`,
  --     nested mana `targetProposalCheckpoint?`, and nested-stack `.clearProposalScope` abort cleanup:
  let treasureTokDef4 : CardDef := {
    name := "Treasure"
    types := #[.artifact]
    subtypes := #[.treasure]
    isToken := true
    activatedAbilities := #[{
      cost := CostSpec.ofItems #[.tapSelf, .sacrifice (.exact 1) .self]
      effect := { Effect.addMana #[.colorless] with }
    }]
  }
  let morphDef4 : CardDef := { bear with name := "P45i4 MorphBear", keywords := #[.morph (CostSpec.ofGeneric 1)] }
  let gMorphCast0 :=
    ((insertObject (addPermanent (addPermanent g3 treasureTokDef4 p0 p0) treasureTokDef4 p0 p0)
        morphDef4 p0 (.hand p0)).addMana p0 .colorless 2)
  let trs4 := (gMorphCast0.permanentsOf p0).filter (·.name == treasureTokDef4.name)
  let handMorphId := (gMorphCast0.player p0).hand.back!
  -- Cast `morphDef4` face-down spending Treasure #0 (`{3}` morph cast cost = `{2}` in pool + `{C}` from Treasure #0):
  let gMorphCast1 := mustApply (mustApply gMorphCast0 p0 (.cast handMorphId)) p0 (.announceAlternativeCast true)
  let stackMorphId := gMorphCast1.proposedSpell.get!.spellId
  let gMorphCast2 : Game :=
    match gMorphCast1.activateManaAbility p0 trs4[0]!.id 0 #[.colorless] with
    | .ok g => g
    | .error e => panic! e
  let gMorphOnStack := mustApply gMorphCast2 p0 .pay
  let gMorphResolved := mustApply (mustApply (mustApply gMorphOnStack p0 .pass) p1 .pass) p2 .pass
  let bfMorphObj := (gMorphResolved.permanentsOf p0).find? (·.status.faceDown) |>.get!
  -- Copy a spell on the stack (`StackObjectEvent.copied`) -> `castEventBound == 0`:
  let copySnapEo : EventObject := {
    id := some ⟨gMorphResolved.nextObjectId + 20⟩
    name := shock.name, owner := p0, controller := some p0, zone := .stack
    isCopy := true, types := #[.instant], printed := some shock
  }
  let gWithStackCopy :=
    gMorphResolved.record
      (GameEvent.rules gMorphResolved.turnNumber
        (.stackObject (.copied stackMorphId copySnapEo p0))
        testCause)
  mustHold "4b.castEventBoundAndNestedCheckpoints" (mustHold "4b_i"
      (bfMorphObj.id != stackMorphId &&
       GameEvent.castEventBound gMorphResolved.events stackMorphId < gMorphResolved.events.size &&
       GameEvent.castEventBound gMorphResolved.events bfMorphObj.id == 0 &&
       GameEvent.castEventBound gWithStackCopy.events copySnapEo.id.get! == 0)) &&
  mustHold "4.replay" (replayOk #[gMorphResolved]) &&
  mustHold "4.replay" (replayOk #[gWithStackCopy])

#guard
  -- Nested mana `targetProposalCheckpoint?` & nested-stack no-rewind abort cleanup + third-party `rewindAbortedProp`:
  let sacSelfAbDef : CardDef := {
    name := "P45i4 SacPod"
    types := #[.artifact]
    activatedAbilities := #[
      { cost := CostSpec.ofItems #[.mana (ManaCost.ofGeneric 1)], effect := Effect.gainLife 2 }
    ]
  }
  let pickManaDef : CardDef := {
    name := "P45i4 SacOtherMana"
    types := #[.artifact]
    activatedAbilities := #[
      { cost := CostSpec.ofItems #[.sacrifice (.exact 1) (.filter (.all #[.otherThan .this, .any #[.hasType .creature, .hasType .artifact]]))]
        effect := { Effect.addMana #[.colorless] with } }
    ]
  }
  let gNested0 := addPermanent (addPermanent (addPermanent g3 sacSelfAbDef p0 p0) pickManaDef p0 p0) bear p0 p0
  let sacPodId := (gNested0.permanentsOf p0).find? (·.name == sacSelfAbDef.name) |>.get!.id
  let pickManaId := (gNested0.permanentsOf p0).find? (·.name == pickManaDef.name) |>.get!.id
  let gNestedOuter := mustApply gNested0 p0 (.activate sacPodId 0)
  let outerCkptEvSize := (gNestedOuter.currentProposalCheckpoint?.map (·.eventsSize)).getD 999999
  let (gNestedSacMoved, _) :=
    gNestedOuter.move sacPodId (.graveyard p0) none (verb := some .sacrifice)
      (actor := some p0) (cause := some (.costPayment .sacrifice p0 (some pickManaId)))
  let gNestedManaOpen :=
    gNestedSacMoved.changes #[
      .pushProposalScope p0 (.manaAbility gNestedSacMoved.pending),
      .beginProposalAction (.manaAbility (some pickManaId)) ]
  let nestedUsesOuterCkpt :=
    gNestedManaOpen.isNestedManaProposalScope &&
    (gNestedManaOpen.targetProposalCheckpoint?.map (·.eventsSize)) == some outerCkptEvSize &&
    gNestedManaOpen.sourceRemovedByCostSince p0 sacPodId outerCkptEvSize &&
    gNestedManaOpen.sourceStillPayable gNestedManaOpen.proposedSpell.get!
  let gNestedAbortedByP0 := mustApply gNestedManaOpen p0 .concede
  -- Third-party `p2` departure while `p0` is at `.chooseAdditionalCost p0` (formerly shadowed `clearProp` arm):
  let altSacSpellDef : CardDef := {
    name := "P45i4 AltCostBolt"
    manaCost := ManaCost.ofColor .red
    types := #[.sorcery]
    spellAbility := some { effect := { body := Instruction.gainLifeFixed 2 }, additionalCosts := #[AdditionalCostSpec.mandatory (CostSpec.sacrificeArtifactOrCreatureOrPayGeneric 2)] }
  }
  let gAltRew00 := insertObject (addPermanent g3 bear p0 p0) altSacSpellDef p2 .exile
  let altExId := (gAltRew00.objects.filter (·.zone == .exile))[0]!.id
  let gAltRew0 :=
    gAltRew00.createEffect
      (.permission (some p0) (.playFromExile altExId { player := p0, withoutManaCost := true }) .untilEndOfTurn)
      (cause := some testCause)
  let gAltProposed := mustApply gAltRew0 p0 (.cast altExId)
  let atChooseAltCost := gAltProposed.pending == .chooseAdditionalCost p0
  let gAltAfterP2 := mustApply gAltProposed p2 .concede
  let oneCreatureRejected :=
    !gDoubleSacOne.canActivate p0 dsEnchObj1 dsEnchObj1.printed.activatedAbilities[0]! (idx? := some 0)
  mustHold "4b.castEventBoundAndNestedCheckpoints" (mustHold "4b_ii"
      (nestedUsesOuterCkpt &&
       !gNestedAbortedByP0.hasProposalScope &&
       gNestedAbortedByP0.proposalCheckpoints.isEmpty)) &&
  mustHold "4.replay" (replayOk #[gNestedAbortedByP0]) &&
  mustHold "4b.castEventBoundAndNestedCheckpoints" (mustHold "4b_iii"
      (atChooseAltCost &&
       gAltAfterP2.proposedSpell.isNone &&
       !gAltAfterP2.hasProposalScope &&
       gAltAfterP2.proposalCheckpoints.isEmpty &&
       gAltAfterP2.stack.isEmpty)) &&
  mustHold "4.replay" (replayOk #[gAltAfterP2]) &&
  mustHold "4c.disjointCombinedCostsAndStackManaRestr" oneCreatureRejected

#guard
  let gDoubleSacTwo := addPermanent gDoubleSacOne hero p0 p0
  let dsEnchId := dsEnchObj1.id
  let dsBearId := (gDoubleSacTwo.permanentsOf p0).find? (·.name == bear.name) |>.get!.id
  let dsHeroId := (gDoubleSacTwo.permanentsOf p0).find? (·.name == hero.name) |>.get!.id
  let gDsStep1 := mustApply (mustApply gDoubleSacTwo p0 (.activate dsEnchId 0)) p0 .pay
  let gDsStep2 := mustApply gDsStep1 p0 (.choosePermanents #[dsBearId])
  let gDsStep3 := mustApply gDsStep2 p0 (.sacrifice dsHeroId)
  -- `.crew 2` + `.tapUntappedCreature` joint satisfiability:
  let crewPlusTapVehDef : CardDef := {
    name := "P45i4 CrewTapSkiff"
    types := #[.artifact]
    subtypes := #[.vehicle]
    power := some (.fixed 4)
    toughness := some (.fixed 4)
    activatedAbilities := #[
      { cost := CostSpec.ofItems #[.tapObjects (.exact 1) (.all #[.hasType .creature, .tapped false, .controlledBy .you]), .tapObjects (.totalPowerAtLeast (.const 2)) (.all #[.otherThan .this, .hasType .creature, .tapped false, .controlledBy .you])], effect := Effect.gainLife 2 }
    ]
  }
  let gCtOne := addPermanent (addPermanent g3 crewPlusTapVehDef p0 p0) bear p0 p0
  let ctVehObj1 := (gCtOne.permanentsOf p0).find? (·.name == crewPlusTapVehDef.name) |>.get!
  let onePilotCrewTapRejected :=
    !gCtOne.canActivate p0 ctVehObj1 ctVehObj1.printed.activatedAbilities[0]! (idx? := some 0)
  let gCtTwo := addPermanent gCtOne hero p0 p0
  let ctBearId := (gCtTwo.permanentsOf p0).find? (·.name == bear.name) |>.get!.id
  let ctHeroId := (gCtTwo.permanentsOf p0).find? (·.name == hero.name) |>.get!.id
  let gCtDone :=
    mustApply
      (mustApply (mustApply gCtTwo p0 (.activate ctVehObj1.id 0)) p0 (.choosePermanents #[ctBearId]))
      p0 (.choosePermanents #[ctHeroId])
  mustHold "4c.disjointCombinedCostsAndStackManaRestr" (gDsStep3.stack.size == 1) &&
  mustHold "4.replay" (replayOk #[gDsStep3]) &&
  mustHold "4c.disjointCombinedCostsAndStackManaRestr" onePilotCrewTapRejected &&
  mustHold "4c.disjointCombinedCostsAndStackManaRestr" (gCtDone.stack.size == 1) &&
  mustHold "4.replay" (replayOk #[gCtDone])

#guard
  -- `sacrificeEquipmentAttachedToSource`: `needsBattlefieldSource` reservation + `laterSacAttachedEquip` disjointness:
  let eqDef4 : CardDef := { name := "P45i4 Blade", types := #[.artifact], subtypes := #[.equipment] }
  let armedArtHeroDef : CardDef := {
    name := "P45i4 ArmedConstruct"
    types := #[.artifact, .creature]
    power := some (.fixed 2)
    toughness := some (.fixed 2)
    activatedAbilities := #[
      { cost := CostSpec.ofItems #[.mana (ManaCost.ofGeneric 1), .sacrifice (.exact 1) (.filter (.all #[.hasSubtype (.literal .equipment), .attachedTo .this]))]
        effect := Effect.gainLife 2 },
      { cost := CostSpec.ofItems #[.sacrifice (.exact 1) (.filter (.hasType .artifact)), .sacrifice (.exact 1) (.filter (.all #[.hasSubtype (.literal .equipment), .attachedTo .this]))]
        effect := Effect.gainLife 3 },
      ActivatedAbility.manaAbility (.oneOf .anyColor (.const 3))
        (cost := CostSpec.ofItems #[.tapSelf, .sacrifice (.exact 1) .self])
    ]
  }
  let gArmed00 := addPermanent (addPermanent g3 armedArtHeroDef p0 p0) eqDef4 p0 p0
  let armedObj0 := (gArmed00.permanentsOf p0).find? (·.name == armedArtHeroDef.name) |>.get!
  let bladeObj0 := (gArmed00.permanentsOf p0).find? (·.name == eqDef4.name) |>.get!
  let gArmed0 :=
    gArmed00.record (GameEvent.attached gArmed00.turnNumber (gArmed00.snapshot bladeObj0) armedObj0.id (cause := testCause))
  let gArmedManaProp := mustApply gArmed0 p0 (.activate armedObj0.id 0)
  let armedReservedAtMana :=
    gArmedManaProp.proposedNeedsBattlefieldSource gArmedManaProp.proposedSpell.get! &&
    (gArmedManaProp.activateManaAbility p0 armedObj0.id 0 #[.colored .red, .colored .red, .colored .red]).toOption.isNone
  let armedNoSpareRejected :=
    !gArmed0.canActivate p0 (gArmed0.object! armedObj0.id) armedArtHeroDef.activatedAbilities[1]! (idx? := some 1)
  let gArmedSpare := addPermanent gArmed0 loneArtDef p0 p0
  let spareId := (gArmedSpare.permanentsOf p0).find? (·.name == loneArtDef.name) |>.get!.id
  let gArmedAb1Step1 := mustApply gArmedSpare p0 (.activate armedObj0.id 1)
  let defaultPicksSpare :=
    match gArmedAb1Step1.defaultChoiceAction p0 (.payProposalCost armedObj0.id (.costPicks #[.custom CostSpec.sacrificeArtifact.items[0]!, .custom (.sacrifice (.exact 1) (.filter (.all #[.hasSubtype (.literal .equipment), .attachedTo .this])))] false)) with
    | .choosePermanents ids => ids == #[spareId]
    | _ => false
  let gArmedAb1Done :=
    mustApply (mustApply gArmedAb1Step1 p0 (.choosePermanents #[spareId])) p0 (.choosePermanents #[bladeObj0.id])
  -- `Agent.choose` (`chooseActivate`) allows a lone 2/2 to satisfy both `.crew` and `sacrificeAnotherCreature`
  -- (CR 601.2h), while still rejecting non-disjoint `.crew` + `tapAnUntappedCreatureYouControl` on a lone 2/2:
  let crewSacVehDef : CardDef := {
    name := "P45i4 SacSkiff"
    types := #[.artifact]
    subtypes := #[.vehicle]
    power := some (.fixed 4)
    toughness := some (.fixed 4)
    activatedAbilities := #[{
      cost := CostSpec.ofItems #[.tapObjects (.totalPowerAtLeast (.const 2)) (.all #[.otherThan .this, .hasType .creature, .tapped false, .controlledBy .you]), .sacrifice (.exact 1) (.filter (.all #[.otherThan .this, .hasType .creature]))]
      effect := Effect.gainLife 3
    }]
  }
  let crewTapVehDef : CardDef := {
    name := "P45i4 TapSkiff"
    types := #[.artifact]
    subtypes := #[.vehicle]
    power := some (.fixed 4)
    toughness := some (.fixed 4)
    activatedAbilities := #[{
      cost := CostSpec.ofItems #[.tapObjects (.totalPowerAtLeast (.const 2)) (.all #[.otherThan .this, .hasType .creature, .tapped false, .controlledBy .you]), .tapObjects (.exact 1) (.all #[.hasType .creature, .tapped false, .controlledBy .you])]
      effect := Effect.gainLife 3
    }]
  }
  let gCrewSacOne :=
    mustApply (mustApply (mustApply (addPermanent (addPermanent g3 crewSacVehDef p0 p0) bear p0 p0) p0 .pass) p1 .pass) p2 .pass
  let crewSacVehId := (gCrewSacOne.permanentsOf p0).find? (·.name == crewSacVehDef.name) |>.get!.id
  let gCrewTapOne :=
    mustApply (mustApply (mustApply (addPermanent (addPermanent g3 crewTapVehDef p0 p0) bear p0 p0) p0 .pass) p1 .pass) p2 .pass
  let crewTapVehId := (gCrewTapOne.permanentsOf p0).find? (·.name == crewTapVehDef.name) |>.get!.id
  let gCrewTapTwo := addPermanent gCrewTapOne bear p0 p0
  let agentCrewSacDisjointOk :=
    (match Agent.choose gCrewSacOne p0 with | some (.activate id idx) => id == crewSacVehId && idx == 0 | _ => false) &&
    (match Agent.choose gCrewTapOne p0 with | some (.activate _ _) => false | _ => true) &&
    (match Agent.choose gCrewTapTwo p0 with | some (.activate id idx) => id == crewTapVehId && idx == 0 | _ => false)
  -- Stack-resolved `.addAnyColorSpendOnlyArtifactSpell` & `.addTwoAnyColorEquipment`:
  let anchor4 := (addPermanent g3 loneArtDef p0 p0).permanentsOf p0 |>.back!
  let (gArtMana0, _) :=
    (addPermanent g3 loneArtDef p0 p0).putStackAbility anchor4 p0
      (abilityEffect := some { Effect.addAnyColorSpendOnlyArtifactSpell with })
  let gArtManaRes := mustApply (mustApply (mustApply (mustApply gArtMana0 p0 .pass) p1 .pass) p2 .pass) p0 (.chooseMode 0)
  let artPool := (gArtManaRes.player p0).manaPool
  let (gEqMana0, _) :=
    (addPermanent g3 loneArtDef p0 p0).putStackAbility anchor4 p0
      (abilityEffect := some { Effect.addTwoAnyColorEquipment with })
  let gEqManaRes := mustApply (mustApply (mustApply (mustApply gEqMana0 p0 .pass) p1 .pass) p2 .pass) p0 (.chooseMode 0)
  let eqPool := (gEqManaRes.player p0).manaPool
  mustHold "4c.disjointCombinedCostsAndStackManaRestr" agentCrewSacDisjointOk &&
  mustHold "4c.disjointCombinedCostsAndStackManaRestr" armedReservedAtMana &&
  mustHold "4c.disjointCombinedCostsAndStackManaRestr" armedNoSpareRejected &&
  mustHold "4c.disjointCombinedCostsAndStackManaRestr" defaultPicksSpare &&
  mustHold "4c.disjointCombinedCostsAndStackManaRestr" (gArmedAb1Done.stack.size == 1) &&
  mustHold "4.replay" (replayOk #[gArmedAb1Done]) &&
  mustHold "4c.disjointCombinedCostsAndStackManaRestr" (artPool.restrictedEntries == #[(.colored .white, .artifactSpell)]) &&
  mustHold "4c.disjointCombinedCostsAndStackManaRestr" (artPool.canPay (ManaCost.ofGeneric 1) (spend := { spell := true, types := #[.artifact] })) &&
  mustHold "4c.disjointCombinedCostsAndStackManaRestr" (!artPool.canPay (ManaCost.ofGeneric 1) (spend := { spell := true, types := #[.creature] })) &&
  mustHold "4.replay" (replayOk #[gArtManaRes]) &&
  mustHold "4c.disjointCombinedCostsAndStackManaRestr" (eqPool.restrictedEntries == #[(.colored .white, .equipmentOrEquip), (.colored .white, .equipmentOrEquip)]) &&
  mustHold "4c.disjointCombinedCostsAndStackManaRestr" (eqPool.canPay (ManaCost.ofGeneric 2) (spend := { equip := true })) &&
  mustHold "4c.disjointCombinedCostsAndStackManaRestr" (!eqPool.canPay (ManaCost.ofGeneric 2) (spend := { spell := true, types := #[.artifact] })) &&
  mustHold "4.replay" (replayOk #[gEqManaRes])

end Part11G4

end Phase45Item4EventAlignment

end Mtg.Engine.EventTests.Shard1

-- Merged from Part12.lean
namespace Mtg.Engine.EventTests.Shard2
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

section Phase46Item1EventAlignment

namespace Part12G1

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def p3 : PlayerId := ⟨3⟩

private def g4 :=
  (miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })).change
    (.addPlayer { id := p3, name := "Jace" })

-- 1a(iii). Non-abort `pendingFreeCopies` preservation when third party `p2` leaves while `p0` is
--          proposing one of `pendingFreeCopies` (`castsLeft == 0` / remaining `budget < mv`):
private def sacOrPayCopyDef : CardDef := {
  name := "P46i1 CopyBolt"
  manaCost := ManaCost.ofGeneric 2
  types := #[.sorcery]
  spellAbility := some { effect := { body := Instruction.gainLifeFixed 2 }, additionalCosts := #[AdditionalCostSpec.mandatory (CostSpec.sacrificeArtifactOrCreatureOrPayGeneric 2)] }
}

private def bigCopyDef : CardDef := {
  name := "P46i1 BigCopy"
  manaCost := ManaCost.ofGeneric 3
  types := #[.sorcery]
  spellAbility := some { effect := { body := Instruction.gainLifeFixed 3 } }
}

private def gFreeCp0 := insertObject (insertObject g4 sacOrPayCopyDef p0 .exile) bigCopyDef p0 .exile

private def cp1Obj := (gFreeCp0.objects.filter (fun o => o.zone == .exile && o.name == sacOrPayCopyDef.name))[0]!

-- 1b. Direct trampoline runtime tests for `ControlDriver.concedeTail`, `WorkStep.finishPostCast`,
--     `ControlDriver.turnStep` (cleanup/turn/combat), and explicit `ControlDriver` ownership:
private def gP1Gone := mustApply g4 p1 .concede

-- Combat step drivers (`.untap`, `.declareAttackers`, `.declareBlockers`, `.combatDamage`):
private def gAtkReady := addPermanent g4 bear p0 p0

private def atkId := (gAtkReady.permanentsOf p0)[0]!.id

private def gWithAttacker :=
  gAtkReady.record (GameEvent.attacked gAtkReady.turnNumber p0 (gAtkReady.snapshot (gAtkReady.object! atkId)) p1)

private def gMultiBlocked0 := addPermanent (addPermanent gWithAttacker bear p1 p1) hero p1 p1

private def p1BlkIds := (gMultiBlocked0.permanentsOf p1).map (·.id)

private def gMultiBlocked :=
  (gMultiBlocked0.record
    (GameEvent.blockersDeclared gMultiBlocked0.turnNumber p1
      #[(gMultiBlocked0.snapshot (gMultiBlocked0.object! p1BlkIds[0]!), atkId),
        (gMultiBlocked0.snapshot (gMultiBlocked0.object! p1BlkIds[1]!), atkId)]
      (cause := some (.turnBased .declareBlockers)))).record
    (GameEvent.becameBlocked gMultiBlocked0.turnNumber
      (gMultiBlocked0.snapshot (gMultiBlocked0.object! atkId)) p1BlkIds
      (cause := some (.turnBased .declareBlockers)))

private def tricksterTasks : Array EngineChange := #[
  .pushTask (.work (.gainLife p0 0 none)),
  .pushTask (.work (.restorePending (.resolutionChoice p1
    (.chooseOption (.mode (.interp true "second from the top" (some ⟨99999⟩) false 0 (some p0)) #[0, 1]
      "put second from the top or on the bottom"))))) ]

#guard
  let legBearDef : CardDef := { bear with name := "P46i1 LegBear", supertypes := #[.legendary] }
  -- 1a(i)-(ii). `StateBasedActions.checkSBACountedWithLeaves` on a paused `.chooseLegend`
  --             pushes an idempotent `.sbaFixpoint` on `g.tasks` above lower queued `.work`
  --             frames, restores `savedIn` at fixpoint before lower work runs, and drains
  --             lower `.work` frames in LIFO order (`100 >> 10 >> 1`) once the prompt resolves:
  let payGen (q : PlayerId) (n : Nat) : Pending :=
    .resolutionChoice q (.chooseBool s!"may pay \{{n}}"
      (cost? := some (CostSpec.ofGeneric n))
      (defaultAns := .payManaForAgent) (kind := .interp true none))
  let gLegBase := addPermanent (addPermanent g4 legBearDef p0 p0) legBearDef p0 p0
  let legIds := ((gLegBase.permanentsOf p0).filter (·.name == legBearDef.name)).map (·.id)
  let gOrdLeave0 :=
    gLegBase.changes #[
      .pushContinuationFrame {},
      .pushTask (.work (.gainLife p0 1 (some testCause))),
      .pushTask (.work (.gainLife p0 10 (some testCause))),
      .pushTask (.work (.gainLife p0 100 (some testCause))),
      .pushTask (.sbaFixpoint { departed := #[p2] }),
      .pending (.chooseLegend p0 legBearDef.name legIds) ]
  let preOrdLeaveIdx := gOrdLeave0.events.size
  let (gOrdLeaveMerged, _, _) :=
    (gOrdLeave0.record (GameEvent.playerLost gOrdLeave0.turnNumber p2 .lifeZeroOrLess)).checkSBACountedWithLeaves
      (savedIn := some (payGen p0 3)) (departedIn := #[p3])
  let gOrdLeaveAtPrompt := mustApply gOrdLeaveMerged p0 (.keepLegend legIds[0]!)
  let gOrdLeaveDone := mustApply gOrdLeaveAtPrompt p0 .decline
  let ordLeaveSlice := gOrdLeaveDone.events.extract preOrdLeaveIdx gOrdLeaveDone.events.size
  let gainPos? (amt : Nat) : Option Nat :=
    ordLeaveSlice.findIdx? fun ev =>
      match ev.change with
      | .rules (.life (.gained q n)) => q == p0 && n == amt
      | _ => false
  let leaveOrderOk :=
    match gainPos? 100, gainPos? 10, gainPos? 1 with
    | some i0, some iTail, some iCaller => i0 < iTail && iTail < iCaller
    | _, _, _ => false
  let gOrdSba0 :=
    gLegBase.changes #[
      .pushContinuationFrame {},
      .pushTask (.work (.gainLife p0 1 (some testCause))),
      .pushTask (.work (.gainLife p0 10 (some testCause))),
      .pushTask (.sbaFixpoint {}),
      .pending (.chooseLegend p0 legBearDef.name legIds) ]
  let preOrdSbaIdx := gOrdSba0.events.size
  let (gOrdSbaMerged, _, _) :=
    (gOrdSba0.record (GameEvent.playerLost gOrdSba0.turnNumber p2 .lifeZeroOrLess)).checkSBACountedWithLeaves
      (savedIn := some (payGen p0 4)) (departedIn := #[p2])
  let gOrdSbaAtPrompt := mustApply gOrdSbaMerged p0 (.keepLegend legIds[0]!)
  let gOrdSbaDone := mustApply gOrdSbaAtPrompt p0 .decline
  let ordSbaSlice := gOrdSbaDone.events.extract preOrdSbaIdx gOrdSbaDone.events.size
  let sbaGainPos? (amt : Nat) : Option Nat :=
    ordSbaSlice.findIdx? fun ev =>
      match ev.change with
      | .rules (.life (.gained q n)) => q == p0 && n == amt
      | _ => false
  let sbaOrderOk :=
    match sbaGainPos? 10, sbaGainPos? 1 with
    | some iTail, some iCaller => iTail < iCaller
    | _, _ => false
  mustHold "1a_leaveSeqOrder"
    (gOrdLeaveAtPrompt.pending == payGen p0 3 &&
     (gOrdLeaveAtPrompt.player p2).leftTheGame &&
     (gOrdLeaveAtPrompt.player p0).life == 20 &&
     leaveOrderOk &&
     (gOrdLeaveDone.player p0).life == 131 &&
     gOrdLeaveDone.pending == .none) &&
  mustHold "1a_sbaSeqOrder"
    (gOrdSbaAtPrompt.pending == payGen p0 4 &&
     (gOrdSbaAtPrompt.player p2).leftTheGame &&
     (gOrdSbaAtPrompt.player p0).life == 20 &&
     sbaOrderOk &&
     (gOrdSbaDone.player p0).life == 31 &&
     gOrdSbaDone.pending == .none) &&
  mustHold "1.replay" (replayOk #[gOrdLeaveDone]) &&
  mustHold "1.replay" (replayOk #[gOrdSbaDone])

#guard
  let cp2Obj := (gFreeCp0.objects.filter (fun o => o.zone == .exile && o.name == bigCopyDef.name))[0]!
  let gFreeCpPrompt :=
    gFreeCp0.changes #[
      .pushContinuationFrame {},
      .pending (.resolutionChoice p0 (.castDuringResolution (.freeCopies #[cp1Obj.id, cp2Obj.id] 2 1))) ]
  -- `p0` proposes `cp1Obj`: `pendingFreeCopies` now holds `(p0, #[cp2Obj.id], 0, 0)` while `p0` is at `.chooseAdditionalCost p0`:
  let gFreeCpProposed := mustApply gFreeCpPrompt p0 (.cast cp1Obj.id)
  let gFreeCpAfterP2 := mustApply gFreeCpProposed p2 .concede
  -- Choose to pay `{2}` with empty mana pool, then click `.pay` -> CR 734.1 reverses back to `.freeCopies` with `cp2Obj` intact!
  let gFreeCpReversed := mustApply (mustApply gFreeCpAfterP2 p0 (.chooseAdditionalCost true)) p0 .pay
  -- Conversely, if `p0` has `{2}` mana and completes casting `cp1Obj`, `finishPostCast` ceases uncastable `cp2Obj`:
  let gFreeCpPayable := gFreeCpAfterP2.addMana p0 .colorless 2
  let gFreeCpCastDone := mustApply (mustApply gFreeCpPayable p0 (.chooseAdditionalCost true)) p0 .pay
  mustHold "1a_pendingFreeCopiesPreserved"
    (gFreeCpProposed.pendingFreeCopies == some (p0, #[cp2Obj.id], 0, 0) &&
     gFreeCpAfterP2.pendingFreeCopies == some (p0, #[cp2Obj.id], 0, 0) &&
     (gFreeCpAfterP2.findObject? cp2Obj.id).any (·.zone == .exile) &&
     gFreeCpReversed.pending == .resolutionChoice p0 (.castDuringResolution (.freeCopies #[cp1Obj.id, cp2Obj.id] 2 1)) &&
     (gFreeCpReversed.findObject? cp1Obj.id).any (·.zone == .exile) &&
     (gFreeCpReversed.findObject? cp2Obj.id).any (·.zone == .exile) &&
     gFreeCpCastDone.stack.size == 1 &&
     gFreeCpCastDone.pendingFreeCopies.isNone &&
     (gFreeCpCastDone.findObject? cp2Obj.id).isNone) &&
  mustHold "1.replay" (replayOk #[gFreeCpAfterP2]) &&
  mustHold "1.replay" (replayOk #[gFreeCpReversed]) &&
  mustHold "1.replay" (replayOk #[gFreeCpCastDone])

#guard
  let fcOrdinary : ConcedeTailState := { wasIdlePriority := true, savedPriority := some p1 }
  let fcCombatDmg : ConcedeTailState := { savedPriority := some p2, wasAssigningCombatDamage := some true }
  let gWithQueuedCont :=
    g4.changes #[.pushContinuationFrame {}, .pushTask (.work (.gainLife p0 1 (some testCause)))]
  let gWithQueuedStep := gWithQueuedCont.stepConcedeTail { savedPriority := some p2 }
  let gWithQueuedRun := gWithQueuedStep.runUntilIdleOrPrompt 0
  let gAllPassed := g4.change (.consecutivePasses 4)
  let gAllPassedRun := gAllPassed.runConcedeTail { wasIdlePriority := true }
  let gAllPassedCombatRun :=
    (gAllPassed.record (GameEvent.stepBegan gAllPassed.turnNumber .beginningOfCombat p0)).runConcedeTail
      { wasIdlePriority := true }
  let cplOrdinary : ConcedeTailState := { remaining := #[p1], wasIdlePriority := true, savedPriority := some p1 }
  let gFcOrdRun := gP1Gone.runConcedeTail fcOrdinary
  let gCplOrdRun := g4.runConcedeTail cplOrdinary
  -- End-to-end `finishAndGrantPriority p0` must NOT hijack `.concedeTail`'s explicit `p2` grant:
  let gFcQueued :=
    (gP1Gone.changes #[.pushContinuationFrame {}, .pushTask (.driver (.concedeTail fcOrdinary))]).finishAndGrantPriority p0
  let gFcCombatMulti := gMultiBlocked.runConcedeTail fcCombatDmg
  let gFcCombatEmpty := g4.runConcedeTail fcCombatDmg
  let gFcQueuedViaRestore :=
    gP1Gone.changes (#[
      .pushContinuationFrame {},
      .pushTask (.driver (.concedeTail { savedPriority := some p2 })) ] ++ tricksterTasks)
  let gFcAfterQueued := gFcQueuedViaRestore.finishAndGrantPriority p0
  let gFcImplicitViaRestore :=
    gP1Gone.changes (#[
      .pushContinuationFrame {},
      .pushTask (.driver (.concedeTail {})) ] ++ tricksterTasks)
  let gFcAfterImplicit := gFcImplicitViaRestore.finishAndGrantPriority p0
  mustHold "1b.priorityDriverAndStepGrants" (mustHold "1b_finishConcede"
      (gFcOrdRun.pending == .none &&
       gFcOrdRun.priority == p2 &&
       gFcQueued.priority == p2 &&
       gFcQueued.pending == .none &&
       gFcQueuedViaRestore.hasControlOwner &&
       gFcAfterQueued.priority == p2 &&
       gFcImplicitViaRestore.hasControlOwner &&
       gFcImplicitViaRestore.queuedPriorityRecipient?.isNone &&
       gFcAfterImplicit.priority == p0 &&
       gFcCombatMulti.pending == .assignCombatDamage p0 true &&
       gFcCombatEmpty.pending == .none &&
       gFcCombatEmpty.priority == p0 &&
       gWithQueuedStep.queuedPriorityRecipient? == some p2 &&
       (gWithQueuedStep.player p0).life == 20 &&
       (gWithQueuedRun.player p0).life == 21 &&
       gWithQueuedRun.priority == p2 &&
       gAllPassedRun.step == .beginningOfCombat &&
       gAllPassedRun.priority == p0 &&
       gAllPassedRun.pending == .none &&
       gAllPassedCombatRun.step == .declareAttackers &&
       gAllPassedCombatRun.pending == .declareAttackers &&
       (gCplOrdRun.player p1).leftTheGame &&
       gCplOrdRun.pending == .none &&
       gCplOrdRun.priority == p2)) &&
  mustHold "1.replay"
    (replayOk #[gFcOrdRun]) &&
  mustHold "1.replay"
    (replayOk #[gCplOrdRun]) &&
  mustHold "1.replay"
    (replayOk #[gFcQueued]) &&
  mustHold "1.replay"
    (replayOk #[gFcAfterQueued]) &&
  mustHold "1.replay"
    (replayOk #[gMultiBlocked])

#guard
  -- `WorkStep.finishPostCast`: direct cast grants caster (`p1`), enclosing resolution driver preserves `p0`,
  -- castable `pendingFreeCopies` opens `.freeCopies`, and exhausted copies cease to exist (CR 704.5e):
  let gPcWithCastable :=
    gFreeCp0.changes #[
      .pushContinuationFrame {},
      .continuation (.pendingFreeCopies (some (p1, #[cp1Obj.id], 2, 1))) ]
  let gPcExhausted :=
    gFreeCp0.changes #[
      .pushContinuationFrame {},
      .continuation (.pendingFreeCopies (some (p1, #[cp1Obj.id], 0, 0))) ]
  let gPcDirect := (g4.pushTask (.work (.finishPostCast p1 true))).runUntilIdleOrPrompt 0
  let gPcInRes :=
    (g4.changes #[
      .pushContinuationFrame {},
      .pushTask (.driver (.receivePriority p0)),
      .pushTask (.driver .finishResolution),
      .pushTask (.work (.finishPostCast p1 true)) ]).runUntilIdleOrPrompt 0
  let gPcCastableRun := (gPcWithCastable.pushTask (.work (.finishPostCast p1 true))).runUntilIdleOrPrompt 0
  let gPcExhaustedRun := (gPcExhausted.pushTask (.work (.finishPostCast p1 true))).runUntilIdleOrPrompt 0
  let gPcQueuedViaRestore :=
    gP1Gone.changes (#[
      .pushContinuationFrame {},
      .pushTask (.driver (.receivePriority p3)),
      .pushTask (.work (.finishPostCast p3 true)) ] ++ tricksterTasks)
  let prePcAfterLen := gPcQueuedViaRestore.events.size
  let gPcAfterQueued := gPcQueuedViaRestore.finishAndGrantPriority p0
  let noPcOverwriteToP0 :=
    !(gPcAfterQueued.events.extract prePcAfterLen gPcAfterQueued.events.size).any fun ev =>
      ev.change == .engine (.insertTask 0 (.driver (.receivePriority p0))) ||
        ev.change == .engine (.pushTask (.driver (.receivePriority p0)))
  mustHold "1b.priorityDriverAndStepGrants" (mustHold "1b_finishPostCast"
      (gPcDirect.pending == .none &&
       gPcDirect.priority == p1 &&
       gPcInRes.pending == .none &&
       gPcInRes.priority == p0 &&
       gPcQueuedViaRestore.hasControlOwner &&
       gPcQueuedViaRestore.queuedPriorityRecipient? == some p3 &&
       gPcAfterQueued.priority == p3 &&
       noPcOverwriteToP0 &&
       gPcCastableRun.pending == .resolutionChoice p1 (.castDuringResolution (.freeCopies #[cp1Obj.id] 2 1)) &&
       gPcExhaustedRun.pending == .none &&
       gPcExhaustedRun.priority == p1 &&
       (gPcExhaustedRun.findObject? cp1Obj.id).isNone)) &&
  mustHold "1.replay"
    (replayOk #[gPcAfterQueued])

#guard
  -- Step / turn / cleanup drivers:
  let gCsntNoBegin := (g4.change (.priority p3)).runTurnStep (.continueStartNextTurn p1 #[] false)
  let gCsntLiveP1 := g4.runTurnStep (.continueStartNextTurn p1 #[] true)
  let gCsntDeadP1 := gP1Gone.runTurnStep (.continueStartNextTurn p1 #[] true)
  let gCleanupDiscRun := g4.runTurnStep .cleanupAfterDiscard
  let gPostSbaTrueRun := g4.runTurnStep (.postSbaCleanup true)
  let gPostSbaFalseRun := g4.runTurnStep (.postSbaCleanup false)
  let gCleanupQueued :=
    (g4.changes #[
      .pushContinuationFrame {},
      .pushTask (.driver (.turnStep (.postSbaCleanup false))) ]).finishAndGrantPriority p3
  mustHold "1b.priorityDriverAndStepGrants" (mustHold "1b_cleanupAndTurn"
      (gCsntNoBegin.activePlayer == p1 &&
       gCsntNoBegin.priority == p3 &&
       gCsntNoBegin.pending == .none &&
       !gCsntNoBegin.hasControlOwner &&
       gCsntLiveP1.activePlayer == p1 &&
       gCsntLiveP1.step == .upkeep &&
       gCsntLiveP1.priority == p1 &&
       gCsntLiveP1.pending == .none &&
       gCsntDeadP1.activePlayer == p2 &&
       gCsntDeadP1.step == .upkeep &&
       gCsntDeadP1.priority == p2 &&
       gCsntDeadP1.pending == .none &&
       gCleanupDiscRun.activePlayer == p1 &&
       gCleanupDiscRun.step == .upkeep &&
       gCleanupDiscRun.priority == p1 &&
       gPostSbaTrueRun.cleanupGivesPriority &&
       gPostSbaTrueRun.priority == p0 &&
       gPostSbaTrueRun.pending == .none &&
       gPostSbaFalseRun.activePlayer == p1 &&
       gPostSbaFalseRun.step == .upkeep &&
       gPostSbaFalseRun.priority == p1 &&
       gCleanupQueued.activePlayer == p1 &&
       gCleanupQueued.priority == p1)) &&
  mustHold "1.replay"
    (replayOk #[gCleanupQueued])

#guard
  let gUntapRun := (g4.change (.priority p3)).runTurnStep (.beginStepCont .untap)
  let gDeclAtkRun := g4.runTurnStep (.beginStepBody .declareAttackers)
  let gDeclBlkEmptyRun := (g4.change (.priority p3)).runTurnStep (.beginStepBody .declareBlockers)
  let gDeclBlkAtkRun := gWithAttacker.runTurnStep (.beginStepBody .declareBlockers)
  let gCombatDmgUnblkRun := (gWithAttacker.change (.priority p3)).runTurnStep (.beginStepBody .combatDamage)
  let gCombatDmgMultiRun := gMultiBlocked.runTurnStep (.beginStepBody .combatDamage)
  mustHold "1b.priorityDriverAndStepGrants" (mustHold "1b_combatSteps"
      (gUntapRun.step == .untap &&
       gUntapRun.priority == p3 &&
       gUntapRun.pending == .none &&
       !gUntapRun.hasControlOwner &&
       gDeclAtkRun.pending == .declareAttackers &&
       gDeclBlkEmptyRun.pending == .none &&
       gDeclBlkEmptyRun.priority == p0 &&
       gDeclBlkAtkRun.pending == .declareBlockers &&
       gCombatDmgUnblkRun.pending == .none &&
       gCombatDmgUnblkRun.priority == p0 &&
       (gCombatDmgUnblkRun.player p1).life == 18 &&
       gCombatDmgMultiRun.pending == .assignCombatDamage p0 true))

#guard
  -- 1c. Delimited `.proposalScope` unwind on targetless reversal via `.resumeChooseTargetsAfterLeave`:
  --     discards speculative tasks queued inside the proposal (`gainLife 9` / inner `.receivePriority p3`)
  --     while preserving any enclosing control owner beneath `.proposalScope` (`.receivePriority p3`),
  --     or falling back to `activePlayer` (`p0`) when only `.finishResolution` sits beneath `.proposalScope`:
  let oppTgtSpellDef : CardDef := {
    name := "P46i1 HexBolt"
    manaCost := ManaCost.empty
    types := #[.sorcery]
    spellAbility := some { effect := {
      targets := .oppCreature
      body := Instruction.gainLifeFixed 1
    } }
  }
  let gTgtRev0 := insertObject (addPermanent g4 hero p1 p1) oppTgtSpellDef p0 (.hand p0)
  let tgtHandId := (gTgtRev0.player p0).hand.back!
  let gTgtProposedP3 := mustApply (gTgtRev0.pushTask (.driver (.receivePriority p3))) p0 (.cast tgtHandId)
  let p1HeroId := (gTgtProposedP3.permanentsOf p1)[0]!.id
  let (gTgtHeroGoneP3, _) :=
    (gTgtProposedP3.change (.pending .none)).move p1HeroId .exile none (cause := some testCause)
  -- `.resumeChooseTargetsAfterLeave p0` reverses `p0`'s targetless proposal, unwinds `.proposalScope`
  -- (discarding `gainLife 9`), and resumes the enclosing `.driver (.receivePriority p3)`:
  let gTgtSeqRev :=
    (gTgtHeroGoneP3.changes #[
      .pushTask (.work (.gainLife p0 9 (some testCause))),
      .pushTask (.work (.finishPostStep (.resumeChooseTargetsAfterLeave p0))) ]).runUntilIdleOrPrompt 0
  -- Speculative `.driver (.receivePriority p3)` pushed ABOVE `.proposalScope` is discarded on unwind,
  -- leaving `.driver .finishResolution` below `.proposalScope` to grant active-player priority (`p0`):
  let gTgtProposedFin := mustApply (gTgtRev0.pushTask (.driver .finishResolution)) p0 (.cast tgtHandId)
  let p1HeroIdFin := (gTgtProposedFin.permanentsOf p1)[0]!.id
  let (gTgtHeroGoneFin, _) :=
    (gTgtProposedFin.change (.pending .none)).move p1HeroIdFin .exile none (cause := some testCause)
  let gImplicitClearsOuter :=
    (gTgtHeroGoneFin.changes #[
      .pushTask (.driver (.receivePriority p3)),
      .pushTask (.work (.finishPostStep (.resumeChooseTargetsAfterLeave p0))) ]).runUntilIdleOrPrompt 0
  let item1cOk :=
    gTgtSeqRev.proposedSpell.isNone &&
    (gTgtSeqRev.player p0).life == 20 &&
    gTgtSeqRev.priority == p3 &&
    gTgtSeqRev.tasks.isEmpty &&
    gImplicitClearsOuter.proposedSpell.isNone &&
    gImplicitClearsOuter.priority == p0 &&
    gImplicitClearsOuter.tasks.isEmpty
  mustHold "1c.proposalScopeUnwindAndOwner" item1cOk &&
  mustHold "1.replay"
    (replayOk #[gTgtSeqRev]) &&
  mustHold "1.replay"
    (replayOk #[gImplicitClearsOuter])

end Part12G1


end Phase46Item1EventAlignment

section Phase46Item2EventAlignment

namespace Part12G2

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def p3 : PlayerId := ⟨3⟩

private def g4 :=
  (miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })).change
    (.addPlayer { id := p3, name := "Jace" })

-- Simultaneous CR 800.4c `coDepartingIds` `skipLogIds` across `clearEOT`, `beginTurn`, `expireUntilNextTurnEffects`,
-- and `recordRemoveCountersMulti`:
private def gP3Gone := mustApply g4 p3 .concede

private def anchorArtDef : CardDef := { name := "P46i2 ChargeAnchor", types := #[.artifact] }

#guard
  let embDef46 : CardDef := { name := "P46i2 Emblem", types := #[] }
  -- 2a(i). `.command` emblem `restoreCopiesWhere` copy-restoration logs (both `expireEffectById` and `ceaseToExist`):
  let gEmbCopy0 := insertObject (addPermanent g4 bear p0 p0) embDef46 p0 .command (some p0)
  let liveBearId := (gEmbCopy0.permanentsOf p0)[0]!.id
  let embCmd := (gEmbCopy0.objects.filter (·.zone == .command))[0]!
  let gEmbCopy1 :=
    (gEmbCopy0.createEffect
      (.gameRule (.commandEmblem embCmd.id) .untilEndOfTurn) (cause := some testCause)).createEffect
      (.layered (.objects #[liveBearId]) (.copy hero) (.whileInZone embCmd.id .command))
      (cause := some testCause)
  let embRuleEid := gEmbCopy1.activeEffects[0]!.1
  let preExpLog := gEmbCopy1.log.size
  let gEmbExpiredById := gEmbCopy1.expireEffectById embRuleEid (cause := some testCause)
  let expByIdLogs := gEmbExpiredById.log.extract preExpLog gEmbExpiredById.log.size
  let gEmbCeasedDirect := gEmbCopy1.ceaseToExist embCmd.id (cause := some testCause)
  let ceasedDirectLogs := gEmbCeasedDirect.log.extract preExpLog gEmbCeasedDirect.log.size
  mustHold "2a_cmdEmblemCopyRestore"
    (gEmbCopy1.name (gEmbCopy1.object! liveBearId) == hero.name &&
     gEmbExpiredById.name (gEmbExpiredById.object! liveBearId) == bear.name &&
     expByIdLogs.any (· == s!"{bear.name} is no longer a copy of {hero.name}") &&
     gEmbCeasedDirect.name (gEmbCeasedDirect.object! liveBearId) == bear.name &&
     ceasedDirectLogs.any (· == s!"{bear.name} is no longer a copy of {hero.name}")) &&
  mustHold "2.replay" (replayOk #[gEmbExpiredById]) &&
  mustHold "2.replay" (replayOk #[gEmbCeasedDirect])

#guard
  -- 2a(ii). Simultaneous timed / counter CR 800.4c `coDepartingIds` `skipLogIds`:
  let gCoLive0 := addPermanent g4 bear p0 p3
  let coBearId := (gCoLive0.permanentsOf p3)[0]!.id
  let gEotCo :=
    mustApply
      (((gCoLive0.createEffect (.layered (.objects #[coBearId]) (.control p0) .untilEndOfTurn)
          (cause := some testCause)).createEffect
        (.layered (.objects #[coBearId]) (.copy hero) .untilEndOfTurn)
        (cause := some testCause)))
      p3 .concede
  let preEotCoLog := gEotCo.log.size
  let gEotCoAfter := gEotCo.clearEOT
  let eotCoLogs := gEotCoAfter.log.extract preEotCoLog gEotCoAfter.log.size
  let gBeginTurnCo :=
    mustApply
      (((gCoLive0.createEffect (.layered (.objects #[coBearId]) (.control p0) (.untilNextTurnOf p1))
          (cause := some testCause)).createEffect
        (.layered (.objects #[coBearId]) (.copy hero) (.untilNextTurnOf p1))
        (cause := some testCause)))
      p3 .concede
  let preBeginTurnCoLog := gBeginTurnCo.log.size
  let gBeginTurnCoAfter := gBeginTurnCo.startNextTurnAndBegin
  let beginTurnCoLogs := gBeginTurnCoAfter.log.extract preBeginTurnCoLog gBeginTurnCoAfter.log.size
  let gNextTurnCo :=
    mustApply
      (((gCoLive0.createEffect (.layered (.objects #[coBearId]) (.control p0) (.untilNextTurnOf p3))
          (cause := some testCause)).createEffect
        (.layered (.objects #[coBearId]) (.copy hero) (.untilNextTurnOf p3))
        (cause := some testCause)))
      p3 .concede
  let preDepTurnCoLog := gNextTurnCo.log.size
  let gDepTurnCoAfter := gNextTurnCo.expireUntilNextTurnEffects p3
  let depTurnCoLogs := gDepTurnCoAfter.log.extract preDepTurnCoLog gDepTurnCoAfter.log.size
  let gCntCo0 :=
    let g := addPermanent gCoLive0 anchorArtDef p0 p0
    let aid := (g.permanentsOf p0).find? (·.name == anchorArtDef.name) |>.get!.id
    g.recordPutCounters aid .charge 1 (some p0) (cause := some testCause)
  let cntAnchorId := (gCntCo0.permanentsOf p0).find? (·.name == anchorArtDef.name) |>.get!.id
  let gCntCo1 :=
    mustApply
      (((gCntCo0.createEffect (.layered (.objects #[coBearId]) (.control p0) (.whileSourceHasCounter cntAnchorId .charge))
          (cause := some testCause)).createEffect
        (.layered (.objects #[coBearId]) (.copy hero) (.whileSourceHasCounter cntAnchorId .charge))
        (cause := some testCause)))
      p3 .concede
  let preCntCoLog := gCntCo1.log.size
  let gCntCoAfter := gCntCo1.recordRemoveCountersMulti cntAnchorId #[(.charge, 1)] (byPlayer := some p0) (cause := some testCause)
  let cntCoLogs := gCntCoAfter.log.extract preCntCoLog gCntCoAfter.log.size
  mustHold "2a_coDepartingSkipLogs"
    ((gEotCoAfter.followMovedToZone? coBearId (· == .exile)).isSome &&
     !eotCoLogs.any (·.contains "is no longer a copy") &&
     (gBeginTurnCoAfter.followMovedToZone? coBearId (· == .exile)).isSome &&
     !beginTurnCoLogs.any (·.contains "is no longer a copy") &&
     (gDepTurnCoAfter.followMovedToZone? coBearId (· == .exile)).isSome &&
     !depTurnCoLogs.any (·.contains "is no longer a copy") &&
     (gCntCoAfter.followMovedToZone? coBearId (· == .exile)).isSome &&
     !cntCoLogs.any (·.contains "is no longer a copy")) &&
  mustHold "2.replay" (replayOk #[gEotCoAfter]) &&
  mustHold "2.replay" (replayOk #[gBeginTurnCoAfter]) &&
  mustHold "2.replay" (replayOk #[gDepTurnCoAfter]) &&
  mustHold "2.replay" (replayOk #[gCntCoAfter])

#guard
  -- 2b. `Core.playPermissionEntriesOf`: `.exile -> .stack` (`!(o.isCopy && o.isAdventureSpell)`),
  --     reverse `depIdx?`, `durationActiveAt` (phased-out source), departed-grantee filtering,
  --     and `Turns` `hadPlayable` expiry logs:
  let advQuestFace : SubFace := {
    kind := .adventure
    name := "P46i2 Quest"
    manaCost := ManaCost.empty
    types := #[.instant]
    spellAbility := some { effect := { body := Instruction.gainLifeFixed 1 } }
  }
  let advCreatureDef : CardDef := { bear with name := "P46i2 Adventurer", subFaces := #[advQuestFace] }
  let gExStack0 := insertObject gP3Gone advCreatureDef p0 .exile
  let exCardId := (gExStack0.objects.filter (·.zone == .exile))[0]!.id
  let gExStackPerm :=
    gExStack0.createEffect
      (.permission (some p0) (.playFromExile exCardId { player := p0, withoutManaCost := true }) .untilEndOfTurn)
      (cause := some testCause)
  -- Cast the Adventure half from `.exile` onto `.stack`, then copy the Adventure spell on `.stack`:
  let gAdvFromExStack := mustApply gExStackPerm p0 (.castAdventure exCardId)
  let stackAdvId := gAdvFromExStack.stack.back!.objectId
  let (gAdvWithCopy, advCopyId?) := gAdvFromExStack.copyStackSpellWithId (gAdvFromExStack.object! stackAdvId) p0
  let advCopyId := advCopyId?.getD ⟨1⟩
  -- Phased-out `whileSourceOnBattlefield` source at `depIdx` -> `durationActiveAt` is `false`!
  let gPhSrcPerm0 := insertObject (addPermanent gP3Gone anchorArtDef p0 p0) bear p0 .exile
  let phPermSrc := (gPhSrcPerm0.permanentsOf p0)[0]!
  let phExId := (gPhSrcPerm0.objects.filter (·.zone == .exile))[0]!.id
  let gPhSrcPerm1 :=
    (gPhSrcPerm0.createEffect
      (.permission (some p0) (.playFromExile phExId { player := p0, withoutManaCost := true })
        (.whileSourceOnBattlefield phPermSrc.id))
      (cause := some testCause)).phaseOut phPermSrc (cause := some testCause)
  let (gPhSrcMovedOut, _) := gPhSrcPerm1.move phExId (.hand p0) none (cause := some testCause)
  -- Departed grantee `p3` (`!gP3Gone.stillInGame p3`) excluded from `playPermissionEntriesOf` and `hadPlayable`:
  let gDeadGrantee0 := insertObject gP3Gone bear p1 .exile
  let deadGrExId := (gDeadGrantee0.objects.filter (·.zone == .exile))[0]!.id
  let gDeadGranteeBoth :=
    ((gDeadGrantee0.createEffect
        (.permission (some p0) (.playFromExile deadGrExId { player := p0 }) .untilEndOfTurn)
        (cause := some testCause)).createEffect
      (.permission (some p3) (.playFromExile deadGrExId { player := p3 }) (.untilNextTurnOf p1))
      (cause := some testCause))
  let preDeadGrEotLog := gDeadGranteeBoth.log.size
  let gDeadGrAfterEot := gDeadGranteeBoth.clearEOT
  let deadGrEotLogs := gDeadGrAfterEot.log.extract preDeadGrEotLog gDeadGrAfterEot.log.size
  let preDeadGrTurnLog := gDeadGrAfterEot.log.size
  let gDeadGrAfterTurn := gDeadGrAfterEot.expireUntilTurnCommandEffects p1
  let deadGrTurnLogs := gDeadGrAfterTurn.log.extract preDeadGrTurnLog gDeadGrAfterTurn.log.size
  let item2bOk :=
    mustHold "2b_exileToStackAndAdvCopy"
      (stackAdvId != exCardId &&
       (gAdvFromExStack.playPermissionEntriesOf stackAdvId).size == 1 &&
       (gAdvFromExStack.playPermissionFor? p0 (gAdvFromExStack.object! stackAdvId)).any (·.withoutManaCost) &&
       advCopyId?.isSome &&
       (gAdvWithCopy.object! advCopyId).isCopy &&
       (gAdvWithCopy.object! advCopyId).isAdventureSpell &&
       (gAdvWithCopy.playPermissionEntriesOf advCopyId).isEmpty) &&
    mustHold "2b_nonexistentAndPhasedSrc"
      ((gAdvFromExStack.playPermissionEntriesOf ⟨999999⟩).isEmpty &&
       (gPhSrcMovedOut.playPermissionEntriesOf phExId).isEmpty) &&
    mustHold "2b_departedGranteeAndHadPlayable"
      ((gDeadGranteeBoth.playPermissionEntriesOf deadGrExId).size == 1 &&
       deadGrEotLogs.any (· == s!"{bear.name} can no longer be played from exile") &&
       !deadGrTurnLogs.any (· == s!"{bear.name} can no longer be played from exile"))
  mustHold "2b.playPermissionEntriesOfScoping" item2bOk &&
  mustHold "2.replay"
    (replayOk #[gAdvWithCopy]) &&
  mustHold "2.replay"
    (replayOk #[gPhSrcMovedOut]) &&
  mustHold "2.replay"
    (replayOk #[gDeadGrAfterTurn])

#guard
  -- 2c(i). Multi-permission ranking (`playPermissionsFor` / `playPermissionFor?`):
  let costedAdvDef : CardDef := {
    name := "P46i2 CostedKnight"
    manaCost := ManaCost.ofGeneric 3
    types := #[.creature]
    subtypes := #[.knight]
    power := some (.fixed 3)
    toughness := some (.fixed 3)
    subFaces := #[{
      kind := .adventure
      name := "P46i2 PaidQuest"
      manaCost := ManaCost.ofGeneric 2
      types := #[.sorcery]
      spellAbility := some { effect := { body := Instruction.gainLifeFixed 2 } }
    }]
  }
  let gMultiGrant0 := insertObject gP3Gone costedAdvDef p0 .exile
  let mgExId := (gMultiGrant0.objects.filter (·.zone == .exile))[0]!.id
  let gMultiGrant1 :=
    (((gMultiGrant0.createEffect
        (.permission (some p0)
          (.playFromExile mgExId { player := p0, fromAdventure := true })
          .untilEndOfTurn)
        (cause := some testCause)).createEffect
      (.permission (some p0)
        (.playFromExile mgExId { player := p0, withoutManaCost := true, ignoreTiming := true })
        .untilEndOfTurn)
      (cause := some testCause)).createEffect
      (.permission (some p0)
        (.playFromExile mgExId { player := p0 })
        .untilEndOfTurn)
      (cause := some testCause))
  let mgObj := gMultiGrant1.object! mgExId
  mustHold "2c_multiGrantRankAndAdv"
    ((gMultiGrant1.playPermissionsFor p0 mgObj).size == 3 &&
     (gMultiGrant1.playPermissionFor? p0 mgObj).any (fun pm => pm.withoutManaCost && pm.ignoreTiming) &&
     gMultiGrant1.playsWithoutPayingManaCost mgObj &&
     gMultiGrant1.canCastAdventure p0 mgObj) &&
  mustHold "2.replay" (replayOk #[gMultiGrant1])

#guard
  -- 2c(ii). `prepareSource` controller transfer & stack cast, and `Costs.playManaCost` (`playsWithoutPayingManaCost`):
  let prepCreatureDef : CardDef := {
    bear with
    name := "P46i2 PrepSquire"
    subFaces := #[{
      kind := .prepare
      name := "P46i2 Rally"
      manaCost := ManaCost.empty
      types := #[.instant]
      spellAbility := some { effect := { body := Instruction.gainLifeFixed 2 } }
    }]
  }
  let gPrep0 := addPermanent gP3Gone prepCreatureDef p0 p0
  let prepSrcObj := (gPrep0.permanentsOf p0)[0]!
  let gPrep1 := gPrep0.becomePrepared prepSrcObj (cause := some testCause)
  let prepCopyId := (gPrep1.objects.filter (·.zone == .exile))[0]!.id
  let gPrepStolen :=
    gPrep1.createEffect (.layered (.objects #[prepSrcObj.id]) (.control p1) .untilEndOfTurn)
      (cause := some testCause)
  let gPrepStolenP1Prio := mustApply gPrepStolen p0 .pass
  let gPrepCastByP1 := mustApply gPrepStolenP1Prio p1 (.cast prepCopyId)
  let prepStackObj := gPrepCastByP1.object! gPrepCastByP1.stack.back!.objectId
  let paidOgreDef : CardDef := creature "P46i2 Ogre" (ManaCost.ofGeneric 3) #[.ogre] 2 2
  let gUnattr0 := insertObject gP3Gone paidOgreDef p0 .exile
  let unattrExId := (gUnattr0.objects.filter (·.zone == .exile))[0]!.id
  let gUnattr1 :=
    ((gUnattr0.createEffect
        (.permission (some p0) (.playFromExile unattrExId { player := p0 }) .untilEndOfTurn)
        (cause := some testCause)).createEffect
      (.permission (some p1) (.playFromExile unattrExId { player := p1, withoutManaCost := true }) .untilEndOfTurn)
      (cause := some testCause))
  let gUnprepPerm0 := insertObject gPrep0 paidOgreDef p0 .exile
  let unprepExId := (gUnprepPerm0.objects.filter (·.zone == .exile))[0]!.id
  let gUnprepPerm1 :=
    gUnprepPerm0.createEffect
      (.permission (some p0)
        (.playFromExile unprepExId { player := p0, withoutManaCost := true, prepareSource := some prepSrcObj.id })
        .untilEndOfTurn)
      (cause := some testCause)
  mustHold "2c_prepareSourceTransfer"
    ((gPrepStolen.playPermissionsFor p0 (gPrepStolen.object! prepCopyId)).isEmpty &&
     (gPrepStolen.playPermissionsFor p1 (gPrepStolen.object! prepCopyId)).size == 1 &&
     (gPrepStolen.activePlayPermissions (gPrepStolen.object! prepCopyId)).map (·.player) == #[p1] &&
     !(gPrepCastByP1.object! prepSrcObj.id).status.prepared &&
     (gPrepCastByP1.playPermissionFor? p1 prepStackObj).any (·.player == p1)) &&
  mustHold "2c_unattributedBestPerm"
    ((gUnattr1.bestActivePlayPermission? (gUnattr1.object! unattrExId)).any (fun pm =>
       pm.player == p1 && pm.withoutManaCost) &&
     gUnattr1.playsWithoutPayingManaCost (gUnattr1.object! unattrExId) &&
     (gUnprepPerm1.playPermission (gUnprepPerm1.object! unprepExId)).isSome &&
     (gUnprepPerm1.bestActivePlayPermission? (gUnprepPerm1.object! unprepExId)).isNone &&
     gUnprepPerm1.playManaCost (gUnprepPerm1.object! unprepExId) paidOgreDef == ManaCost.ofGeneric 3 &&
     !gUnprepPerm1.playsWithoutPayingManaCost (gUnprepPerm1.object! unprepExId)) &&
  mustHold "2.replay" (replayOk #[gPrepCastByP1, gUnattr1, gUnprepPerm1])

end Part12G2


end Phase46Item2EventAlignment

section Phase46Item3EventAlignment

namespace Part12G3

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def p3 : PlayerId := ⟨3⟩

private def g4 :=
  (miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })).change
    (.addPlayer { id := p3, name := "Jace" })

-- `stepHistoricalSlice` & `queueTriggersForBatch` (`findEventObj`) `ZoneEvent.created` with `eo.controller == none` on `.battlefield`:
private def tokWatcherDef : CardDef := {
  name := "P46i3 TokWatcher"
  types := #[.enchantment]
  triggeredAbilities := #[TriggeredAbility.ofPattern .tokenYouControlEnters (Instruction.drawFixed 1)]
}

private def gCreatedStepBase := addPermanent g4 tokWatcherDef p1 p1

private def noCtrlTokId : ObjectId := ⟨gCreatedStepBase.nextObjectId + 15⟩

private def noCtrlTokEo : EventObject := {
  id := some noCtrlTokId
  name := "P46i3 NoCtrlWisp"
  owner := p1
  controller := none
  defaultController := some p1
  zone := .battlefield
  token := true
  types := #[.creature]
  power := some 1
  toughness := some 1
  printed := none
}

private def gCreatedStep0 :=
  (gCreatedStepBase.record (GameEvent.created gCreatedStepBase.turnNumber p1 noCtrlTokEo (cause := testCause))).record
    (GameEvent.life gCreatedStepBase.turnNumber p0 1 (gained := true) (cause := testCause))

#guard
  -- 3a. Aborted ETB-lookahead `ObjectId` (`⟨g4.nextObjectId⟩`) does NOT poison the subsequent real
  --     allocation of `⟨g4.nextObjectId⟩` in `Core.isInitialMaterialize`, whereas an already-live
  --     non-prospective reference (`grantor`) still marks the permanent as pre-existing:
  let nextProspId : ObjectId := ⟨g4.nextObjectId⟩
  let prospRid : ReplacementId := { kind := .asEntersChooseColor .red, object := some nextProspId }
  let gAbortedEtb :=
    (g4.changes #[
      .replacementOrder #[prospRid],
      .pending (.chooseReplacement p0 #[prospRid]),
      .pending .none,
      .replacementOrder #[] ]).record
      (GameEvent.life g4.turnNumber p0 1 (gained := true)
        (cause := .replaced { kind := .entersTappedSelf, object := some nextProspId } testCause))
  let preRealMatIdx := gAbortedEtb.events.size
  let gRealAlloc := addPermanent gAbortedEtb bear p0 p0
  let realAllocObj := (gRealAlloc.permanentsOf p0)[0]!
  let gLiveGrantor0 := quiet (addPermanent g4 bear p0 p0)
  let grantorPerm := (gLiveGrantor0.permanentsOf p0)[0]!
  let grantorRid : ReplacementId := {
    kind := .asEntersChooseColor .red
    object := some ⟨99998⟩
    grantor := some grantorPerm.id
  }
  let gLiveGrantor1 :=
    (gLiveGrantor0.changes #[
      .replacementOrder #[grantorRid],
      .replacementOrder #[] ]).change (.materializeObject grantorPerm)
  let item3aOk :=
    realAllocObj.id == nextProspId &&
    gRealAlloc.objectZoneAndPhasedOutAt? nextProspId preRealMatIdx == none &&
    gRealAlloc.objectZoneAndPhasedOutAt? nextProspId gRealAlloc.events.size == some (.battlefield, false) &&
    gLiveGrantor1.objectZoneAndPhasedOutAt? grantorPerm.id 0 == some (.battlefield, false)
  mustHold "3a.abortedEtbLookaheadScoping" item3aOk &&
  mustHold "3.replay"
    (replayOk #[gRealAlloc])

#guard
  -- 3b. `objectCounterCountAt` post-bound `.ceasedToExist` & pre-log LKI filtering,
  --     `eventObjectIsLiveSubject` `StackObjectEvent.resolved`, and `stepHistoricalSlice` / `findEventObj` `.created` `eo.controller == none`:
  let gPreTokBase := insertObject g4 bear p0 .exile
  let tokExId := (gPreTokBase.objects.filter (·.zone == .exile))[0]!.id
  let (gPreTok000, preTok) := gPreTokBase.createOneToken p0 bear (extraCounters := #[(.charge, 2)]) (cause := some testCause)
  let gPreTokWithPerm :=
    (quiet gPreTok000).createEffect
      (.permission (some p0) (.playFromExile tokExId { player := p0 }) (.whileSourceHasCounter preTok.id .charge))
      (cause := some testCause)
  let (gPreTokMoved, _) := gPreTokWithPerm.move tokExId (.hand p0) none (cause := some testCause)
  let preTokBound := gPreTokMoved.events.size
  let gPreTokCeased := gPreTokMoved.ceaseToExist preTok.id (cause := some testCause)
  -- Pre-log departed token's non-live LKI snapshot in `[0 : bound]` must NOT seed `count?` (`|| count?.isNone` dropped):
  let deadTokSnap := gPreTok000.snapshot (gPreTok000.object! preTok.id)
  let gPreDeadQuiet :=
    (quiet gPreTokCeased).record
      (GameEvent.rules gPreTokCeased.turnNumber
        (.triggerQueue (.triggered deadTokSnap p0 default ⟨1⟩))
        testCause)
  -- `StackObjectEvent.resolved` does NOT resurrect `stackBearId` as a live `.stack` object:
  let gCastBear0 := insertObject g4 bear p0 (.hand p0)
  let gCastBearOnStack := mustApply gCastBear0 p0 (.cast (gCastBear0.player p0).hand.back!)
  let stackBearId := gCastBearOnStack.stack.back!.objectId
  let gCastBearResolved :=
    mustApply (mustApply (mustApply (mustApply gCastBearOnStack p0 .pass) p1 .pass) p2 .pass) p3 .pass
  let resolvedEvIdx? :=
    gCastBearResolved.events.findIdx? fun ev =>
      match ev.change with
      | .rules (.stackObject (.resolved eo ..)) => eo.id == some stackBearId
      | _ => false
  let gBatchedTransientTok :=
    gCreatedStepBase.withBatch (some testCause) fun g =>
      (g.record (GameEvent.created g.turnNumber p1 noCtrlTokEo (cause := testCause))).ceaseToExist
        noCtrlTokId (cause := some testCause)
  let item3bOk :=
    mustHold "3b_postBoundCeasedAndPreLogLki"
      (gPreTokCeased.objectCounterCountAt preTok.id .charge preTokBound == 2 &&
       (gPreTokCeased.playPermissionEntriesOf tokExId).size == 1 &&
       gPreDeadQuiet.objectCounterCountAt preTok.id .charge gPreDeadQuiet.events.size == 0) &&
    mustHold "3b_resolvedNotLiveSubject"
      (match resolvedEvIdx? with
       | some rIdx =>
         gCastBearResolved.objectZoneAndPhasedOutAt? stackBearId (rIdx + 1) == none
       | none => false) &&
    mustHold "3b_stepHistoricalCreatedController"
      ((gCreatedStep0.findObject? noCtrlTokId).any (fun o =>
         gCreatedStep0.controllerOf o == some p1 && o.printed.isToken) &&
       (gBatchedTransientTok.waitingTriggers.filter (·.pattern == .tokenYouControlEnters)).size == 1)
  mustHold "3b.counterCountLiveSubjectAndCreatedSlice" item3bOk &&
  mustHold "3.replay"
    (replayOk #[gCastBearResolved]) &&
  mustHold "3.replay"
    (replayOk #[gBatchedTransientTok])

#guard
  -- 3c(i). Simultaneous `Phasing.phaseInControlledLoop`, newly phased-in `hadPriorCtrl` CR 800.4c exile
  --        + `Movement.preBatchBoardFor` `phasedOut == false`, `.ringBearer` & `reconcilePostReplayDepartures` phased-out guards:
  let gP2Gone := mustApply g4 p2 .concede
  let anchorArt3 : CardDef := { name := "P46i3 Anchor", types := #[.artifact] }
  let gSimPh0 := addPermanent (addPermanent gP2Gone bear p2 p2) anchorArt3 p0 p0
  let phDepB := (gSimPh0.objects.filter (fun o => o.zone == .battlefield && o.name == bear.name))[0]!
  let phAnchorA := (gSimPh0.permanentsOf p0).find? (·.name == anchorArt3.name) |>.get!
  let gSimPh1 :=
    gSimPh0.createEffect
      (.layered (.objects #[phDepB.id]) (.control p0) (.whileSourceOnBattlefield phAnchorA.id))
      (cause := some testCause)
  let gSimPhBothOut :=
    gSimPh1.phaseOutPermanents #[gSimPh1.object! phDepB.id, gSimPh1.object! phAnchorA.id] (cause := some testCause)
  let gSimPhBothIn := gSimPhBothOut.phaseInControlled p0
  let gOrphanOut := gSimPh1.phaseOut (gSimPh1.object! phDepB.id) (cause := some testCause)
  let (gOrphanAnchorGone, _) := gOrphanOut.move phAnchorA.id .exile none (cause := some testCause)
  let preOrphanInIdx := gOrphanAnchorGone.events.size
  let gOrphanPhasedIn := gOrphanAnchorGone.phaseInControlled p0
  let orphanExileBeforePhasedOut? : Option Bool :=
    (gOrphanPhasedIn.events.extract preOrphanInIdx gOrphanPhasedIn.events.size).findSome? fun ev =>
      match ev.change with
      | .rules (.zone (.moved before _ .battlefield .exile ..)) =>
        if before.id == some phDepB.id then some before.phasedOut else none
      | _ => none
  let gRb0 := addPermanent gP2Gone bear p0 p0
  let rbId := (gRb0.permanentsOf p0)[0]!.id
  let gRbPhased :=
    (gRb0.record (GameEvent.ringTempted gRb0.turnNumber p0 (some rbId) 1 (cause := some testCause))).phaseOut
      (gRb0.object! rbId) (cause := some testCause)
  let gPostReplayGuard := gOrphanAnchorGone.reconcilePostReplayDepartures
  mustHold "3c_simPhaseIn"
    ((gSimPhBothIn.object! phAnchorA.id).isOnBattlefield &&
     (gSimPhBothIn.object! phDepB.id).isOnBattlefield &&
     gSimPhBothIn.controllerOf (gSimPhBothIn.object! phDepB.id) == some p0) &&
  mustHold "3c_orphanPhaseInExileAndPreBatchBoard"
    ((gOrphanPhasedIn.followMovedToZone? phDepB.id (· == .exile)).isSome &&
     orphanExileBeforePhasedOut? == some false) &&
  mustHold "3c_ringBearerAndReplayGuard"
    ((gRbPhased.player p0).ringBearerId == some rbId &&
     (gPostReplayGuard.object! phDepB.id).zone == .battlefield &&
     (gPostReplayGuard.object! phDepB.id).status.phasedOut) &&
  mustHold "3.replay" (replayOk #[gSimPhBothIn, gOrphanPhasedIn, gRbPhased])

#guard
  -- 3c(ii). Pre-log regular-turn reconstruction in `departedNextTurnWouldHaveBegunSince`:
  let gTurnRegP1 := g4.startNextTurnAndBegin
  let gInP3Extra0 :=
    (gTurnRegP1.record (GameEvent.extraTurnAdded gTurnRegP1.turnNumber p3 (cause := testCause))).startNextTurnAndBegin
  let gInP3Extra1 := addPermanent gInP3Extra0 bear p0 p0
  let preLogPhId := (gInP3Extra1.permanentsOf p0)[0]!.id
  let gInP3ExtraPhased :=
    (gInP3Extra1.createEffect (.layered (.objects #[preLogPhId]) (.control p2) .indefinite)
      (cause := some testCause)).phaseOut (gInP3Extra1.object! preLogPhId) (cause := some testCause)
  let gPreLogExtraP2Gone := mustApply gInP3ExtraPhased p2 .concede
  let gP3RegAfterPreLogExtra := gPreLogExtraP2Gone.startNextTurnAndBegin
  let gRegP1WithPh0 := addPermanent gTurnRegP1 bear p0 p0
  let preLogPhId2 := (gRegP1WithPh0.permanentsOf p0)[0]!.id
  let gRegP1Phased :=
    (gRegP1WithPh0.createEffect (.layered (.objects #[preLogPhId2]) (.control p2) .indefinite)
      (cause := some testCause)).phaseOut (gRegP1WithPh0.object! preLogPhId2) (cause := some testCause)
  let gPreLogRegP2Gone := mustApply gRegP1Phased p2 .concede
  let gDuringP0Extra :=
    (gPreLogRegP2Gone.record (GameEvent.extraTurnAdded gPreLogRegP2Gone.turnNumber p0 (cause := testCause))).startNextTurnAndBegin
  let gP3RegAfterP0Extra := gDuringP0Extra.startNextTurnAndBegin
  mustHold "3c_preLogRegularTurnReconstruction"
    (gInP3ExtraPhased.activePlayer == p3 &&
     gInP3ExtraPhased.lastRegularTurnSeat == p1 &&
     !(gP3RegAfterPreLogExtra.object! preLogPhId).status.phasedOut &&
     (gP3RegAfterPreLogExtra.object! preLogPhId).isOnBattlefield &&
     (gDuringP0Extra.object! preLogPhId2).status.phasedOut &&
     !(gP3RegAfterP0Extra.object! preLogPhId2).status.phasedOut &&
     (gP3RegAfterP0Extra.object! preLogPhId2).isOnBattlefield) &&
  mustHold "3.replay" (replayOk #[gInP3ExtraPhased, gRegP1Phased])

#guard
  let gCreatedStepCeased := gCreatedStep0.ceaseToExist noCtrlTokId (cause := some testCause)
  mustHold "3.replay"
    (replayOk #[gCreatedStepCeased])

end Part12G3


end Phase46Item3EventAlignment

section Phase46Item4EventAlignment

private def mustStepAgent46 (g : Game) (p : PlayerId) : Game :=
  match Agent.choose g p with
  | some act => mustApply g p act
  | none => panic! "Phase46Item4EventAlignment: Agent.choose returned none"

namespace Part12G4

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def g3 := miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })

private def spareArtDef : CardDef := { name := "P46i4 SpareCog", types := #[.artifact] }

private def dork22C : CardDef := { creature "P46i4 Pilot22C" ManaCost.empty #[.pilot] 2 2 with activatedAbilities := #[ActivatedAbility.manaAbility (.sequence #[(.colorless, .const 1)])] }

#guard
  -- 4a(i). Multi-tap CR 601.2h `Casting.preferredManaTap` subset preservation (Crew 2 & two artifacts):
  let dork11C : CardDef := { creature "P46i4 Dork11C" ManaCost.empty #[.scout] 1 1 with activatedAbilities := #[ActivatedAbility.manaAbility (.sequence #[(.colorless, .const 1)])] }
  let dork11G : CardDef := { creature "P46i4 Dork11G" ManaCost.empty #[.elf] 1 1 with activatedAbilities := #[ActivatedAbility.manaAbility (.sequence #[(.colored .green, .const 1)])] }
  let crew1GVehDef : CardDef := {
    name := "P46i4 EmeraldSkiff"
    types := #[.artifact]
    subtypes := #[.vehicle]
    power := some (.fixed 4)
    toughness := some (.fixed 4)
    activatedAbilities := #[
      { cost := CostSpec.ofItems #[.mana (ManaCost.ofGenericAndColor 1 .green), .tapObjects (.totalPowerAtLeast (.const 2)) (.all #[.otherThan .this, .hasType .creature, .tapped false, .controlledBy .you])], effect := Effect.gainLife 2 }
    ]
  }
  let gMultiCrew0 :=
    addPermanent
      (addPermanent
        (addPermanent (addPermanent g3 crew1GVehDef p0 p0) dork22C p0 p0)
        dork11C p0 p0)
      dork11G p0 p0
  let mcVehId := (gMultiCrew0.permanentsOf p0).find? (·.name == crew1GVehDef.name) |>.get!.id
  let mc22Id := (gMultiCrew0.permanentsOf p0).find? (·.name == dork22C.name) |>.get!.id
  let mc11CId := (gMultiCrew0.permanentsOf p0).find? (·.name == dork11C.name) |>.get!.id
  let mc11GId := (gMultiCrew0.permanentsOf p0).find? (·.name == dork11G.name) |>.get!.id
  let gMultiCrewProp := mustApply gMultiCrew0 p0 (.activate mcVehId 0)
  let singleTapWouldLookSafe :=
    gMultiCrewProp.tapPreservesPostManaCosts p0 gMultiCrewProp.proposedSpell.get! #[mc22Id]
  let prefTap1? := gMultiCrewProp.preferredManaTap p0 gMultiCrewProp.proposedSpell.get!
  let gMultiCrewTap1 := mustStepAgent46 gMultiCrewProp p0
  let gMultiCrewTap2 := mustStepAgent46 gMultiCrewTap1 p0
  let gMultiCrewPaid := mustApply gMultiCrewTap2 p0 .pay
  let gMultiCrewDone := mustApply gMultiCrewPaid p0 (.choosePermanents #[mc22Id])
  let manaRockDef : CardDef := { name := "P46i4 ManaRock", types := #[.artifact], activatedAbilities := #[ActivatedAbility.manaAbility (.sequence #[(.colorless, .const 1)])] }
  let tapTwoArt2ManaDef : CardDef := {
    name := "P46i4 ArtFoundry"
    types := #[.enchantment]
    activatedAbilities := #[
      { cost := CostSpec.ofItems #[.mana (ManaCost.ofGeneric 2), .tapObjects (.exact 2) (.all #[.hasType .artifact, .tapped false, .controlledBy .you])], effect := Effect.gainLife 3 }
    ]
  }
  let gTwoArt0 :=
    addPermanent
      (addPermanent
        (addPermanent
          (addPermanent (addPermanent g3 tapTwoArt2ManaDef p0 p0) manaRockDef p0 p0)
          manaRockDef p0 p0)
        spareArtDef p0 p0)
      forest p0 p0
  let foundryId := (gTwoArt0.permanentsOf p0).find? (·.name == tapTwoArt2ManaDef.name) |>.get!.id
  let forestTwoArtId := (gTwoArt0.permanentsOf p0).find? (·.name == forest.name) |>.get!.id
  let rocks := (gTwoArt0.permanentsOf p0).filter (·.name == manaRockDef.name)
  let spareCogId := (gTwoArt0.permanentsOf p0).find? (·.name == spareArtDef.name) |>.get!.id
  let gTwoArtProp := mustApply gTwoArt0 p0 (.activate foundryId 0)
  let twoArtPrefPicksLandFirst :=
    match gTwoArtProp.preferredManaTap p0 gTwoArtProp.proposedSpell.get! with
    | some (o, _) => o.id == forestTwoArtId
    | none => false
  let gTwoArtTap1 := mustStepAgent46 gTwoArtProp p0
  let gTwoArtTap2 := mustStepAgent46 gTwoArtTap1 p0
  let gTwoArtPaid := mustApply gTwoArtTap2 p0 .pay
  let gTwoArtDone := mustApply gTwoArtPaid p0 (.choosePermanents #[rocks[1]!.id, spareCogId])
  mustHold "4a_multiCrewSubset"
    (singleTapWouldLookSafe &&
     prefTap1?.any (fun (o, _) => o.id == mc11CId || o.id == mc11GId) &&
     !(gMultiCrewPaid.object! mc22Id).status.tapped &&
     gMultiCrewDone.stack.size == 1) &&
  mustHold "4a_twoArtifactsSubset"
    (twoArtPrefPicksLandFirst && gTwoArtDone.stack.size == 1) &&
  mustHold "4.replay" (replayOk #[gMultiCrewDone, gTwoArtDone])

#guard
  -- 4a(ii). `Agent.choose` `.chooseX` reserves `crewExcl` (`dork22C` kept for `Crew 2`, so `X == 2` from 2 forests):
  let xCrewVehDef : CardDef := {
    name := "P46i4 XSkiff"
    types := #[.artifact]
    subtypes := #[.vehicle]
    power := some (.fixed 4)
    toughness := some (.fixed 4)
    activatedAbilities := #[
      { cost := CostSpec.ofItems #[.mana { symbols := #[.x] }, .tapObjects (.totalPowerAtLeast (.const 2)) (.all #[.otherThan .this, .hasType .creature, .tapped false, .controlledBy .you])], effect := Effect.gainLife 1 }
    ]
  }
  let gXCrew0 :=
    addPermanent
      (addPermanent (addPermanent (addPermanent g3 xCrewVehDef p0 p0) dork22C p0 p0) forest p0 p0)
      forest p0 p0
  let xVehId := (gXCrew0.permanentsOf p0).find? (·.name == xCrewVehDef.name) |>.get!.id
  let xPilotId := (gXCrew0.permanentsOf p0).find? (·.name == dork22C.name) |>.get!.id
  let gXCrewProp := mustApply gXCrew0 p0 (.activate xVehId 0)
  let agentChoosesX2 :=
    match Agent.choose gXCrewProp p0 with
    | some (.chooseX 2) => true
    | _ => false
  let gXCrewStep1 := mustApply gXCrewProp p0 (.chooseX 2)
  let gXCrewStep2 := mustStepAgent46 gXCrewStep1 p0
  let gXCrewStep3 := mustStepAgent46 gXCrewStep2 p0
  let gXCrewDone := mustApply (mustApply gXCrewStep3 p0 .pay) p0 (.choosePermanents #[xPilotId])
  mustHold "4a_agentChooseXReservesCrew"
    (agentChoosesX2 &&
     gXCrewDone.stack.size == 1 &&
     (gXCrewDone.object! gXCrewDone.stack.back!.objectId).chosenX == some 2) &&
  mustHold "4.replay" (replayOk #[gXCrewDone])

#guard
  -- 4b. Spell-scoped `Casting.sacrificeCreatureOrArtifactChoices` & Treasure mana provenance:
  let dualSacPermanentDef : CardDef := {
    name := "P46i4 AltarFiend"
    manaCost := ManaCost.empty
    types := #[.creature]
    subtypes := #[.demon]
    power := some (.fixed 3)
    toughness := some (.fixed 3)
    spellAbility := some { additionalCosts := #[AdditionalCostSpec.mandatory CostSpec.sacrificeCreature] }
    activatedAbilities := #[
      { cost := CostSpec.ofItems #[.sacrifice (.exact 1) (.filter (.all #[.otherThan .this, .any #[.hasType .creature, .hasType .artifact]]))], effect := Effect.gainLife 2 }
    ]
  }
  let gDualSacBf0 := addPermanent (addPermanent g3 dualSacPermanentDef p0 p0) spareArtDef p0 p0
  let fiendBfId := (gDualSacBf0.permanentsOf p0).find? (·.name == dualSacPermanentDef.name) |>.get!.id
  let cogBfId := (gDualSacBf0.permanentsOf p0).find? (·.name == spareArtDef.name) |>.get!.id
  let bfChoicesIncludeArtifact :=
    (gDualSacBf0.sacrificeCreatureOrArtifactChoices p0 fiendBfId).any (·.id == cogBfId)
  let gDualSacAbDone := mustApply (mustApply (mustApply gDualSacBf0 p0 (.activate fiendBfId 0)) p0 .pay) p0 (.sacrifice cogBfId)
  let gDualSpell0 := insertObject (addPermanent (addPermanent g3 spareArtDef p0 p0) bear p0 p0) dualSacPermanentDef p0 (.hand p0)
  let spellCogId := (gDualSpell0.permanentsOf p0).find? (·.name == spareArtDef.name) |>.get!.id
  let gDualSpellProp := mustApply gDualSpell0 p0 (.cast (gDualSpell0.player p0).hand.back!)
  let spellStackId := gDualSpellProp.proposedSpell.get!.spellId
  let gDualSpellAtSac := mustApply gDualSpellProp p0 .pay
  let spellChoicesExcludeArtifact :=
    !(gDualSpellProp.sacrificeCreatureOrArtifactChoices p0 spellStackId).any (fun o => o.name == spareArtDef.name) &&
    (gDualSpellAtSac.apply p0 (.sacrifice spellCogId)).toOption.isNone
  let stackTreasureDef : CardDef := {
    name := "P46i4 ModalTreasure"
    types := #[.artifact]
    subtypes := #[.treasure]
    activatedAbilities := #[{
      cost := CostSpec.ofItems #[.tapSelf, .sacrifice (.exact 1) .self]
      effect := {
        targets := .player
        body := Instruction.addSimpleMana #[.colored .red, .colored .red]
      }
    }]
  }
  let gTr0 := addPermanent g3 stackTreasureDef p0 p0
  let trId := (gTr0.permanentsOf p0)[0]!.id
  let gTrBfDirect := gTr0.addMana p0 (.colored .green) 1 (source := some trId)
  let gTrStackAb := mustApply (mustApply gTr0 p0 (.activate trId 0)) p0 (.target (.player p0))
  let gTrStackRes := mustApply (mustApply (mustApply gTrStackAb p0 .pass) p1 .pass) p2 .pass
  let trTrigAb := TriggeredAbility.ofPattern (.gainLife .you) (Instruction.addSimpleMana #[.colored .blue, .colored .blue])
  let gTrTrigOnStack := gTr0.putTriggeredAbilityOnStack p0 (gTr0.object! trId) trTrigAb "triggers" (eventCause := some testCause)
  let (gTrTrigGone, _) := gTrTrigOnStack.move trId (.graveyard p0) none (cause := some testCause)
  let gTrTrigRes := mustApply (mustApply (mustApply gTrTrigGone p0 .pass) p1 .pass) p2 .pass
  mustHold "4b_spellScopedSacChoices"
    (bfChoicesIncludeArtifact &&
     gDualSacAbDone.stack.size == 1 &&
     spellChoicesExcludeArtifact) &&
  mustHold "4b_treasureProvenance"
    ((gTrBfDirect.player p0).manaPool.units.all (fun u => u.fromTreasure && u.restriction.isNone) &&
     (gTrStackRes.player p0).manaPool.units.size == 2 &&
     (gTrStackRes.player p0).manaPool.units.all (fun u =>
       u.mana == .colored .red && u.fromTreasure && u.restriction.isNone) &&
     (gTrTrigRes.player p0).manaPool.units.size == 2 &&
     (gTrTrigRes.player p0).manaPool.units.all (fun u =>
       u.mana == .colored .blue && u.fromTreasure && u.restriction.isNone)) &&
  mustHold "4.replay" (replayOk #[gDualSacAbDone, gTrBfDirect, gTrStackRes, gTrTrigRes])

private def gobShrineDef : CardDef := {
  name := "P46i4 GoblinShrine"
  types := #[.artifact]
  activatedAbilities := #[{
    cost := CostSpec.ofItems #[.tapSelf]
    effect := {
      body := Instruction.addMana {
        spec := .oneOf .anyColor (.const 1)
        restriction := some (.subtypeSpellOrSource .goblin)
      }
    }
  }]
}

#guard
  -- 4c(i). `PlayerOp.addMana` counted mana (`amount != 1`) & arbitrary-subtype `.subtypeSpellOrSource .goblin`:
  let chargeDynamoDef : CardDef := {
    name := "P46i4 ChargeDynamo"
    types := #[.artifact]
    activatedAbilities := #[{
      cost := CostSpec.ofItems #[.tapSelf]
      effect := { body := Instruction.addMana { spec := .sequence #[(.colored .red, .counterCount (some .charge) .this)] } }
    }]
  }
  let ritual3Def : CardDef := {
    name := "P46i4 Ritual3"
    manaCost := ManaCost.empty
    types := #[.sorcery]
    spellAbility := some { effect := { body := Instruction.addSimpleMana #[.colored .red, .colored .red, .colored .red] } }
  }
  let gDyn0 :=
    let g := addPermanent g3 chargeDynamoDef p0 p0
    let did := (g.permanentsOf p0)[0]!.id
    g.recordPutCounters did .charge 3 (some p0) (cause := some testCause)
  let dynId := (gDyn0.permanentsOf p0)[0]!.id
  let gDynTapped : Game :=
    match gDyn0.activateManaAbility p0 dynId 0 #[.colored .red, .colored .red, .colored .red] with
    | .ok g => g
    | .error e => panic! e
  let gRit0 := insertObject g3 ritual3Def p0 (.hand p0)
  let gRitRes :=
    mustApply (mustApply (mustApply (mustApply gRit0 p0 (.cast (gRit0.player p0).hand.back!)) p0 .pass) p1 .pass) p2 .pass
  let gobPermanentDef : CardDef := {
    name := "P46i4 GoblinTinkerer"
    manaCost := ManaCost.ofColor .red
    types := #[.creature]
    subtypes := #[.goblin]
    power := some (.fixed 1)
    toughness := some (.fixed 1)
    activatedAbilities := #[
      { cost := CostSpec.ofItems #[.mana (ManaCost.ofGeneric 1)], effect := Effect.gainLife 2 }
    ]
  }
  let nonGobArtDef : CardDef := {
    name := "P46i4 PlainRelic"
    types := #[.artifact]
    activatedAbilities := #[
      { cost := CostSpec.ofItems #[.mana (ManaCost.ofGeneric 1)], effect := Effect.gainLife 1 }
    ]
  }
  let gGob0 :=
    insertObject
      (addPermanent (addPermanent (addPermanent g3 gobShrineDef p0 p0) gobPermanentDef p0 p0) nonGobArtDef p0 p0)
      gobPermanentDef p0 (.hand p0)
  let shrineId := (gGob0.permanentsOf p0).find? (·.name == gobShrineDef.name) |>.get!.id
  let gobPermId := (gGob0.permanentsOf p0).find? (·.name == gobPermanentDef.name) |>.get!.id
  let plainRelicId := (gGob0.permanentsOf p0).find? (·.name == nonGobArtDef.name) |>.get!.id
  let gobHandId := (gGob0.player p0).hand.back!
  let gGobMana : Game :=
    match gGob0.activateManaAbility p0 shrineId 0 #[.colored .red] with
    | .ok g => g
    | .error e => panic! e
  let gGobAbPaid := mustApply (mustApply gGobMana p0 (.activate gobPermId 0)) p0 .pay
  let gGobSpellPaid := mustApply (mustApply gGobMana p0 (.cast gobHandId)) p0 .pay
  let gNonGobAbProp := mustApply gGobMana p0 (.activate plainRelicId 0)
  let gNonGobAbRev := mustApply gNonGobAbProp p0 .pay
  let nonGobAbRejected :=
    gNonGobAbRev.stack.isEmpty &&
    gNonGobAbRev.proposedSpell.isNone &&
    (gNonGobAbRev.player p0).manaPool.restrictedEntries == #[(.colored .red, .subtypeSpellOrSource .goblin)]
  mustHold "4c_addManaNumberSelector"
    ((gDynTapped.player p0).manaPool.red == 3 && (gRitRes.player p0).manaPool.red == 3) &&
  mustHold "4c_arbitrarySubtypeSpendOnly"
    ((gGobMana.player p0).manaPool.restrictedEntries == #[(.colored .red, .subtypeSpellOrSource .goblin)] &&
     gGobAbPaid.stack.size == 1 &&
     gGobSpellPaid.stack.size == 1 &&
     nonGobAbRejected) &&
  mustHold "4.replay" (replayOk #[gDynTapped, gRitRes, gGobAbPaid])

#guard
  -- 4c(ii). Layer 3 `TextChange` (`.replaceCreatureType`) mana parity:
  let archdruidDef : CardDef := {
    creature "P46i4 Archdruid" ManaCost.empty #[.druid] 2 2 with
    activatedAbilities := #[ActivatedAbility.manaAbility
      (.sequence #[(.colored .green, .count (.inZones .battlefield (.all #[.hasSubtype (.literal .elf), .controlledBy .you])))])]
  }
  let powerChanDef : CardDef := {
    creature "P46i4 PowerChan" ManaCost.empty #[.druid] 2 2 with
    activatedAbilities := #[ActivatedAbility.manaAbility
      (.oneOf .anyColor (.objectStat .power .this))
      (restriction := some .elf)]
  }
  let dragonHoardSpellDef : CardDef := {
    name := "P46i4 DragonRitual"
    manaCost := ManaCost.empty
    types := #[.sorcery]
    spellAbility := some { effect := {
      body := Instruction.addMana {
        spec := .combination .anyColor (.const 4)
        restriction := some (.subtypeSpell .dragon)
      }
    } }
  }
  let gL3Base :=
    insertObject
      (addPermanent
        (addPermanent
          (addPermanent
            (addPermanent (addPermanent g3 archdruidDef p0 p0) powerChanDef p0 p0)
            gobShrineDef p0 p0)
          bear p0 p0)
        bear p0 p0)
      dragonHoardSpellDef p0 (.hand p0)
  let archId := (gL3Base.permanentsOf p0).find? (·.name == archdruidDef.name) |>.get!.id
  let pchanId := (gL3Base.permanentsOf p0).find? (·.name == powerChanDef.name) |>.get!.id
  let l3ShrineId := (gL3Base.permanentsOf p0).find? (·.name == gobShrineDef.name) |>.get!.id
  let hoardHandId := (gL3Base.player p0).hand.back!
  let gL3Changed :=
    (((gL3Base.createEffect
        (.layered (.objects #[archId]) (.text (.replaceCreatureType .elf .bear)) .untilEndOfTurn)
        (cause := some testCause)).createEffect
      (.layered (.objects #[pchanId]) (.text (.replaceCreatureType .elf .goblin)) .untilEndOfTurn)
      (cause := some testCause)).createEffect
      (.layered (.objects #[l3ShrineId]) (.text (.replaceCreatureType .goblin .wizard)) .untilEndOfTurn)
      (cause := some testCause))
  let gArchTapped : Game :=
    match gL3Changed.activateManaAbility p0 archId 0 #[.colored .green, .colored .green] with
    | .ok g => g
    | .error e => panic! e
  let gPchanTapped : Game :=
    match gL3Changed.activateManaAbility p0 pchanId 0 #[.colored .red, .colored .red] with
    | .ok g => g
    | .error e => panic! e
  let gL3ShrineTapped : Game :=
    match gL3Changed.activateManaAbility p0 l3ShrineId 0 #[.colored .blue] with
    | .ok g => g
    | .error e => panic! e
  let gHoardCast := mustApply gL3Changed p0 (.cast hoardHandId)
  let hoardStackId := gHoardCast.stack.back!.objectId
  let gHoardText :=
    gHoardCast.createEffect
      (.layered (.objects #[hoardStackId]) (.text (.replaceCreatureType .dragon .goblin)) .indefinite)
      (cause := some testCause)
  let gHoardResPrompt := mustApply (mustApply (mustApply gHoardText p0 .pass) p1 .pass) p2 .pass
  mustHold "4c_layer3TextChangeMana"
    ((gArchTapped.player p0).manaPool.green == 2 &&
     (gPchanTapped.player p0).manaPool.restrictedEntries ==
       #[(.colored .red, .subtypeSpellOrSource .goblin), (.colored .red, .subtypeSpellOrSource .goblin)] &&
     (gL3ShrineTapped.player p0).manaPool.restrictedEntries == #[(.colored .blue, .subtypeSpellOrSource .wizard)] &&
     (match gHoardResPrompt.pending with
      | .resolutionChoice q (.chooseOption (.color 4 r? _ _)) => q == p0 && r? == some (.subtypeSpell .goblin)
      | _ => false)) &&
  mustHold "4.replay" (replayOk #[gArchTapped, gPchanTapped, gL3ShrineTapped, gHoardResPrompt])

end Part12G4


end Phase46Item4EventAlignment

end Mtg.Engine.EventTests.Shard2

-- Merged from Part13.lean
namespace Mtg.Engine.EventTests.Shard3
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

section Phase47Item1EventAlignment

namespace Part13G1

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def p3 : PlayerId := ⟨3⟩

private def g4 :=
  (miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })).change
    (.addPlayer { id := p3, name := "Jace" })

private def legBearDef : CardDef := { bear with name := "P47i1 LegBear", supertypes := #[.legendary] }

-- 1a(ii). Control-owner vs non-owner `.finishResolution` driver separation:
--         All-passed non-empty stack `.concedeTail` IS a control owner (`hasControlOwner == true`),
--         resolves the top spell (`resolveTop`) and grants priority to `activePlayer` (`p0`),
--         so `finishAndGrantPriority p2` does NOT insert `.receivePriority p2`:
private def zeroInstDef : CardDef := {
  name := "P47i1 Inst"
  manaCost := ManaCost.zero
  types := #[.instant]
  spellAbility := some { effect := Effect.gainLife 1 }
}

-- 1b(ii). Delimited `.proposalScope` unwind across cost reversal (`.resumeProposalCostAfterLeave`)
--         and `.restorePending .none` chaining into reversal:
private def sorc3Def : CardDef := {
  name := "P47i1 Sorc3"
  manaCost := ManaCost.ofGeneric 3
  types := #[.sorcery]
  spellAbility := some { effect := Effect.gainLife 2 }
}

#guard
  -- 1a(i). `Concede.runConcedeTail` direct execution (priority recipient vs combat damage prompt):
  let cplGrantsP1 : ConcedeTailState :=
    { remaining := #[p2], wasIdlePriority := true, savedPriority := some p1 }
  let cplCombatDmg : ConcedeTailState :=
    { remaining := #[p2], wasAssigningCombatDamage := some true }
  let gAtkReady := addPermanent g4 bear p0 p0
  let atkId := (gAtkReady.permanentsOf p0)[0]!.id
  let gWithAttacker :=
    gAtkReady.record (GameEvent.attacked gAtkReady.turnNumber p0 (gAtkReady.snapshot (gAtkReady.object! atkId)) p1)
  let gMultiBlocked0 := addPermanent (addPermanent gWithAttacker bear p1 p1) hero p1 p1
  let p1BlkIds := (gMultiBlocked0.permanentsOf p1).map (·.id)
  let gMultiBlocked :=
    (gMultiBlocked0.record
      (GameEvent.blockersDeclared gMultiBlocked0.turnNumber p1
        #[(gMultiBlocked0.snapshot (gMultiBlocked0.object! p1BlkIds[0]!), atkId),
          (gMultiBlocked0.snapshot (gMultiBlocked0.object! p1BlkIds[1]!), atkId)]
        (cause := some (.turnBased .declareBlockers)))).record
      (GameEvent.becameBlocked gMultiBlocked0.turnNumber
        (gMultiBlocked0.snapshot (gMultiBlocked0.object! atkId)) p1BlkIds
        (cause := some (.turnBased .declareBlockers)))
  let gCplGrant := g4.runConcedeTail cplGrantsP1
  let gCplNoGrant := gMultiBlocked.runConcedeTail cplCombatDmg
  mustHold "1a.concedeTailAndControlOwnerSeparation" (mustHold "1a_concedeTailExecution"
      ((gCplGrant.player p2).leftTheGame &&
       gCplGrant.pending == .none &&
       gCplGrant.priority == p1 &&
       (gCplNoGrant.player p2).leftTheGame &&
       gCplNoGrant.pending == .assignCombatDamage p0 true)) &&
  mustHold "1.replay" (replayOk #[gCplGrant]) &&
  mustHold "1.replay" (replayOk #[gCplNoGrant])

#guard
  let gStackHand := insertObject g4 zeroInstDef p0 (.hand p0)
  let gStackReady := mustApply gStackHand p0 (.cast (gStackHand.player p0).hand.back!)
  let gAllPassedStack := gStackReady.change (.consecutivePasses 4)
  let fcAllPassed : ConcedeTailState := { wasIdlePriority := true }
  let gAllPassedRun := gAllPassedStack.runConcedeTail fcAllPassed
  let gAllPassedQueued :=
    gAllPassedStack.changes #[
      .pushContinuationFrame {},
      .pushTask (.driver (.concedeTail fcAllPassed)) ]
  let preAllPassedLen := gAllPassedQueued.events.size
  let gAllPassedAfterGrant := gAllPassedQueued.finishAndGrantPriority p2
  let noAllPassedOverwrite :=
    !(gAllPassedAfterGrant.events.extract preAllPassedLen gAllPassedAfterGrant.events.size).any fun ev =>
      ev.change == .engine (.insertTask 0 (.driver (.receivePriority p2))) ||
        ev.change == .engine (.pushTask (.driver (.receivePriority p2)))
  -- Conversely, `.driver .finishResolution` alone is NOT a control owner (`!hasControlOwner`),
  -- so `finishAndGrantPriority p3` inserts `.receivePriority p3` beneath it and grants `p3`:
  let gFcImplicit0 :=
    g4.changes #[
      .pushContinuationFrame {},
      .pushTask (.driver .finishResolution) ]
  let gFcImplicitGranted := gFcImplicit0.finishAndGrantPriority p3
  -- `.beginStepCont .untap` grants no priority on its own (CR 502.4), and carries through to an enclosing `.upkeep` driver:
  let gUntapSolo := (g4.change (.priority p3)).runTurnStep (.beginStepCont .untap)
  let gUntapWithUpkeep :=
    (g4.changes #[
      .pushTask (.driver (.turnStep (.beginStepCont .upkeep))),
      .pushTask (.driver (.turnStep (.beginStepCont .untap))) ]).runUntilIdleOrPrompt 0
  let untapCarryOk :=
    gUntapSolo.step == .untap &&
    gUntapSolo.priority == p3 &&
    gUntapSolo.pending == .none &&
    !gUntapSolo.hasControlOwner &&
    gUntapWithUpkeep.step == .upkeep &&
    gUntapWithUpkeep.priority == p0 &&
    gUntapWithUpkeep.pending == .none
  mustHold "1a.concedeTailAndControlOwnerSeparation" (mustHold "1a_controlOwnerSeparation"
      (gAllPassedRun.stack.isEmpty &&
       (gAllPassedRun.player p0).life == 21 &&
       gAllPassedRun.pending == .none &&
       gAllPassedRun.priority == p0 &&
       gAllPassedQueued.hasControlOwner &&
       noAllPassedOverwrite &&
       gAllPassedAfterGrant.priority == p0 &&
       (gAllPassedAfterGrant.player p0).life == 21 &&
       !gFcImplicit0.hasControlOwner &&
       gFcImplicit0.hasDriver &&
       gFcImplicitGranted.priority == p3 &&
       untapCarryOk)) &&
  mustHold "1.replay" (replayOk #[gAllPassedAfterGrant]) &&
  mustHold "1.replay" (replayOk #[gFcImplicitGranted])

#guard
  -- 1a(iii). Open-resolution post-cast recipient (`activePlayer == p0`, not `caster == p2`),
  --          non-granting `finishPostCast` prompt (`pendingMayCastFromExile`), and `finishAndGrantPriority`
  --          preserving non-active `queuedPriorityRecipient?` (`some p2`) across `promptTriggerTargetsIfNeeded`:
  let gAnchorBase := addPermanent g4 ({ name := "P47i1 Anchor", types := #[.artifact] }) p0 p0
  let tgtTrigAnchor := (gAnchorBase.permanentsOf p0).back!
  let tgtTrigAb : TriggeredAbility :=
    TriggeredAbility.mkTrigger (.gainLife .you)
      { targets := .player, body := Instruction.gainLifeFixed 1 (.target 0) }
  let gWithUnannTrig :=
    gAnchorBase.putTriggeredAbilityOnStack p0 tgtTrigAnchor tgtTrigAb "triggers" (eventCause := some testCause)
  let gTrigTargetGranted := gWithUnannTrig.finishAndGrantPriority p2
  let gExCastPromptBase := insertObject g4 zeroInstDef p2 .exile
  let exCastPromptId := (gExCastPromptBase.objects.filter (fun (o : GameObject) => o.zone == Zone.exile)).back!.id
  let gFinishPostCastPrompt :=
    gExCastPromptBase.changes #[
      .pushContinuationFrame {},
      .pendingMayCastFromExile (some (p2, #[exCastPromptId], 1)) ]
  let gPcOpenContRun :=
    (g4.changes #[
      .pushContinuationFrame {},
      .pushTask (.driver (.receivePriority p0)),
      .pushTask (.driver .finishResolution),
      .pushTask (.work (.finishPostCast p2 true)) ]).runUntilIdleOrPrompt 0
  let gPcDirectP2Run := (g4.pushTask (.work (.finishPostCast p2 true))).runUntilIdleOrPrompt 0
  let gPcPromptRun := (gFinishPostCastPrompt.pushTask (.work (.finishPostCast p2 true))).runUntilIdleOrPrompt 0
  mustHold "1a.concedeTailAndControlOwnerSeparation" (mustHold "1a_openContTriggerTargetQueuedPriority"
      (gPcOpenContRun.pending == .none &&
       gPcOpenContRun.priority == p0 &&
       gPcDirectP2Run.pending == .none &&
       gPcDirectP2Run.priority == p2 &&
       gPcPromptRun.pending == .resolutionChoice p2 (.castDuringResolution (.exileCasts #[exCastPromptId] 1)) &&
       gTrigTargetGranted.pending == .chooseTargets p0 &&
       gTrigTargetGranted.queuedPriorityRecipient? == some p2)) &&
  mustHold "1.replay" (replayOk #[gTrigTargetGranted])

#guard
  -- 1b(i). Step / turn / cleanup runtime pauses & skipped-`.draw` execution:
  let gCsntNoBegin := (g4.change (.priority p3)).runTurnStep (.continueStartNextTurn p1 #[] false)
  let gBeginTurnP0 := (g4.change (.priority p3)).runTurnStep .beginTurnAfterStartExpiry
  let gP0Gone := mustApply g4 p0 .concede
  let gBeginTurnP0Gone := gP0Gone.runTurnStep .beginTurnAfterStartExpiry
  -- `continueStartNextTurn` (`runBeginTurn == true`) resumes after a `.chooseLegend` pause and grants `p1` priority:
  let gCsntLeg0 := addPermanent (addPermanent g4 legBearDef p0 p0) legBearDef p0 p0
  let csntLeg2Id := (gCsntLeg0.permanentsOf p0)[1]!.id
  let gCsntLeg1 :=
    mustApply
      (gCsntLeg0.createEffect (.layered (.objects #[csntLeg2Id]) (.control p2) (.untilNextTurnOf p2))
        (cause := some testCause))
      p2 .concede
  let gCsntLeg1Tasks := gCsntLeg1.tasks.filter (fun f => !f.isControlOwner)
  let gCsntLeg1Queued :=
    gCsntLeg1.change (.setTasks (#[.driver (.turnStep (.continueStartNextTurn p1 #[p2] true))] ++ gCsntLeg1Tasks))
  let gCsntLeg1StillPaused := gCsntLeg1Queued.runUntilIdleOrPrompt 0
  let csntLegKeepId :=
    match gCsntLeg1Queued.pending with
    | .chooseLegend _ _ ids => ids[0]!
    | _ => csntLeg2Id
  let gCsntLegDone := mustApply gCsntLeg1Queued p0 (.keepLegend csntLegKeepId)
  let csntLegendPauseOk :=
    gCsntLeg1Queued.hasControlOwner &&
    gCsntLeg1StillPaused.pending == gCsntLeg1Queued.pending &&
    gCsntLegDone.activePlayer == p1 &&
    gCsntLegDone.step == .upkeep &&
    gCsntLegDone.priority == p1 &&
    gCsntLegDone.pending == .none
  -- Turn 1 2-player upkeep (`started`) skips `.draw` -> `.precombatMain` grants priority to `p0`:
  let gSkippedDrawRun := started.runTurnStep (.beginStepCont .draw)
  let skippedDrawOk :=
    gSkippedDrawRun.step == .precombatMain &&
    gSkippedDrawRun.priority == p0 &&
    gSkippedDrawRun.pending == .none
  -- Cleanup drains queued `.endControlExileLoop` BEFORE `.cleanupAfterDiscard` so LTB triggers trigger CR 514.3a priority:
  let ltbBearDef : CardDef := {
    bear with
    name := "P47i1 LtbBear"
    triggeredAbilities := #[TriggeredAbility.mkTrigger .thisLeaves (Effect.gainLife 1)]
  }
  let gCleanupDrain0 := addPermanent g4 ltbBearDef p0 p0
  let ltbPerm := (gCleanupDrain0.permanentsOf p0)[0]!
  let gCleanupDrainPaused :=
    gCleanupDrain0.changes #[
      .pushContinuationFrame {},
      .pushTask (.driver (.turnStep .cleanupAfterDiscard)),
      .pushTask (.work (.endControlExileLoop #[(ltbPerm.id, ltbPerm.name, some p0)] (some testCause) none #[])) ]
  let gCleanupDrainRun := gCleanupDrainPaused.runUntilIdleOrPrompt 0
  let cleanupDrainOk :=
    gCleanupDrainRun.cleanupGivesPriority &&
    gCleanupDrainRun.priority == p0 &&
    gCleanupDrainRun.stack.size == 1 &&
    gCleanupDrainRun.pending == .none
  let g2pOver := mustApply started p0 .concede
  let g2pOverRun := g2pOver.runTurnStep .beginTurnAfterStartExpiry
  mustHold "1b.turnStepExecutionAndProposalScopeReversal" (mustHold "1b_stepTurnCleanupExecution"
      (gCsntNoBegin.activePlayer == p1 &&
       gCsntNoBegin.priority == p3 &&
       gCsntNoBegin.pending == .none &&
       !gCsntNoBegin.hasControlOwner &&
       gBeginTurnP0.step == .upkeep &&
       gBeginTurnP0.priority == p0 &&
       gBeginTurnP0.pending == .none &&
       gBeginTurnP0Gone.step == .upkeep &&
       gBeginTurnP0Gone.priority == p1 &&
       gBeginTurnP0Gone.pending == .none &&
       g2pOverRun.over &&
       g2pOverRun.events.size == g2pOver.events.size &&
       csntLegendPauseOk &&
       skippedDrawOk &&
       cleanupDrainOk)) &&
  mustHold "1.replay" (replayOk #[gCsntLegDone]) &&
  mustHold "1.replay" (replayOk #[gCleanupDrainRun])

#guard
  let gUnpayableBase := insertObject (emptyHand g4 p0) sorc3Def p0 (.hand p0)
  let unpayableHandId := (gUnpayableBase.player p0).hand.back!
  let revCostStep : TaskFrame :=
    .work (.finishPostStep (.resumeProposalCostAfterLeave p0 (.resolutionChoice p0 (.payProposalCost unpayableHandId .discardCard))))
  let mkUnpayableProp (outerTasks : Array TaskFrame) : Game :=
    let g0 := outerTasks.foldl (fun acc f => acc.pushTask f) gUnpayableBase
    (mustApply g0 p0 (.cast unpayableHandId)).change (.pending .none)
  -- Reversing inside `.proposalScope` discards speculative tasks above `.proposalScope` (`.receivePriority p3` / `gainLife`)
  -- and resumes the enclosing driver beneath `.proposalScope` (`p2` vs `p3`):
  let gSeqFinishFraLeft :=
    ((mkUnpayableProp #[.driver (.receivePriority p2), .driver .finishResolution]).changes #[
      .pushTask (.driver (.receivePriority p3)),
      .pushTask revCostStep ]).runUntilIdleOrPrompt 0
  let gSeqFinishFraRight :=
    ((mkUnpayableProp #[.driver (.receivePriority p2)]).changes #[
      .pushTask (.driver (.receivePriority p3)),
      .pushTask (.work (.gainLife p0 5 (some testCause))),
      .pushTask revCostStep ]).runUntilIdleOrPrompt 0
  let gSeqExplicitP3 :=
    ((mkUnpayableProp #[.driver (.receivePriority p3)]).changes #[
      .pushTask (.driver .finishResolution),
      .pushTask revCostStep ]).runUntilIdleOrPrompt 0
  -- `.restorePending .none` above `revCostStep` completes as a no-op, then `revCostStep` unwinds `.proposalScope`
  -- (discarding speculative `.receivePriority p3`) and resumes enclosing `.receivePriority p2`:
  let gRestorePopRev :=
    ((mkUnpayableProp #[.driver (.receivePriority p2)]).changes #[
      .pushContinuationFrame {},
      .pushTask (.driver (.receivePriority p3)),
      .pushTask revCostStep,
      .pushTask (.work (.restorePending .none)) ]).runUntilIdleOrPrompt 0
  mustHold "1b.turnStepExecutionAndProposalScopeReversal" (mustHold "1b_proposalScopeCostReversal"
      (gSeqFinishFraLeft.proposedSpell.isNone &&
       gSeqFinishFraLeft.priority == p2 &&
       gSeqFinishFraRight.proposedSpell.isNone &&
       gSeqFinishFraRight.priority == p2 &&
       (gSeqFinishFraRight.player p0).life == 20 &&
       gSeqExplicitP3.proposedSpell.isNone &&
       gSeqExplicitP3.priority == p3 &&
       gRestorePopRev.proposedSpell.isNone &&
       gRestorePopRev.priority == p2)) &&
  mustHold "1.replay" (replayOk #[gSeqFinishFraLeft]) &&
  mustHold "1.replay" (replayOk #[gSeqFinishFraRight]) &&
  mustHold "1.replay" (replayOk #[gSeqExplicitP3]) &&
  mustHold "1.replay" (replayOk #[gRestorePopRev])

#guard
  -- 1c(i). Stacked `.sbaFixpoint` frames preserve both saved prompts sequentially (LIFO) before running lower `.work` tail:
  let payGen (q : PlayerId) (n : Nat) : Pending :=
    .resolutionChoice q (.chooseBool s!"may pay \{{n}}"
      (cost? := some (CostSpec.ofGeneric n))
      (defaultAns := .payManaForAgent) (kind := .interp true none))
  let gLegBase := addPermanent (addPermanent g4 legBearDef p0 p0) legBearDef p0 p0
  let legIds := ((gLegBase.permanentsOf p0).filter (·.name == legBearDef.name)).map (·.id)
  let gMergeBoth0 :=
    gLegBase.changes #[
      .pushContinuationFrame {},
      .pushTask (.work (.gainLife p0 7 (some testCause))),
      .pushTask (.sbaFixpoint { savedPending := some (payGen p0 2), departed := #[p2] }),
      .pending (.chooseLegend p0 legBearDef.name legIds) ]
  let (gMergeBoth1, _, _) :=
    ((gMergeBoth0.record (GameEvent.playerLost gMergeBoth0.turnNumber p2 .lifeZeroOrLess)).record
      (GameEvent.playerLost gMergeBoth0.turnNumber p3 .lifeZeroOrLess)).checkSBACountedWithLeaves
      (savedIn := some (payGen p0 5)) (departedIn := #[p3])
  let gMergePrompt1 := mustApply gMergeBoth1 p0 (.keepLegend legIds[0]!)
  let gMergePrompt2 := mustApply gMergePrompt1 p0 .decline
  let gMergeDone := mustApply gMergePrompt2 p0 .decline
  -- 1c(ii). Deferred post-`curPending` `Leaving.playerLeavesGameCore` stash reopen (`reopenDeferredExileCasts`):
  let gStash0 := insertObject g4 sorc3Def p0 .exile
  let stashExId := (gStash0.objects.filter (fun (o : GameObject) => o.zone == Zone.exile)).back!.id
  let gStashBlockedByP2 :=
    gStash0.changes #[
      .pushContinuationFrame {},
      .continuation (.pendingMayCastFromExile (some (p0, #[stashExId], 1))),
      .pending (payGen p2 2) ]
  let gStashReopened := mustApply gStashBlockedByP2 p2 .concede
  let item1cOk :=
    mustHold "1c_stackedSbaFixpointBothPromptsAndTail"
      (gMergePrompt1.pending == payGen p0 5 &&
       gMergePrompt2.pending == payGen p0 2 &&
       gMergeDone.pending == .none &&
       (gMergeDone.player p0).life == 27 &&
       (gMergeDone.player p2).leftTheGame &&
       (gMergeDone.player p3).leftTheGame) &&
    mustHold "1c_reopenDeferredExileStash"
      (gStashReopened.pending == .resolutionChoice p0 (.castDuringResolution (.exileCasts #[stashExId] 1)) &&
       gStashReopened.pendingMayCastFromExile.isNone)
  mustHold "1c.stackedSbaFixpointAndDeferredStashReopen" item1cOk &&
  mustHold "1.replay" (replayOk #[gMergeDone]) &&
  mustHold "1.replay" (replayOk #[gStashReopened])

end Part13G1

end Phase47Item1EventAlignment

section Phase47Item2EventAlignment

namespace Part13G2

private def p0 : PlayerId := ⟨0⟩

private def p2 : PlayerId := ⟨2⟩

private def p3 : PlayerId := ⟨3⟩

private def g4 :=
  (miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })).change
    (.addPlayer { id := p3, name := "Jace" })

private def sorc3Def : CardDef := {
  name := "P47i2 Sorc3"
  manaCost := ManaCost.ofGeneric 3
  types := #[.sorcery]
  spellAbility := some { effect := Effect.gainLife 2 }
}

-- 2a(ii). CR 707.12 card-copy Adventure in `.exile -> .stack`, departed-stack tracing, and return-to-`.exile` stop:
private def advCardDef : CardDef := {
  bear with
  name := "P47i2 CopyKnight"
  manaCost := ManaCost.ofGeneric 3
  subFaces := #[{
    kind := .adventure
    name := "P47i2 CopyQuest"
    manaCost := ManaCost.ofGeneric 2
    types := #[.instant]
    spellAbility := some { effect := Effect.gainLife 1 }
  }]
}

-- 2a(iii). `CastSpell` `prepPerm` guard skipped when `mayCastExiledBySource` holds:
private def nullSummonerDef : CardDef := {
  bear with
  name := "P47i2 NullSummoner"
  staticAbilities := #[.castExiledWithSevenInGraveyard]
}

private def prepHostDef : CardDef := {
  bear with
  name := "P47i2 UnprepHost"
  subFaces := #[{ kind := .prepare, name := "P47i2 Prep", manaCost := ManaCost.zero, types := #[.instant], spellAbility := some { effect := Effect.gainLife 1 }}]
}

private def gNull0 :=
  Id.run do
    let mut g := addPermanent (addPermanent g4 nullSummonerDef p0 p0) prepHostDef p0 p0
    for _ in [0:7] do
      g := insertObject g bear p0 (.graveyard p0)
    return g

private def nullId := (gNull0.permanentsOf p0).find? (·.name == nullSummonerDef.name) |>.get!.id

#guard
  -- 2a(i). Strict live-exile vs historical `depIdx` `requireSubtype` filtering + `Turns` `hadPlayable` expiry logs:
  let gReqSub0 := insertObject g4 sorc3Def p0 .exile
  let reqExId := (gReqSub0.objects.filter (fun (o : GameObject) => o.zone == Zone.exile)).back!.id
  let gReqNoElf :=
    gReqSub0.createEffect
      (.permission (some p0)
        (.playFromExile reqExId { player := p0, withoutManaCost := true, requireSubtype := some .elf })
        .untilEndOfTurn)
      (cause := some testCause)
  let reqObjNoElf := gReqNoElf.object! reqExId
  let preNoElfEotLog := gReqNoElf.log.size
  let gReqNoElfEot := gReqNoElf.clearEOT
  let noElfEotLogs := gReqNoElfEot.log.extract preNoElfEotLog gReqNoElfEot.log.size
  -- Add an Elf: now playable, `clearEOT` logs `"can no longer be played from exile"`, AND if cast onto `.stack`
  -- before the Elf leaves, historical `depIdx` preserves `withoutManaCost` on `.stack`!
  let gReqWithElf := addPermanent gReqNoElf llanowarElves p0 p0
  let elfId := (gReqWithElf.permanentsOf p0).find? (·.name == llanowarElves.name) |>.get!.id
  let preWithElfEotLog := gReqWithElf.log.size
  let gReqWithElfEot := gReqWithElf.clearEOT
  let withElfEotLogs := gReqWithElfEot.log.extract preWithElfEotLog gReqWithElfEot.log.size
  let gReqOnStack := mustApply gReqWithElf p0 (.cast reqExId)
  let reqStackId := gReqOnStack.stack.back!.objectId
  let (gReqElfGoneOnStack, _) := gReqOnStack.move elfId .exile none (cause := some testCause)
  let gCopyAdvHand := insertObject g4 advCardDef p0 (.hand p0)
  let (gCopyAdv0, copyAdvExId) :=
    gCopyAdvHand.move (gCopyAdvHand.player p0).hand.back! .exile none (isCopy := some true) (cause := some testCause)
  let gCopyAdv1 :=
    gCopyAdv0.createEffect
      (.permission (some p0) (.playFromExile copyAdvExId { player := p0, withoutManaCost := true }) .untilEndOfTurn)
      (cause := some testCause)
  let gCopyAdvStack := mustApply gCopyAdv1 p0 (.castAdventure copyAdvExId)
  let copyAdvStackId := gCopyAdvStack.stack.back!.objectId
  let copyAdvStackObj := gCopyAdvStack.object! copyAdvStackId
  -- Departed-stack tracing (`reqStackId` moved `.stack -> .graveyard p0`) & return-to-`.exile` stop (`reqStackId` moved `.stack -> .exile`):
  let (gDepartedStack, _) := gReqOnStack.move reqStackId (.graveyard p0) none (cause := some testCause)
  let (gReturnedExile, reExiledId) := gReqOnStack.move reqStackId .exile none (cause := some testCause)
  mustHold "2a.strictExilePermsCopyAdvAndPrepGuard" (mustHold "2a_requireSubtypeStrictAndHistorical"
      ((gReqNoElf.playPermissionsFor p0 reqObjNoElf).isEmpty &&
       (gReqNoElf.activePlayPermissions reqObjNoElf).isEmpty &&
       (gReqNoElf.bestActivePlayPermission? reqObjNoElf).isNone &&
       !gReqNoElf.playsWithoutPayingManaCost reqObjNoElf &&
       gReqNoElf.playManaCost reqObjNoElf sorc3Def == ManaCost.ofGeneric 3 &&
       !noElfEotLogs.any (·.contains "can no longer be played from exile") &&
       withElfEotLogs.any (· == s!"{sorc3Def.name} can no longer be played from exile")) &&
  mustHold "2.replay" (replayOk #[gReqNoElfEot]) &&
  mustHold "2.replay" (replayOk #[gReqWithElfEot]) &&
  mustHold "2a.strictExilePermsCopyAdvAndPrepGuard" ((gReqElfGoneOnStack.playPermissionsFor p0 (gReqElfGoneOnStack.object! reqStackId)).any (·.withoutManaCost))) &&
  mustHold "2.replay" (replayOk #[gReqElfGoneOnStack]) &&
  mustHold "2a.strictExilePermsCopyAdvAndPrepGuard" (mustHold "2a_cardCopyAdvDepartedStackAndReExile"
      (copyAdvStackObj.isCopy &&
       copyAdvStackObj.isAdventureSpell &&
       (gCopyAdvStack.playPermissionEntriesOf copyAdvStackId).size == 1 &&
       (gCopyAdvStack.playPermissionFor? p0 copyAdvStackObj).any (·.withoutManaCost) &&
       (gDepartedStack.playPermissionEntriesOf reqStackId).size == 1 &&
       (gReturnedExile.playPermissionEntriesOf reExiledId).isEmpty)) &&
  mustHold "2.replay" (replayOk #[gCopyAdvStack]) &&
  mustHold "2.replay" (replayOk #[gDepartedStack]) &&
  mustHold "2.replay" (replayOk #[gReturnedExile])

#guard
  let unprepHostId := (gNull0.permanentsOf p0).find? (·.name == prepHostDef.name) |>.get!.id
  let zeroInstDef2 : CardDef := { name := "P47i2 ZeroBolt", manaCost := ManaCost.zero, types := #[.instant], spellAbility := some { effect := Effect.gainLife 1 }}
  let gNull1 := insertObject gNull0 zeroInstDef2 p0 (.hand p0)
  let handBoltId := (gNull1.player p0).hand.back!
  let (gNull2Raw, nullExId) := gNull1.move handBoltId .exile none (cause := some testCause)
  let gNull2 := gNull2Raw.changeObject nullExId (.exiledBy (some nullId))
  let gNullWithStalePrep :=
    gNull2.createEffect
      (.permission (some p0) (.playFromExile nullExId { player := p0, withoutManaCost := true, prepareSource := some unprepHostId }) .untilEndOfTurn)
      (cause := some testCause)
  let gNullCastOk := mustApply gNullWithStalePrep p0 (.cast nullExId)
  -- 2b. One-shot paid resolution casts (`paidResolutionOrigPerm?`, `ResolutionChoices` `.castDuringResolution`)
  --     vs unpayable `payLifeEqualManaValue`, plus `Impending` under clean `.playFromExile` & `Adventure` exile permissions:
  let gPaidRes0 := ((insertObject g4 sorc3Def p0 .exile).loseLife p0 18).addMana p0 .colorless 3
  let paidResExId := (gPaidRes0.objects.filter (fun (o : GameObject) => o.zone == Zone.exile)).back!.id
  let gPaidResUnpayableLife :=
    gPaidRes0.createEffect
      (.permission (some p0) (.playFromExile paidResExId { player := p0, payLifeEqualManaValue := true }) .untilEndOfTurn)
      (cause := some testCause)
  let gMayCastCardsPrompt :=
    gPaidResUnpayableLife.change (.pending (.resolutionChoice p0 (.castDuringResolution {
      eligible := #[paidResExId]
      withoutPaying := false
      exileInstantSorceryInstead := false
      defaultTryCast := true
      agentTryCast := true
      prompt := "may cast a spell, or decline"
    })))
  let gMayCastCardsProposed := mustApply gMayCastCardsPrompt p0 (.cast paidResExId)
  let gMayCastCardsPaid := mustApply gMayCastCardsProposed p0 .pay
  -- Conversely, when `p0` has 20 life, `paidResolutionOrigPerm?` DOES select `payLifeEqualManaValue`:
  let gPaidResHealthy0 := insertObject g4 sorc3Def p0 .exile
  let paidResHealthyId := (gPaidResHealthy0.objects.filter (fun (o : GameObject) => o.zone == Zone.exile)).back!.id
  let gPaidResHealthy :=
    gPaidResHealthy0.createEffect
      (.permission (some p0) (.playFromExile paidResHealthyId { player := p0, payLifeEqualManaValue := true }) .untilEndOfTurn)
      (cause := some testCause)
  mustHold "2a.strictExilePermsCopyAdvAndPrepGuard" (mustHold "2a_mayCastExiledBySourceSkipsStalePrep"
      (gNullCastOk.stack.size == 1)) &&
  mustHold "2.replay" (replayOk #[gNullCastOk]) &&
  mustHold "2b.paidResCastsImpendingAndAdvExile" (mustHold "2b_paidResSkipsUnpayableLifeGrant"
      (gPaidResUnpayableLife.paidResolutionOrigPerm? p0 (gPaidResUnpayableLife.object! paidResExId) == none &&
       gMayCastCardsPaid.stack.size == 1 &&
       (gMayCastCardsPaid.player p0).manaPool.colorless == 0 &&
       (gMayCastCardsPaid.player p0).life == 2 &&
       (gPaidResHealthy.paidResolutionOrigPerm? p0 (gPaidResHealthy.object! paidResHealthyId)).any (·.payLifeEqualManaValue))) &&
  mustHold "2.replay" (replayOk #[gMayCastCardsPaid])

#guard
  -- `Impending` under `.playFromExile` (with both `payLifeEqualManaValue` and clean permission):
  let impExDef : CardDef := {
    bear with
    name := "P47i2 ImpendingTitan"
    manaCost := ManaCost.ofGeneric 4
    keywords := #[.impending 2 (CostSpec.ofGeneric 1)]
  }
  let gImpEx0 := (insertObject g4 impExDef p0 .exile).addMana p0 .colorless 1
  let impExId := (gImpEx0.objects.filter (fun (o : GameObject) => o.zone == Zone.exile)).back!.id
  let gImpEx1 :=
    ((gImpEx0.createEffect
        (.permission (some p0) (.playFromExile impExId { player := p0, payLifeEqualManaValue := true }) .untilEndOfTurn)
        (cause := some testCause)).createEffect
      (.permission (some p0) (.playFromExile impExId { player := p0 }) .untilEndOfTurn)
      (cause := some testCause))
  let gImpProposed := mustApply gImpEx1 p0 (.cast impExId)
  let gImpChosen := mustApply gImpProposed p0 (.announceAlternativeCast true)
  let gImpPaid := mustApply gImpChosen p0 .pay
  mustHold "2b.paidResCastsImpendingAndAdvExile" (mustHold "2b_impendingCleanExileGrant"
      (gImpProposed.pending == .chooseAlternativeCast p0 .impending &&
       gImpChosen.proposedSpell.any (fun prop => prop.payLife == 0 && prop.cost == ManaCost.ofGeneric 1) &&
       gImpPaid.stack.size == 1 &&
       (gImpPaid.player p0).life == 20)) &&
  mustHold "2.replay" (replayOk #[gImpPaid])

#guard
  -- `adventureExileForbidsRecast` with `mayCastExiledBySource` & `Agent` `!·.fromAdventure`:
  let gAdvNull0 := insertObject gNull0 advCardDef p0 (.hand p0)
  let advHandId := (gAdvNull0.player p0).hand.back!
  let (gAdvNull1Raw, advNullExId) := gAdvNull0.move advHandId .exile none (cause := some testCause)
  let gAdvNull1 := gAdvNull1Raw.changeObject advNullExId (.exiledBy (some nullId))
  let gAdvNullFromAdv :=
    gAdvNull1.createEffect
      (.permission (some p0) (.playFromExile advNullExId { player := p0, fromAdventure := true }) .untilEndOfTurn)
      (cause := some testCause)
  let advNullObj := gAdvNullFromAdv.object! advNullExId
  let gAdvAgent0 := (insertObject (emptyHand g4 p0) advCardDef p0 .exile).addMana p0 .colorless 2
  let advAgentExId := (gAdvAgent0.objects.filter (fun (o : GameObject) => o.zone == Zone.exile)).back!.id
  let gAdvAgentForbidden :=
    gAdvAgent0.createEffect
      (.permission (some p0) (.playFromExile advAgentExId { player := p0, fromAdventure := true }) .untilEndOfTurn)
      (cause := some testCause)
  let gAdvAgentClean :=
    gAdvAgent0.createEffect
      (.permission (some p0) (.playFromExile advAgentExId { player := p0 }) .untilEndOfTurn)
      (cause := some testCause)
  let agentForbiddenPasses :=
    match Agent.choose gAdvAgentForbidden p0 with | some .pass => true | _ => false
  let agentCleanCastsAdv :=
    match Agent.choose gAdvAgentClean p0 with | some (.castAdventure id) => id == advAgentExId | _ => false
  mustHold "2b.paidResCastsImpendingAndAdvExile" (mustHold "2b_advExileRecastAndAgent"
      (!gAdvNullFromAdv.adventureExileForbidsRecast advNullObj (some p0) &&
       !gAdvNullFromAdv.adventureExileForbidsRecast advNullObj none &&
       agentForbiddenPasses &&
       agentCleanCastsAdv)) &&
  mustHold "2.replay" (replayOk #[gAdvNullFromAdv])

#guard
  let p1 : PlayerId := ⟨1⟩
  -- 2c. Phased-out `coDepartingIds` (`isBattlefieldObject`), copy-before-emblem in `beginTurn`,
  --     emblem-scoped `.copy`, transitive `.commandEmblem`, and multi-object `.copy` restoration logs:
  let embDef : CardDef := { name := "P47i2 Emblem", types := #[] }
  -- Phased-out permanent owned by living `p2` with underlying `.control p3 .indefinite` (departed `p3`, CR 800.4c)
  -- and `.control p0 .untilEndOfTurn` does NOT depart on `clearEOT`, so its copy-restoration log IS emitted!
  let gPhCo0 := addPermanent g4 bear p2 p2
  let phCoId := (gPhCo0.permanentsOf p2)[0]!.id
  let gPhCo1 :=
    mustApply
      ((((gPhCo0.createEffect (.layered (.objects #[phCoId]) (.control p3) .indefinite) (cause := some testCause)).createEffect
          (.layered (.objects #[phCoId]) (.control p0) .untilEndOfTurn) (cause := some testCause)).createEffect
         (.layered (.objects #[phCoId]) (.copy hero) .untilEndOfTurn) (cause := some testCause)).phaseOut
        (gPhCo0.object! phCoId) (cause := some testCause))
      p3 .concede
  let prePhCoLog := gPhCo1.log.size
  let gPhCoAfter := gPhCo1.clearEOT
  let phCoLogs := gPhCoAfter.log.extract prePhCoLog gPhCoAfter.log.size
  -- Copy-before-emblem in `beginTurn`:
  let gCbE0 := insertObject (addPermanent g4 bear p0 p0) embDef p0 .command (some p0)
  let cbeBearId := (gCbE0.permanentsOf p0)[0]!.id
  let cbeEmbId := (gCbE0.objects.filter (fun (o : GameObject) => o.zone == Zone.command))[0]!.id
  let gCbE1 :=
    ((gCbE0.createEffect (.layered (.objects #[cbeBearId]) (.copy hero) (.untilNextTurnOf p1))
        (cause := some testCause)).createEffect
      (.gameRule (.commandEmblem cbeEmbId) (.untilNextTurnOf p1)) (cause := some testCause))
  let preCbELog := gCbE1.log.size
  let gCbEAfter := gCbE1.startNextTurnAndBegin
  let cbeLogs := gCbEAfter.log.extract preCbELog gCbEAfter.log.size
  -- Emblem-scoped `.copy` (`emb1` vs `emb2`), transitive `.commandEmblem`, and multi-object `.copy`:
  let gTwoEmb0 :=
    insertObject (insertObject (addPermanent (addPermanent g4 bear p0 p0) ({ bear with name := "P47i2 BearTwo" }) p0 p0)
      embDef p0 .command (some p0)) embDef p0 .command (some p0)
  let b1Id := (gTwoEmb0.permanentsOf p0)[0]!.id
  let b2Id := (gTwoEmb0.permanentsOf p0)[1]!.id
  let embs := gTwoEmb0.objects.filter (fun (o : GameObject) => o.zone == Zone.command)
  let emb1Id := embs[0]!.id
  let emb2Id := embs[1]!.id
  let gTwoEmb1 :=
    ((gTwoEmb0.createEffect (.layered (.objects #[b1Id]) (.copy hero) (.whileInZone emb1Id .command))
        (cause := some testCause)).createEffect
      (.layered (.objects #[b2Id]) (.copy hero) (.whileInZone emb2Id .command))
      (cause := some testCause))
  let preTwoEmbLog := gTwoEmb1.log.size
  let gOneEmbCeased := gTwoEmb1.ceaseToExist emb1Id (cause := some testCause)
  let oneEmbLogs := gOneEmbCeased.log.extract preTwoEmbLog gOneEmbCeased.log.size
  -- Transitive `srcPerm -> embMid (.whileSourceOnBattlefield srcPerm) -> bTrans (.whileInZone embMid .command)`:
  let anchorDef2 : CardDef := { name := "P47i2 TransAnchor", types := #[.artifact] }
  let gTrans0 := insertObject (addPermanent (addPermanent g4 anchorDef2 p0 p0) bear p0 p0) embDef p0 .command (some p0)
  let transSrcId := ((gTrans0.permanentsOf p0).find? (fun (o : GameObject) => o.name == anchorDef2.name)).get!.id
  let transBearId := ((gTrans0.permanentsOf p0).find? (fun (o : GameObject) => o.name == bear.name)).get!.id
  let transEmbId := (gTrans0.objects.filter (fun (o : GameObject) => o.zone == Zone.command))[0]!.id
  let gTrans1 :=
    ((gTrans0.createEffect (.gameRule (.commandEmblem transEmbId) (.whileSourceOnBattlefield transSrcId))
        (cause := some testCause)).createEffect
      (.layered (.objects #[transBearId]) (.copy hero) (.whileInZone transEmbId .command))
      (cause := some testCause))
  let preTransLog := gTrans1.log.size
  let (gTransSrcGone, _) := gTrans1.move transSrcId .exile none (cause := some testCause)
  let transLogs := gTransSrcGone.log.extract preTransLog gTransSrcGone.log.size
  -- Multi-object `.copy`:
  let gMultiCopy :=
    gTwoEmb0.createEffect (.layered (.objects #[b1Id, b2Id]) (.copy hero) .untilEndOfTurn)
      (cause := some testCause)
  let preMultiCopyLog := gMultiCopy.log.size
  let gMultiCopyEot := gMultiCopy.clearEOT
  let multiCopyLogs := gMultiCopyEot.log.extract preMultiCopyLog gMultiCopyEot.log.size
  let item2cOk :=
    mustHold "2c_phasedOutCoDepartingLogsRestore"
      ((gPhCoAfter.object! phCoId).status.phasedOut &&
       phCoLogs.any (· == s!"{bear.name} is no longer a copy of {hero.name}")) &&
    mustHold "2c_copyBeforeEmblemBeginTurn"
      ((cbeLogs.filter (· == s!"{bear.name} is no longer a copy of {hero.name}")).size == 1 &&
       (gCbEAfter.findObject? cbeEmbId).isNone) &&
    mustHold "2c_emblemScopedTransitiveAndMultiCopy"
      (oneEmbLogs.any (· == s!"{bear.name} is no longer a copy of {hero.name}") &&
       !oneEmbLogs.any (· == "P47i2 BearTwo is no longer a copy of Event Hero") &&
       gOneEmbCeased.name (gOneEmbCeased.object! b2Id) == hero.name &&
       (gTransSrcGone.findObject? transEmbId).isNone &&
       transLogs.any (· == s!"{bear.name} is no longer a copy of {hero.name}") &&
       multiCopyLogs.any (· == s!"{bear.name} is no longer a copy of {hero.name}") &&
       multiCopyLogs.any (· == "P47i2 BearTwo is no longer a copy of Event Hero"))
  mustHold "2c.coDepartingEmblemAndMultiCopyLogs" item2cOk &&
  mustHold "2.replay" (replayOk #[gPhCoAfter]) &&
  mustHold "2.replay" (replayOk #[gCbEAfter]) &&
  mustHold "2.replay" (replayOk #[gOneEmbCeased]) &&
  mustHold "2.replay" (replayOk #[gTransSrcGone]) &&
  mustHold "2.replay" (replayOk #[gMultiCopyEot])

end Part13G2

end Phase47Item2EventAlignment

section Phase47Item3EventAlignment

namespace Part13G3

private def p0 : PlayerId := ⟨0⟩

private def p2 : PlayerId := ⟨2⟩

private def p3 : PlayerId := ⟨3⟩

private def g4 :=
  (miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })).change
    (.addPlayer { id := p3, name := "Jace" })

#guard
  let p1 : PlayerId := ⟨1⟩
  -- 3a(i). ETB `EventCause.costPayment (.life | .behold)` prospective scoping in `Core.isInitialMaterialize`
  --        vs live-source `payLifeCost`:
  let gWithElf := addPermanent g4 (creature "P47i3 Elf" ManaCost.empty #[.elf] 1 1) p0 p0
  let elfId := (gWithElf.permanentsOf p0)[0]!.id
  let prospId : ObjectId := ⟨gWithElf.nextObjectId⟩
  let gAbortedEtbCosts :=
    (((gWithElf.change
        (.replacementOrder #[
          { kind := .entersUntappedPayLife 2, object := some prospId },
          { kind := .entersUntappedBehold elfId .elf, object := some prospId } ])).record
        (GameEvent.life gWithElf.turnNumber p0 2 (gained := false)
          (cause := .costPayment .life p0 (some prospId)))).record
      (GameEvent.life gWithElf.turnNumber p0 1 (gained := true)
        (cause := .costPayment .behold p0 (some prospId))))
  let preRealIdx := gAbortedEtbCosts.events.size
  let gAfterAbortedCosts := addPermanent gAbortedEtbCosts bear p0 p0
  let realPerm := (gAfterAbortedCosts.permanentsOf p0)[1]!
  let gLivePay0 := quiet (addPermanent g4 bear p0 p0)
  let livePayPerm := (gLivePay0.permanentsOf p0)[0]!
  let gLivePay1 :=
    match gLivePay0.payLifeCost p0 1 (forObject := some livePayPerm.id) with
    | .ok g => g.change (.materializeObject livePayPerm)
    | .error e => panic! e
  -- 3a(ii). Post-departure `.ringBearer false` & `.removedOnResolution` `eventObjectIsLiveSubject` guards,
  --         non-initial `.materializeObject` overwrite in `abilitySourceLiveAt`, and `.materializeObject`
  --         counter registration in `preLogEffectsAndCounterSources`:
  let gRbDep0 := addPermanent g4 bear p0 p0
  let rbOldObj := (gRbDep0.permanentsOf p0)[0]!
  let rbOldSnap := gRbDep0.snapshot rbOldObj
  let (gRbDep1, _) := gRbDep0.move rbOldObj.id (.graveyard p0) none (cause := some testCause)
  let gRbDep2 :=
    gRbDep1.record (GameEvent.designation gRbDep1.turnNumber rbOldSnap .ringBearer false (cause := testCause))
  let gSpellRem0 := insertObject g4 ({ name := "P47i3 Inst", manaCost := ManaCost.zero, types := #[.instant], spellAbility := some { effect := Effect.gainLife 1 }}) p0 (.hand p0)
  let gSpellOnStack := mustApply gSpellRem0 p0 (.cast (gSpellRem0.player p0).hand.back!)
  let stackSpellObj := gSpellOnStack.object! gSpellOnStack.stack.back!.objectId
  let stackSpellSnap := gSpellOnStack.snapshot stackSpellObj
  let gSpellResolved :=
    mustApply (mustApply (mustApply (mustApply gSpellOnStack p0 .pass) p1 .pass) p2 .pass) p3 .pass
  let gSpellAfterRem :=
    gSpellResolved.record
      (GameEvent.rules gSpellResolved.turnNumber (.stackObject (.removedOnResolution stackSpellSnap)) testCause)
  -- Non-initial `.materializeObject` overwrite in `abilitySourceLiveAt`:
  let gNonInitMat0 := addPermanent (addPermanent g4 ({ name := "P47i3 SrcArt", types := #[.artifact] }) p0 p0) bear p0 p0
  let srcArt := (gNonInitMat0.permanentsOf p0).find? (·.name == "P47i3 SrcArt") |>.get!
  let buffBearId := (gNonInitMat0.permanentsOf p0).find? (·.name == bear.name) |>.get!.id
  let gNonInitMat1 :=
    ((gNonInitMat0.createEffect
        (.layered (.objects #[buffBearId]) (.ptModify 3 3) (.whileSourceOnBattlefield srcArt.id))
        (cause := some testCause)).record
      (GameEvent.abilityActivated gNonInitMat0.turnNumber ⟨gNonInitMat0.nextObjectId + 50⟩
        (gNonInitMat0.snapshot srcArt) p0 (.nonMana none false false false (some 0) false))).change
      (.materializeObject { srcArt with zone := .exile, controller := none })
  -- Counter persistence across non-initial `.materializeObject` + `objectCounterCountAt`:
  let gPreCnt0 := addPermanent (addPermanent g4 ({ name := "P47i3 CntSrc", types := #[.artifact] }) p0 p0) bear p0 p0
  let cntSrc0 := (gPreCnt0.permanentsOf p0).find? (·.name == "P47i3 CntSrc") |>.get!
  let cntBearId := (gPreCnt0.permanentsOf p0).find? (·.name == bear.name) |>.get!.id
  let gPreCnt1 :=
    (gPreCnt0.recordPutCounters cntSrc0.id .charge 1 (some p0) (cause := some testCause)).createEffect
      (.layered (.objects #[cntBearId]) (.ptModify 2 2) (.whileSourceHasCounter cntSrc0.id .charge))
      (cause := some testCause)
  let cntSrcWithCharge := gPreCnt1.object! cntSrc0.id
  let gPreCntQuiet :=
    (((quiet gPreCnt1).record
        (GameEvent.life gPreCnt1.turnNumber p0 1 (gained := false)
          (cause := .costPayment .tap p0 (some cntSrc0.id)))).change
      (.materializeObject cntSrcWithCharge)).ceaseToExist cntSrc0.id (cause := some testCause)
  let item3aOk :=
    mustHold "3a_etbProspectiveCostScoping"
      (realPerm.id == prospId &&
       gAfterAbortedCosts.objectZoneAndPhasedOutAt? prospId preRealIdx == none &&
       gAfterAbortedCosts.objectZoneAndPhasedOutAt? prospId gAfterAbortedCosts.events.size == some (.battlefield, false) &&
       gLivePay1.objectZoneAndPhasedOutAt? livePayPerm.id 0 == some (.battlefield, false)) &&
    mustHold "3a_liveSubjectAndMaterialize"
      (gRbDep2.objectZoneAndPhasedOutAt? rbOldObj.id gRbDep2.events.size == none &&
       gSpellAfterRem.objectZoneAndPhasedOutAt? stackSpellObj.id gSpellAfterRem.events.size == none &&
       gNonInitMat1.power (gNonInitMat1.object! buffBearId) == 2 &&
       gPreCnt1.power (gPreCnt1.object! cntBearId) == 4 &&
       gPreCntQuiet.objectCounterCountAt cntSrc0.id .charge 0 == 1)
  mustHold "3a.etbProspectiveAndMaterializeLiveness" item3aOk &&
  mustHold "3.replay" (replayOk #[gAfterAbortedCosts]) &&
  mustHold "3.replay" (replayOk #[gRbDep2]) &&
  mustHold "3.replay" (replayOk #[gSpellAfterRem]) &&
  mustHold "3.replay" (replayOk #[gNonInitMat1])

#guard
  -- 3b. Phased-out arrival (`poIdx + 1`) & controllerless newly phased-in CR 800.4c exile,
  --     paused `phaseInControlledLoop` `startEventIdx`, and forward `phaseOutBatchStartIdx`:
  let gP2Gone := mustApply g4 p2 .concede
  let anchor3 := ({ name := "P47i3 Anchor", types := #[.artifact] } : CardDef)
  -- Phased-out arrival (`status := { phasedOut := true }` on initial allocation, controlled by `p0` via `anchor3`,
  -- then `anchor3` leaves while phased out, then it phases in -> `poIdx + 1` sees `p0`'s prior control and exiles it!):
  let gPoArr0 := addPermanent gP2Gone anchor3 p0 p0
  let poArrAnchorId := (gPoArr0.permanentsOf p0)[0]!.id
  let (gPoArr1, poArrObj) := gPoArr0.allocObject bear p2 .battlefield none { phasedOut := true }
  let gPoArr2 :=
    gPoArr1.createEffect
      (.layered (.objects #[poArrObj.id]) (.control p0) (.whileSourceOnBattlefield poArrAnchorId))
      (cause := some testCause)
  let (gPoArrAnchorGone, _) := gPoArr2.move poArrAnchorId .exile none (cause := some testCause)
  let gPoArrPhasedIn := gPoArrAnchorGone.phaseIn (gPoArrAnchorGone.object! poArrObj.id)
  let gPoArrReconciled :=
    Game.reconcileControlAfterTransition gPoArrAnchorGone gPoArrPhasedIn (cause := some testCause)
  -- Controllerless newly phased-in permanent (`defaultController == none`, `owner == p2` departed, no control effect ever):
  let (gNoCtrlPh0, noCtrlPhObj) := gP2Gone.allocObject bear p2 .battlefield none { phasedOut := true }
  let gNoCtrlPhIn := gNoCtrlPh0.phaseIn (gNoCtrlPh0.object! noCtrlPhObj.id) (reconcile := false)
  let gNoCtrlReconciled :=
    Game.reconcileControlAfterTransition gNoCtrlPh0 gNoCtrlPhIn (cause := some testCause)
  -- Paused `phaseInControlledLoop` (`preCtrls` carried across `.phaseInControlledLoop #[] (some testCause) (some preCtrls)`):
  let gLoopResume0 := gNoCtrlPhIn
  let loopPreCtrls := gNoCtrlPh0.capturePreControlSnapshot
  let gLoopResumed :=
    (gLoopResume0.pushTask (.work (.phaseInControlledLoop #[] (some testCause) (some loopPreCtrls)))).runUntilIdleOrPrompt 0
  -- Forward `phaseOutBatchStartIdx` across an unbatched `.rules` event inside a paused batch:
  let gBatchGap0 := addPermanent (addPermanent g4 bear p0 p0) hero p0 p0
  let bg1 := (gBatchGap0.permanentsOf p0)[0]!
  let bg2 := (gBatchGap0.permanentsOf p0)[1]!
  let gapBid : BatchId := ⟨gBatchGap0.nextBatchId⟩
  let gBatchStep1 :=
    (gBatchGap0.change
      (.pauseBatch gapBid (some testCause) (some gBatchGap0.events.size) none)).phaseOut bg1 (cause := some testCause)
  let gBatchStep2 :=
    (gBatchStep1.change .clearPausedBatch).record
      (GameEvent.life gBatchStep1.turnNumber p0 1 (gained := true) (cause := testCause))
  let gBatchGap1 :=
    ((gBatchStep2.change
      (.pauseBatch gapBid (some testCause) (some gBatchStep2.events.size) none)).phaseOut
      (gBatchStep2.object! bg2.id) (cause := some testCause)).change .clearPausedBatch
  let bg1Idx? := gBatchGap1.events.findIdx? fun ev =>
    match ev.change with | .rules (.permanent (.phasedOut eo)) => eo.id == some bg1.id | _ => false
  let bg2Idx? := gBatchGap1.events.findIdx? fun ev =>
    match ev.change with | .rules (.permanent (.phasedOut eo)) => eo.id == some bg2.id | _ => false
  let item3bOk :=
    mustHold "3b_phasedOutArrivalControllerlessAndLoop"
      ((gPoArrReconciled.followMovedToZone? poArrObj.id (· == .exile)).isSome &&
       (gNoCtrlReconciled.followMovedToZone? noCtrlPhObj.id (· == .exile)).isSome &&
       (gLoopResumed.followMovedToZone? noCtrlPhObj.id (· == .exile)).isSome) &&
    mustHold "3b_phaseOutBatchStartIdxForward"
      (match bg1Idx?, bg2Idx? with
       | some i1, some i2 => i1 + 1 < i2 && gBatchGap1.phaseOutBatchStartIdx i2 == i1
       | _, _ => false)
  -- 3c. Authoritative `departedTurnSkipped` across `clearEOT` & `dropLost` extra-turn skip:
  let gRegT2 := g4.startNextTurnAndBegin
  let gExtraT3 :=
    (gRegT2.record (GameEvent.extraTurnAdded gRegT2.turnNumber p3 (cause := testCause))).startNextTurnAndBegin
  -- `dropLost` extra-turn skip: `p2` gets an extra turn on `p1`'s regular turn, then `p2` concedes
  -- before the turn ends; when `startNextTurnAndBegin` advances to `p3`'s regular turn (`extra := false`),
  -- a permanent phased out under `p2` on `p1`'s turn DOES phase in on `p3`'s turn (`p1 -> [p2 departed] -> p3`)!
  let gDropExtra0 := addPermanent gRegT2 bear p0 p0
  let dropPhId := (gDropExtra0.permanentsOf p0)[0]!.id
  let gDropExtra1 :=
    (gDropExtra0.createEffect (.layered (.objects #[dropPhId]) (.control p2) .indefinite)
      (cause := some testCause)).phaseOut (gDropExtra0.object! dropPhId) (cause := some testCause)
  let gDropExtraQuiet :=
    mustApply
      ((quiet gDropExtra1).record (GameEvent.extraTurnAdded gDropExtra1.turnNumber p2 (cause := testCause)))
      p2 .concede
  let gDropExtraP3Turn := gDropExtraQuiet.startNextTurnAndBegin
  let item3cOk :=
    mustHold "3c_4_dropExtraActiveP3"
      (gDropExtraP3Turn.activePlayer == p3) &&
    mustHold "3c_5_dropExtraPhasedIn"
      (!(gDropExtraP3Turn.object! dropPhId).status.phasedOut &&
       (gDropExtraP3Turn.object! dropPhId).isOnBattlefield)
  mustHold "3b.phasedOutArrivalAndBatchStartIdx" item3bOk &&
  mustHold "3.replay" (replayOk #[gPoArrReconciled]) &&
  mustHold "3.replay" (replayOk #[gNoCtrlReconciled]) &&
  mustHold "3.replay" (replayOk #[gLoopResumed]) &&
  mustHold "3.replay" (replayOk #[gBatchGap1]) &&
  mustHold "3c.preLogExtraTurnAndDropLost" item3cOk &&
  mustHold "3.replay" (replayOk #[gDropExtra1]) &&
  mustHold "3.replay" (replayOk #[gExtraT3])

end Part13G3

end Phase47Item3EventAlignment

section Phase47Item4EventAlignment

private def mustStepAgent47 (g : Game) (p : PlayerId) : Game :=
  match Agent.choose g p with
  | some act => mustApply g p act
  | none => panic! "Phase47Item4EventAlignment: Agent.choose returned none"

namespace Part13G4

private def p0 : PlayerId := ⟨0⟩

private def p2 : PlayerId := ⟨2⟩

private def g3 := emptyHand (miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })) p0

#guard
  -- 4a(i). `Game.manaTypesFromTap` mixed-type `.fixed` tap simulation (`{T}: Add {U}{R}`):
  let urLandDef : CardDef := {
    name := "P47i4 SteamBoiler"
    types := #[.land]
    activatedAbilities := #[ActivatedAbility.manaAbility (.sequence #[(.colored .blue, .const 1), (.colored .red, .const 1)])]
  }
  let urBoltDef : CardDef := {
    bear with
    name := "P47i4 SteamDrake"
    manaCost := { symbols := #[.colored .blue, .colored .red] }
  }
  let gUr0 := insertObject (addPermanent g3 urLandDef p0 p0) urBoltDef p0 (.hand p0)
  let urLandObj := (gUr0.permanentsOf p0)[0]!
  let urCost := urBoltDef.manaCost
  let gUrStep1 := mustStepAgent47 gUr0 p0 -- casts `urBoltDef`
  let gUrStep2 := mustStepAgent47 gUrStep1 p0 -- taps `urLandObj` once (adding `{U}{R}`)
  let gUrStep3 := mustStepAgent47 gUrStep2 p0 -- pays `{U}{R}`!
  -- 4a(ii). `canPayFromSources` & `preferredManaTap` pruning on 12 any-color sources:
  let anyRockDef : CardDef := {
    name := "P47i4 RainbowOrb"
    types := #[.artifact]
    activatedAbilities := #[ActivatedAbility.manaAbility (.oneOf .anyColor (.const 1))]
  }
  let gManyAny0 :=
    Id.run do
      let mut g := g3
      for _ in [0:12] do
        g := addPermanent g anyRockDef p0 p0
      return g
  let manySources := (gManyAny0.manaSources p0).toList
  let uSpell4Def : CardDef := {
    name := "P47i4 Wave4"
    manaCost := ManaCost.ofGenericAndColor 3 .blue
    types := #[.sorcery]
    spellAbility := some { effect := Effect.gainLife 1 }
  }
  let gManyAnyCast :=
    let g := insertObject gManyAny0 uSpell4Def p0 (.hand p0)
    mustApply g p0 (.cast (g.player p0).hand.back!)
  let manyPref? := gManyAnyCast.preferredManaTap p0 gManyAnyCast.proposedSpell.get!
  mustHold "4a.mixedTapPruningAndAgentCosts" (mustHold "4a_mixedFixedTap"
      (gUr0.manaTypesFromTap urLandObj (.colored .blue) == #[.colored .blue, .colored .red] &&
       (gUr0.availableManaExcept p0 none).canPay urCost &&
       gUr0.canPayFromSources ManaPool.empty urCost (gUr0.manaSources p0).toList &&
       gUrStep3.stack.size == 1)) &&
  mustHold "4.replay" (replayOk #[gUrStep3]) &&
  mustHold "4a.mixedTapPruningAndAgentCosts" (mustHold "4a_anyColorPruning"
      (manySources.length == 12 &&
       gManyAny0.canPayFromSources ManaPool.empty (ManaCost.ofGeneric 10) manySources &&
       !gManyAny0.canPayFromSources ManaPool.empty (ManaCost.ofGeneric 13) manySources &&
       manyPref?.any (fun (_, t) => t == .colored .blue)))

#guard
  -- 4a(iii). `Agent` `disjointFromAllPicks := false` on `.chooseX` + `.crew` + `sacrificeAnotherCreature`
  --          AND tap-pick color preservation (`{G}, Tap an untapped creature` with `hasteElf + bear` vs `hasteElf` alone):
  let xCrewSacVehDef : CardDef := {
    name := "P47i4 XSacSkiff"
    types := #[.artifact]
    subtypes := #[.vehicle]
    power := some (.fixed 4)
    toughness := some (.fixed 4)
    activatedAbilities := #[{
      cost := CostSpec.ofItems #[.mana { symbols := #[.x] }, .tapObjects (.totalPowerAtLeast (.const 2)) (.all #[.otherThan .this, .hasType .creature, .tapped false, .controlledBy .you]), .sacrifice (.exact 1) (.filter (.all #[.otherThan .this, .hasType .creature]))]
      effect := Effect.gainLife 2
    }]
  }
  let gXCrewSac0 :=
    addPermanent
      (addPermanent (addPermanent (addPermanent g3 xCrewSacVehDef p0 p0) bear p0 p0) forest p0 p0)
      forest p0 p0
  let xcsVehId := (gXCrewSac0.permanentsOf p0).find? (·.name == xCrewSacVehDef.name) |>.get!.id
  let xcsActOk :=
    match Agent.choose gXCrewSac0 p0 with | some (.activate id 0) => id == xcsVehId | _ => false
  let gXCrewSacProp := mustApply gXCrewSac0 p0 (.activate xcsVehId 0)
  let xcsXOk :=
    match Agent.choose gXCrewSacProp p0 with | some (.chooseX 2) => true | _ => false
  let gXCrewSacDone :=
    mustStepAgent47 (mustStepAgent47 (mustStepAgent47 (mustStepAgent47 (mustStepAgent47 (mustStepAgent47 gXCrewSacProp p0) p0) p0) p0) p0) p0
  let tapCreatureGDef : CardDef := {
    name := "P47i4 RiteAltar"
    types := #[.enchantment]
    activatedAbilities := #[{
      cost := CostSpec.ofItems #[.mana { symbols := #[.colored .green] }, .tapObjects (.exact 1) (.all #[.hasType .creature, .tapped false, .controlledBy .you])]
      effect := Effect.gainLife 2
    }]
  }
  let hasteElfDef : CardDef := { llanowarElves with name := "P47i4 HasteElf", keywords := #[Keyword.haste] }
  let gTapGOnlyElf := addPermanent (addPermanent g3 tapCreatureGDef p0 p0) hasteElfDef p0 p0
  let gTapGWithBear := addPermanent gTapGOnlyElf bear p0 p0
  let altarId := (gTapGWithBear.permanentsOf p0).find? (·.name == tapCreatureGDef.name) |>.get!.id
  let tapGWithBearActOk :=
    match Agent.choose gTapGWithBear p0 with | some (.activate id 0) => id == altarId | _ => false
  let gTapGDone :=
    mustStepAgent47 (mustStepAgent47 (mustStepAgent47 (mustStepAgent47 gTapGWithBear p0) p0) p0) p0
  mustHold "4a.mixedTapPruningAndAgentCosts" (mustHold "4a_agentSharedCrewSacAndTapColor"
      (xcsActOk &&
       xcsXOk &&
       gXCrewSacDone.stack.size == 1 &&
       (match Agent.choose gTapGOnlyElf p0 with | some (.activate _ _) => false | _ => true) &&
       tapGWithBearActOk &&
       gTapGDone.stack.size == 1)) &&
  mustHold "4.replay" (replayOk #[gXCrewSacDone]) &&
  mustHold "4.replay" (replayOk #[gTapGDone])

#guard
  -- 4b(i). `ManaAbilities` mana-cost `spend := ManaSpend.forAbility ...`:
  let gobFilterDef : CardDef := {
    creature "P47i4 GobAlchemist" ManaCost.empty #[.goblin] 1 1 with
    keywords := #[Keyword.haste]
    activatedAbilities := #[ActivatedAbility.manaAbility
      (.combination (.explicit #[.colored .blue]) (.const 2))
      (cost := CostSpec.ofItems #[.mana (ManaCost.ofGeneric 1), .tapSelf])]
  }
  let rockFilterDef : CardDef := {
    name := "P47i4 PlainFilter"
    types := #[.artifact]
    activatedAbilities := #[ActivatedAbility.manaAbility
      (.combination (.explicit #[.colored .blue]) (.const 2))
      (cost := CostSpec.ofItems #[.mana (ManaCost.ofGeneric 1), .tapSelf])]
  }
  let gGobFilt0 :=
    (addPermanent (addPermanent g3 gobFilterDef p0 p0) rockFilterDef p0 p0).addMana
      p0 (.colored .red) 1 (restriction := some (.subtypeSpellOrSource .goblin))
  let gobFiltObj := (gGobFilt0.permanentsOf p0).find? (·.name == gobFilterDef.name) |>.get!
  let rockFiltObj := (gGobFilt0.permanentsOf p0).find? (·.name == rockFilterDef.name) |>.get!
  let gGobFiltPaid : Game :=
    match gGobFilt0.activateManaAbility p0 gobFiltObj.id 0 #[.colored .blue, .colored .blue] with
    | .ok g => g
    | .error e => panic! e
  -- 4b(ii). `ManaPool` `.notSpellsFromHand` after narrow positive restrictions & `.colorless` before colored restricted mana:
  let poolNarrowVsHand : ManaPool :=
    ((ManaPool.empty.addUnit { mana := .colored .red, restriction := some (.subtypeSpell .goblin) }).addUnit
      { mana := .colored .blue, restriction := some .notSpellsFromHand })
  let poolAfterExileGob :=
    match poolNarrowVsHand.pay? (ManaCost.ofGeneric 1)
        (spend := { spell := true, fromHand := false, subtypes := #[.goblin] }) with
    | some p' => p'
    | none => panic! "expected poolNarrowVsHand payment"
  let poolColorlessFirst : ManaPool :=
    ((ManaPool.empty.addUnit { mana := .colored .red, restriction := some .notSpellsFromHand }).addUnit
      { mana := .colorless, restriction := some .notSpellsFromHand })
  let poolAfterGeneric :=
    match poolColorlessFirst.pay? (ManaCost.ofGeneric 1)
        (spend := { spell := true, fromHand := false }) with
    | some p' => p'
    | none => panic! "expected poolColorlessFirst payment"
  -- 4b(iii). `ManaUnit.fromTreasure` on restricted Treasure mana, live non-Treasure check in `addManaUnits`,
  --          and latest-entry `GameEvent.isTreasureSourceInLog`:
  let trRestrDef : CardDef := {
    name := "P47i4 RelicTreasure"
    types := #[.artifact]
    subtypes := #[.treasure]
    activatedAbilities := #[{
      cost := CostSpec.ofItems #[.tapSelf, .sacrifice (.exact 1) .self]
      effect := { Effect.addAnyColorSpendOnlyArtifactSpell with }
    }]
  }
  let gTrRestr0 := addPermanent g3 trRestrDef p0 p0
  let trRestrId := (gTrRestr0.permanentsOf p0)[0]!.id
  let gTrRestrTapped : Game :=
    match gTrRestr0.activateManaAbility p0 trRestrId 0 #[.colored .red] with
    | .ok g => g
    | .error e => panic! e
  -- Token created as a Treasure, then Layer 4 changes type to Enchantment (stripping `.treasure` subtype) while still on battlefield:
  let (gTrStripped0, strippedTok) := g3.createOneToken p0 treasureToken (cause := some testCause)
  let trSnapBeforeStrip := gTrStripped0.snapshot strippedTok
  let gTrStripped1 :=
    gTrStripped0.createEffect
      (.layered (.objects #[strippedTok.id]) (.types .set #[.enchantment] #[] #[]) .untilEndOfTurn)
      (cause := some testCause)
  let gTrStrippedMana := gTrStripped1.addMana p0 (.colored .green) 1 (source := some strippedTok.id)
  let trSnapAfterStrip := gTrStripped1.snapshot (gTrStripped1.object! strippedTok.id)
  let gTrTwoActs :=
    (gTrStripped1.record
      (GameEvent.abilityActivated gTrStripped1.turnNumber ⟨gTrStripped1.nextObjectId + 10⟩ trSnapBeforeStrip p0 .mana)).record
      (GameEvent.abilityActivated gTrStripped1.turnNumber ⟨gTrStripped1.nextObjectId + 11⟩ trSnapAfterStrip p0 .mana)
  let item4bOk :=
    mustHold "4b_manaAbSourceSubtypeSpend"
      (gGobFilt0.manaAbilityIndexFor gobFiltObj (.colored .blue) (plainOnly := false) == some 0 &&
       gGobFilt0.manaAbilityIndexFor rockFiltObj (.colored .blue) (plainOnly := false) == none &&
       (gGobFilt0.activateManaAbility p0 rockFiltObj.id 0 #[.colored .blue, .colored .blue]).toOption.isNone &&
       (gGobFiltPaid.player p0).manaPool.blue == 2 &&
       (gGobFiltPaid.player p0).manaPool.restrictedEntries.isEmpty) &&
    mustHold "4b_poolNotSpellsFromHandAndColorlessOrder"
      (poolAfterExileGob.restrictedEntries == #[(.colored .blue, .notSpellsFromHand)] &&
       poolAfterGeneric.restrictedEntries == #[(.colored .red, .notSpellsFromHand)]) &&
    mustHold "4b_restrictedTreasureAndLiveNonTreasure"
      ((gTrRestrTapped.player p0).manaPool.units.all (·.fromTreasure) &&
       !(gTrRestrTapped.player p0).manaPool.units.isEmpty &&
       (gTrStrippedMana.player p0).manaPool.units.all (!·.fromTreasure) &&
       !GameEvent.isTreasureSourceInLog gTrTwoActs.events strippedTok.id)
  mustHold "4b.manaAbSpendPoolOrderAndTreasure" item4bOk &&
  mustHold "4.replay" (replayOk #[gGobFiltPaid]) &&
  mustHold "4.replay" (replayOk #[gTrRestrTapped]) &&
  mustHold "4.replay" (replayOk #[gTrStrippedMana]) &&
  mustHold "4.replay" (replayOk #[gTrTwoActs])

#guard
  let p1 : PlayerId := ⟨1⟩
  -- 4c(i). `applyAddMana` `.chosenX` & `lastKnownToughness` forwarding:
  let xManaShrineDef : CardDef := {
    name := "P47i4 XGenerator"
    types := #[.artifact]
    activatedAbilities := #[{
      cost := CostSpec.ofItems #[.mana { symbols := #[.x] }]
      effect := {
        targets := .player
        body := Instruction.addMana { spec := .sequence #[(.colored .red, .chosenX)] }
      }
    }]
  }
  let gXMana0 := (addPermanent g3 xManaShrineDef p0 p0).addMana p0 .colorless 3
  let xGenId := (gXMana0.permanentsOf p0)[0]!.id
  let gXManaAct :=
    mustApply (mustApply (mustApply (mustApply gXMana0 p0 (.activate xGenId 0)) p0 (.chooseX 3)) p0 (.target (.player p0))) p0 .pay
  let gXManaRes := mustApply (mustApply (mustApply gXManaAct p0 .pass) p1 .pass) p2 .pass
  let toughDiesDef : CardDef := {
    creature "P47i4 WallSap" ManaCost.empty #[.plant] 1 4 with
    triggeredAbilities := #[
      TriggeredAbility.mkTrigger .thisDies { body := Instruction.addMana { spec := .sequence #[(.colored .green, .objectStat .toughness .this)] } }
    ]
  }
  let gTough0 := addPermanent g3 toughDiesDef p0 p0
  let wallId := (gTough0.permanentsOf p0)[0]!.id
  let gToughDestroyed := (gTough0.destroyPermanent (gTough0.object! wallId) (cause := some testCause)).receivePriority p0
  let gToughRes := mustApply (mustApply (mustApply gToughDestroyed p0 .pass) p1 .pass) p2 .pass
  -- 4c(ii). Layer 3 `TextChange` `PlayerOp.addMana` / unified mana restriction (`ManaSpendRestriction.dwarfEquipmentSagaSpell`)
  --         & unified per-subtype colorless mana parity:
  let countElfRitualDef : CardDef := {
    name := "P47i4 ElfRite"
    manaCost := ManaCost.zero
    types := #[.sorcery]
    spellAbility := some { effect := { body := Instruction.addMana { spec := .sequence #[(.colored .green, .count (.inZones .battlefield (.all #[.hasSubtype (.literal .elf), .controlledBy .you])))] } } }
  }
  let dwarfForgeDef : CardDef := {
    name := "P47i4 DwarfForge"
    types := #[.land]
    activatedAbilities := #[ActivatedAbility.manaAbility (.sequence #[(.colored .red, .const 1)]) (restriction := some .dwarfEquipmentSagaSpell)]
  }
  let elfTowerDef : CardDef := {
    name := "P47i4 ElfTower"
    types := #[.land]
    activatedAbilities := #[ActivatedAbility.manaAbility
      (.sequence #[(.colorless, .count (.inZones .battlefield (.all #[.hasSubtype (.literal .elf), .controlledBy .you])))])]
  }
  let gL3Base0 :=
    insertObject
      (addPermanent
        (addPermanent
          (addPermanent (addPermanent g3 bear p0 p0) bear p0 p0)
          dwarfForgeDef p0 p0)
        elfTowerDef p0 p0)
      countElfRitualDef p0 (.hand p0)
  let forgeId := (gL3Base0.permanentsOf p0).find? (·.name == dwarfForgeDef.name) |>.get!.id
  let towerId := (gL3Base0.permanentsOf p0).find? (·.name == elfTowerDef.name) |>.get!.id
  let riteHandId := (gL3Base0.player p0).hand.back!
  let gL3Text :=
    ((gL3Base0.createEffect
        (.layered (.objects #[forgeId]) (.text (.replaceCreatureType .dwarf .bear)) .untilEndOfTurn)
        (cause := some testCause)).createEffect
      (.layered (.objects #[towerId]) (.text (.replaceCreatureType .elf .bear)) .untilEndOfTurn)
      (cause := some testCause))
  let gForgeTapped : Game :=
    match gL3Text.activateManaAbility p0 forgeId 0 #[.colored .red] with
    | .ok g => g
    | .error e => panic! e
  let gTowerTapped : Game :=
    match gL3Text.activateManaAbility p0 towerId 0 #[.colorless, .colorless] with
    | .ok g => g
    | .error e => panic! e
  let gRiteCast := mustApply gL3Text p0 (.cast riteHandId)
  let riteStackId := gRiteCast.stack.back!.objectId
  let gRiteText :=
    gRiteCast.createEffect
      (.layered (.objects #[riteStackId]) (.text (.replaceCreatureType .elf .bear)) .indefinite)
      (cause := some testCause)
  let gRiteRes := mustApply (mustApply (mustApply gRiteText p0 .pass) p1 .pass) p2 .pass
  let item4cOk :=
    mustHold "4c_chosenXAndLkiToughness"
      ((gXManaRes.player p0).manaPool.red == 3 &&
       (gToughRes.player p0).manaPool.green == 4) &&
    mustHold "4c_layer3AddManaRestrictedAndColorlessPerSub"
      ((gForgeTapped.player p0).manaPool.restrictedEntries == #[(.colored .red, .subtypeEquipmentSagaSpell .bear)] &&
       ((gForgeTapped.player p0).manaPool.canPay (ManaCost.ofGeneric 1) (spend := { spell := true, subtypes := #[.bear] })) &&
       !((gForgeTapped.player p0).manaPool.canPay (ManaCost.ofGeneric 1) (spend := { spell := true, subtypes := #[.dwarf] })) &&
       (gTowerTapped.player p0).manaPool.colorless == 2 &&
       (gRiteRes.player p0).manaPool.green == 2 &&
       elfTowerDef.manaAbilities == #[.colorless])
  mustHold "4c.addManaChosenXToughnessAndLayer3" item4cOk &&
  mustHold "4.replay" (replayOk #[gXManaRes]) &&
  mustHold "4.replay" (replayOk #[gToughRes]) &&
  mustHold "4.replay" (replayOk #[gForgeTapped]) &&
  mustHold "4.replay" (replayOk #[gTowerTapped]) &&
  mustHold "4.replay" (replayOk #[gRiteRes])

end Part13G4

end Phase47Item4EventAlignment

end Mtg.Engine.EventTests.Shard3
