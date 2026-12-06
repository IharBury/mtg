import Mtg.Engine.Tests.Builders
import Mtg.Engine.Tests.Events.Common

namespace Mtg.Engine.EventTests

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
