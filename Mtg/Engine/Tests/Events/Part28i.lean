import Mtg.Engine.Catalog.MysteryBoosterCommander
import Mtg.Engine.Tests.Builders
import Mtg.Engine.Tests.Events.Common

namespace Mtg.Engine.EventTests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Game
open Mtg.Engine.Tests

/-! ### Phase 30 Regressions (Defect #37): `.whileControlledBy` & `.whilePlayerHasCounter`
expiry/co-departure/player-leave/historical/protection/installation/proposal-reversal parity,
`.attachAuraToPlayer` departure continuation, and pause-safe APNAP multi-creature `.connive`
& multi-player `.amass` execution -/
section Phase30Regressions

namespace Part30G1

private def p0 : PlayerId := ⟨0⟩
private def p1 : PlayerId := ⟨1⟩
private def p2 : PlayerId := ⟨2⟩
private def g3Base := emptyHand (emptyHand (emptyHand miniThreePlayer p0) p1) p2
private def g2Base := emptyHand (emptyHand miniAfterDraw p0) p1

private def bearA : CardDef := creature "P30 Bear A" (ManaCost.ofGeneric 2) #[.bear] 2 2
private def bearB : CardDef := creature "P30 Bear B" (ManaCost.ofGeneric 2) #[.bear] 2 2
private def bearC : CardDef := creature "P30 Bear C" (ManaCost.ofGeneric 2) #[.bear] 2 2
private def bearD : CardDef := creature "P30 Bear D" (ManaCost.ofGeneric 2) #[.bear] 2 2
private def bearE : CardDef := creature "P30 Bear E" (ManaCost.ofGeneric 2) #[.bear] 2 2
private def copyWolf1 : CardDef := creature "P30 Wolf One" (ManaCost.ofGeneric 3) #[.wolf] 3 3
private def copyWolf2 : CardDef := creature "P30 Wolf Two" (ManaCost.ofGeneric 4) #[.wolf] 4 4

#guard
  -- 1. Simultaneous `.whileControlledBy` expiry via `reconcileControlWithSnapshotWith`
  --    (including `restoreCopiesWhereWith` preserving `preRef` control state so stacked
  --    copies collapse into 1 copy-end log, command emblem cessation, CR 800.4c exile of
  --    departed-default-controller permanent, and chained `.whileControlledBy` control loss).
  let g1 := addPermanent (addPermanent (addPermanent (addPermanent (addPermanent g3Base
    bearA p0 p0) bearB p0 p0) bearC p0 p2) bearD p1 p1) bearE p1 p1
  let aId := (g1.permanentsOf p0).find? (·.name == bearA.name) |>.get!.id
  let bId := (g1.permanentsOf p0).find? (·.name == bearB.name) |>.get!.id
  let cId := (g1.permanentsOf p2).find? (·.name == bearC.name) |>.get!.id
  let dId := (g1.permanentsOf p1).find? (·.name == bearD.name) |>.get!.id
  let eId := (g1.permanentsOf p1).find? (·.name == bearE.name) |>.get!.id
  let g2 := g1.createCommandObject p0 { name := "P30 Ctrl Emblem", types := #[] }
  let embId := (g2.objects.find? (·.name == "P30 Ctrl Emblem")).get!.id
  let g3 :=
    ((((((g2.createEffect (.layered (.objects #[bId]) (.copy copyWolf1) (.whileControlledBy aId p0)) (cause := some testCause))
      |>.createEffect (.layered (.objects #[bId]) (.copy copyWolf2) (.whileControlledBy aId p0)) (cause := some testCause))
      |>.createEffect (.gameRule (.commandEmblem embId) (.whileControlledBy aId p0)) (cause := some testCause))
      |>.createEffect (.layered (.objects #[cId]) (.control p0) (.whileControlledBy aId p0)) (cause := some testCause))
      |>.createEffect (.layered (.objects #[dId]) (.control p0) (.whileControlledBy aId p0)) (cause := some testCause))
      |>.createEffect (.layered (.objects #[eId]) (.control p0) (.whileControlledBy dId p0)) (cause := some testCause))
  let gP2Left := g3.playerLeavesGame p2
  let logBefore := gP2Left.log.size
  -- p1 steals bearA -> p0 loses control of bearA -> all `.whileControlledBy aId p0` AND chained
  -- `.whileControlledBy dId p0` expire simultaneously in one reconciliation pass.
  let gAfter := gP2Left.createEffect
    (.layered (.objects #[aId]) (.control p1) .indefinite)
    (cause := some testCause)
  let newLogs := gAfter.log.extract logBefore gAfter.log.size
  let copyLogs := newLogs.filter (fun s => s.contains "is no longer a copy")
  let ok :=
    (gP2Left.findObject? cId).any (·.isOnBattlefield) &&
    gP2Left.name (gP2Left.object! bId) == copyWolf2.name &&
    gP2Left.controllerOf (gP2Left.object! dId) == some p0 &&
    gP2Left.controllerOf (gP2Left.object! eId) == some p0 &&
    gAfter.controllerOf (gAfter.object! aId) == some p1 &&
    gAfter.name (gAfter.object! bId) == bearB.name &&
    copyLogs.size == 1 &&
    newLogs.any (fun s => s.contains "P30 Ctrl Emblem ends") &&
    (gAfter.findObject? embId).isNone &&
    (gAfter.followMovedToZone? cId (· == .exile)).isSome &&
    !newLogs.any (fun s => s.contains s!"{bearC.name} returns to") &&
    gAfter.controllerOf (gAfter.object! dId) == some p1 &&
    gAfter.controllerOf (gAfter.object! eId) == some p1 &&
    !gAfter.activeEffects.any (fun (_, e) =>
      e.duration == .whileControlledBy aId p0 || e.duration == .whileControlledBy dId p0)
  mustHold "p30_whileControlledBySimultaneousReconcile" ok &&
  mustHold "p30_whileControlledBySimultaneousReconcile.replay" (replayOk #[gP2Left, gAfter])

#guard
  -- 2. `.whileControlledBy` in `coDepartingIds`, `effectExpiresWithLeavingObj` / leaving move,
  --    `EffectQueries.{controlUntilSourceLeaves,copyUntilSourceLeaves}`,
  --    `Layer6.resolveGrantedProtectionKw`, and `Leaving.PlayerLeave` (departing controller `ctrl == p`).
  let g1 := insertObject (addPermanent (addPermanent g3Base bearB p2 p1) bearC p0 p0)
    bearA p0 .battlefield (some p0) { chosenColor := some .red }
  let srcId := (g1.permanentsOf p0).find? (·.name == bearA.name) |>.get!.id
  let depId := (g1.permanentsOf p1).find? (·.name == bearB.name) |>.get!.id
  let protId := (g1.permanentsOf p0).find? (·.name == bearC.name) |>.get!.id
  let g2 := g1.createCommandObject p0 { name := "P30 WCB Emb", types := #[] }
  let embId := (g2.objects.find? (·.name == "P30 WCB Emb")).get!.id
  let g3 :=
    ((((g2.createEffect (.gameRule (.commandEmblem embId) (.whileControlledBy srcId p0)) (cause := some testCause))
      |>.createEffect (.layered (.objects #[depId]) (.control p0) (.whileControlledBy srcId p0)) (cause := some testCause))
      |>.createEffect (.layered (.objects #[depId]) (.copy copyWolf1) (.whileControlledBy srcId p0)) (cause := some testCause))
      |>.createEffect (.layered (.objects #[protId])
        (.abilities { keywords := #[.protection (.color .chosenOnSource)] } .none)
        (.whileControlledBy srcId p0)) (cause := some (.gameRule .continuousEffect)))
  let gP1Left := g3.playerLeavesGame p1
  let coDeps := gP1Left.coDepartingIds #[srcId]
  let hasRedProt := gP1Left.hasKeyword (gP1Left.object! protId) (· == .protection (.color (.literal .red)))
  let ctrlSrc := gP1Left.controlUntilSourceLeaves (gP1Left.object! depId)
  let copySrc := gP1Left.copyUntilSourceLeaves (gP1Left.object! depId)
  let logBefore := gP1Left.log.size
  let (gMoved, _) := gP1Left.move srcId (.graveyard p0) none (cause := some testCause)
  let moveLogs := gMoved.log.extract logBefore gMoved.log.size
  -- Departing controller `ctrl == p1` (anchor owned by surviving p0, emblem owned by p0):
  let gL0 := addPermanent (addPermanent g3Base bearA p0 p0) bearB p0 p0
  let lSrc := (gL0.permanentsOf p0).find? (·.name == bearA.name) |>.get!.id
  let lTarget := (gL0.permanentsOf p0).find? (·.name == bearB.name) |>.get!.id
  let gL1 := gL0.createCommandObject p0 { name := "P30 P1Ctrl Emb", types := #[] }
  let lEmb := (gL1.objects.find? (·.name == "P30 P1Ctrl Emb")).get!.id
  let gL2 :=
    ((((gL1.createEffect (.layered (.objects #[lSrc]) (.control p1) .indefinite) (cause := some testCause))
      |>.createEffect (.gameRule (.commandEmblem lEmb) (.whileControlledBy lSrc p1)) (cause := some testCause))
      |>.createEffect (.layered (.objects #[lTarget]) (.copy copyWolf1) (.whileControlledBy lSrc p1)) (cause := some testCause))
      |>.createEffect (.layered (.objects #[lTarget]) (.abilities { keywords := #[Keyword.flying] } .none) (.whileControlledBy lSrc p1)) (cause := some testCause))
  let gLAfter := gL2.concede p1
  let ok :=
    hasRedProt &&
    ctrlSrc == some srcId &&
    copySrc == some srcId &&
    coDeps.contains srcId &&
    coDeps.contains embId &&
    coDeps.contains depId &&
    (gMoved.findObject? embId).isNone &&
    (gMoved.followMovedToZone? depId (· == .exile)).isSome &&
    !moveLogs.any (fun s => s.contains "is no longer a copy") &&
    !moveLogs.any (fun s => s.contains "returns to") &&
    !gMoved.hasKeyword (gMoved.object! protId) (· == .protection (.color (.literal .red))) &&
    gL2.hasActiveCopy (gL2.object! lTarget) &&
    gL2.hasKeyword (gL2.object! lTarget) (· == Keyword.flying) &&
    (gLAfter.findObject? lEmb).isNone &&
    !gLAfter.hasActiveCopy (gLAfter.object! lTarget) &&
    !gLAfter.hasKeyword (gLAfter.object! lTarget) (· == Keyword.flying) &&
    !gLAfter.activeEffects.any (fun (_, e) => e.duration == .whileControlledBy lSrc p1)
  mustHold "p30_whileControlledByCoDepartingAndLeaving" ok &&
  mustHold "p30_whileControlledByCoDepartingAndLeaving.replay" (replayOk #[gP1Left, gMoved, gLAfter])

#guard
  -- 3. Historical `objectControllerAt?` / `playerStillInGameAt` / `durationActiveAt` /
  --    `durationActiveContinuouslySince` for `.whileControlledBy` and `.whilePlayerHasCounter`.
  let g1 := addPermanent g3Base bearA p0 p0
  let srcId := (g1.permanentsOf p0).find? (·.name == bearA.name) |>.get!.id
  let idxP0 := g1.events.size
  let gStolen := g1.createEffect (.layered (.objects #[srcId]) (.control p1) .indefinite) (cause := some testCause)
  let idxP1 := gStolen.events.size
  let stealEid := gStolen.activeEffects.back!.1
  let gReverted := gStolen.expireEffectById stealEid (cause := some testCause)
  let idxReverted := gReverted.events.size
  let gStayP0 := gReverted.gainLife p0 1 (cause := some testCause)
  -- Phase out and phase back in interrupts `durationActiveContinuouslySince`:
  let gPhOut := gReverted.phaseOut (gReverted.object! srcId) (cause := some testCause)
  let gPhIn := gPhOut.phaseIn (gPhOut.object! srcId) (cause := some testCause)
  -- `.whilePlayerHasCounter` across counter put and player loss/leave:
  let gCnt := g3Base.record (GameEvent.playerCounters g3Base.turnNumber p1 .contract (.put 1) (cause := testCause))
  let idxHasCnt := gCnt.events.size
  let gLost := gCnt.record (GameEvent.playerLost gCnt.turnNumber p1 .lifeZeroOrLess (cause := some (.stateBased .lifeZeroOrLess)))
  let idxLost := gLost.events.size
  let gLeft := gLost.playerLeavesGame p1
  let ok :=
    gStolen.objectControllerAt? srcId idxP0 == some p0 &&
    gStolen.durationActiveAt (.whileControlledBy srcId p0) idxP0 &&
    !gStolen.durationActiveAt (.whileControlledBy srcId p1) idxP0 &&
    gStolen.objectControllerAt? srcId idxP1 == some p1 &&
    gStolen.durationActiveAt (.whileControlledBy srcId p1) idxP1 &&
    !gStolen.durationActive (.whileControlledBy srcId p0) &&
    -- After reverting back to p0: live is true, historical at `idxP1` was p1 (false for p0),
    -- continuous since `idxP0` is false (interrupted by steal!), continuous since `idxReverted` is true.
    gStayP0.durationActive (.whileControlledBy srcId p0) &&
    !gStayP0.durationActiveAt (.whileControlledBy srcId p0) idxP1 &&
    !gStayP0.durationActiveContinuouslySince (.whileControlledBy srcId p0) idxP0 &&
    gStayP0.durationActiveContinuouslySince (.whileControlledBy srcId p0) idxReverted &&
    -- Phase out + phase in interrupts continuous control window:
    gPhIn.durationActive (.whileControlledBy srcId p0) &&
    !gPhIn.durationActiveContinuouslySince (.whileControlledBy srcId p0) idxReverted &&
    -- `.whilePlayerHasCounter` respects `PlayerEvent.lost` and `PlayerEvent.leftGame`:
    gCnt.durationActive (.whilePlayerHasCounter p1 .contract) &&
    !gLost.durationActive (.whilePlayerHasCounter p1 .contract) &&
    gLeft.durationActiveAt (.whilePlayerHasCounter p1 .contract) idxHasCnt &&
    !gLeft.durationActiveAt (.whilePlayerHasCounter p1 .contract) idxLost &&
    !gLeft.durationActiveContinuouslySince (.whilePlayerHasCounter p1 .contract) idxHasCnt &&
    !gLeft.durationActive (.whilePlayerHasCounter p1 .contract)
  mustHold "p30_whileControlledByAndCounterHistory" ok &&
  mustHold "p30_whileControlledByAndCounterHistory.replay" (replayOk #[gStayP0, gPhIn, gLeft])

#guard
  -- 4. `InstallEffect` unified `effectDurationStillValid` (`.applyRule`, `.applyContinuous`,
  --    and `registerGenericDelayed` checking `stillInGame` / `.whileControlledBy` / `.whileSourceHasCounter`)
  --    and `ProposalReversal` `cleanupRemappedLeavingId` expiring `.whileControlledBy`.
  let g1 := addPermanent (addPermanent g3Base bearA p0 p0) bearB p1 p1
  let aId := (g1.permanentsOf p0).find? (·.name == bearA.name) |>.get!.id
  let bId := (g1.permanentsOf p1).find? (·.name == bearB.name) |>.get!.id
  -- `.applyRule` refuses `.whileControlledBy bId p0` (p1 controls bId) and `.whileHasCounter aId .oil` (0 counters):
  let ruleOpCtrl : Instruction :=
    .installEffect (.applyRule (.whileControlledBy (.target 0) .you) (.player (.cantGainLife .you)))
  let ruleOpCnt : Instruction :=
    .installEffect (.applyRule (.whileHasCounter (.target 0) .stun) (.player (.cantGainLife .you)))
  let gNoRule1 := g1.runInstruction { controller := p0, sourceId := some aId, targets := #[.permanent bId] } ruleOpCtrl
  let gNoRule2 := g1.runInstruction { controller := p0, sourceId := some aId, targets := #[.permanent aId] } ruleOpCnt
  -- Departed player `p1` with a contract counter: `.applyRule`, `.applyContinuous`, and `registerGenericDelayed` all refuse.
  let gP1Cnt := g1.record (GameEvent.playerCounters g1.turnNumber p1 .contract (.put 1) (cause := testCause))
  let gP1Lost := gP1Cnt.record (GameEvent.playerLost gP1Cnt.turnNumber p1 .lifeZeroOrLess (cause := some (.stateBased .lifeZeroOrLess)))
  let durP1Cnt : DurationExpr := .whilePlayerHasCounter (.matching .anyPlayer (.isSeat 1)) .contract
  let gNoRule3 := gP1Lost.runInstruction { controller := p0, sourceId := some aId }
    (.installEffect (.applyRule durP1Cnt (.player (.cantGainLife .you))))
  let gNoCont := gP1Lost.runInstruction { controller := p0, sourceId := some aId }
    (.installEffect (.applyContinuous durP1Cnt .this (.grantKeywords #[Keyword.flying])))
  let gNoDelay := gP1Lost.runInstruction { controller := p0, sourceId := some aId }
    (.installEffect (.createDelayedTrigger {
      pattern := .playerAction (.seat 1) .losesGame
      effect := Effect.gainLife 1
      duration := durP1Cnt
      oneShot := false
    }))
  -- ProposalReversal `cleanupRemappedLeavingId` expires `.whileControlledBy` anchored to remapped leaving object:
  let sacArtDef : CardDef := {
    name := "P30 SacArt"
    types := #[.artifact]
    activatedAbilities := #[{
      cost := { items := #[.sacrifice (.exact 1) .self] }
      effect := { body := .player (.addMana .you { spec := .fixed #[.colored .blue] }) }
    }]
  }
  let dummySpell : CardDef := {
    name := "P30 DummySpell"
    manaCost := ManaCost.ofColors [.blue, .blue]
    types := #[.instant]
    spellAbility := some { effect := Effect.gainLife 1 }
  }
  let gPr0 := insertObject (addPermanent (addPermanent g2Base bearA p0 p0) sacArtDef p0 p0) dummySpell p0 (.hand p0)
  let hostId := (gPr0.permanentsOf p0).find? (·.name == bearA.name) |>.get!.id
  let sacId := (gPr0.permanentsOf p0).find? (·.name == "P30 SacArt") |>.get!.id
  let gPr1 := gPr0.createEffect
    (.layered (.objects #[hostId]) (.abilities { keywords := #[Keyword.flying] } .none) (.whileControlledBy sacId p0))
    (cause := some testCause)
  let gPrProp := mustApply gPr1 p0 (.cast (gPr1.player p0).hand.back!)
  let gPrSac := mustApply gPrProp p0 (.activate sacId 0)
  let gPrDraw := gPrSac.withProposalAction (.manaAbility none) fun g => g.draw p0 1
  let gPrRev := gPrDraw.reverseProposedSpell (resumeContinuation := false)
  let ok :=
    gNoRule1.activeEffects.size == g1.activeEffects.size &&
    gNoRule2.activeEffects.size == g1.activeEffects.size &&
    gNoRule3.activeEffects.size == gP1Lost.activeEffects.size &&
    gNoCont.activeEffects.size == gP1Lost.activeEffects.size &&
    gNoDelay.delayedTriggers.size == gP1Lost.delayedTriggers.size &&
    gPr1.hasKeyword (gPr1.object! hostId) (· == Keyword.flying) &&
    !gPrSac.hasKeyword (gPrSac.object! hostId) (· == Keyword.flying) &&
    gPrRev.hasKeyword (gPrRev.object! hostId) (· == Keyword.flying)
  mustHold "p30_installAndProposalReversal" ok &&
  mustHold "p30_installAndProposalReversal.replay" (replayOk #[gPrRev])

#guard
  -- 5. `.whilePlayerHasCounter` player loss/leave:
  --    (a) With p2 surviving (game continues): p1 loses at 0 life -> Miss Highwater-style
  --        `DelayedTriggerExpiry.whilePlayerHasCounter` STILL fires on `pre`, while all
  --        `.whilePlayerHasCounter p1 .contract` continuous effects expire cleanly (copy log,
  --        non-p1-owned emblem ceases, granted flying gone, control returns to p2); after p1
  --        is gone, `TriggerMatch` suppresses post-leave triggers and `clearTurnActivations`
  --        expires the delayed triggers.
  --    (b) CR 800.4c exile when p2 already left and p0 controlled p2's permanent under
  --        `.whilePlayerHasCounter p1 .contract`, then p1 leaves.
  let g1 := addPermanent (addPermanent (addPermanent (addPermanent g3Base
    bearA p0 p0) bearB p1 p1) bearC p0 p2) missHighwater p0 p0
  let p0Bear := (g1.permanentsOf p0).find? (·.name == bearA.name) |>.get!.id
  let p2Bear := (g1.permanentsOf p2).find? (·.name == bearC.name) |>.get!.id
  let mhId := (g1.permanentsOf p0).find? (·.name == missHighwater.name) |>.get!.id
  let g2 := g1.record (GameEvent.playerCounters g1.turnNumber p1 .contract (.put 1) (cause := testCause))
  let g3 := g2.createCommandObject p0 { name := "P30 Contract Emb", types := #[] }
  let embId := (g3.objects.find? (·.name == "P30 Contract Emb")).get!.id
  let g4 :=
    ((((g3.createEffect (.layered (.objects #[p0Bear]) (.copy copyWolf1) (.whilePlayerHasCounter p1 .contract)) (cause := some testCause))
      |>.createEffect (.gameRule (.commandEmblem embId) (.whilePlayerHasCounter p1 .contract)) (cause := some testCause))
      |>.createEffect (.layered (.objects #[p2Bear]) (.control p0) (.whilePlayerHasCounter p1 .contract)) (cause := some testCause))
      |>.createEffect (.layered (.objects #[p0Bear]) (.abilities { keywords := #[Keyword.flying] } .none) (.whilePlayerHasCounter p1 .contract)) (cause := some testCause))
  let g5 := g4.registerDelayedTrigger {
    controller := p0
    source := g4.findObject? mhId
    kind := .generic (.playerAction (.seat 1) .losesGame) .perOccurrence none (Effect.gainLife 3) false
      (.whilePlayerHasCounter p1 .contract) #[] #[]
    cause := testCause
  }
  let g6 := g5.registerDelayedTrigger {
    controller := p0
    source := g5.findObject? mhId
    kind := .generic (.gainLife (.seat 0)) .perOccurrence none (Effect.gainLife 1) false
      (.whilePlayerHasCounter p1 .contract) #[] #[]
    cause := testCause
  }
  -- (a) p1 drops to 0 life while p2 is still alive -> game continues:
  let logBefore := g6.log.size
  let gP1Zero := g6.loseLife p1 20 (cause := some testCause)
  let gAfterSba := gP1Zero.checkSBA
  let sbaLogs := gAfterSba.log.extract logBefore gAfterSba.log.size
  let mhQueued := gAfterSba.waitingTriggers.any (fun t => t.controller == p0) ||
    gAfterSba.stack.any (fun e => e.controller == p0)
  let trigCountBefore := gAfterSba.waitingTriggers.size
  let gGainAfter := gAfterSba.withBatch (some testCause) fun g => g.gainLife p0 2 (cause := some testCause)
  let noPostLeaveTrig := gGainAfter.waitingTriggers.size == trigCountBefore
  let gCleaned := gGainAfter.clearTurnActivations
  -- (b) CR 800.4c exile when p2 already left and p1 loses/leaves (4-player board so game stays active):
  let g4P0 := g3Base.change (.addPlayer { id := ⟨3⟩, name := "Dana", life := 20 })
  let g4P1 := addPermanent g4P0 bearC p0 p2
  let p2Bear4 := (g4P1.permanentsOf p2).find? (·.name == bearC.name) |>.get!.id
  let g4P2 := g4P1.record (GameEvent.playerCounters g4P1.turnNumber p1 .contract (.put 1) (cause := testCause))
  let g4P3 := g4P2.createEffect (.layered (.objects #[p2Bear4]) (.control p0) (.whilePlayerHasCounter p1 .contract)) (cause := some testCause)
  let gP2Left := g4P3.playerLeavesGame p2
  let gExileAfter := (gP2Left.loseLife p1 20 (cause := some testCause)).checkSBA
  let ok :=
    !gAfterSba.over &&
    mhQueued &&
    (gAfterSba.player p1).leftTheGame &&
    sbaLogs.any (fun s => s.contains "is no longer a copy") &&
    sbaLogs.any (fun s => s.contains "P30 Contract Emb ends") &&
    (gAfterSba.findObject? embId).isNone &&
    gAfterSba.controllerOf (gAfterSba.object! p2Bear) == some p2 &&
    !gAfterSba.hasActiveCopy (gAfterSba.object! p0Bear) &&
    !gAfterSba.hasKeyword (gAfterSba.object! p0Bear) (· == Keyword.flying) &&
    !gAfterSba.activeEffects.any (fun (_, e) => e.duration == .whilePlayerHasCounter p1 .contract) &&
    noPostLeaveTrig &&
    !gCleaned.delayedTriggers.any (fun dt =>
      match dt.kind with
      | .generic _ _ _ _ _ (.whilePlayerHasCounter q _) _ _ => q == p1
      | _ => false) &&
    (gP2Left.findObject? p2Bear4).any (·.isOnBattlefield) &&
    (gExileAfter.followMovedToZone? p2Bear4 (· == .exile)).isSome
  mustHold "p30_whilePlayerHasCounterLeaveAndMissHighwater" ok &&
  mustHold "p30_whilePlayerHasCounterLeaveAndMissHighwater.replay" (replayOk #[gAfterSba, gCleaned, gExileAfter])

#guard
  -- 6. `Leaving.Redirect` `.attachAuraToPlayer`: when `q != p` and `opps'.isEmpty` with
  --    non-empty `remainingAuras`, advance through `remainingAuras` and attach to remaining
  --    legal opponent instead of silently dropping `remainingAuras`.
  let curseDef (nm : String) : CardDef := {
    name := nm
    types := #[.enchantment]
    subtypes := #[.aura, .curse]
    staticAbilities := #[.enchantRestriction { domain := .player .any }]
  }
  let g1 := addPermanent (addPermanent g3Base (curseDef "P30 Curse One") p0 p0) (curseDef "P30 Curse Two") p0 p0
  let aura1 := (g1.permanentsOf p0).find? (·.name == "P30 Curse One") |>.get!.id
  let aura2 := (g1.permanentsOf p0).find? (·.name == "P30 Curse Two") |>.get!.id
  let gPrompt := g1.change (.pending (.resolutionChoice p0 (.chooseOption (.attachAuraToPlayer aura1 #[p1] #[aura2] #[p1, p2]))))
  let gAfter := gPrompt.concede p1
  let ok :=
    gAfter.pending == .none &&
    (gAfter.followMovedToZone? aura1 (· == .graveyard p0)).isSome &&
    (gAfter.object! aura2).attachedToPlayer == some p2
  mustHold "p30_attachAuraToPlayerDeparture" ok &&
  mustHold "p30_attachAuraToPlayerDeparture.replay" (replayOk #[gPrompt, gAfter])

#guard
  -- 7. Pause-safe multi-creature `.connive`:
  --    (a) Same controller with 2 creatures: pauses on creature 1 discard without clobbering
  --        `g.conniveSource` or drawing for creature 2, then resumes for creature 2.
  --    (b) Multi-controller APNAP ordering: active player `p0`'s creature connives BEFORE
  --        non-active `p1`'s creature even when `p1`'s creature entered first.
  let g1 := addPermanent (addPermanent (g2Base.change (.pending .none)) bearA p0 p0) bearB p0 p0
  let c1 := (g1.permanentsOf p0).find? (·.name == bearA.name) |>.get!.id
  let c2 := (g1.permanentsOf p0).find? (·.name == bearB.name) |>.get!.id
  let g2 := insertObject (insertObject g1 bearC p0 (.library p0)) bearD p0 (.library p0)
  let gSameP1 := (g2.runInstruction { controller := p0 }
    (.player (.connive (.inZones .battlefield (.all #[.hasType .creature, .controlledBy .you]))))).runUntilIdleOrPrompt 0
  let h1 := (gSameP1.player p0).hand
  let gSameP2 := mustApply gSameP1 p0 (.choosePermanents #[h1[0]!])
  let h2 := (gSameP2.player p0).hand
  let gSameDone := mustApply gSameP2 p0 (.choosePermanents #[h2[0]!])
  -- (b) Multi-controller APNAP: p1's bear added first, p0's bear added second; p0 is activePlayer.
  let gM1 := addPermanent (addPermanent (g2Base.change (.pending .none)) bearA p1 p1) bearB p0 p0
  let mP1 := (gM1.permanentsOf p1).find? (·.name == bearA.name) |>.get!.id
  let mP0 := (gM1.permanentsOf p0).find? (·.name == bearB.name) |>.get!.id
  let gM2 := insertObject (insertObject gM1 bearC p0 (.library p0)) bearD p1 (.library p1)
  let gApnap1 := (gM2.runInstruction { controller := p0 }
    (.player (.connive (.inZones .battlefield (.hasType .creature))))).runUntilIdleOrPrompt 0
  let gApnap2 := mustApply gApnap1 p0 (.choosePermanents #[(gApnap1.player p0).hand[0]!])
  let gApnapDone := mustApply gApnap2 p1 (.choosePermanents #[(gApnap2.player p1).hand[0]!])
  let ok :=
    -- Same-controller checks:
    gSameP1.conniveSource == some c1 &&
    h1.size == 1 &&
    gSameP2.conniveSource == some c2 &&
    h2.size == 1 &&
    (gSameP2.object! c1).status.counters.count .plusOnePlusOne == 1 &&
    gSameDone.pending == .none &&
    (gSameDone.object! c1).status.counters.count .plusOnePlusOne == 1 &&
    (gSameDone.object! c2).status.counters.count .plusOnePlusOne == 1 &&
    -- APNAP multi-controller checks (p0 prompted first, then p1):
    gApnap1.conniveSource == some mP0 &&
    (match gApnap1.pending with | .resolutionChoice q _ => q == p0 | _ => false) &&
    (gApnap1.player p1).hand.isEmpty &&
    gApnap2.conniveSource == some mP1 &&
    (match gApnap2.pending with | .resolutionChoice q _ => q == p1 | _ => false) &&
    (gApnap2.object! mP0).status.counters.count .plusOnePlusOne == 1 &&
    gApnapDone.pending == .none &&
    (gApnapDone.object! mP0).status.counters.count .plusOnePlusOne == 1 &&
    (gApnapDone.object! mP1).status.counters.count .plusOnePlusOne == 1
  mustHold "p30_multiCreatureConnive" ok &&
  mustHold "p30_multiCreatureConnive.replay" (replayOk #[gSameP1, gSameP2, gSameDone, gApnap1, gApnap2, gApnapDone])

#guard
  -- 8. Pause-safe multi-player `.amass` when player 1 controls multiple Armies (`armies.size > 1`):
  --    pauses on `ObjectChoiceAction.amassArmy` without amassing for player 2 yet, then finishes
  --    player 1's chosen Army and runs player 2's amass cleanly on resume.
  let armyDef (nm : String) : CardDef := creature nm (ManaCost.ofGeneric 2) #[.orc, .army] 1 1
  let g1 := addPermanent (addPermanent (g2Base.change (.pending .none)) (armyDef "P30 Army 1") p0 p0) (armyDef "P30 Army 2") p0 p0
  let army1 := (g1.permanentsOf p0).find? (·.name == "P30 Army 1") |>.get!.id
  let gPaused := (g1.runInstruction { controller := p0 }
    (.player (.amass .eachPlayer .orc (.const 2)))).runUntilIdleOrPrompt 0
  let isAmassPrompt : Bool :=
    match gPaused.pending with
    | .resolutionChoice q (.chooseObjects spec) =>
      q == p0 &&
      match spec.action with
      | .amassArmy sub n _ => sub == .orc && n == 2
      | _ => false
    | _ => false
  let gDone := mustApply gPaused p0 (.choosePermanents #[army1])
  let p1Armies := (gDone.permanentsOf p1).filter (fun o => gDone.hasSubtype o .army)
  let ok :=
    isAmassPrompt &&
    (gPaused.permanentsOf p1).isEmpty &&
    gDone.pending == .none &&
    (gDone.object! army1).status.counters.count .plusOnePlusOne == 2 &&
    p1Armies.size == 1 &&
    p1Armies[0]!.status.counters.count .plusOnePlusOne == 2
  mustHold "p30_multiPlayerAmass" ok &&
  mustHold "p30_multiPlayerAmass.replay" (replayOk #[gPaused, gDone])

#guard
  -- 9. Scoped Layer 2 control parity across `objectControllerAt?`, `durationActive`,
  --    `durationActiveAt`, and `durationActiveContinuouslySince` (CR 613.1a–b / 613.7–8):
  --    (a) CR 613.8 dependency: `.creaturesControlledBy p0 -> .control p1` created BEFORE
  --        `.objects #[id] -> .control p2` yields `p2` (matching live `controllerOf`).
  --    (b) `.creaturesWithout #[Keyword.flying] -> .control p1` with Layer 1a copy and
  --        Layer 1b face-down masking (turning face up or copying a flyer breaks continuous
  --        `.whileControlledBy` control).
  --    (c) `.permanentsOfSubtype p0 .bear -> .control p1` matching a Changeling creature.
  --    (d) Stack object stays on its base controller even while scoped battlefield control
  --        effects are active.
  let flyerDef : CardDef :=
    { creature "P30 Flyer" (ManaCost.ofGeneric 2) #[.bird] 2 2 with keywords := #[Keyword.flying] }
  let changelingDef : CardDef :=
    { creature "P30 Shapeshifter" (ManaCost.ofGeneric 2) #[.shapeshifter] 2 2 with
        keywords := #[.simple .changeling] }
  -- (a) CR 613.8 dependency: scoped `.creaturesControlledBy p0 -> .control p1` waits on `.objects -> .control p2`
  let gDep0 := addPermanent g3Base bearA p0 p0
  let depId := (gDep0.permanentsOf p0).find? (·.name == bearA.name) |>.get!.id
  let gDep1 := gDep0.createEffect (.layered (.creaturesControlledBy p0) (.control p1) .indefinite) (cause := some testCause)
  let idxDep1 := gDep1.events.size
  let gDep2 := gDep1.createEffect (.layered (.objects #[depId]) (.control p2) .indefinite) (cause := some testCause)
  let idxDep2 := gDep2.events.size
  -- (b) `.creaturesWithout #[Keyword.flying]` + Layer 1a copy + Layer 1b face-down
  let gCw0 := addPermanent g3Base bearB p0 p0
  let cwId := (gCw0.permanentsOf p0).find? (·.name == bearB.name) |>.get!.id
  let gCw1 := gCw0.createEffect (.layered (.creaturesWithout #[Keyword.flying]) (.control p1) .indefinite) (cause := some testCause)
  let idxCwP1 := gCw1.events.size
  let gCwCopy := gCw1.createEffect (.layered (.objects #[cwId]) (.copy flyerDef) .indefinite) (cause := some testCause)
  let idxCwCopy := gCwCopy.events.size
  let copyEid := gCwCopy.activeEffects.back!.1
  let gCwRestored := gCwCopy.expireEffectById copyEid (cause := some testCause)
  let gFd0 := addPermanent g3Base flyerDef p0 p0
  let fdId := (gFd0.permanentsOf p0).find? (·.name == flyerDef.name) |>.get!.id
  let gFdDown := gFd0.record (GameEvent.turnedFaceDown gFd0.turnNumber (gFd0.snapshot (gFd0.object! fdId)) (cause := testCause))
  let gFdCtrl := gFdDown.createEffect (.layered (.creaturesWithout #[Keyword.flying]) (.control p1) .indefinite) (cause := some testCause)
  let idxFdDown := gFdCtrl.events.size
  let gFdUp := gFdCtrl.record (GameEvent.turnedFaceUp gFdCtrl.turnNumber (gFdCtrl.snapshot (gFdCtrl.object! fdId)) (cause := testCause))
  let idxFdUp := gFdUp.events.size
  -- (c) `.permanentsOfSubtype p0 .bear` matching Changeling creature
  let gSub0 := addPermanent g3Base changelingDef p0 p0
  let chId := (gSub0.permanentsOf p0).find? (·.name == changelingDef.name) |>.get!.id
  let gSub1 := gSub0.createEffect (.layered (.permanentsOfSubtype p0 .bear) (.control p1) .indefinite) (cause := some testCause)
  -- (d) Stack object stays on base controller despite scoped battlefield control effect
  let gStk0 := insertObject g3Base bearC p0 .stack (some p0)
  let stkId := (gStk0.zoneObjects .stack).find? (·.name == bearC.name) |>.get!.id
  let gStk1 := gStk0.createEffect (.layered (.creaturesWithout #[Keyword.flying]) (.control p1) .indefinite) (cause := some testCause)
  let ok :=
    -- (a) dependency checks
    gDep2.controllerOf (gDep2.object! depId) == some p2 &&
    gDep2.objectControllerAt? depId idxDep1 == some p1 &&
    gDep2.objectControllerAt? depId idxDep2 == some p2 &&
    gDep2.durationActive (.whileControlledBy depId p2) &&
    !gDep2.durationActive (.whileControlledBy depId p1) &&
    gDep2.durationActiveAt (.whileControlledBy depId p1) idxDep1 &&
    gDep2.durationActiveAt (.whileControlledBy depId p2) idxDep2 &&
    !gDep2.durationActiveContinuouslySince (.whileControlledBy depId p1) idxDep1 &&
    -- (b) `.creaturesWithout` + Layer 1a copy + Layer 1b face-down
    gCw1.controllerOf (gCw1.object! cwId) == some p1 &&
    gCw1.durationActive (.whileControlledBy cwId p1) &&
    gCwRestored.objectControllerAt? cwId idxCwP1 == some p1 &&
    gCwRestored.objectControllerAt? cwId idxCwCopy == some p0 &&
    gCwRestored.objectControllerAt? cwId gCwRestored.events.size == some p1 &&
    gCwRestored.durationActive (.whileControlledBy cwId p1) &&
    !gCwRestored.durationActiveContinuouslySince (.whileControlledBy cwId p1) idxCwP1 &&
    gFdCtrl.controllerOf (gFdCtrl.object! fdId) == some p1 &&
    gFdCtrl.durationActive (.whileControlledBy fdId p1) &&
    gFdUp.controllerOf (gFdUp.object! fdId) == some p0 &&
    gFdUp.objectControllerAt? fdId idxFdDown == some p1 &&
    gFdUp.objectControllerAt? fdId idxFdUp == some p0 &&
    !gFdUp.durationActiveContinuouslySince (.whileControlledBy fdId p1) idxFdDown &&
    -- (c) `.permanentsOfSubtype` + Changeling
    gSub1.controllerOf (gSub1.object! chId) == some p1 &&
    gSub1.objectControllerAt? chId gSub1.events.size == some p1 &&
    gSub1.durationActive (.whileControlledBy chId p1) &&
    -- (d) Stack object stays on base controller
    gStk1.controllerOf (gStk1.object! stkId) == some p0 &&
    gStk1.objectControllerAt? stkId gStk1.events.size == some p0 &&
    gStk1.durationActive (.whileControlledBy stkId p0)
  mustHold "p30_scopedLayer2ControlHistory" ok &&
  mustHold "p30_scopedLayer2ControlHistory.replay" (replayOk #[gDep2, gCwRestored, gFdUp, gSub1, gStk1])

#guard
  -- 10. Paused phasing reconciliation preserves pre-batch `Game` via `preStateSnap` so
  --     `.phaseOutPermanentsLoop #[]` / `.phaseInControlledLoop #[]` resuming after a
  --     `.chooseReplacement` / `.chooseLegend` pause still emits pre-batch copy-end logs,
  --     control-return logs, and CR 800.4c co-departure cleanup for `.whileControlledBy`.
  let g0 := addPermanent (addPermanent (addPermanent g3Base bearA p0 p0) bearB p0 p0) bearC p1 p1
  let srcId := (g0.permanentsOf p0).find? (·.name == bearA.name) |>.get!.id
  let copyHostId := (g0.permanentsOf p0).find? (·.name == bearB.name) |>.get!.id
  let stolenId := (g0.permanentsOf p1).find? (·.name == bearC.name) |>.get!.id
  let g1 :=
    (g0.createEffect (.layered (.objects #[copyHostId]) (.copy copyWolf1) (.whileControlledBy srcId p0))
      (cause := some testCause)).createEffect
      (.layered (.objects #[stolenId]) (.control p0) (.whileControlledBy srcId p0))
      (cause := some testCause)
  -- Capture pre-batch snapshot & pre-control snapshot, phase out `srcId` without reconciling,
  -- simulate an interactive pause, then resume via `.phaseOutPermanentsLoop #[] ... (some preSnap)`.
  let preCtrls := g1.capturePreControlSnapshot
  let preSnap := g1.captureOpenBatchSnapshot
  let logBefore := g1.log.size
  let gPhasedOnly := g1.phaseOut (g1.object! srcId) (cause := some testCause) (reconcile := false)
  let gResumed :=
    (gPhasedOnly.pushTask (.work (.phaseOutPermanentsLoop #[] (some testCause) #[] (some preCtrls) true (some preSnap))))
      |>.runUntilIdleOrPrompt 0
  let resumedLogs := gResumed.log.extract logBefore gResumed.log.size
  -- Also verify `phaseInControlled` pausing on `.chooseReplacement` threads `preStateSnap`
  -- through `.phaseInControlledLoop` when a `.whileControlledBy` effect loses control during phase-in:
  let leyADef : CardDef := { name := "P30 LeyA", types := #[.enchantment] }
  let leyBDef : CardDef := { name := "P30 LeyB", types := #[.enchantment] }
  let flyerDef : CardDef :=
    { creature "P30 InFlyer" (ManaCost.ofGeneric 2) #[.bird] 2 2 with keywords := #[Keyword.flying] }
  let g4 := g3Base.change (.addPlayer { id := ⟨3⟩, name := "Dana", life := 20 })
  let gIn0 :=
    addPermanent (addPermanent (addPermanent (addPermanent (addPermanent (addPermanent g4
      bearA p0 p0) bearB p0 p0) bearC ⟨3⟩ p1) bearD p0 p0) leyADef p0 p0) leyBDef p0 p0
  let phSrcId := (gIn0.permanentsOf p0).find? (·.name == bearA.name) |>.get!.id
  let inCopyHostId := (gIn0.permanentsOf p0).find? (·.name == bearB.name) |>.get!.id
  let inJailId := (gIn0.permanentsOf p1).find? (·.name == bearC.name) |>.get!.id
  let inVicId := (gIn0.permanentsOf p0).find? (·.name == bearD.name) |>.get!.id
  let leyAId := (gIn0.permanentsOf p0).find? (·.name == leyADef.name) |>.get!.id
  let leyBId := (gIn0.permanentsOf p0).find? (·.name == leyBDef.name) |>.get!.id
  let ridA : ReplacementId := { kind := .entersWithExtraCounters, object := some leyAId, counterKind := some .plusOnePlusOne }
  let ridB : ReplacementId := { kind := .entersWithExtraCounters, object := some leyBId, counterKind := some .plusOnePlusOne }
  let gIn1 :=
    ((((((((gIn0.exileUntilSourceLeaves (some inJailId) (gIn0.object! inVicId) (cause := some testCause)).createEffect
      (.layered (.creaturesWithout #[Keyword.flying]) (.control p0) .indefinite) (cause := some testCause)).concede p1).createEffect
      (.layered (.objects #[inCopyHostId]) (.copy copyWolf1) (.whileControlledBy inJailId p0)) (cause := some testCause)).phaseOut
      (gIn0.object! phSrcId) (cause := some testCause)).createEffect
      (.layered (.objects #[inJailId]) (.copy flyerDef) (.whileSourceOnBattlefield phSrcId)) (cause := some testCause)).createEffect
      (.replacement {
        id := ridA, source := some leyAId, controller := some p0, affectedPlayer := p0,
        kind := .entersWithExtraCounters none .plusOnePlusOne 1 }) (cause := some testCause)).createEffect
      (.replacement {
        id := ridB, source := some leyBId, controller := some p0, affectedPlayer := p0,
        kind := .entersWithExtraCounters none .plusOnePlusOne 2 }) (cause := some testCause))
  let inLogBefore := gIn1.log.size
  let gInPaused := gIn1.phaseInControlled p0
  let gInDone := (mustApply gInPaused p0 (.chooseReplacement ridA)).drainPendingContinuations
  let inLogs := gInDone.log.extract inLogBefore gInDone.log.size
  let ok :=
    -- Resumed `.phaseOutPermanentsLoop #[]` with `preStateSnap` emits both pre-batch copy-end & control-return logs:
    !gResumed.hasActiveCopy (gResumed.object! copyHostId) &&
    gResumed.controllerOf (gResumed.object! stolenId) == some p1 &&
    resumedLogs.any (fun s => s.contains "P30 Bear B is no longer a copy of P30 Wolf One") &&
    resumedLogs.any (fun s => s.contains "P30 Bear C returns to") &&
    -- Paused `phaseInControlled` preserves pre-batch copy-end log & completes linked-exile return:
    gInPaused.sbaPaused &&
    !gInDone.hasActiveCopy (gInDone.object! inCopyHostId) &&
    inLogs.any (fun s => s.contains "P30 Bear B is no longer a copy of P30 Wolf One")
  mustHold "p30_pausedPhasingPreStateSnap" ok &&
  mustHold "p30_pausedPhasingPreStateSnap.replay" (replayOk #[gResumed, gInPaused, gInDone])

#guard
  -- 11. CR 611.2c creation-time phasing lock parity across `controllerOf`, live `durationActive`,
  --     `objectControllerAt?`, and `durationActiveAt` for phased-in permanents:
  --     (a) A timed/one-shot scoped `.control` effect created while `src` was phased out does NOT
  --         apply to `src` once `src` phases in (`durationActive (.whileControlledBy src p0)` stays true).
  --     (b) A timed/one-shot scoped `.copy flyerDef` effect created while `src` was phased out does NOT
  --         mask `src` from a static `.creaturesWithout #[Keyword.flying] (.control p1)` once `src`
  --         phases in (`controllerOf`, `durationActive`, and `objectControllerAt?` all report `p1`).
  let flyerDef : CardDef :=
    { creature "P30 LockFlyer" (ManaCost.ofGeneric 2) #[.bird] 2 2 with keywords := #[Keyword.flying] }
  let gA0 := addPermanent (addPermanent g3Base bearA p0 p0) bearB p0 p0
  let srcA := (gA0.permanentsOf p0).find? (·.name == bearA.name) |>.get!.id
  let hostA := (gA0.permanentsOf p0).find? (·.name == bearB.name) |>.get!.id
  let gAOut := gA0.phaseOut (gA0.object! srcA) (cause := some testCause)
  -- Create a one-shot `.creaturesControlledBy p0 -> .control p1` effect while `srcA` is phased out:
  let gALocked := gAOut.createEffect
    (.layered (.creaturesControlledBy p0) (.control p1) .indefinite)
    (cause := some testCause)
  -- Phase `srcA` back in and anchor a `.whileControlledBy srcA p0` flying effect on `hostA`:
  let gAIn := (gALocked.phaseIn (gALocked.object! srcA) (cause := some testCause)).createEffect
    (.layered (.objects #[hostA]) (.abilities { keywords := #[Keyword.flying] } .none) (.whileControlledBy srcA p0))
    (cause := some testCause)
  -- (b) Scoped timed `.copy flyerDef` created while `srcB` is phased out, plus static `.creaturesWithout`:
  let gB0 := addPermanent (addPermanent g3Base bearC p0 p0) bearD p0 p0
  let srcB := (gB0.permanentsOf p0).find? (·.name == bearC.name) |>.get!.id
  let hostB := (gB0.permanentsOf p0).find? (·.name == bearD.name) |>.get!.id
  let gBOut := gB0.phaseOut (gB0.object! srcB) (cause := some testCause)
  let gBLocked :=
    (gBOut.createEffect (.layered (.creaturesControlledBy p0) (.copy flyerDef) .untilEndOfTurn)
      (cause := some (.gameRule .staticAbility))).createEffect
      (.layered (.creaturesWithout #[Keyword.flying]) (.control p1) .indefinite)
      (cause := some (.gameRule .staticAbility))
  let gBIn := (gBLocked.phaseIn (gBLocked.object! srcB) (cause := some testCause)).createEffect
    (.layered (.objects #[hostB]) (.abilities { keywords := #[Keyword.flying] } .none) (.whileControlledBy srcB p1))
    (cause := some testCause)
  let ok :=
    -- (a) Locked-out scoped `.control p1` does not affect `srcA` after phase-in:
    gAIn.controllerOf (gAIn.object! srcA) == some p0 &&
    gAIn.durationActive (.whileControlledBy srcA p0) &&
    !gAIn.durationActive (.whileControlledBy srcA p1) &&
    gAIn.objectControllerAt? srcA gAIn.events.size == some p0 &&
    gAIn.durationActiveAt (.whileControlledBy srcA p0) gAIn.events.size &&
    gAIn.hasKeyword (gAIn.object! hostA) (· == Keyword.flying) &&
    -- (b) Locked-out scoped `.copy flyerDef` does not block static `.creaturesWithout #[flying] -> .control p1`:
    !gBIn.hasActiveCopy (gBIn.object! srcB) &&
    gBIn.controllerOf (gBIn.object! srcB) == some p1 &&
    gBIn.durationActive (.whileControlledBy srcB p1) &&
    !gBIn.durationActive (.whileControlledBy srcB p0) &&
    gBIn.objectControllerAt? srcB gBIn.events.size == some p1 &&
    gBIn.durationActiveAt (.whileControlledBy srcB p1) gBIn.events.size &&
    gBIn.hasKeyword (gBIn.object! hostB) (· == Keyword.flying)
  mustHold "p30_liveDurationPhasingLock" ok &&
  mustHold "p30_liveDurationPhasingLock.replay" (replayOk #[gAIn, gBIn])

end Part30G1

end Phase30Regressions

end Mtg.Engine.EventTests
