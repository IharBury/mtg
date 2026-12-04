import Mtg.Engine.Tests.Builders
import Mtg.Engine.Tests.Events.Common

namespace Mtg.Engine.EventTests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

/-! ### Phase 36 Item 1: Live `Pending.chooseLegend` batch-pause preservation, non-rewind dismissed paused-batch flushing without closing live cost/mana batches, `insertRestoreAfterOpenBatch` ordering, and pending Pass-1 loser CR 800.4a departure before Pass 2 in `runSbaFixpointCore` -/
section Phase36Item1EventAlignment

namespace Part7G1

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def p3 : PlayerId := ⟨3⟩

private def g4 :=
  (miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })).change
    (.addPlayer { id := p3, name := "Jace" })

-- 1a. Live `Pending.chooseLegend` batch-pause preservation across unrelated departures
--     (`batchPausePromptValid`, `batchPausePromptGoneOrInvalid`, `runConcedeTail`, `leavePlayersWhoLostCore`):
private def leg0Def : CardDef := { bear with name := "P36i1 Legend P0", supertypes := #[.legendary] }

-- 1b. Non-rewind (`rewindProposal == false`) dismissed paused-batch flushing:
--     (i) `playerLeavesGame p3` closes dismissed `origBid` BEFORE opening post-cleanup
--         `Pending.resolveRandom (.orderInto ...)`:
private def leyA : CardDef := { name := "P36i1 LeyA", types := #[.enchantment] }

private def leyB : CardDef := { name := "P36i1 LeyB", types := #[.enchantment] }

#guard
  let leg1Def : CardDef := { bear with name := "P36i1 Legend P1", supertypes := #[.legendary] }
  let leg2Def : CardDef := { bear with name := "P36i1 Legend P2", supertypes := #[.legendary] }
  let gLeg0 :=
    addPermanent (addPermanent (addPermanent (addPermanent g4 leg0Def p0 p0) leg0Def p0 p0) leg2Def p2 p2) leg2Def p2 p2
  let leg0Ids := (gLeg0.permanentsOf p0).filter (·.name == leg0Def.name) |>.map (·.id)
  let leg2Ids := (gLeg0.permanentsOf p2).filter (·.name == leg2Def.name) |>.map (·.id)
  let gLegPaused := gLeg0.checkSBA
  let sbaBid? := gLegPaused.currentBatch.map Prod.fst
  let pausePredicatesOk :=
    gLegPaused.batchPausePromptValid gLegPaused.pending &&
    !gLegPaused.batchPausePromptGoneOrInvalid gLegPaused.pending &&
    !gLegPaused.batchPausePromptGoneOrInvalid (.chooseX p0) &&
    gLegPaused.batchPausePromptGoneOrInvalid .none &&
    gLegPaused.batchPausePromptGoneOrInvalid (.chooseLegend p0 leg0Def.name #[leg0Ids[0]!])
  let gLegAfterConcedeP1 := mustApply gLegPaused p1 .concede
  let gLegAfterP0 := mustApply gLegAfterConcedeP1 p0 (.keepLegend leg0Ids[0]!)
  let gLegAfterP2 := mustApply gLegAfterP0 p2 (.keepLegend leg2Ids[0]!)
  let legendBatchPreservedOk :=
    sbaBid?.isSome &&
    pausePredicatesOk &&
    (gLegAfterConcedeP1.player p1).leftTheGame &&
    gLegAfterConcedeP1.currentBatch.map Prod.fst == sbaBid? &&
    gLegAfterConcedeP1.pending == .chooseLegend p0 leg0Def.name leg0Ids &&
    gLegAfterP0.currentBatch.map Prod.fst == sbaBid? &&
    gLegAfterP0.pending == .chooseLegend p2 leg2Def.name leg2Ids &&
    gLegAfterP2.currentBatch.isNone &&
    gLegAfterP2.pending == .none
  -- Multi-seat `runConcedeTail` (`remaining := #[p1, p3]`) & `leavePlayersWhoLostCore`: `p1`'s `.chooseLegend p1`
  -- is dismissed when `p1` leaves, then `flushDismissedPausedBatch` runs `.finishSbaSweep` and pauses
  -- on `p2`'s `.chooseLegend p2` BEFORE `p3` leaves, keeping `sbaBid2` open until `p2` chooses!
  let gP1P2Leg0 :=
    addPermanent (addPermanent (addPermanent (addPermanent g4 leg1Def p1 p1) leg1Def p1 p1) leg2Def p2 p2) leg2Def p2 p2
  let p1P2Leg2Ids := (gP1P2Leg0.permanentsOf p2).filter (·.name == leg2Def.name) |>.map (·.id)
  let gP1P2LegPaused := gP1P2Leg0.checkSBA
  let sbaBid2? := gP1P2LegPaused.currentBatch.map Prod.fst
  let gMultiConcedePaused := gP1P2LegPaused.runConcedeTail { remaining := #[p1, p3], midResolutionOrBatch := true }
  let gMultiConcedeDone := mustApply gMultiConcedePaused p2 (.keepLegend p1P2Leg2Ids[0]!)
  let multiConcedeLegendPauseOk :=
    sbaBid2?.isSome &&
    (gMultiConcedePaused.player p1).leftTheGame &&
    !(gMultiConcedePaused.player p3).leftTheGame &&
    gMultiConcedePaused.currentBatch.map Prod.fst == sbaBid2? &&
    gMultiConcedePaused.pending == .chooseLegend p2 leg2Def.name p1P2Leg2Ids &&
    (gMultiConcedeDone.player p3).leftTheGame &&
    gMultiConcedeDone.currentBatch.isNone &&
    gMultiConcedeDone.pending == .none
  mustHold "1a.legendBatchPreserved" legendBatchPreservedOk &&
  mustHold "1.replay" (replayOk #[gLegPaused]) &&
  mustHold "1.replay" (replayOk #[gLegAfterConcedeP1]) &&
  mustHold "1.replay" (replayOk #[gLegAfterP0]) &&
  mustHold "1.replay" (replayOk #[gLegAfterP2]) &&
  mustHold "1a.multiConcedeLegendPause" multiConcedeLegendPauseOk &&
  mustHold "1.replay" (replayOk #[gP1P2LegPaused]) &&
  mustHold "1.replay" (replayOk #[gMultiConcedePaused]) &&
  mustHold "1.replay" (replayOk #[gMultiConcedeDone])

#guard
  let gFlush0 :=
    insertObject
      (insertObject
        (insertObject
          (addPermanent (addPermanent (addPermanent g4 bear p3 p3) leyA p0 p0) leyB p0 p0)
          bear p3 .exile)
        bear p0 .exile)
      bear p0 .exile
  let p3Bear := (gFlush0.permanentsOf p3)[0]!
  let leyAId := (gFlush0.permanentsOf p0).find? (·.name == leyA.name) |>.get!.id
  let leyBId := (gFlush0.permanentsOf p0).find? (·.name == leyB.name) |>.get!.id
  let exObjs := gFlush0.objects.filter (·.zone == .exile)
  let p3ExCard := exObjs.find? (·.owner == p3) |>.get!
  let p0CascCards := exObjs.filter (·.owner == p0) |>.map (·.id)
  let ridA : ReplacementId := { kind := .exileOppDeath, object := some leyAId }
  let ridB : ReplacementId := { kind := .exileOppDeath, object := some leyBId }
  let gFlush1 :=
    (gFlush0.createEffect (.replacement {
      id := ridA, source := some leyAId, controller := some p0, affectedPlayer := p3,
      kind := .exileInsteadOfGraveyard (some p3Bear.id) false }) (cause := some testCause)).createEffect
      (.replacement {
      id := ridB, source := some leyBId, controller := some p0, affectedPlayer := p3,
      kind := .exileInsteadOfGraveyard (some p3Bear.id) false }) (cause := some testCause)
  let gFlushPaused :=
    gFlush1.withBatch (some testCause) fun g =>
      g.destroyPermanent (g.object! p3Bear.id) (cause := some testCause)
  let (gFlushStack, p3StackObj) := gFlushPaused.allocObject bear p3 .stack (some p0)
  let nonRewindProp : ProposedSpell := {
    caster := p0, cost := ManaCost.ofGeneric 1, spellId := p3StackObj.id
    original := p3ExCard, originalSnapshot := gFlushStack.snapshot p3ExCard, kind := .spell
  }
  let gFlushReady :=
    gFlushStack.changes #[
      .pushContinuationFrame {
        postCastCleanup := some (.cascadeBottom p0 p0CascCards[0]! #[p0CascCards[1]!])
      },
      .proposedSpell (some nonRewindProp) ]
  let gFlushAfterP3 := gFlushReady.playerLeavesGame p3
  let nonRewindFlushOk :=
    gFlushReady.currentBatch.isSome &&
    gFlushReady.proposalCheckpoints.isEmpty &&
    (gFlushAfterP3.player p3).leftTheGame &&
    gFlushAfterP3.currentBatch.isNone &&
    (match gFlushAfterP3.pending with | .resolveRandom (.orderInto ..) => true | _ => false)
  mustHold "1b.nonRewindFlush" nonRewindFlushOk &&
  mustHold "1.replay" (replayOk #[gFlushAfterP3])

#guard
  --     (ii) Live mana batch (`finishActivateManaAbilityPostSac`) is NOT closed prematurely on
  --          ordinary `.restorePending (.activateManaAbilities p0)`:
  let petalDef : CardDef := { name := "P36i1 Petal", types := #[.artifact], activatedAbilities := #[ActivatedAbility.manaTapSacrificeAnyColor] }
  let greenSpellDef : CardDef := {
    name := "P36i1 Green Instant", manaCost := ManaCost.ofColor .green, types := #[.instant]
    spellAbility := some { effect := Effect.gainLife 1 }
  }
  let gMana0 :=
    insertObject (addPermanent (addPermanent (addPermanent g4 petalDef p0 p0) leyA p0 p0) leyB p0 p0)
      greenSpellDef p0 (.hand p0)
  let petalId := (gMana0.permanentsOf p0).find? (·.name == petalDef.name) |>.get!.id
  let mLeyA := (gMana0.permanentsOf p0).find? (·.name == leyA.name) |>.get!.id
  let mLeyB := (gMana0.permanentsOf p0).find? (·.name == leyB.name) |>.get!.id
  let mRidA : ReplacementId := { kind := .exileOppDeath, object := some mLeyA }
  let mRidB : ReplacementId := { kind := .exileOppDeath, object := some mLeyB }
  let gMana1 :=
    (gMana0.createEffect (.replacement {
      id := mRidA, source := some mLeyA, controller := some p0, affectedPlayer := p0,
      kind := .exileInsteadOfGraveyard (some petalId) false }) (cause := some testCause)).createEffect
      (.replacement {
      id := mRidB, source := some mLeyB, controller := some p0, affectedPlayer := p0,
      kind := .exileInsteadOfGraveyard (some petalId) false }) (cause := some testCause)
  let gSpellId := (gMana1.player p0).hand.back!
  let gManaCast := mustApply gMana1 p0 (.cast gSpellId)
  let gManaPaused := mustApply gManaCast p0 (.tapForMana petalId (.colored .green))
  let gManaDone := mustApply gManaPaused p0 (.chooseReplacement mRidA)
  let liveManaBatchOk :=
    gManaPaused.currentBatch.isSome &&
    gManaDone.currentBatch.isNone &&
    gManaDone.pending == .activateManaAbilities p0 &&
    (gManaDone.player p0).manaPool.green == 1
  -- 1c. `insertRestoreAfterOpenBatch`: when `oldP` (`p0`'s `.scry`) was already saved on `p1`'s departure
  --     and `p1`'s departure opened a paused replacement batch (`curBid`) on `p3`'s returning exiled card,
  --     `p2`'s departure (`saved? == some oldP`, `newlySaved? == some (.chooseReplacement p3 _)`) orders
  --     `restoreOld` AFTER `curBid`'s `.closeBatch` prefix so when `p3` also leaves, `curBid` closes
  --     before `.scry p0 1` opens and `saved?` is NOT dropped:
  let p4 : PlayerId := ⟨4⟩
  let g5 := g4.change (.addPlayer { id := p4, name := "Chandra" })
  let gChain0 :=
    addPermanent (addPermanent (addPermanent (addPermanent g5 bear p1 p1) bear p3 p3) leyA p0 p0) leyB p0 p0
  let p1Jailer := (gChain0.permanentsOf p1)[0]!
  let p3ExVictim := (gChain0.permanentsOf p3)[0]!
  let cLeyA := (gChain0.permanentsOf p0).find? (·.name == leyA.name) |>.get!.id
  let cLeyB := (gChain0.permanentsOf p0).find? (·.name == leyB.name) |>.get!.id
  let gChainExiled := gChain0.exileUntilSourceLeaves (some p1Jailer.id) p3ExVictim (cause := some testCause)
  let cRidA : ReplacementId := { kind := .entersWithExtraCounters, object := some cLeyA, counterKind := some .plusOnePlusOne }
  let cRidB : ReplacementId := { kind := .entersWithExtraCounters, object := some cLeyB, counterKind := some .plusOnePlusOne }
  let gChain1 :=
    (((gChainExiled.logLookAtTop p0 1 (looked := gChainExiled.scryLookedIds p0 1)).createEffect
      (.replacement {
        id := cRidA, source := some cLeyA, controller := some p0, affectedPlayer := p3,
        kind := .entersWithExtraCounters none .plusOnePlusOne 1 }) (cause := some testCause)).createEffect
      (.replacement {
        id := cRidB, source := some cLeyB, controller := some p0, affectedPlayer := p3,
        kind := .entersWithExtraCounters none .plusOnePlusOne 2 }) (cause := some testCause)).changes #[
      .pushContinuationFrame {},
      .pending (.scry p0 1) ]
  let gChainDone := gChain1.runConcedeTail { remaining := #[p1, p2, p3], midResolutionOrBatch := true }
  let chainRestoreOrderOk :=
    (gChainDone.player p1).leftTheGame &&
    (gChainDone.player p2).leftTheGame &&
    (gChainDone.player p3).leftTheGame &&
    !gChainDone.over &&
    gChainDone.currentBatch.isNone &&
    gChainDone.pending == .scry p0 1
  mustHold "1b.liveManaBatch" liveManaBatchOk &&
  mustHold "1.replay" (replayOk #[gManaPaused]) &&
  mustHold "1.replay" (replayOk #[gManaDone]) &&
  mustHold "1c.chainRestoreOrder" chainRestoreOrderOk &&
  mustHold "1.replay" (replayOk #[gChainDone])

#guard
  -- 1d. `runSbaFixpointCore` `hasPendingLosers`: Pass 1 marks `p1.lost = true` and pauses on
  --     `p0`'s `.chooseLegend`; keeping `leg0Ids[0]!` puts `leg0Ids[1]!` (which buffed `p1`'s 2-damage 2/2
  --     bear to 3/3) into the graveyard, and resuming finishes `p1`'s CR 800.4a departure BEFORE Pass 2
  --     runs `checkSBACounted`, so `p1`'s bear leaves the game instead of dying in Pass 2!
  let gLoser0 :=
    addPermanent (addPermanent (addPermanent g4 leg0Def p0 p0) leg0Def p0 p0) bear p1 p1
  let loserLegIds := (gLoser0.permanentsOf p0).filter (·.name == leg0Def.name) |>.map (·.id)
  let p1DamagedBear := (gLoser0.permanentsOf p1)[0]!
  let gLoser1 :=
    (((gLoser0.createEffect
      (.layered (.objects #[p1DamagedBear.id]) (.ptModify 1 1) (.whileSourceOnBattlefield loserLegIds[1]!))
      (cause := some testCause)).dealDamageToPermanent p1DamagedBear 2 (cause := some testCause)).loseLife p1 20
      (cause := some testCause))
  let preLoserIdx := gLoser1.events.size
  let gLoserPaused := gLoser1.checkSBA
  let gLoserDone := mustApply gLoserPaused p0 (.keepLegend loserLegIds[0]!)
  let p1BearDiedToGy :=
    (gLoserDone.events.extract preLoserIdx gLoserDone.events.size).any fun e =>
      match e.change with
      | .rules (.zone (.moved prev _ .battlefield (.graveyard _) ..)) => prev.id == some p1DamagedBear.id
      | _ => false
  let pendingLoserBeforePass2Ok :=
    (gLoserPaused.player p1).lost &&
    !(gLoserPaused.player p1).leftTheGame &&
    gLoserPaused.pending == .chooseLegend p0 leg0Def.name loserLegIds &&
    (gLoserDone.player p1).leftTheGame &&
    (gLoserDone.findObject? p1DamagedBear.id).isNone &&
    !p1BearDiedToGy
  mustHold "1d.pendingLoserBeforePass2" pendingLoserBeforePass2Ok &&
  mustHold "1.replay" (replayOk #[gLoserPaused]) &&
  mustHold "1.replay" (replayOk #[gLoserDone])

end Part7G1

end Phase36Item1EventAlignment

/-! ### Phase 36 Item 2: Continuation preservation, wrapper stripping, and checkpoint-replay batch handling across proposal rewinds -/
section Phase36Item2EventAlignment

private def lifeGainsSince36i2 (g : Game) (startIdx : Nat) (p : PlayerId) : Array Nat :=
  (g.events.extract startIdx g.events.size).filterMap fun e =>
    match e.change with
    | .rules (.life (.gained q amt)) => if q == p then some amt else none
    | _ => none

namespace Part7G2

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def p3 : PlayerId := ⟨3⟩

private def g4 :=
  (miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })).change
    (.addPlayer { id := p3, name := "Jace" })

private def auraDef : CardDef := { name := "P36i2 Aura", types := #[.enchantment] }

private def gBase :=
  addPermanent (addPermanent (addPermanent g4 bear p3 p3) auraDef p1 p1) auraDef p2 p2

private def p3Bear := (gBase.permanentsOf p3)[0]!

private def p1Aura := (gBase.permanentsOf p1)[0]!

-- 2b. Post-leave `.restorePending` wrapper does NOT falsely dismiss `p2`'s unrelated `.chooseReplacement`,
--     `p1`'s departure clears `.chooseX p0` when aborting `p0`'s proposal, and `.restorePending` reversal
--     drains pre-proposal tasks below `.proposalScope` in LIFO order:
private def leyA2 : CardDef := { name := "P36i2 LeyA", types := #[.enchantment] }

private def leyB2 : CardDef := { name := "P36i2 LeyB", types := #[.enchantment] }

-- Reversal pausing with `sbaPaused == true`:
-- (i) open `.chooseReplacement` left by `reverseToProposalCheckpoint?` (`flushQueuedLinkedExile`) AND
-- (ii) open `.chooseLegend` restored from checkpoint:
-- neither resumes pre-proposal tasks early while paused, and answering drains `#[3, 7, 2]` in LIFO order
-- and clears the empty continuation frame:
private def revSrcDef := creature "P36i2 RevSrc" ManaCost.empty #[.bear] 2 2

#guard
  -- 2a(i). Compound pre-proposal tasks (`+2` then `+3`, pushed LIFO below `.proposalScope`) run ONCE:
  let gComp0 :=
    (gBase.createEffect (.layered (.objects #[p3Bear.id]) (.control p0) (.whileSourceOnBattlefield p1Aura.id))
      (cause := some testCause)).changes #[
      .pushContinuationFrame {},
      .pushTask (.work (.gainLife p0 3 (some testCause))),
      .pushTask (.work (.gainLife p0 2 (some testCause))),
      .pushProposalScope p0 .activatedAbility ]
  let (gComp1, compAb) := gComp0.putStackAbility p3Bear p0 (abilityEffect := some (Effect.gainLife 1))
  let compProp : ProposedSpell := {
    caster := p0, cost := ManaCost.empty, spellId := compAb.id, original := compAb
    originalSnapshot := gComp1.snapshot compAb, kind := .activatedAbility, sourceId := some p3Bear.id
  }
  let gCompReady := gComp1.changes #[.proposedSpell (some compProp), .pending (.chooseX p0)]
  let compStartIdx := gCompReady.events.size
  let gCompRewound := gCompReady.concede p1
  let dropCkptCompoundOk :=
    gCompRewound.proposedSpell.isNone &&
    lifeGainsSince36i2 gCompRewound compStartIdx p0 == #[2, 3]
  -- 2a(ii). Immediate rewind path (`playerLeavesGame p1`, `deferRestore = false`) discards proposal-internal
  --         work (`+9`) above `.proposalScope` and preserves pre-proposal task (`+4`) below it without double-executing:
  let gImm0 :=
    (gBase.createEffect (.layered (.objects #[p3Bear.id]) (.control p0) (.whileSourceOnBattlefield p1Aura.id))
      (cause := some testCause)).changes #[
      .pushContinuationFrame {},
      .pushTask (.work (.gainLife p0 4 (some testCause))),
      .pushProposalScope p0 .activatedAbility ]
  let (gImm1, immAb) := gImm0.putStackAbility p3Bear p0 (abilityEffect := some (Effect.gainLife 1))
  let immProp : ProposedSpell := {
    caster := p0, cost := ManaCost.empty, spellId := immAb.id, original := immAb
    originalSnapshot := gImm1.snapshot immAb, kind := .activatedAbility, sourceId := some p3Bear.id
  }
  let gImmReady :=
    gImm1.changes #[
      .proposedSpell (some immProp),
      .pending (.chooseX p0),
      .pushTask (.work (.gainLife p0 9 (some testCause))) ]
  let immStartIdx := gImmReady.events.size
  let gImmLeft := (gImmReady.playerLeavesGame p1).runUntilIdleOrPrompt 0
  let immediatePopOuterOk :=
    gImmLeft.proposedSpell.isNone &&
    lifeGainsSince36i2 gImmLeft immStartIdx p0 == #[4]
  mustHold "2a.dropCkptCompound" dropCkptCompoundOk &&
  mustHold "2.replay" (replayOk #[gCompRewound]) &&
  mustHold "2a.immediatePopOuter" immediatePopOuterOk &&
  mustHold "2.replay" (replayOk #[gImmLeft])

#guard
  let p2Aura := (gBase.permanentsOf p2)[0]!
  -- 2a(iii). Pre-proposal tasks below `.proposalScope` preserve exact LIFO ordering across multi-departure
  --          proposal-scope reversal (`+1` -> `+3` -> `+7` -> `+11`):
  let gLifo0 :=
    (gBase.createEffect (.layered (.objects #[p3Bear.id]) (.control p0) (.whileSourceOnBattlefield p2Aura.id))
      (cause := some testCause)).changes #[
      .pushContinuationFrame {},
      .pushTask (.work (.gainLife p0 11 (some testCause))),
      .pushTask (.work (.gainLife p0 7 (some testCause))),
      .pushTask (.work (.gainLife p0 3 (some testCause))),
      .pushTask (.work (.gainLife p0 1 (some testCause))),
      .pushProposalScope p0 .activatedAbility ]
  let (gLifo1, lifoAb) := gLifo0.putStackAbility p3Bear p0 (abilityEffect := some (Effect.gainLife 1))
  let lifoProp : ProposedSpell := {
    caster := p0, cost := ManaCost.empty, spellId := lifoAb.id, original := lifoAb
    originalSnapshot := gLifo1.snapshot lifoAb, kind := .activatedAbility
    sourceId := some p3Bear.id, resolutionCast := true
  }
  let gLifo2 :=
    gLifo1.changes #[
      .proposedSpell (some lifoProp),
      .pending (.chooseX p0) ]
  let (gLifoAfterP1, savedAfterP1?, _) :=
    gLifo2.playerLeavesGameCore p1 (deferRestore := true) (departedIn := #[])
  let gLifoBeforeP2 :=
    gLifoAfterP1.change (.pending (savedAfterP1?.getD .none))
  let (gLifoAfterP2, _, rwAfterP2) :=
    gLifoBeforeP2.playerLeavesGameCore p2 (deferRestore := true) (departedIn := #[p1])
  let lifoStartIdx := gLifoAfterP2.events.size
  let gLifoDrained :=
    (gLifoAfterP2.restoreSavedPostLeave none (departed := #[p1, p2]) (rewindProposal := rwAfterP2)).runUntilIdleOrPrompt 0
  let lifoMovedOrderOk :=
    gLifoDrained.proposedSpell.isNone &&
    gLifoDrained.proposalCheckpoints.isEmpty &&
    lifeGainsSince36i2 gLifoAfterP2 0 p0 == #[] &&
    lifeGainsSince36i2 gLifoDrained lifoStartIdx p0 == #[1, 3, 7, 11]
  -- 2a(iv). Pre-proposal tasks stacked below `.proposalScope` drain in LIFO order (`+2` before `+5` -> `#[2, 5]`):
  let gUnmoved0 :=
    (gBase.createEffect (.layered (.objects #[p3Bear.id]) (.control p0) (.whileSourceOnBattlefield p2Aura.id))
      (cause := some testCause)).changes #[
      .pushContinuationFrame {},
      .pushTask (.work (.gainLife p0 5 (some testCause))),
      .pushTask (.work (.gainLife p0 2 (some testCause))),
      .pushProposalScope p0 .activatedAbility ]
  let (gUnmoved1, unmovedAb) := gUnmoved0.putStackAbility p3Bear p0 (abilityEffect := some (Effect.gainLife 1))
  let unmovedProp : ProposedSpell := {
    caster := p0, cost := ManaCost.empty, spellId := unmovedAb.id, original := unmovedAb
    originalSnapshot := gUnmoved1.snapshot unmovedAb, kind := .activatedAbility, sourceId := some p3Bear.id
  }
  let gUnmoved2 :=
    gUnmoved1.changes #[
      .proposedSpell (some unmovedProp),
      .pending (.chooseX p0) ]
  let unmovedStartIdx := gUnmoved2.events.size
  let gUnmovedDone := gUnmoved2.concede p2
  let lifoUnmovedOrderOk :=
    gUnmovedDone.proposedSpell.isNone &&
    lifeGainsSince36i2 gUnmovedDone unmovedStartIdx p0 == #[2, 5]
  mustHold "2a.lifoMovedOrder" lifoMovedOrderOk &&
  mustHold "2.replay" (replayOk #[gLifoDrained]) &&
  mustHold "2a.lifoUnmovedOrder" lifoUnmovedOrderOk &&
  mustHold "2.replay" (replayOk #[gUnmovedDone])

#guard
  let gBound0 :=
    addPermanent (addPermanent (addPermanent gBase bear p2 p2) leyA2 p0 p0) leyB2 p0 p0
  let p2OwnBear := (gBound0.permanentsOf p2).find? (·.name == bear.name) |>.get!
  let bLeyA := (gBound0.permanentsOf p0).find? (·.name == leyA2.name) |>.get!.id
  let bLeyB := (gBound0.permanentsOf p0).find? (·.name == leyB2.name) |>.get!.id
  let bRidA : ReplacementId := { kind := .exileOppDeath, object := some bLeyA }
  let bRidB : ReplacementId := { kind := .exileOppDeath, object := some bLeyB }
  let gBound1 :=
    (((gBound0.createEffect (.layered (.objects #[p3Bear.id]) (.control p0) (.whileSourceOnBattlefield p1Aura.id))
      (cause := some testCause)).createEffect
      (.replacement {
        id := bRidA, source := some bLeyA, controller := some p0, affectedPlayer := p2,
        kind := .exileInsteadOfGraveyard (some p2OwnBear.id) false }) (cause := some testCause)).createEffect
      (.replacement {
        id := bRidB, source := some bLeyB, controller := some p0, affectedPlayer := p2,
        kind := .exileInsteadOfGraveyard (some p2OwnBear.id) false }) (cause := some testCause)).change
      (.pushProposalScope p0 .activatedAbility)
  let (gBound2, boundAb) := gBound1.putStackAbility p3Bear p0 (abilityEffect := some (Effect.gainLife 1))
  let boundProp : ProposedSpell := {
    caster := p0, cost := ManaCost.empty, spellId := boundAb.id, original := boundAb
    originalSnapshot := gBound2.snapshot boundAb, kind := .activatedAbility, sourceId := some p3Bear.id
  }
  let gBoundPaused :=
    (gBound2.destroyPermanent (gBound2.object! p2OwnBear.id) (cause := some testCause)).changes #[
      .proposedSpell (some boundProp) ]
  let gBoundWithWrapper :=
    gBoundPaused.chainWork (.restorePending (.chooseX p0) none #[p3])
  let gBoundAfterP1 := mustApply gBoundWithWrapper p1 .concede
  let gBoundAfterP2Choice := mustApply gBoundAfterP1 p2 (.chooseReplacement bRidA)
  let boundaryAndClearOk :=
    (gBoundAfterP1.player p1).leftTheGame &&
    gBoundAfterP1.pending == .chooseReplacement p2 #[bRidA, bRidB] &&
    gBoundAfterP2Choice.proposedSpell.isNone &&
    gBoundAfterP2Choice.pending != .chooseX p0
  -- Reversal on unpayable `.restorePending (.chooseX p0)`: `+3` runs BEFORE `+7` (`#[3, 7]`):
  let gRevPopBase := addPermanent g4 bear p0 p0
  let revSrcBear := (gRevPopBase.permanentsOf p0)[0]!
  let gRevPop0 :=
    gRevPopBase.changes #[
      .pushContinuationFrame {},
      .pushTask (.work (.gainLife p0 7 (some testCause))),
      .pushTask (.work (.gainLife p0 3 (some testCause))),
      .pushProposalScope p0 .activatedAbility ]
  let (gRevPop1', tAb) :=
    (gRevPop0.change (.beginProposalAction .costAction)).putStackAbility revSrcBear p0
      (abilityEffect := some (Effect.gainLife 1))
  let tProp : ProposedSpell := {
    caster := p0, cost := ManaCost.empty, spellId := tAb.id, original := tAb
    originalSnapshot := gRevPop1'.snapshot tAb, kind := .activatedAbility
    sourceId := some revSrcBear.id, tapSource := true
  }
  let gRevPop1 := (gRevPop1'.change (.proposedSpell (some tProp))).change .endProposalAction
  let gRevPop2 := gRevPop1.becomeTapped (gRevPop1.object! revSrcBear.id) (cause := some testCause)
  let revPopStartIdx := gRevPop0.events.size
  let gRevPopDone :=
    ((gRevPop2.stepWorkStep (.restorePending (.chooseX p0) none #[p1])).runUntilIdleOrPrompt 0).popEmptyContinuationFrames
  let reverseOrResumePoppedOk :=
    gRevPopDone.proposedSpell.isNone &&
    gRevPopDone.proposalCheckpoints.isEmpty &&
    lifeGainsSince36i2 gRevPopDone revPopStartIdx p0 == #[3, 7]
  mustHold "2b.boundaryAndClear" boundaryAndClearOk &&
  mustHold "2.replay" (replayOk #[gBoundAfterP1]) &&
  mustHold "2.replay" (replayOk #[gBoundAfterP2Choice]) &&
  mustHold "2b.reverseOrResumePopped" reverseOrResumePoppedOk &&
  mustHold "2.replay" (replayOk #[gRevPopDone])

#guard
  let gRr0 :=
    addPermanent
      (addPermanent (addPermanent (addPermanent (addPermanent g4 bear p1 p1) bear p0 p0) revSrcDef p0 p0) leyA2 p0 p0)
      leyB2 p0 p0
  let rrJail := (gRr0.permanentsOf p1)[0]!
  let rrVictim := (gRr0.permanentsOf p0).find? (·.name == bear.name) |>.get!
  let rrSrc := (gRr0.permanentsOf p0).find? (·.name == revSrcDef.name) |>.get!
  let rrLeyA := (gRr0.permanentsOf p0).find? (·.name == leyA2.name) |>.get!.id
  let rrLeyB := (gRr0.permanentsOf p0).find? (·.name == leyB2.name) |>.get!.id
  let gRrEx := gRr0.exileUntilSourceLeaves (some rrJail.id) rrVictim (cause := some testCause)
  let rrRidA : ReplacementId := { kind := .entersWithExtraCounters, object := some rrLeyA, counterKind := some .plusOnePlusOne }
  let rrRidB : ReplacementId := { kind := .entersWithExtraCounters, object := some rrLeyB, counterKind := some .plusOnePlusOne }
  let gRrCkpt :=
    ((gRrEx.createEffect
      (.replacement {
        id := rrRidA, source := some rrLeyA, controller := some p0, affectedPlayer := p0,
        kind := .entersWithExtraCounters none .plusOnePlusOne 1 }) (cause := some testCause)).createEffect
      (.replacement {
        id := rrRidB, source := some rrLeyB, controller := some p0, affectedPlayer := p0,
        kind := .entersWithExtraCounters none .plusOnePlusOne 2 }) (cause := some testCause)).changes #[
      .pushContinuationFrame {},
      .pushTask (.work (.gainLife p0 2 (some testCause))),
      .pushTask (.work (.gainLife p0 7 (some testCause))),
      .pushTask (.work (.gainLife p0 3 (some testCause))),
      .pushProposalScope p0 .activatedAbility ]
  let rrCkptIdx := gRrCkpt.events.size
  let (gRrProp', rrAb) :=
    (gRrCkpt.change (.beginProposalAction .costAction)).putStackAbility rrSrc p0
      (abilityEffect := some (Effect.gainLife 1))
  let rrProp : ProposedSpell := {
    caster := p0, cost := ManaCost.empty, spellId := rrAb.id, original := rrAb
    originalSnapshot := gRrProp'.snapshot rrAb, kind := .activatedAbility
    sourceId := some rrSrc.id, tapSource := true
  }
  let gRrProp :=
    (gRrProp'.changes #[.proposedSpell (some rrProp), .pending (.chooseX p0)]).change .endProposalAction
  let gRrAfterLeave := mustApply gRrProp p1 .concede
  let gRrTapped := gRrAfterLeave.becomeTapped (gRrAfterLeave.object! rrSrc.id) (cause := some testCause)
  let gRrMid :=
    gRrTapped.stepWorkStep (.restorePending (.chooseX p0) none #[p1])
  let gRrDone := mustApply gRrMid p0 (.chooseReplacement rrRidA)
  let reverseOrResumePoppedReplOk :=
    gRrMid.sbaPaused &&
    gRrMid.pending == .chooseReplacement p0 #[rrRidA, rrRidB] &&
    (lifeGainsSince36i2 gRrMid rrCkptIdx p0).isEmpty &&
    gRrDone.proposedSpell.isNone &&
    gRrDone.proposalCheckpoints.isEmpty &&
    gRrDone.continuations.isEmpty &&
    lifeGainsSince36i2 gRrDone rrCkptIdx p0 == #[3, 7, 2]
  mustHold "2b.reverseOrResumePoppedRepl" reverseOrResumePoppedReplOk &&
  mustHold "2.replay" (replayOk #[gRrMid]) &&
  mustHold "2.replay" (replayOk #[gRrDone])

#guard
  let legDef : CardDef := { (creature "P36i2 Legend" ManaCost.empty #[.bear] 3 3) with supertypes := #[.legendary] }
  let gLegBase := addPermanent (addPermanent (addPermanent g4 legDef p0 p0) legDef p0 p0) revSrcDef p0 p0
  let legs := (gLegBase.permanentsOf p0).filter (fun o => o.name == legDef.name)
  let leg1 := legs[0]!
  let leg2 := legs[1]!
  let legSrc := (gLegBase.permanentsOf p0).find? (fun o => o.name == revSrcDef.name) |>.get!
  let gLegCkpt :=
    gLegBase.changes #[
      .pushContinuationFrame {},
      .pushTask (.work (.gainLife p0 2 (some testCause))),
      .pushTask (.work (.gainLife p0 7 (some testCause))),
      .pushTask (.work (.gainLife p0 3 (some testCause))),
      .pending (.chooseLegend p0 legDef.name #[leg1.id, leg2.id]),
      .pushProposalScope p0 .activatedAbility ]
  let legCkptIdx := gLegCkpt.events.size
  let (gLegProp', legAb) :=
    (gLegCkpt.change (.beginProposalAction .costAction)).putStackAbility legSrc p0
      (abilityEffect := some (Effect.gainLife 1))
  let legProp : ProposedSpell := {
    caster := p0, cost := ManaCost.empty, spellId := legAb.id, original := legAb
    originalSnapshot := gLegProp'.snapshot legAb, kind := .activatedAbility
    sourceId := some legSrc.id, tapSource := true
  }
  let gLegProp := (gLegProp'.change (.proposedSpell (some legProp))).change .endProposalAction
  let gLegTapped := gLegProp.becomeTapped (gLegProp.object! legSrc.id) (cause := some testCause)
  let gLegMid :=
    gLegTapped.stepWorkStep (.restorePending (.chooseX p0) none #[p1])
  let gLegDone := mustApply gLegMid p0 (.keepLegend leg1.id)
  let reverseOrResumePoppedLegendOk :=
    gLegMid.sbaPaused &&
    gLegMid.pending == .chooseLegend p0 legDef.name #[leg1.id, leg2.id] &&
    (lifeGainsSince36i2 gLegMid legCkptIdx p0).isEmpty &&
    gLegDone.proposedSpell.isNone &&
    gLegDone.proposalCheckpoints.isEmpty &&
    gLegDone.continuations.isEmpty &&
    lifeGainsSince36i2 gLegDone legCkptIdx p0 == #[3, 7, 2]
  mustHold "2b.reverseOrResumePoppedLegend" reverseOrResumePoppedLegendOk &&
  mustHold "2.replay" (replayOk #[gLegMid]) &&
  mustHold "2.replay" (replayOk #[gLegDone])

#guard
  -- 2c(i). `Core.reverseToProposalCheckpointCore?` `preDepBatches`: mana-ability sacrifice batch paused on
  --        `.chooseReplacement` before unrelated `p3` departs STILL reverses its sacrifice & wipes `.manaAdded`:
  let petal2Def : CardDef := { name := "P36i2 Petal", types := #[.artifact], activatedAbilities := #[ActivatedAbility.manaTapSacrificeAnyColor] }
  let rgSpellDef : CardDef := {
    name := "P36i2 RG Instant", manaCost := ⟨#[.colored .red, .colored .green]⟩, types := #[.instant]
    spellAbility := some { effect := Effect.gainLife 1 }
  }
  let gPreDep0 :=
    insertObject
      (addPermanent (addPermanent (addPermanent g4 petal2Def p0 p0) leyA2 p0 p0) leyB2 p0 p0)
      rgSpellDef p1 .exile
  let pet2Id := (gPreDep0.permanentsOf p0).find? (·.name == petal2Def.name) |>.get!.id
  let pdLeyA := (gPreDep0.permanentsOf p0).find? (·.name == leyA2.name) |>.get!.id
  let pdLeyB := (gPreDep0.permanentsOf p0).find? (·.name == leyB2.name) |>.get!.id
  let p1ExRgId := (gPreDep0.objects.filter (fun o => o.zone == .exile && o.owner == p1))[0]!.id
  let pdRidA : ReplacementId := { kind := .exileOppDeath, object := some pdLeyA }
  let pdRidB : ReplacementId := { kind := .exileOppDeath, object := some pdLeyB }
  let gPreDep1 :=
    (((gPreDep0.createEffect (.permission p0 (.playFromExile p1ExRgId { player := p0 }) .untilEndOfTurn)
      (cause := some testCause)).createEffect
      (.replacement {
        id := pdRidA, source := some pdLeyA, controller := some p0, affectedPlayer := p0,
        kind := .exileInsteadOfGraveyard (some pet2Id) false }) (cause := some testCause)).createEffect
      (.replacement {
        id := pdRidB, source := some pdLeyB, controller := some p0, affectedPlayer := p0,
        kind := .exileInsteadOfGraveyard (some pet2Id) false }) (cause := some testCause))
  let gPreDepCast := mustApply gPreDep1 p0 (.cast p1ExRgId)
  let gPreDepManaPaused := mustApply gPreDepCast p0 (.tapForMana pet2Id (.colored .red))
  let gPreDepAfterP3 := mustApply gPreDepManaPaused p3 .concede
  let gPreDepManaFinished := mustApply gPreDepAfterP3 p0 (.chooseReplacement pdRidA)
  let gPreDepAborted := mustApply gPreDepManaFinished p1 .concede
  let preDepManaReversedOk :=
    (gPreDepManaFinished.player p0).manaPool.red == 1 &&
    (gPreDepAborted.player p3).leftTheGame &&
    (gPreDepAborted.player p1).leftTheGame &&
    gPreDepAborted.proposedSpell.isNone &&
    gPreDepAborted.proposalCheckpoints.isEmpty &&
    (gPreDepAborted.player p0).manaPool.total == 0 &&
    (gPreDepAborted.permanentsOf p0).any (fun o => o.id == pet2Id && !o.status.tapped)
  mustHold "2c.preDepManaReversed" preDepManaReversedOk &&
  mustHold "2.replay" (replayOk #[gPreDepManaPaused]) &&
  mustHold "2.replay" (replayOk #[gPreDepAfterP3]) &&
  mustHold "2.replay" (replayOk #[gPreDepManaFinished]) &&
  mustHold "2.replay" (replayOk #[gPreDepAborted])

#guard
  -- 2c(ii). `Movement.reverseToProposalCheckpoint?` post-replay `flushQueuedLinkedExile`:
  --         when `p1` departs (pausing `p1Jail`'s `linkedExile` return on `lkRidA`/`lkRidB`) and `p2`
  --         then departs (aborting `lkProp` with deferred rewind), finishing the pre-rewind choice runs
  --         `reverseToProposalCheckpoint?`, which replays `p1`'s and `p2`'s departure batches separately
  --         via `withBatchCore` and flushes `queuedLinkedExile` once at the end in its own batch:
  let gLink0 :=
    addPermanent
      (addPermanent (addPermanent (addPermanent (addPermanent g4 bear p1 p1) bear p0 p0) bear p2 p2) leyA2 p0 p0)
      leyB2 p0 p0
  let p1Jail := (gLink0.permanentsOf p1)[0]!
  let p0LinkVictim := (gLink0.permanentsOf p0).find? (·.name == bear.name) |>.get!
  let p2SrcBear := (gLink0.permanentsOf p2)[0]!
  let lkLeyA := (gLink0.permanentsOf p0).find? (·.name == leyA2.name) |>.get!.id
  let lkLeyB := (gLink0.permanentsOf p0).find? (·.name == leyB2.name) |>.get!.id
  let gLinkEx := gLink0.exileUntilSourceLeaves (some p1Jail.id) p0LinkVictim (cause := some testCause)
  let lkRidA : ReplacementId := { kind := .entersWithExtraCounters, object := some lkLeyA, counterKind := some .plusOnePlusOne }
  let lkRidB : ReplacementId := { kind := .entersWithExtraCounters, object := some lkLeyB, counterKind := some .plusOnePlusOne }
  let gLink1 :=
    (((gLinkEx.createEffect (.control p2SrcBear.id p0) (cause := some testCause)).createEffect
      (.replacement {
        id := lkRidA, source := some lkLeyA, controller := some p0, affectedPlayer := p0,
        kind := .entersWithExtraCounters none .plusOnePlusOne 1 }) (cause := some testCause)).createEffect
      (.replacement {
        id := lkRidB, source := some lkLeyB, controller := some p0, affectedPlayer := p0,
        kind := .entersWithExtraCounters none .plusOnePlusOne 2 }) (cause := some testCause)).change
      (.pushProposalScope p0 .activatedAbility)
  let lkCkptIdx := gLink1.events.size
  let (gLink2', lkAb) :=
    (gLink1.change (.beginProposalAction .costAction)).putStackAbility p2SrcBear p0
      (abilityEffect := some (Effect.gainLife 1))
  let lkProp : ProposedSpell := {
    caster := p0, cost := ManaCost.empty, spellId := lkAb.id, original := lkAb
    originalSnapshot := gLink2'.snapshot lkAb, kind := .activatedAbility, sourceId := some p2SrcBear.id
  }
  let gLink2 :=
    (gLink2'.changes #[.proposedSpell (some lkProp), .pending (.chooseX p0)]).change .endProposalAction
  let gLinkAfterP1 := mustApply gLink2 p1 .concede
  let gLinkAfterP2 := mustApply gLinkAfterP1 p2 .concede
  let gLinkAllDone := mustApply gLinkAfterP2 p0 (.chooseReplacement lkRidA)
  let postSlice := gLinkAllDone.events.extract lkCkptIdx gLinkAllDone.events.size
  let p1Batch? :=
    (postSlice.find? (fun e =>
      match e.change with | .rules (.player (.leftGame q)) => q == p1 | _ => false)).bind (·.batch)
  let p2Batch? :=
    (postSlice.find? (fun e =>
      match e.change with | .rules (.player (.leftGame q)) => q == p2 | _ => false)).bind (·.batch)
  let returnBatch? :=
    (postSlice.find? (fun e =>
      match e.change with
      | .rules (.zone (.moved _ _ .exile .battlefield ..)) => true
      | _ => false)).bind (·.batch)
  let postReplayLinkedExileOk :=
    p1Batch?.isSome && p2Batch?.isSome && returnBatch?.isSome &&
    p1Batch? != p2Batch? && returnBatch? != p1Batch? && returnBatch? != p2Batch? &&
    gLinkAllDone.currentBatch.isNone &&
    gLinkAllDone.proposedSpell.isNone &&
    (gLinkAllDone.permanentsOf p0).any (fun o => o.name == bear.name && o.status.plusOnePlusOne == 3)
  mustHold "2c.postReplayLinkedExile" postReplayLinkedExileOk &&
  mustHold "2.replay" (replayOk #[gLinkAfterP1]) &&
  mustHold "2.replay" (replayOk #[gLinkAfterP2]) &&
  mustHold "2.replay" (replayOk #[gLinkAllDone])

end Part7G2

end Phase36Item2EventAlignment

/-! ### Phase 36 Item 3: Post-departure proposal-prompt & `CastSpell.announceX` source payability and `.leftTheGame`-gated cascaded / prior-departed CR 800.4a / 800.4c control-loss handling -/
section Phase36Item3EventAlignment

namespace Part7G3

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def p3 : PlayerId := ⟨3⟩

private def g4 :=
  (miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })).change
    (.addPlayer { id := p3, name := "Jace" })

#guard
  -- 3a(i). Post-departure `.restorePending` reverses `.chooseX` when stolen duplicate legendary
  --        planeswalker `L2` returns to `p0` and `p0` keeps `L2` so `L1` dies in post-concede SBAs:
  let legPwDef : CardDef := {
    name := "P36i3 Jace", supertypes := #[.legendary], types := #[.planeswalker], loyalty := some 3
  }
  let gPw0 := addPermanent (addPermanent g4 legPwDef p0 p0) legPwDef p0 p0
  let pwIds := (gPw0.permanentsOf p0).filter (·.name == legPwDef.name) |>.map (·.id)
  let l1Id := pwIds[0]!
  let l2Id := pwIds[1]!
  let gPw1 :=
    (((gPw0.recordPutCounters l1Id .loyalty 3 (some p0) (cause := some testCause)).recordPutCounters
      l2Id .loyalty 3 (some p0) (cause := some testCause)).changeControl
      (gPw0.object! l2Id) p1 (untilEot := true) (cause := some testCause)).change
      (.pushProposalScope p0 .activatedAbility)
  let minusXAb : ActivatedAbility := { cost := CostSpec.ofItems #[.loyalty .minusX], effect := Effect.gainLife 1 }
  let (gPw2, l1AbObj) := gPw1.putStackAbility (gPw1.object! l1Id) p0 (abilityEffect := some (Effect.gainLife 1))
  let l1Prop : ProposedSpell := {
    caster := p0, cost := ManaCost.empty, spellId := l1AbObj.id, original := l1AbObj
    originalSnapshot := gPw2.snapshot l1AbObj, kind := .activatedAbility
    sourceId := some l1Id, activation := some minusXAb, loyaltyX := true
  }
  let gPwAtX := gPw2.changes #[.proposedSpell (some l1Prop), .pending (.chooseX p0)]
  let gPwConcedePaused := mustApply gPwAtX p1 .concede
  let gPwKeepL2 := mustApply gPwConcedePaused p0 (.keepLegend l2Id)
  -- Also test `.activateManaAbilities`, `.chooseKicker`, and `.proposalScope` tail discard when `l1Id` is stolen:
  let gPwStolen := (gPw2.createEffect (.control l1Id p2) (cause := some testCause)).change (.proposedSpell (some l1Prop))
  let gRestMana := gPwStolen.stepWorkStep (.restorePending (.activateManaAbilities p0) none #[p1])
  let gPwStolen2 := (gPw2.createEffect (.control l1Id p2) (cause := some testCause)).change (.proposedSpell (some l1Prop))
  let gRestKicker := gPwStolen2.stepWorkStep (.restorePending (.chooseKicker p0) none #[p1])
  let gPwStolen3 := (gPw2.createEffect (.control l1Id p2) (cause := some testCause)).change (.proposedSpell (some l1Prop))
  let gSeqHalted :=
    ((gPwStolen3.pushTask (.work (.restorePending (.activateManaAbilities p0) none #[p1]))).pushTask
      (.work (.restorePending (.chooseX p0) none #[p1]))).runUntilIdleOrPrompt 0
  -- 3a(ii). `CastSpell.announceX` reverses before recording `GameEvent.announced` when `!sourceStillPayable`,
  --         while still throwing when `src` is payable at `x = 0` and `x > loyaltyCounters`:
  let gAnnStolen :=
    (gPw2.createEffect (.control l1Id p2) (cause := some testCause)).changes #[
      .proposedSpell (some l1Prop), .pending (.chooseX p0) ]
  let annPreIdx := gAnnStolen.events.size
  let annRevOk :=
    match gAnnStolen.announceX p0 1 with
    | .ok gRev =>
      gRev.proposedSpell.isNone &&
      !(gRev.events.extract annPreIdx gRev.events.size).any (fun e =>
        match e.change with | .rules (.cast (.announced ..)) => true | _ => false)
    | .error _ => false
  let annTooHighThrows := (gPwAtX.announceX p0 4).toOption.isNone
  let annLegalOk := (gPwAtX.announceX p0 2).toOption.isSome
  let postDepPromptsAndAnnounceXOk :=
    gPwConcedePaused.legendChoicePending? &&
    gPwKeepL2.proposedSpell.isNone &&
    gPwKeepL2.proposalCheckpoints.isEmpty &&
    gPwKeepL2.stack.isEmpty &&
    gPwKeepL2.pending != .chooseX p0 &&
    gRestMana.proposedSpell.isNone &&
    gRestKicker.proposedSpell.isNone &&
    gSeqHalted.proposedSpell.isNone && gSeqHalted.pending == .none &&
    annRevOk && annTooHighThrows && annLegalOk
  mustHold "3a.postDepPromptsAndAnnounceX" postDepPromptsAndAnnounceXOk &&
  mustHold "3.replay" (replayOk #[gPwConcedePaused]) &&
  mustHold "3.replay" (replayOk #[gPwKeepL2]) &&
  mustHold "3.replay" (replayOk #[gRestMana]) &&
  mustHold "3.replay" (replayOk #[gRestKicker]) &&
  mustHold "3.replay" (replayOk #[gSeqHalted])

#guard
  -- 3b(i). Multi-hop CR 800.4c cascade in `isProposalAbortedByLeave` & `concede`:
  --        `p1` owns `W1`; `p3`-owned `W2` (`defaultController = p1`) is controlled by `p2` via `W1`;
  --        `p3`-owned `srcBear` (`defaultController = p1`) is controlled by `p0` via `W2`:
  let wardDef : CardDef := { name := "P36i3 Ward", types := #[.enchantment] }
  let gCasc0 :=
    addPermanent (addPermanent (addPermanent g4 wardDef p1 p1) wardDef p3 p1) bear p3 p1
  let w1 := (gCasc0.battlefield.filter (fun o => o.name == wardDef.name && o.owner == p1))[0]!
  let w2 := (gCasc0.battlefield.filter (fun o => o.name == wardDef.name && o.owner == p3))[0]!
  let cascSrc := (gCasc0.battlefield.filter (·.name == bear.name))[0]!
  let gCasc1 :=
    (((gCasc0.createEffect (.layered (.objects #[w2.id]) (.control p2) (.whileSourceOnBattlefield w1.id))
      (cause := some testCause)).createEffect
      (.layered (.objects #[cascSrc.id]) (.control p0) (.whileSourceOnBattlefield w2.id))
      (cause := some testCause)).change (.pushProposalScope p0 .activatedAbility))
  let (gCasc2, cascAb) := gCasc1.putStackAbility cascSrc p0 (abilityEffect := some (Effect.gainLife 1))
  let cascProp : ProposedSpell := {
    caster := p0, cost := ManaCost.empty, spellId := cascAb.id, original := cascAb
    originalSnapshot := gCasc2.snapshot cascAb, kind := .activatedAbility, sourceId := some cascSrc.id
  }
  let gCascReady := gCasc2.changes #[.proposedSpell (some cascProp), .pending (.chooseX p0)]
  let gCascConceded := gCascReady.concede p1
  let multiHopCascadeOk :=
    gCascReady.isProposalAbortedByLeave p1 &&
    gCascConceded.proposedSpell.isNone &&
    gCascConceded.proposalCheckpoints.isEmpty &&
    (gCascConceded.followMovedToZone? w2.id (· == .exile)).isSome &&
    (gCascConceded.followMovedToZone? cascSrc.id (· == .exile)).isSome
  -- 3b(ii). Prior-departed `defaultController` (`p1` already left on an earlier turn; `p3`-owned `relic`
  --         put onto battlefield by `p1` and stolen by `p2`): exiles `relic` when `p2` leaves, when `p2`'s
  --         battlefield source leaves via `Movement.move`, and when `p2`'s hand source leaves via
  --         `Movement.move` or `objectLeavesTheGame` (`old.zone != .battlefield`):
  let relicDef : CardDef := { name := "P36i3 Relic", types := #[.artifact] }
  let gPrior0 :=
    insertObject (addPermanent (addPermanent g4 relicDef p3 p1) wardDef p2 p2) wardDef p2 (.hand p2)
  let relicObj := (gPrior0.battlefield.filter (·.name == relicDef.name))[0]!
  let p2BfSrc := (gPrior0.battlefield.filter (·.name == wardDef.name))[0]!
  let p2HandSrcId := (gPrior0.player p2).hand.back!
  -- Subcase A: `p2` concedes after `p1` already conceded:
  let gPriorIndef := (gPrior0.createEffect (.control relicObj.id p2) (cause := some testCause)).concede p1
  let gPriorAfterP2 := gPriorIndef.concede p2
  -- Subcase B: `p2BfSrc` destroyed via `Movement.move` after `p1` already conceded:
  let gPriorBfSrc :=
    (gPrior0.createEffect (.layered (.objects #[relicObj.id]) (.control p2) (.whileSourceOnBattlefield p2BfSrc.id))
      (cause := some testCause)).concede p1
  let (gPriorBfMoved, _) := gPriorBfSrc.move p2BfSrc.id (.graveyard p2) none (cause := some testCause)
  -- Subcase C: `p2HandSrcId` moved from `.hand p2` to `.graveyard p2` (`old.zone != .battlefield`) AND
  --            via `p2` leaving (`objectLeavesTheGame` with `o.zone != .battlefield`):
  let gPriorHandSrc :=
    (gPrior0.createEffect (.layered (.objects #[relicObj.id]) (.control p2) (.whileInZone p2HandSrcId (.hand p2)))
      (cause := some testCause)).concede p1
  let (gPriorHandMoved, _) := gPriorHandSrc.move p2HandSrcId (.graveyard p2) none (cause := some testCause)
  let gPriorHandLeaveObj := gPriorHandSrc.objectLeavesTheGame (gPriorHandSrc.object! p2HandSrcId) p2
  let priorDepartedExileOk :=
    (gPriorIndef.permanentsOf p2).any (·.id == relicObj.id) &&
    (gPriorAfterP2.followMovedToZone? relicObj.id (· == .exile)).isSome &&
    (gPriorBfMoved.followMovedToZone? relicObj.id (· == .exile)).isSome &&
    (gPriorHandMoved.followMovedToZone? relicObj.id (· == .exile)).isSome &&
    (gPriorHandLeaveObj.followMovedToZone? relicObj.id (· == .exile)).isSome
  mustHold "3b.multiHopCascade" multiHopCascadeOk &&
  mustHold "3.replay" (replayOk #[gCascConceded]) &&
  mustHold "3b.priorDepartedExile" priorDepartedExileOk &&
  mustHold "3.replay" (replayOk #[gPriorIndef]) &&
  mustHold "3.replay" (replayOk #[gPriorAfterP2]) &&
  mustHold "3.replay" (replayOk #[gPriorBfMoved]) &&
  mustHold "3.replay" (replayOk #[gPriorHandMoved]) &&
  mustHold "3.replay" (replayOk #[gPriorHandLeaveObj])

#guard
  -- 3b(iii). Pending simultaneous loser (`lost && !leftTheGame`) isolation:
  --          `p1` and `p2` both lost simultaneously in Pass 1 (`!leftTheGame`); `p2`'s permanent stolen
  --          by `p1` returns to `p2` (NOT exiled!) when `p1` leaves first, and `isProposalAbortedByLeave p1`
  --          does NOT delete `p2`'s permanents while `!leftTheGame`:
  let gSimul0 := addPermanent (addPermanent g4 bear p2 p2) bear p2 p2
  let p2Bears := gSimul0.permanentsOf p2
  let p2StolenByP1 := p2Bears[0]!
  let p2StolenByP0 := p2Bears[1]!
  let gSimul1 :=
    ((((gSimul0.createEffect (.control p2StolenByP1.id p1) (cause := some testCause)).createEffect
      (.control p2StolenByP0.id p0) (cause := some testCause)).record
      (GameEvent.playerLost gSimul0.turnNumber p1 .lifeZeroOrLess (cause := some (.stateBased .lifeZeroOrLess)))).record
      (GameEvent.playerLost gSimul0.turnNumber p2 .lifeZeroOrLess (cause := some (.stateBased .lifeZeroOrLess)))).change
      (.pushProposalScope p0 .activatedAbility)
  let (gSimul2, simAb) := gSimul1.putStackAbility p2StolenByP0 p0 (abilityEffect := some (Effect.gainLife 1))
  let simProp : ProposedSpell := {
    caster := p0, cost := ManaCost.empty, spellId := simAb.id, original := simAb
    originalSnapshot := gSimul2.snapshot simAb, kind := .activatedAbility, sourceId := some p2StolenByP0.id
  }
  let gSimulProp := gSimul2.changes #[.proposedSpell (some simProp), .pending (.chooseX p0)]
  let (gSimulAfterP1Only, _, _) := gSimulProp.playerLeavesGameCore p1 (deferRestore := true)
  let simultaneousLoserIsolatedOk :=
    (gSimulProp.player p2).lost && !(gSimulProp.player p2).leftTheGame &&
    !gSimulProp.isProposalAbortedByLeave p1 &&
    (gSimulAfterP1Only.player p1).leftTheGame &&
    !(gSimulAfterP1Only.player p2).leftTheGame &&
    (gSimulAfterP1Only.findObject? p2StolenByP1.id).any (fun o =>
      o.isOnBattlefield && gSimulAfterP1Only.controllerOf o == some p2)
  mustHold "3b.simultaneousLoserIsolated" simultaneousLoserIsolatedOk &&
  mustHold "3.replay" (replayOk #[gSimulAfterP1Only])

end Part7G3

end Phase36Item3EventAlignment

/-! ### Phase 36 Item 4: `Choices.sourceStillPayable` (`sneakAttacker`, CR 702.37e morph copiable values, ability-zone guards) and `CostPick` self-use exclusion, `{T}`-before-self-sacrifice payment, multi-pick disjointness, and `canPayLife` -/
section Phase36Item4EventAlignment

namespace Part7G4

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def g3 := miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })

private def tapUntappedCrPick : CostPick := .custom CostSpec.tapUntappedCreature.items[0]!

private def sacArtOrCrPick : CostPick := .custom CostSpec.sacrificeArtifactOrCreature.items[0]!

#guard
  -- 4a(i). `sneakAttacker` in `sourceStillPayable`, `finishProposedSpell`, `proposalCostPromptStillPayable`,
  --        `.resumeChooseModeAfterLeave`, and `isProposalAbortedByLeave`:
  let sneakSpellDef : CardDef := {
    bear with
    name := "P36i4 Sneak Ninja"
    keywords := #[.sneak (CostSpec.ofGeneric 1)]
  }
  let auraDef4 : CardDef := { name := "P36i4 Aura", types := #[.enchantment] }
  let gSnkSetup :=
    insertObject
      (addPermanent (addPermanent g3 { bear with keywords := #[Keyword.haste] } p0 p0) auraDef4 p1 p1)
      sneakSpellDef p0 (.hand p0)
  let atkInitId := (gSnkSetup.permanentsOf p0).find? (·.name == bear.name) |>.get!.id
  let p1SnkAuraId := (gSnkSetup.permanentsOf p1)[0]!.id
  let snkHandId := (gSnkSetup.player p0).hand.back!
  let gSnkCombat :=
    let g := mustApply (mustApply (mustApply (gSnkSetup.beginStep .beginningOfCombat) p0 .pass) p1 .pass) p2 .pass
    let g := mustApply g p0 (.declareAttackers #[atkInitId] none #[] #[])
    let g := mustApply (mustApply (mustApply g p0 .pass) p1 .pass) p2 .pass
    mustApply g p1 (.declareBlockers #[])
  let gSnkProposed := mustApply (gSnkCombat.addMana p0 .colorless 1) p0 (.castWithSneak snkHandId atkInitId)
  let snkProp := gSnkProposed.proposedSpell.get!
  let gSnkStolen := gSnkProposed.createEffect (.control atkInitId p2) (cause := some testCause)
  let gSnkNonCreature :=
    gSnkProposed.createEffect (.layered (.objects #[atkInitId]) (.types .set #[.artifact] #[] #[]) .untilEndOfTurn)
      (cause := some testCause)
  let gSnkPaidEvt :=
    (gSnkStolen.record (GameEvent.announced gSnkStolen.turnNumber snkProp.spellId
      (costs := #[.sneak atkInitId (some (.player p1))])
      (cause := some (.costPayment .returnToHand p0 (some snkProp.spellId)))))
  let gSnkFinishStolen :=
    match gSnkStolen.finishProposedSpell with
    | .ok g => g
    | .error e => panic! e
  let gSnkViaP1Aura :=
    ((gSnkProposed.createEffect (.control atkInitId p2) (cause := some testCause)).createEffect
      (.layered (.objects #[atkInitId]) (.control p0) (.whileSourceOnBattlefield p1SnkAuraId))
      (cause := some testCause))
  let gSnkViaP1Paid :=
    gSnkViaP1Aura.record (GameEvent.announced gSnkViaP1Aura.turnNumber snkProp.spellId
      (costs := #[.sneak atkInitId (some (.player p1))])
      (cause := some (.costPayment .returnToHand p0 (some snkProp.spellId))))
  let gSnkModeStolen :=
    (gSnkStolen.change (.pending (.chooseMode p0))).stepPostStep (.resumeChooseModeAfterLeave p0)
  let sneakPayabilityOk :=
    gSnkProposed.sourceStillPayable snkProp &&
    !gSnkStolen.sourceStillPayable snkProp &&
    !gSnkNonCreature.sourceStillPayable snkProp &&
    gSnkPaidEvt.sourceStillPayable snkProp &&
    !gSnkStolen.proposalCostPromptStillPayable p0 (.resolutionChoice p0 (.payProposalCost snkProp.spellId .discardCard)) &&
    gSnkFinishStolen.proposedSpell.isNone &&
    (gSnkFinishStolen.player p0).manaPool.colorless == 1 &&
    gSnkModeStolen.proposedSpell.isNone &&
    gSnkViaP1Aura.isProposalAbortedByLeave p1 &&
    !gSnkViaP1Paid.isProposalAbortedByLeave p1
  mustHold "4a.sneakPayability" sneakPayabilityOk &&
  mustHold "4.replay" (replayOk #[gSnkCombat]) &&
  mustHold "4.replay" (replayOk #[gSnkProposed]) &&
  mustHold "4.replay" (replayOk #[gSnkFinishStolen]) &&
  mustHold "4.replay" (replayOk #[gSnkModeStolen])

#guard
  -- 4a(ii). CR 702.37e morph copiable values (`(g.unmaskedCopiableValues src).morph.isSome`):
  --         granted morph makes `turnFaceUp` payable while active, losing morph before payment reverses,
  --         `isProposalAbortedByLeave` detects losing morph on `p1`'s departure, AND sacrificing the
  --         morph-granting artifact *as* the morph cost still completes `completeTurnFaceUp`!
  let plainDef : CardDef := creature "P36i4 Plain" ManaCost.empty #[.bear] 2 2
  let morphGrantFace : CardDef := {
    creature "P36i4 Morph Copy" ManaCost.empty #[.shapeshifter] 3 3 with
    keywords := #[.morph CostSpec.empty]
  }
  let granterArtDef : CardDef := { name := "P36i4 Morph Lens", types := #[.artifact] }
  let gMorphBase0 :=
    addPermanent (addPermanent (addPermanent g3 plainDef p0 p0) granterArtDef p1 p1) granterArtDef p0 p0
  let plainInitId := (gMorphBase0.permanentsOf p0).find? (·.name == plainDef.name) |>.get!.id
  let p1LensId := (gMorphBase0.permanentsOf p1)[0]!.id
  let p0LensId := (gMorphBase0.permanentsOf p0).find? (·.name == granterArtDef.name) |>.get!.id
  let gMorphFd0 := setFaceDown gMorphBase0 plainInitId true
  let fdObj := (gMorphFd0.permanentsOf p0).find? (·.status.faceDown) |>.get!
  let fdProp : ProposedSpell := {
    caster := p0, cost := ManaCost.empty, spellId := fdObj.id, sourceId := some fdObj.id
    original := fdObj, originalSnapshot := gMorphFd0.snapshot fdObj, kind := .turnFaceUp
    needsSacrificeOther := true
  }
  let gFdNoMorph := gMorphFd0.change (.proposedSpell (some fdProp))
  let gFdGrantedByP1 :=
    (gMorphFd0.createEffect (.layered (.objects #[fdObj.id]) (.copy morphGrantFace) (.whileSourceOnBattlefield p1LensId))
      (cause := some testCause)).change (.proposedSpell (some fdProp))
  let gFdGrantedByP0 :=
    ((gMorphFd0.createEffect (.layered (.objects #[fdObj.id]) (.copy morphGrantFace) (.whileSourceOnBattlefield p0LensId))
      (cause := some testCause)).changes #[
      .pushProposalScope p0 .turnFaceUp,
      .proposedSpell (some fdProp),
      .pending (.resolutionChoice p0 (.payProposalCost fdObj.id .sacrificeArtifactOrCreature)) ])
  let gFdSacGranterAsCost := mustApply gFdGrantedByP0 p0 (.sacrifice p0LensId)
  let morphCopiableOk :=
    !gFdNoMorph.sourceStillPayable fdProp &&
    gFdGrantedByP1.sourceStillPayable fdProp &&
    gFdGrantedByP1.isProposalAbortedByLeave p1 &&
    !(gFdSacGranterAsCost.object! fdObj.id).status.faceDown &&
    gFdSacGranterAsCost.proposedSpell.isNone
  -- 4a(iii). `.activatedAbility` zone guards (`activeZones` graveyard / hand):
  let bfOnlyAb : ActivatedAbility := { cost := CostSpec.empty, effect := Effect.gainLife 1 }
  let gyOnlyAb : ActivatedAbility := { cost := CostSpec.empty, activeZones := #[.graveyard], effect := Effect.gainLife 1 }
  let handOnlyAb : ActivatedAbility := { cost := CostSpec.empty, activeZones := #[.hand], effect := Effect.gainLife 1 }
  let gZone0 :=
    insertObject (insertObject (addPermanent g3 bear p0 p0) bear p0 (.graveyard p0)) bear p0 (.hand p0)
  let zBfObj := (gZone0.permanentsOf p0)[0]!
  let zGyObj := gZone0.object! (gZone0.player p0).graveyard.back!
  let zHandObj := gZone0.object! (gZone0.player p0).hand.back!
  let (gZone1, zStackAb) := gZone0.putStackAbility zBfObj p0 (abilityEffect := some (Effect.gainLife 1))
  let mkZoneProp (src : GameObject) (ab? : Option ActivatedAbility) : ProposedSpell := {
    caster := p0, cost := ManaCost.empty, spellId := zStackAb.id, original := zStackAb
    originalSnapshot := gZone1.snapshot zStackAb, kind := .activatedAbility
    sourceId := some src.id, activation := ab?
  }
  let abilityZoneGuardsOk :=
    gZone1.sourceStillPayable (mkZoneProp zBfObj (some bfOnlyAb)) &&
    !gZone1.sourceStillPayable (mkZoneProp zGyObj (some bfOnlyAb)) &&
    !gZone1.sourceStillPayable (mkZoneProp zGyObj none) &&
    !gZone1.sourceStillPayable (mkZoneProp zHandObj (some bfOnlyAb)) &&
    gZone1.sourceStillPayable (mkZoneProp zGyObj (some gyOnlyAb)) &&
    !gZone1.sourceStillPayable (mkZoneProp zBfObj (some gyOnlyAb)) &&
    gZone1.sourceStillPayable (mkZoneProp zHandObj (some handOnlyAb)) &&
    !gZone1.sourceStillPayable (mkZoneProp zBfObj (some handOnlyAb)) &&
    (gZone1.payActivationExtraCosts p0 zGyObj.id false false (ab := some bfOnlyAb)).toOption.isNone &&
    (gZone1.payActivationExtraCosts p0 zGyObj.id false false (ab := none)).toOption.isNone
  mustHold "4a.morphCopiable" morphCopiableOk &&
  mustHold "4.replay" (replayOk #[gFdSacGranterAsCost]) &&
  mustHold "4a.abilityZoneGuards" abilityZoneGuardsOk

#guard
  -- 4b(i). `CostPick` self-use exclusion (`tapSource`, `sacrificeOrExileSource`, `discardOrExileHandSource`):
  let legArtCreatureDef : CardDef := {
    name := "P36i4 Golem", supertypes := #[.legendary], types := #[.artifact, .creature]
    power := some (.fixed 2), toughness := some (.fixed 2), keywords := #[Keyword.haste]
  }
  let gSelf0 :=
    insertObject
      (addPermanent ({ g3 with players := g3.players.map (fun pl => if pl.id == p0 then { pl with hand := #[] } else pl) } |> quiet)
        legArtCreatureDef p0 p0)
      legArtCreatureDef p0 (.hand p0)
  let selfPerm := (gSelf0.permanentsOf p0)[0]!
  let selfHand := gSelf0.object! (gSelf0.player p0).hand[0]!
  let tapOtherCrAb : ActivatedAbility := {
    cost := CostSpec.ofItems #[.tapSelf, .tapObjects (.exact 1) (.all #[.hasType .creature, .tapped false, .controlledBy .you])], effect := Effect.gainLife 1
  }
  let tapTwoArtFraAb : ActivatedAbility := {
    cost := CostSpec.ofItems #[.tapSelf, .tapObjects (.exact 2) (.all #[.hasType .artifact, .tapped false, .controlledBy .you])], effect := Effect.gainLife 1
  }
  let sacSelfAndLegArtAb : ActivatedAbility := {
    cost := CostSpec.ofItems #[.sacrifice (.exact 1) .self, .sacrifice (.exact 1) (.filter (.all #[.hasSupertype .legendary, .hasType .artifact]))], effect := Effect.gainLife 1
  }
  let sacSelfAndArtOrLandFraAb : ActivatedAbility := {
    cost := CostSpec.ofItems #[.sacrifice (.exact 1) .self, .sacrifice (.exact 1) (.filter (.any #[.hasType .artifact, .hasType .land]))], effect := Effect.gainLife 1
  }
  let discSelfAndLegHandFraAb : ActivatedAbility := {
    activeZones := #[.hand]
    cost := CostSpec.ofItems #[.discard (.exact 1) .self, .discard (.exact 1) (.matching (.hasSupertype .legendary))], effect := Effect.gainLife 1
  }
  let sacArtPick : CostPick := .custom CostSpec.sacrificeArtifact.items[0]!
  let sacLegArtPick : CostPick := .custom (.sacrifice (.exact 1) (.filter (.all #[.hasSupertype .legendary, .hasType .artifact])))
  let sacArtOrLandPick : CostPick := .custom (.sacrifice (.exact 1) (.filter (.any #[.hasType .artifact, .hasType .land])))
  let discNonlandPick : CostPick := .custom CostSpec.discardNonland.items[0]!
  let discLegPick : CostPick := .custom (.discard (.exact 1) (.matching (.hasSupertype .legendary)))
  let discLegSamePick : CostPick := .custom CostSpec.discardLegendarySameName.items[0]!
  let selfExclusionOk :=
    gSelf0.costPickAllows p0 (some selfPerm.id) tapUntappedCrPick selfPerm (tapSource := false) &&
    !gSelf0.costPickAllows p0 (some selfPerm.id) tapUntappedCrPick selfPerm (tapSource := true) &&
    !gSelf0.costPickAllows p0 (some selfPerm.id) .tapTwoUntappedArtifacts selfPerm (tapSource := true) &&
    !gSelf0.canPayActivationNonManaCost p0 selfPerm tapTwoArtFraAb &&
    (gSelf0.validateActivation p0 selfPerm tapOtherCrAb).toOption.isNone &&
    gSelf0.costPickAllows p0 (some selfPerm.id) sacArtPick selfPerm (sacrificeOrExileSource := false) &&
    !gSelf0.costPickAllows p0 (some selfPerm.id) sacArtPick selfPerm (sacrificeOrExileSource := true) &&
    !gSelf0.costPickAllows p0 (some selfPerm.id) sacLegArtPick selfPerm (sacrificeOrExileSource := true) &&
    !gSelf0.costPickAllows p0 (some selfPerm.id) sacArtOrCrPick selfPerm (sacrificeOrExileSource := true) &&
    !gSelf0.costPickAllows p0 (some selfPerm.id) sacArtOrLandPick selfPerm (sacrificeOrExileSource := true) &&
    !gSelf0.canPayActivationNonManaCost p0 selfPerm sacSelfAndArtOrLandFraAb &&
    (gSelf0.validateActivation p0 selfPerm sacSelfAndLegArtAb).toOption.isNone &&
    gSelf0.costPickAllows p0 (some selfHand.id) .discardACard selfHand (discardOrExileHandSource := false) &&
    !gSelf0.costPickAllows p0 (some selfHand.id) .discardACard selfHand (discardOrExileHandSource := true) &&
    !gSelf0.costPickAllows p0 (some selfHand.id) discNonlandPick selfHand (discardOrExileHandSource := true) &&
    !gSelf0.costPickAllows p0 (some selfHand.id) discLegPick selfHand (discardOrExileHandSource := true) &&
    !gSelf0.costPickAllows p0 (some selfHand.id) discLegSamePick selfHand (discardOrExileHandSource := true) &&
    !gSelf0.costPickAllows p0 (some selfHand.id) (.custom (.or #[CostSpec.sacrificeArtifact, CostSpec.discardNonland])) selfHand (discardOrExileHandSource := true) &&
    !gSelf0.canPayActivationNonManaCost p0 selfHand discSelfAndLegHandFraAb
  mustHold "4b.selfExclusion" selfExclusionOk

#guard
  -- 4b(ii). `{T}`-before-self-sacrifice payment when `!sacrificeOrExileSource` (both non-mana ability
  --         with `payLife` + 2nd pick AND mana ability):
  let selfSacAb : ActivatedAbility := {
    cost := CostSpec.ofItems #[.tapSelf, .payLife (.const 2), .sacrifice (.exact 1) (.filter (.hasType .artifact)), .tapObjects (.exact 1) (.all #[.hasType .creature, .tapped false, .controlledBy .you])]
    effect := Effect.gainLife 1
  }
  let selfSacArtDef : CardDef := {
    name := "P36i4 Censer", types := #[.artifact], activatedAbilities := #[selfSacAb]
  }
  let manaSelfSacArtDef : CardDef := {
    name := "P36i4 Mana Censer", types := #[.artifact]
    activatedAbilities := #[{ cost := CostSpec.ofItems #[.tapSelf, .sacrifice (.exact 1) (.filter (.hasType .artifact))], effect := Effect.addMana #[.colorless] }]
  }
  let gTapSac0 := addPermanent (addPermanent g3 selfSacArtDef p0 p0) bear p0 p0
  let censer := (gTapSac0.permanentsOf p0).find? (·.name == selfSacArtDef.name) |>.get!
  let helperBear := (gTapSac0.permanentsOf p0).find? (·.name == bear.name) |>.get!
  let baseLife4 := (gTapSac0.player p0).life
  let preTapSacIdx := gTapSac0.events.size
  let gTapSacStarted := mustApply gTapSac0 p0 (.activate censer.id 0)
  let gTapSacAfterPick0 :=
    match gTapSacStarted.answerResolutionChoice p0 (.objects #[censer.id]) with
    | .ok g => g
    | .error e => panic! e
  let midPromptPayable :=
    gTapSacAfterPick0.proposalCostPromptStillPayable p0 gTapSacAfterPick0.pending
  let gTapSacFinished :=
    match gTapSacAfterPick0.answerResolutionChoice p0 (.objects #[helperBear.id]) with
    | .ok g => g
    | .error e => panic! e
  let tapBeforeSacEvents (g : Game) (startIdx : Nat) (oid : ObjectId) : Bool :=
    let slice := g.events.extract startIdx g.events.size
    let tapIdx? := slice.findIdx? (fun e =>
      match e.change with
      | .rules (.permanent (.tapped snap _)) => snap.id == some oid
      | _ => false)
    let sacIdx? := slice.findIdx? (fun e =>
      match e.change with
      | .rules (.zone (.moved prev _ .battlefield (.graveyard _) ..)) => prev.id == some oid
      | _ => false)
    match tapIdx?, sacIdx? with
    | some ti, some si => ti < si
    | _, _ => false
  let gManaTapSac0 := addPermanent g3 manaSelfSacArtDef p0 p0
  let manaCenser := (gManaTapSac0.permanentsOf p0)[0]!
  let preManaTapSacIdx := gManaTapSac0.events.size
  let gManaTapSacDone :=
    match gManaTapSac0.activateManaAbility p0 manaCenser.id 0 #[.colorless] #[manaCenser.id] with
    | .ok g => g
    | .error e => panic! e
  let tapBeforeSelfSacOk :=
    (gTapSac0.validateActivation p0 censer selfSacAb).isOk &&
    midPromptPayable &&
    tapBeforeSacEvents gTapSacFinished preTapSacIdx censer.id &&
    (gTapSacFinished.player p0).life == baseLife4 - 2 &&
    gTapSacFinished.proposedSpell.isNone &&
    gTapSacFinished.stack.size == 1 &&
    tapBeforeSacEvents gManaTapSacDone preManaTapSacIdx manaCenser.id &&
    (gManaTapSacDone.player p0).manaPool.colorless == 1
  mustHold "4b.tapBeforeSelfSac" tapBeforeSelfSacOk &&
  mustHold "4.replay" (replayOk #[gTapSacStarted]) &&
  mustHold "4.replay" (replayOk #[gTapSacAfterPick0]) &&
  mustHold "4.replay" (replayOk #[gTapSacFinished]) &&
  mustHold "4.replay" (replayOk #[gManaTapSacDone])

#guard
  -- 4b(iii). Multi-pick disjointness (`costPicksPayable`, `firstPayableCostPickSlice?`, `answerResolutionChoice`)
  --          and pre-`completeActivation` `canPayLife` on `.costPicks`, `.crew`, `.zemoBoastExile`:
  let disjointAb : ActivatedAbility := {
    cost := CostSpec.ofItems #[.sacrifice (.exact 1) (.filter (.any #[.hasType .artifact, .hasType .creature])), .tapObjects (.exact 1) (.all #[.hasType .creature, .tapped false, .controlledBy .you])]
    effect := Effect.gainLife 1
  }
  let disjointFraAb : ActivatedAbility := {
    cost := CostSpec.ofItems #[.sacrifice (.exact 1) (.filter (.hasType .artifact)), .tapObjects (.exact 2) (.all #[.hasType .artifact, .tapped false, .controlledBy .you])]
    effect := Effect.gainLife 1
  }
  let crTokDef : CardDef := { bear with name := "P36i4 Cr Token", isToken := true }
  let plainArt2Def : CardDef := {
    name := "P36i4 MV2 Art", manaCost := ManaCost.ofGeneric 2, types := #[.artifact]
  }
  let activatorDef : CardDef := {
    name := "P36i4 Altar", types := #[.enchantment], activatedAbilities := #[disjointAb]
  }
  let gDisjOne := addPermanent (addPermanent g3 crTokDef p0 p0) activatorDef p0 p0
  let altarOne := (gDisjOne.permanentsOf p0).find? (·.name == activatorDef.name) |>.get!
  let gDisjTwo := addPermanent gDisjOne plainArt2Def p0 p0
  let crTokObj := (gDisjTwo.permanentsOf p0).find? (·.name == crTokDef.name) |>.get!
  let plainArtObj := (gDisjTwo.permanentsOf p0).find? (·.name == plainArt2Def.name) |>.get!
  let altarTwo := (gDisjTwo.permanentsOf p0).find? (·.name == activatorDef.name) |>.get!
  let gDisjFraTwo := addPermanent gDisjTwo plainArt2Def p0 p0
  let gDisjFraThree := addPermanent gDisjFraTwo plainArt2Def p0 p0
  let picks2 : Array CostPick := #[sacArtOrCrPick, tapUntappedCrPick]
  let gDisjStarted := mustApply gDisjTwo p0 (.activate altarTwo.id 0)
  let gDisjGreedy :=
    match gDisjStarted.answerResolutionChoice p0 (.objects #[crTokObj.id]) with
    | .ok g => g
    | .error e => panic! e
  let greedyStarves :=
    gDisjGreedy.proposedSpell.isNone &&
    gDisjGreedy.stack.isEmpty &&
    (gDisjGreedy.permanentsOf p0).any (·.id == crTokObj.id)
  let gDisjPick0Ok :=
    match gDisjStarted.answerResolutionChoice p0 (.objects #[plainArtObj.id]) with
    | .ok g => g
    | .error e => panic! e
  let gDisjDone :=
    match gDisjPick0Ok.answerResolutionChoice p0 (.objects #[crTokObj.id]) with
    | .ok g => g
    | .error e => panic! e
  -- Pre-`completeActivation` `canPayLife` across `.costPicks`, `.crew`, and `.zemoBoastExile`:
  let vehDef4 : CardDef := {
    name := "P36i4 Skiff", types := #[.artifact], subtypes := #[.vehicle], power := some (.fixed 4), toughness := some (.fixed 4)
  }
  let black15Def : CardDef :=
    creature "P36i4 Black15" { symbols := Array.replicate 15 (.colored .black) } #[.horror] 2 2
  let gLife0 :=
    insertObject (addPermanent (addPermanent g3 bear p0 p0) vehDef4 p0 p0) black15Def p0 (.graveyard p0)
  let lBear := (gLife0.permanentsOf p0).find? (·.name == bear.name) |>.get!
  let lVeh := (gLife0.permanentsOf p0).find? (·.name == vehDef4.name) |>.get!
  let (gLife1, lBearAb) := gLife0.putStackAbility lBear p0 (abilityEffect := some (Effect.gainLife 1))
  let (gLife2, lVehAb) := gLife1.putStackAbility lVeh p0 (abilityEffect := some (Effect.gainLife 1))
  let bearLife5Prop : ProposedSpell := {
    caster := p0, cost := ManaCost.empty, spellId := lBearAb.id, original := lBearAb
    originalSnapshot := gLife2.snapshot lBearAb, kind := .activatedAbility
    sourceId := some lBear.id, payLife := 5
  }
  let vehLife5Prop : ProposedSpell := {
    caster := p0, cost := ManaCost.empty, spellId := lVehAb.id, original := lVehAb
    originalSnapshot := gLife2.snapshot lVehAb, kind := .activatedAbility
    sourceId := some lVeh.id, payLife := 5
  }
  let gBearLife20 := gLife2.change (.proposedSpell (some bearLife5Prop))
  let gBearLife4 := (gBearLife20.loseLife p0 16 (cause := some testCause))
  let gVehLife20 := gLife2.change (.proposedSpell (some vehLife5Prop))
  let gVehLife4 := (gVehLife20.loseLife p0 16 (cause := some testCause))
  let cpPrompt4 : Pending := .resolutionChoice p0 (.payProposalCost lBear.id (.costPicks #[.discardACard] false))
  let crewPrompt4 : Pending := .resolutionChoice p0 (.payProposalCost lVeh.id (.crew lVehAb.id 2))
  let zemoPrompt4 : Pending := .resolutionChoice p0 (.payProposalCost lBear.id (.zemoBoastExile lBearAb.id))
  let disjointAndCanPayLifeOk :=
    !gDisjOne.costPicksPayable p0 (some altarOne.id) picks2 &&
    (gDisjOne.validateActivation p0 altarOne disjointAb).toOption.isNone &&
    !gDisjFraTwo.canPayActivationNonManaCost p0 altarTwo disjointFraAb &&
    gDisjFraThree.canPayActivationNonManaCost p0 altarTwo disjointFraAb &&
    gDisjTwo.costPicksPayable p0 (some altarTwo.id) picks2 &&
    (gDisjTwo.costPickCandidates p0 (some altarTwo.id) sacArtOrCrPick)[0]? == some crTokObj.id &&
    gDisjTwo.firstPayableCostPickSlice? p0 (some altarTwo.id) picks2 == some #[plainArtObj.id] &&
    greedyStarves &&
    gDisjDone.proposedSpell.isNone && gDisjDone.stack.size == 1 &&
    gBearLife20.proposalCostPromptStillPayable p0 cpPrompt4 &&
    !gBearLife4.proposalCostPromptStillPayable p0 cpPrompt4 &&
    gVehLife20.proposalCostPromptStillPayable p0 crewPrompt4 &&
    !gVehLife4.proposalCostPromptStillPayable p0 crewPrompt4 &&
    gBearLife20.proposalCostPromptStillPayable p0 zemoPrompt4 &&
    !gBearLife4.proposalCostPromptStillPayable p0 zemoPrompt4
  mustHold "4b.disjointAndCanPayLife" disjointAndCanPayLifeOk &&
  mustHold "4.replay" (replayOk #[gDisjStarted]) &&
  mustHold "4.replay" (replayOk #[gDisjGreedy]) &&
  mustHold "4.replay" (replayOk #[gDisjPick0Ok]) &&
  mustHold "4.replay" (replayOk #[gDisjDone]) &&
  mustHold "4.replay" (replayOk #[gBearLife4]) &&
  mustHold "4.replay" (replayOk #[gVehLife4])

end Part7G4

end Phase36Item4EventAlignment

/-! ### Phase 37 Item 1: Checkpoint-replay continuation/batch isolation, per-batch CR 610.3 `queuedLinkedExile` chronology, `runPostCastCleanup` ordering, `dropCkptTarget`, and dynamic `nonDepBatches` tracking -/
section Phase37Item1EventAlignment

private def lifeGainsSince37i1 (g : Game) (startIdx : Nat) (p : PlayerId) : Array Nat :=
  (g.events.extract startIdx g.events.size).filterMap fun e =>
    match e.change with
    | .rules (.life (.gained q amt)) => if q == p then some amt else none
    | _ => none

namespace Part7G5

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def p3 : PlayerId := ⟨3⟩

private def g4 :=
  (miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })).change
    (.addPlayer { id := p3, name := "Jace" })

private def auraDef : CardDef := { name := "P37i1 Aura", types := #[.enchantment] }

private def leyADef : CardDef := { name := "P37i1 LeyA", types := #[.enchantment] }

private def leyBDef : CardDef := { name := "P37i1 LeyB", types := #[.enchantment] }

private def cageDef : CardDef := { name := "P37i1 Cage", types := #[.artifact] }

private def twoPickAb : ActivatedAbility := {
  cost := CostSpec.ofItems #[.sacrifice (.exact 1) (.filter (.hasType .artifact)), .tapObjects (.exact 1) (.all #[.hasType .creature, .tapped false, .controlledBy .you])], effect := Effect.gainLife 1
}

private def altar2Def : CardDef := {
  name := "P37i1 Altar2", types := #[.enchantment], activatedAbilities := #[twoPickAb]
}

#guard
  -- 1a. `ckpt` continuation (`ckptCont? = some (.seq (+5) (.closeBatch origBid ...))`), paused batch (`origBid`),
  --     and `queuedLinkedExile` isolation during multi-departure `keptStream` replay + `restorePausedBatch (closeIfOrphaned := false)`:
  let gIso00 :=
    addPermanent (addPermanent (addPermanent (addPermanent g4 bear p3 p3) auraDef p2 p2) bear p0 p0) bear p0 p0
  let p3IsoBear := (gIso00.permanentsOf p3)[0]!
  let p2IsoAura := (gIso00.permanentsOf p2)[0]!
  let p0ExSrc := (gIso00.permanentsOf p0)[0]!
  let p0ExTarget := (gIso00.permanentsOf p0)[1]!
  let gIso0 := gIso00.exileUntilSourceLeaves (some p0ExSrc.id) p0ExTarget (cause := some testCause)
  let preExId := (gIso0.objects.filter (fun o => o.zone == .exile && o.owner == p0))[0]!.id
  let origBid : BatchId := ⟨900⟩
  let origStartIdx := gIso0.events.size
  let gIso1 :=
    ((gIso0.logLookAtTop p0 1 (looked := gIso0.scryLookedIds p0 1)).createEffect
      (.layered (.objects #[p3IsoBear.id]) (.control p0) (.whileSourceOnBattlefield p2IsoAura.id))
      (cause := some testCause)).changes #[
      .pushContinuationFrame {},
      .pauseBatch origBid (some testCause) none (some {
        objects := gIso0.objects, players := gIso0.players, effects := gIso0.activeEffects,
        pending := .scry p0 1, stack := gIso0.stack }),
      .queueLinkedExile #[preExId],
      .pending (.scry p0 1),
      .pushTask (.work (.closeBatch origBid origStartIdx)),
      .pushTask (.work (.gainLife p0 5 (some testCause))),
      .pushProposalScope p0 .activatedAbility ]
  let isoCkptIdx := gIso1.events.size
  let (gIso2, isoAb) := gIso1.putStackAbility p3IsoBear p0 (abilityEffect := some (Effect.gainLife 1))
  let isoProp : ProposedSpell := {
    caster := p0, cost := ManaCost.empty, spellId := isoAb.id, original := isoAb
    originalSnapshot := gIso2.snapshot isoAb, kind := .activatedAbility
    sourceId := some p3IsoBear.id, resolutionCast := true
  }
  let gIso3 :=
    gIso2.changes #[
      .proposedSpell (some isoProp),
      .pending (.chooseX p0) ]
  let gIsoAfterP1 := mustApply gIso3 p1 .concede
  let gIsoAfterP2 := mustApply gIsoAfterP1 p2 .concede
  let isoSlice := gIsoAfterP2.events.extract isoCkptIdx gIsoAfterP2.events.size
  let isoP1Batch? :=
    (isoSlice.find? (fun e =>
      match e.change with | .rules (.player (.leftGame q)) => q == p1 | _ => false)).bind (·.batch)
  let isoP2Batch? :=
    (isoSlice.find? (fun e =>
      match e.change with | .rules (.player (.leftGame q)) => q == p2 | _ => false)).bind (·.batch)
  let scryId := (gIso0.scryLookedIds p0 1)[0]!
  let gIsoScryDone := mustApply gIsoAfterP2 p0 (.scry #[scryId] #[])
  let ckptIsolationOk :=
    isoP1Batch?.isSome && isoP2Batch?.isSome &&
    isoP1Batch? != some origBid && isoP2Batch? != some origBid && isoP1Batch? != isoP2Batch? &&
    gIsoAfterP2.proposedSpell.isNone &&
    gIsoAfterP2.pending == .scry p0 1 &&
    -- `preExId` from `ckpt.queuedLinkedExile` was NOT prematurely returned by `p1`/`p2`'s batches:
    (gIsoAfterP2.findObject? preExId).any (·.zone == .exile) &&
    gIsoAfterP2.queuedLinkedExile == #[preExId] &&
    gIsoAfterP2.currentBatch.map Prod.fst == some origBid &&
    -- Once `.scry p0 1` finishes, pre-proposal tasks run `+5`, close `origBid`, and return `preExId`!
    gIsoScryDone.currentBatch.isNone &&
    (gIsoScryDone.followMovedToZone? preExId (· == .battlefield)).isSome &&
    lifeGainsSince37i1 gIsoScryDone isoCkptIdx p0 == #[5]
  mustHold "1a.ckptIsolation" ckptIsolationOk &&
  mustHold "1.replay" (replayOk #[gIsoAfterP1]) &&
  mustHold "1.replay" (replayOk #[gIsoAfterP2]) &&
  mustHold "1.replay" (replayOk #[gIsoScryDone])

#guard
  -- 1b. Per-batch CR 610.3 `queuedLinkedExile` chronology (`[B1, return(L), B2]`),
  --     `.continueCheckpointReplay` pause chaining, and pre-proposal task preservation:
  let sacArtAb : ActivatedAbility := {
    cost := CostSpec.ofItems #[.sacrifice (.exact 1) (.filter (.hasType .artifact))], effect := Effect.gainLife 1
  }
  let altarDef : CardDef := {
    name := "P37i1 Altar", types := #[.enchantment], activatedAbilities := #[sacArtAb]
  }
  let gChr0 :=
    addPermanent
      (addPermanent
        (addPermanent
          (addPermanent (addPermanent (addPermanent g4 cageDef p1 p1) bear p2 p2) altarDef p2 p2)
          leyADef p0 p0)
        leyBDef p0 p0)
      bear p0 p0
  let p1Cage := (gChr0.permanentsOf p1)[0]!
  let p2Linked := (gChr0.permanentsOf p2).find? (·.name == bear.name) |>.get!
  let gChrSync0 :=
    ((addPermanent (gChr0.exileUntilSourceLeaves (some p1Cage.id) p2Linked (cause := some testCause)) altar2Def p2 p2).createEffect
      (.control p1Cage.id p0) (cause := some testCause))
  let p2Altar2 := (gChrSync0.permanentsOf p2).find? (·.name == altar2Def.name) |>.get!
  let gChrSync1 := gChrSync0.createEffect (.control p2Altar2.id p0) (cause := some testCause)
  let gChrStarted := mustApply gChrSync1 p0 (.activate p2Altar2.id 0)
  let ckptSyncIdx := gChrStarted.currentProposalCheckpoint?.get!.eventsSize
  let gChrAfterPick0 :=
    match gChrStarted.answerResolutionChoice p0 (.objects #[p1Cage.id]) with
    | .ok g => g
    | .error e => panic! e
  let gChrAfterP1 := mustApply gChrAfterPick0 p1 .concede
  let gChrAfterP2 := mustApply gChrAfterP1 p2 .concede
  let syncSlice := gChrAfterP2.events.extract ckptSyncIdx gChrAfterP2.events.size
  let b1Idx? := syncSlice.findIdx? (fun e =>
    match e.change with | .rules (.player (.leftGame q)) => q == p1 | _ => false)
  let retIdx? := syncSlice.findIdx? (fun e =>
    match e.change with
    | .rules (.zone (.moved prev _ .exile .battlefield ..)) => prev.name == bear.name && prev.owner == p2
    | _ => false)
  let b2Idx? := syncSlice.findIdx? (fun e =>
    match e.change with | .rules (.player (.leftGame q)) => q == p2 | _ => false)
  let b2RemovedFromBf := syncSlice.any (fun e =>
    match e.change with
    | .rules (.zone (.ceasedToExist obj)) => obj.name == bear.name && obj.owner == p2 && obj.zone == .battlefield
    | _ => false)
  let syncChronologyOk :=
    match b1Idx?, retIdx?, b2Idx? with
    | some i1, some ir, some i2 =>
      i1 < ir && ir < i2 && b2RemovedFromBf && gChrAfterP2.proposedSpell.isNone
    | _, _, _ => false
  mustHold "1b.syncChronology" syncChronologyOk &&
  mustHold "1.replay" (replayOk #[gChrAfterP1]) &&
  mustHold "1.replay" (replayOk #[gChrAfterP2])

#guard
  -- Paused `.continueCheckpointReplay` + single execution of pre-proposal task (`+9`):
  let gPauseBase0 :=
    addPermanent
      (addPermanent
        (addPermanent (addPermanent (addPermanent g4 cageDef p1 p1) altar2Def p2 p2) leyADef p0 p0)
        leyBDef p0 p0)
      bear p0 p0
  let p1PauseCage := (gPauseBase0.permanentsOf p1)[0]!
  let p2PauseAltar := (gPauseBase0.permanentsOf p2)[0]!
  let p0Victim := (gPauseBase0.permanentsOf p0).find? (·.name == bear.name) |>.get!
  let chrLeyA := (gPauseBase0.permanentsOf p0).find? (·.name == leyADef.name) |>.get!.id
  let chrLeyB := (gPauseBase0.permanentsOf p0).find? (·.name == leyBDef.name) |>.get!.id
  let cRidA : ReplacementId := { kind := .entersWithExtraCounters, object := some chrLeyA, counterKind := some .plusOnePlusOne }
  let cRidB : ReplacementId := { kind := .entersWithExtraCounters, object := some chrLeyB, counterKind := some .plusOnePlusOne }
  let gPause0 :=
    ((((((gPauseBase0.exileUntilSourceLeaves (some p1PauseCage.id) p0Victim (cause := some testCause)).createEffect
      (.control p1PauseCage.id p0) (cause := some testCause)).createEffect
      (.control p2PauseAltar.id p0) (cause := some testCause)).createEffect
      (.replacement {
        id := cRidA, source := some chrLeyA, controller := some p0, affectedPlayer := p0,
        kind := .entersWithExtraCounters none .plusOnePlusOne 1 }) (cause := some testCause)).createEffect
      (.replacement {
        id := cRidB, source := some chrLeyB, controller := some p0, affectedPlayer := p0,
        kind := .entersWithExtraCounters none .plusOnePlusOne 2 }) (cause := some testCause)).changes #[
      .pushContinuationFrame {},
      .pushTask (.work (.gainLife p0 9 (some testCause))),
      .pushProposalScope p0 .activatedAbility ])
  let pauseCkptIdx := gPause0.events.size
  let gPause1 := gPause0.change (.beginProposalAction .costAction)
  let (gPause2, pauseAb) := gPause1.putStackAbility p2PauseAltar p0 (abilityEffect := some (Effect.gainLife 1))
  let sacCause := some (EventCause.costPayment .sacrifice p0 (some pauseAb.id))
  -- Sacrifice `p1PauseCage` inside `.costAction` batch so `queuedLinkedExile` flushes and pauses on `cRidA`/`cRidB`:
  let gPauseSac :=
    gPause2.withBatch sacCause fun g =>
      g.sacrificeToGraveyard (g.object! p1PauseCage.id) "sac" (cause := sacCause)
  let gPauseRet := mustApply gPauseSac p0 (.chooseReplacement cRidA)
  let pauseProp : ProposedSpell := {
    caster := p0, cost := ManaCost.empty, spellId := pauseAb.id, original := pauseAb
    originalSnapshot := gPauseRet.snapshot pauseAb, kind := .activatedAbility
    sourceId := some p2PauseAltar.id, resolutionCast := true
  }
  let gPauseReady :=
    (gPauseRet.changes #[.proposedSpell (some pauseProp), .pending (.chooseX p0)]).change .endProposalAction
  let gPauseP1 := mustApply gPauseReady p1 .concede
  let gPauseP2 := mustApply gPauseP1 p2 .concede
  let pausedBeforeB2 :=
    gPauseP2.sbaPaused &&
    !(gPauseP2.events.extract pauseCkptIdx gPauseP2.events.size).any (fun e =>
      match e.change with | .rules (.player (.leftGame q)) => q == p2 | _ => false)
  let gPauseDone := mustApply gPauseP2 p0 (.chooseReplacement cRidB)
  let pSlice := gPauseDone.events.extract pauseCkptIdx gPauseDone.events.size
  let pb1? := pSlice.findIdx? (fun e =>
    match e.change with | .rules (.player (.leftGame q)) => q == p1 | _ => false)
  let pret? := pSlice.findIdx? (fun e =>
    match e.change with
    | .rules (.zone (.moved prev _ .exile .battlefield ..)) => prev.owner == p0 && prev.name == bear.name
    | _ => false)
  let pb2? := pSlice.findIdx? (fun e =>
    match e.change with | .rules (.player (.leftGame q)) => q == p2 | _ => false)
  let pauseReplayAndDropOk :=
    pausedBeforeB2 &&
    (match pb1?, pret?, pb2? with
     | some i1, some ir, some i2 => i1 < ir && ir < i2
     | _, _, _ => false) &&
    gPauseDone.proposedSpell.isNone &&
    (gPauseDone.permanentsOf p0).any (fun o => o.name == bear.name && o.status.plusOnePlusOne == 3) &&
    lifeGainsSince37i1 gPauseDone pauseCkptIdx p0 == #[9]
  mustHold "1b.pauseReplayAndDrop" pauseReplayAndDropOk &&
  mustHold "1.replay" (replayOk #[gPauseP1]) &&
  mustHold "1.replay" (replayOk #[gPauseP2]) &&
  mustHold "1.replay" (replayOk #[gPauseDone])

#guard
  -- 1c. `runPostCastCleanup` runs BEFORE `ckptPending` on reversal so multi-card
  --     `.cascadeBottom` opens `Pending.resolveRandom (.orderInto ...)` and chains `.restorePending ckptPending`:
  let gClean00 :=
    insertObject
      (addPermanent
        (addPermanent
          (addPermanent (addPermanent (addPermanent g4 bear p3 p3) auraDef p1 p1) bear p0 p0)
          bear p0 p0)
        bear p0 p0)
      bear p0 .exile
  let cOuterCard := (gClean00.objects.filter (fun o => o.zone == .exile && o.owner == p0))[0]!
  let p0Bears := gClean00.permanentsOf p0
  let (gClean0a, cCardId) := gClean00.move p0Bears[0]!.id .exile (cause := some testCause)
  let (gClean0b, cOther1) := gClean0a.move p0Bears[1]!.id .exile (cause := some testCause)
  let (gClean0, cOther2) := gClean0b.move p0Bears[2]!.id .exile (cause := some testCause)
  let p3CleanBear := (gClean0.permanentsOf p3)[0]!
  let p1CleanAura := (gClean0.permanentsOf p1)[0]!
  let outerPrompt : Pending := .resolutionChoice p0 (.castDuringResolution { eligible := #[cOuterCard.id], withoutPaying := true })
  let gClean1 :=
    (gClean0.createEffect (.layered (.objects #[p3CleanBear.id]) (.control p0) (.whileSourceOnBattlefield p1CleanAura.id))
      (cause := some testCause)).changes #[
      .pushContinuationFrame {},
      .pending outerPrompt,
      .postCastCleanup (some (.cascadeBottom p0 cCardId #[cOther1, cOther2])),
      .pushProposalScope p0 .activatedAbility ]
  let (gClean2, cleanAb) := gClean1.putStackAbility p3CleanBear p0 (abilityEffect := some (Effect.gainLife 1))
  let cleanProp : ProposedSpell := {
    caster := p0, cost := ManaCost.empty, spellId := cleanAb.id, original := cleanAb
    originalSnapshot := gClean2.snapshot cleanAb, kind := .activatedAbility
    sourceId := some p3CleanBear.id, resolutionCast := true
  }
  let gCleanReady := gClean2.changes #[.proposedSpell (some cleanProp), .pending (.chooseX p0)]
  let gCleanAborted :=
    match gCleanReady.apply p1 .concede with
    | .ok g => g
    | .error e => panic! e
  let orderOpenedFirst :=
    match gCleanAborted.pending with
    | .resolveRandom (.orderInto ids (.library q) _) => q == p0 && ids.size == 3
    | _ => false
  let gCleanOrdered := mustApply gCleanAborted p0 (.supplyOrder #[cCardId, cOther1, cOther2])
  let postCastCleanupBeforePendingOk :=
    orderOpenedFirst &&
    gCleanOrdered.pending == outerPrompt
  mustHold "1c.postCastCleanupBeforePending" postCastCleanupBeforePendingOk &&
  mustHold "1.replay" (replayOk #[gCleanAborted]) &&
  mustHold "1.replay" (replayOk #[gCleanOrdered])

#guard
  -- 1d. Inter-departure `nonDepBatches`: `p1` departs -> `p0` opens reversible mana batch pausing on
  --     `.chooseReplacement` -> `p2` departs -> `p0` finishes `.chooseReplacement` -> `p3` departs (aborting):
  let petalDef : CardDef := { name := "P37i1 Petal", types := #[.artifact], activatedAbilities := #[ActivatedAbility.manaTapSacrificeAnyColor] }
  let rgInstDef : CardDef := {
    name := "P37i1 RG Instant", manaCost := ⟨#[.colored .red, .colored .green]⟩, types := #[.instant]
    spellAbility := some { effect := Effect.gainLife 1 }
  }
  let p4 : PlayerId := ⟨4⟩
  let g5 := g4.change (.addPlayer { id := p4, name := "Chandra" })
  let gInter0 :=
    insertObject
      (addPermanent (addPermanent (addPermanent g5 petalDef p0 p0) leyADef p0 p0) leyBDef p0 p0)
      rgInstDef p3 .exile
  let iPetId := (gInter0.permanentsOf p0).find? (·.name == petalDef.name) |>.get!.id
  let iLeyA := (gInter0.permanentsOf p0).find? (·.name == leyADef.name) |>.get!.id
  let iLeyB := (gInter0.permanentsOf p0).find? (·.name == leyBDef.name) |>.get!.id
  let p3SpellId := (gInter0.objects.filter (fun o => o.zone == .exile && o.owner == p3))[0]!.id
  let iRidA : ReplacementId := { kind := .exileOppDeath, object := some iLeyA }
  let iRidB : ReplacementId := { kind := .exileOppDeath, object := some iLeyB }
  let gInter1 :=
    (((gInter0.createEffect (.permission p0 (.playFromExile p3SpellId { player := p0 }) .untilEndOfTurn)
      (cause := some testCause)).createEffect
      (.replacement {
        id := iRidA, source := some iLeyA, controller := some p0, affectedPlayer := p0,
        kind := .exileInsteadOfGraveyard (some iPetId) false }) (cause := some testCause)).createEffect
      (.replacement {
        id := iRidB, source := some iLeyB, controller := some p0, affectedPlayer := p0,
        kind := .exileInsteadOfGraveyard (some iPetId) false }) (cause := some testCause))
  let gInterCast := mustApply gInter1 p0 (.cast p3SpellId)
  let gInterAfterP1 := mustApply gInterCast p1 .concede
  let gInterManaPaused := mustApply gInterAfterP1 p0 (.tapForMana iPetId (.colored .red))
  let gInterAfterP2 := mustApply gInterManaPaused p2 .concede
  let gInterManaDone := mustApply gInterAfterP2 p0 (.chooseReplacement iRidA)
  let gInterAborted := mustApply gInterManaDone p3 .concede
  let interDepManaReversedOk :=
    (gInterManaDone.player p0).manaPool.red == 1 &&
    (gInterAborted.player p1).leftTheGame &&
    (gInterAborted.player p2).leftTheGame &&
    (gInterAborted.player p3).leftTheGame &&
    gInterAborted.proposedSpell.isNone &&
    gInterAborted.proposalCheckpoints.isEmpty &&
    (gInterAborted.player p0).manaPool.total == 0 &&
    (gInterAborted.permanentsOf p0).any (fun o => o.id == iPetId && !o.status.tapped)
  mustHold "1d.interDepManaReversed" interDepManaReversedOk &&
  mustHold "1.replay" (replayOk #[gInterAfterP1]) &&
  mustHold "1.replay" (replayOk #[gInterManaPaused]) &&
  mustHold "1.replay" (replayOk #[gInterAfterP2]) &&
  mustHold "1.replay" (replayOk #[gInterManaDone]) &&
  mustHold "1.replay" (replayOk #[gInterAborted])

end Part7G5

end Phase37Item1EventAlignment

/-! ### Phase 37 Item 2: `Decisions.reverseOrResumePopped` alignment, `.restorePending` `shouldSplitBatch` LIFO split, multi-departure `saved?` clearing, and `.chooseLegend` / pre-SBA flush continuations -/
section Phase37Item2EventAlignment

private def lifeGainsSince37i2 (g : Game) (startIdx : Nat) (p : PlayerId) : Array Nat :=
  (g.events.extract startIdx g.events.size).filterMap fun e =>
    match e.change with
    | .rules (.life (.gained q amt)) => if q == p then some amt else none
    | _ => none

namespace Part7G6

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def p3 : PlayerId := ⟨3⟩

private def g4 :=
  (miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })).change
    (.addPlayer { id := p3, name := "Jace" })

private def auraDef : CardDef := { name := "P37i2 Aura", types := #[.enchantment] }

private def leyADef : CardDef := { name := "P37i2 LeyA", types := #[.enchantment] }

private def leyBDef : CardDef := { name := "P37i2 LeyB", types := #[.enchantment] }

private def morphDef2 : CardDef := {
  creature "P37i2 Morph" ManaCost.empty #[.human] 2 2 with keywords := #[.morph CostSpec.empty]
}

#guard
  -- 2a(i). Proposal-scope reversal preserves pre-proposal tasks (`+3`), discards proposal-internal
  --        tasks (`+88`), and sequences `ckptPending` (`.mayCastCards`) AFTER departure work (`+4`)
  --        and BEFORE pre-proposal tasks (`+3` / `+8`):
  let gRr00 := insertObject (addPermanent (addPermanent g4 morphDef2 p0 p0) bear p0 p0) bear p0 .exile
  let rrMorphInitId := (gRr00.permanentsOf p0).find? (fun (o : GameObject) => o.name == morphDef2.name) |>.get!.id
  let gRr0 := setFaceDown gRr00 rrMorphInitId true
  let rrMorph := gRr0.object! rrMorphInitId
  let rrExCard := (gRr0.objects.filter (fun o => o.zone == .exile && o.owner == p0))[0]!
  let rrOuterPrompt : Pending := .resolutionChoice p0 (.castDuringResolution { eligible := #[rrExCard.id], withoutPaying := true })
  let gRr1 :=
    gRr0.changes #[
      .pushContinuationFrame {},
      .pending rrOuterPrompt,
      .pushTask (.work (.gainLife p0 3 (some testCause))),
      .pushProposalScope p0 .turnFaceUp ]
  let rrProp : ProposedSpell := {
    caster := p0, cost := ManaCost.empty, spellId := rrMorph.id, original := rrMorph
    originalSnapshot := gRr1.snapshot rrMorph, kind := .turnFaceUp
    sourceId := some rrMorph.id, resolutionCast := true
  }
  let gRr3 :=
    ((gRr1.changes #[
      .proposedSpell (some rrProp),
      .pending .none ]).record
      (GameEvent.playerLeftGame gRr1.turnNumber p1 (cause := some (.gameRule .playerLeftGame)))).record
      (GameEvent.playerLeftGame gRr1.turnNumber p2 (cause := some (.gameRule .playerLeftGame)))
  let gRrStolen := gRr3.createEffect (.control rrMorph.id p2) (cause := some testCause)
  let gRrResumed :=
    (gRrStolen.changes #[
      .pushTask (.work (.gainLife p0 88 (some testCause))),
      .pushTask (.work (.restorePending (.resolutionChoice p0 (.payProposalCost rrMorph.id (.costPicks #[.custom CostSpec.tapUntappedCreature.items[0]!] false))) none #[p1, p2])),
      .pushTask (.work (.gainLife p0 4 (some testCause))) ]).runUntilIdleOrPrompt 0
  -- Departure work (`+4`) ran BEFORE `rrOuterPrompt` reopened; pre-proposal `+3` waits behind `rrOuterPrompt`;
  -- and aborted proposal-tail `+88` never ran!
  let rrBeforeDeclineOk :=
    gRrResumed.proposedSpell.isNone &&
    gRrResumed.pending == rrOuterPrompt &&
    lifeGainsSince37i2 gRrResumed 0 p0 == #[4]
  let gRrFinished := (mustApply gRrResumed p0 .decline).runUntilIdleOrPrompt 0
  -- Also verify pre-proposal `+8` behind `rrOuterPrompt`: `+4` -> `rrOuterPrompt` -> `+8`:
  let gRrUncons1 :=
    gRr0.changes #[
      .pushContinuationFrame {},
      .pending rrOuterPrompt,
      .pushTask (.work (.gainLife p0 8 (some testCause))),
      .pushProposalScope p0 .turnFaceUp ]
  let rrUnconsProp : ProposedSpell := {
    caster := p0, cost := ManaCost.empty, spellId := rrMorph.id, original := rrMorph
    originalSnapshot := gRrUncons1.snapshot rrMorph, kind := .turnFaceUp
    sourceId := some rrMorph.id, resolutionCast := true
  }
  let gRrUnconsStolen :=
    ((gRrUncons1.changes #[
      .proposedSpell (some rrUnconsProp),
      .pending .none ]).record
      (GameEvent.playerLeftGame gRrUncons1.turnNumber p2 (cause := some (.gameRule .playerLeftGame)))).createEffect
      (.control rrMorph.id p2) (cause := some testCause)
  let gRrUnconsResumed :=
    (gRrUnconsStolen.changes #[
      .pushTask (.work (.restorePending (.resolutionChoice p0 (.payProposalCost rrMorph.id (.costPicks #[.custom CostSpec.tapUntappedCreature.items[0]!] false))) none #[p2])),
      .pushTask (.work (.gainLife p0 4 (some testCause))) ]).runUntilIdleOrPrompt 0
  let gRrUnconsFinished := (mustApply gRrUnconsResumed p0 .decline).runUntilIdleOrPrompt 0
  let reverseOrResumeSomeOk :=
    rrBeforeDeclineOk &&
    lifeGainsSince37i2 gRrFinished 0 p0 == #[4, 3] &&
    gRrUnconsResumed.pending == rrOuterPrompt &&
    lifeGainsSince37i2 gRrUnconsResumed 0 p0 == #[4] &&
    lifeGainsSince37i2 gRrUnconsFinished 0 p0 == #[4, 8] &&
    replayOk #[gRrUnconsResumed, gRrUnconsFinished]
  mustHold "2a.reverseOrResumeSome" reverseOrResumeSomeOk &&
  mustHold "2.replay" (replayOk #[gRrResumed]) &&
  mustHold "2.replay" (replayOk #[gRrFinished])

#guard
  -- 2a(ii). Proposal-scope reversal discards proposal-internal `+77` and runs pre-proposal `+5` below `.proposalScope`:
  let gRn00 := addPermanent (addPermanent g4 morphDef2 p0 p0) bear p0 p0
  let rnMorphInitId := (gRn00.permanentsOf p0).find? (fun (o : GameObject) => o.name == morphDef2.name) |>.get!.id
  let gRn0 := setFaceDown gRn00 rnMorphInitId true
  let rnMorph := gRn0.object! rnMorphInitId
  let gRn1 :=
    gRn0.changes #[
      .pushContinuationFrame {},
      .pushTask (.work (.gainLife p0 5 (some testCause))),
      .pushProposalScope p0 .turnFaceUp ]
  let rnProp : ProposedSpell := {
    caster := p0, cost := ManaCost.empty, spellId := rnMorph.id, original := rnMorph
    originalSnapshot := gRn1.snapshot rnMorph, kind := .turnFaceUp
    sourceId := some rnMorph.id, resolutionCast := true
  }
  let gRn3 :=
    (((gRn1.changes #[.proposedSpell (some rnProp), .pending .none]).record
      (GameEvent.playerLeftGame gRn1.turnNumber p1 (cause := some (.gameRule .playerLeftGame)))).createEffect
      (.control rnMorph.id p2) (cause := some testCause)).changes #[
      .pushTask (.work (.gainLife p0 77 (some testCause))),
      .pushTask (.work (.restorePending (.resolutionChoice p0 (.payProposalCost rnMorph.id (.costPicks #[.custom CostSpec.tapUntappedCreature.items[0]!] false))) none #[p1])) ]
  let gRnDone := gRn3.runUntilIdleOrPrompt 0
  let reverseOrResumeNoneOk :=
    gRnDone.proposedSpell.isNone &&
    lifeGainsSince37i2 gRnDone 0 p0 == #[5]
  -- 2b. `.restorePending` `shouldSplitBatch` inserts below `.closeBatch` when `rewindProposal == true`,
  --     so batch work (`+6`) and `.closeBatch` finish BEFORE rewinding and draining pre-proposal `+9` (`#[6, 9]`):
  let gSp0 := addPermanent (addPermanent g4 bear p3 p3) auraDef p2 p2
  let spBear := (gSp0.permanentsOf p3)[0]!
  let spAura := (gSp0.permanentsOf p2)[0]!
  let gSp1 :=
    (gSp0.createEffect (.layered (.objects #[spBear.id]) (.control p0) (.whileSourceOnBattlefield spAura.id))
      (cause := some testCause)).changes #[
      .pushContinuationFrame {},
      .pushTask (.work (.gainLife p0 9 (some testCause))),
      .pushProposalScope p0 .activatedAbility ]
  let (gSp2, spAb) := gSp1.putStackAbility spBear p0 (abilityEffect := some (Effect.gainLife 1))
  let spProp : ProposedSpell := {
    caster := p0, cost := ManaCost.empty, spellId := spAb.id, original := spAb
    originalSnapshot := gSp2.snapshot spAb, kind := .activatedAbility
    sourceId := some spBear.id, resolutionCast := true
  }
  let splitBid : BatchId := ⟨910⟩
  let gSpAfterP2 :=
    (gSp2.changes #[.proposedSpell (some spProp), .pending .none]).record
      (GameEvent.playerLeftGame gSp2.turnNumber p2 (cause := some (.gameRule .playerLeftGame)))
  let splitStartIdx := gSpAfterP2.events.size
  let gSpSplitReady :=
    gSpAfterP2.changes #[
      .pauseBatch splitBid (some (.gameRule .playerLeftGame)) (some splitStartIdx) (some {
        objects := gSpAfterP2.objects, players := gSpAfterP2.players, effects := gSpAfterP2.activeEffects,
        pending := .chooseReplacement p2 #[], stack := gSpAfterP2.stack }),
      .pushTask (.work (.closeBatch splitBid splitStartIdx)),
      .pushTask (.work (.gainLife p0 6 (some testCause))),
      .pushTask (.work (.restorePending .none none #[p2] (rewindProposal := true))) ]
  let gSpDrained := gSpSplitReady.runUntilIdleOrPrompt 0
  let shouldSplitLifoOk :=
    gSpDrained.proposedSpell.isNone &&
    gSpDrained.currentBatch.isNone &&
    lifeGainsSince37i2 gSpDrained 0 p0 == #[6, 9]
  mustHold "2a.reverseOrResumeNone" reverseOrResumeNoneOk &&
  mustHold "2.replay" (replayOk #[gRnDone]) &&
  mustHold "2b.shouldSplitLifo" shouldSplitLifoOk &&
  mustHold "2.replay" (replayOk #[gSpDrained])

#guard
  -- 2c. Multi-departure loop (`leavePlayersWhoLostCore`) clearing `saved?` proposal prompt when subsequent
  --     departing player aborts `p0`'s proposal:
  let gMd0 :=
    addPermanent
      (addPermanent
        (addPermanent (addPermanent (addPermanent g4 bear p3 p3) auraDef p2 p2) bear p1 p1)
        leyADef p0 p0)
      leyBDef p0 p0
  let mdBear := (gMd0.permanentsOf p3)[0]!
  let mdAura := (gMd0.permanentsOf p2)[0]!
  let mdP1Perm := (gMd0.permanentsOf p1)[0]!
  let mdLeyA := (gMd0.permanentsOf p0).find? (fun (o : GameObject) => o.name == leyADef.name) |>.get!.id
  let mdLeyB := (gMd0.permanentsOf p0).find? (fun (o : GameObject) => o.name == leyBDef.name) |>.get!.id
  let mdRidA : ReplacementId := { kind := .entersWithExtraCounters, object := some mdLeyA, counterKind := some .plusOnePlusOne }
  let mdRidB : ReplacementId := { kind := .entersWithExtraCounters, object := some mdLeyB, counterKind := some .plusOnePlusOne }
  let p0Link := addPermanent gMd0 bear p0 p0
  let p0LinkBear := (p0Link.permanentsOf p0).find? (fun (o : GameObject) => o.name == bear.name) |>.get!
  let gMd1 :=
    ((((p0Link.exileUntilSourceLeaves (some mdP1Perm.id) p0LinkBear (cause := some testCause)).createEffect
      (.layered (.objects #[mdBear.id]) (.control p0) (.whileSourceOnBattlefield mdAura.id))
      (cause := some testCause)).createEffect
      (.replacement {
        id := mdRidA, source := some mdLeyA, controller := some p0, affectedPlayer := p0,
        kind := .entersWithExtraCounters none .plusOnePlusOne 1 }) (cause := some testCause)).createEffect
      (.replacement {
        id := mdRidB, source := some mdLeyB, controller := some p0, affectedPlayer := p0,
        kind := .entersWithExtraCounters none .plusOnePlusOne 2 }) (cause := some testCause)).change
      (.pushProposalScope p0 .activatedAbility)
  let (gMd2, mdAb) := gMd1.putStackAbility mdBear p0 (abilityEffect := some (Effect.gainLife 1))
  let mdProp : ProposedSpell := {
    caster := p0, cost := ManaCost.empty, spellId := mdAb.id, original := mdAb
    originalSnapshot := gMd2.snapshot mdAb, kind := .activatedAbility, sourceId := some mdBear.id
  }
  -- `p2` is at 0 life while `p1` concedes: `p1` leaves first (stashing `saved? = some (.chooseX p0)` and
  -- pausing on `mdRidA`/`mdRidB`), then once `mdRidA` is chosen `checkSBACountedWithLeaves` processes `p2` at 0 life
  -- via `leavePlayersWhoLostCore (savedIn := some (.chooseX p0))`, where `p2`'s departure aborts `mdProp` and clears `saved?`:
  let gMdZeroP2 :=
    (gMd2.changes #[.proposedSpell (some mdProp), .pending (.chooseX p0)]).loseLife p2 20 (cause := some testCause)
  let gMdSbaPaused := mustApply gMdZeroP2 p1 .concede
  let gMdResolved := mustApply gMdSbaPaused p0 (.chooseReplacement mdRidA)
  let multiDepSavedClearOk :=
    gMdSbaPaused.sbaPaused &&
    (gMdResolved.player p1).leftTheGame &&
    (gMdResolved.player p2).leftTheGame &&
    gMdResolved.proposedSpell.isNone &&
    gMdResolved.proposalCheckpoints.isEmpty &&
    gMdResolved.pending == Pending.none
  mustHold "2c.multiDepSavedClear" multiDepSavedClearOk &&
  mustHold "2.replay" (replayOk #[gMdSbaPaused]) &&
  mustHold "2.replay" (replayOk #[gMdResolved])

#guard
  -- 2d. Pre-SBA flush `.sbaFixpoint` chaining, `finishAndGrantPriority` `.chooseLegend` priority driver,
  --     and `afterWardResolved` `.chooseLegend` chaining:
  -- 2d(i) `checkSBA` flushes dismissed paused batch that opens `.chooseReplacement`, chaining `.sbaFixpoint`
  --       so 0-toughness creature dies once `.chooseReplacement` is answered:
  let zeroDef : CardDef := creature "P37i2 Zero" ManaCost.empty #[.spirit] 0 0
  let gFl0 :=
    addPermanent
      (addPermanent (addPermanent (addPermanent g4 bear p1 p1) bear p0 p0) leyADef p0 p0)
      leyBDef p0 p0
  let flJail := (gFl0.permanentsOf p1)[0]!
  let flVic := (gFl0.permanentsOf p0).find? (fun (o : GameObject) => o.name == bear.name) |>.get!
  let flLeyA := (gFl0.permanentsOf p0).find? (fun (o : GameObject) => o.name == leyADef.name) |>.get!.id
  let flLeyB := (gFl0.permanentsOf p0).find? (fun (o : GameObject) => o.name == leyBDef.name) |>.get!.id
  let flRidA : ReplacementId := { kind := .entersWithExtraCounters, object := some flLeyA, counterKind := some .plusOnePlusOne }
  let flRidB : ReplacementId := { kind := .entersWithExtraCounters, object := some flLeyB, counterKind := some .plusOnePlusOne }
  let flBid : BatchId := ⟨920⟩
  let gFlBase :=
    addPermanent
      (((gFl0.exileUntilSourceLeaves (some flJail.id) flVic (cause := some testCause)).createEffect
        (.replacement {
          id := flRidA, source := some flLeyA, controller := some p0, affectedPlayer := p0,
          kind := .entersWithExtraCounters none .plusOnePlusOne 1 }) (cause := some testCause)).createEffect
        (.replacement {
          id := flRidB, source := some flLeyB, controller := some p0, affectedPlayer := p0,
          kind := .entersWithExtraCounters none .plusOnePlusOne 2 }) (cause := some testCause))
      zeroDef p0 p0
  let gFlLeft := gFlBase.record (GameEvent.playerLeftGame gFlBase.turnNumber p1 (cause := some (.gameRule .playerLeftGame)))
  let flExiledId := (gFlLeft.objects.filter (fun (o : GameObject) => o.zone == .exile && o.owner == p0))[0]!.id
  let gFlPaused :=
    gFlLeft.changes #[
      .pushContinuationFrame {},
      .pauseBatch flBid (some testCause) none (some {
        objects := gFlLeft.objects, players := gFlLeft.players, effects := gFlLeft.activeEffects,
        pending := .chooseReplacement p1 #[], stack := gFlLeft.stack }),
      .queueLinkedExile #[flExiledId],
      .pushTask (.work (.closeBatch flBid gFlLeft.events.size)) ]
  let gFlSba1 := gFlPaused.checkSBA
  let gFlSbaDone := mustApply gFlSba1 p0 (.chooseReplacement flRidA)
  let preSbaFlushChainsCheckSbaOk :=
    gFlSba1.sbaPaused &&
    (gFlSba1.permanentsOf p0).any (fun (o : GameObject) => o.name == zeroDef.name) &&
    !(gFlSbaDone.permanentsOf p0).any (fun (o : GameObject) => o.name == zeroDef.name)
  -- 2d(ii) `finishAndGrantPriority p1` preserves `.driver (.receivePriority p1)` when drain opens `.chooseLegend`:
  let legDef : CardDef := { bear with name := "P37i2 Legend", supertypes := #[.legendary] }
  let gFg0 := addPermanent (addPermanent g4 legDef p0 p0) legDef p0 p0
  let legs := gFg0.permanentsOf p0
  let gFg1 :=
    (gFg0.changes #[
      .pushContinuationFrame {},
      .pushTask (.sbaFixpoint {}) ]).finishAndGrantPriority p1
  let gFgKept := mustApply gFg1 p0 (.keepLegend legs[0]!.id)
  let finishGrantLegendPrioOk :=
    (match gFg1.pending with | .chooseLegend q _ _ => q == p0 | _ => false) &&
    gFg1.queuedPriorityRecipient? == some p1 &&
    gFgKept.priority == p1
  -- 2d(iii) `afterWardResolved` chains `.driver .afterWard` below `.sbaFixpoint` when draining opens `.chooseLegend`:
  let gWd0 := addPermanent (addPermanent g4 legDef p0 p0) legDef p0 p0
  let wdLegs := gWd0.permanentsOf p0
  let gWd1 :=
    (gWd0.changes #[
      .pushContinuationFrame {},
      .pushTask (.work (.gainLife p0 4 (some testCause))),
      .pushTask (.sbaFixpoint {}) ]).afterWardResolved
  let gWdKept := mustApply gWd1 p0 (.keepLegend wdLegs[0]!.id)
  let afterWardLegendOk :=
    (match gWd1.pending with | .chooseLegend q _ _ => q == p0 | _ => false) &&
    gWdKept.pending == Pending.none &&
    (gWdKept.player p0).life == (24 : Int)
  mustHold "2d.preSbaFlushChainsCheckSba" preSbaFlushChainsCheckSbaOk &&
  mustHold "2.replay" (replayOk #[gFlSba1]) &&
  mustHold "2.replay" (replayOk #[gFlSbaDone]) &&
  mustHold "2d.finishGrantLegendPrio" finishGrantLegendPrioOk &&
  mustHold "2.replay" (replayOk #[gFg1]) &&
  mustHold "2.replay" (replayOk #[gFgKept]) &&
  mustHold "2d.afterWardLegend" afterWardLegendOk &&
  mustHold "2.replay" (replayOk #[gWd1]) &&
  mustHold "2.replay" (replayOk #[gWdKept])

end Part7G6

end Phase37Item2EventAlignment

end Mtg.Engine.EventTests
