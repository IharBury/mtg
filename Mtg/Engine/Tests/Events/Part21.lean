import Mtg.Engine.Tests.Events.Common

namespace Mtg.Engine.EventTests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Game
open Mtg.Engine.Tests

/-! ### Phase 55 Item 1: Task-stack priority & deferral-tail parity, `finishAndGrantPriority`
post-drain priority preservation, `afterWard`, runtime continuation ordering (`becomeCast`,
`completeTurnFaceUp`, `Decisions.putCardsOnBottom`), SBA `.chooseLegend` preservation,
`.receivePriority`, mana-ability / `restorePending` leaves, and concede SBA handling -/
section Phase55Item1EventAlignment

namespace Part21G1

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def p3 : PlayerId := ⟨3⟩

private def g4 :=
  (miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })).change
    (.addPlayer { id := p3, name := "Jace" })

private def legBearDef : CardDef := { bear with name := "P55i1 LegBear", supertypes := #[.legendary] }

#guard
  -- 1a(i). Pure post-log work frames alongside `.driver (.receivePriority p2 .full)` / `.driver .finishResolution`,
  --        plus newly opened `.chooseReplacement` pausing cleanly above `.driver (.receivePriority p2 .full)`:
  let logTail1 : WorkStep := .logMessage "tail"
  let logTail2 : WorkStep := .finishPostStep (.logCreatedTokensSummary p0 0)
  let gSeqRecvLogRun :=
    (g4.changes #[
      .pushTask (.work logTail1),
      .pushTask (.driver (.receivePriority p2 .full))
    ]).runUntilIdleOrPrompt 0
  let gSeqFrcLogRun :=
    (g4.changes #[
      .pushContinuationFrame {},
      .pushTask (.work logTail2),
      .pushTask (.driver (.receivePriority p2 .full)),
      .pushTask (.driver .finishResolution)
    ]).runUntilIdleOrPrompt 0
  let seqEventHelpersOk :=
    gSeqRecvLogRun.pending == .none &&
    gSeqRecvLogRun.priority == p2 &&
    gSeqRecvLogRun.tasks.isEmpty &&
    gSeqRecvLogRun.log.back? == some "tail" &&
    gSeqFrcLogRun.pending == .none &&
    gSeqFrcLogRun.priority == p2 &&
    gSeqFrcLogRun.tasks.isEmpty
  -- Newly opened `.chooseReplacement` inside `[.driver (.receivePriority p2 .full), .work moveDieWork]`
  -- pauses cleanly on `.chooseReplacement p0` and grants priority to `p2` once resolved:
  let headWolfDef : CardDef := {
    bear with name := "P55i1 HeadWolf", staticAbilities := #[.exileOppDeathCreateWolf]
  }
  let gRepSeq0 := addPermanent (addPermanent g4 bear p0 p0) headWolfDef p1 p1
  let repBearId := (gRepSeq0.permanentsOf p0)[0]!.id
  let gRepSeq1 := gRepSeq0.recordPutCounters repBearId .finality 1 (some p0) (cause := some testCause)
  let moveDieWork : WorkStep :=
    .move repBearId (.graveyard p0) none (some .destroy) none false false false none false false false #[] (some .bottom) 0 true none none none none true none #[] (some testCause)
  let gRepSeqPaused :=
    (gRepSeq1.changes #[
      .pushTask (.driver (.receivePriority p2 .full)),
      .pushTask (.work moveDieWork)
    ]).runUntilIdleOrPrompt 0
  let repChoice0? :=
    match gRepSeqPaused.pending with
    | .chooseReplacement _ cs => cs[0]?
    | _ => none
  let gRepSeqDone :=
    match repChoice0? with
    | some c0 => mustApply gRepSeqPaused p0 (.chooseReplacement c0)
    | none => gRepSeqPaused
  let seqOpenRepOk :=
    (match gRepSeqPaused.pending with | .chooseReplacement q cs => q == p0 && cs.size == 2 | _ => false) &&
    gRepSeqPaused.queuedPriorityRecipient? == some p2 &&
    gRepSeqDone.pending == .none &&
    gRepSeqDone.priority == p2 &&
    gRepSeqDone.tasks.isEmpty
  mustHold "1a_seqEventHelpers" seqEventHelpersOk &&
  mustHold "1.replay" (replayOk #[gSeqRecvLogRun]) &&
  mustHold "1.replay" (replayOk #[gSeqFrcLogRun]) &&
  mustHold "1a_seqOpenRep" seqOpenRepOk &&
  mustHold "1.replay" (replayOk #[gRepSeqPaused]) &&
  mustHold "1.replay" (replayOk #[gRepSeqDone])

#guard
  -- 1a(ii). Proposal reversal via `.resumeProposalCostAfterLeave` unwinds `.proposalScope`
  --         and restores outer `.driver (.receivePriority p3 .full)` vs `[.driver (.receivePriority p2 .full), .driver .finishResolution]`:
  let sorc1Def : CardDef := {
    name := "P55i1 Sorc1"
    manaCost := ManaCost.ofGeneric 1
    types := #[.sorcery]
    spellAbility := some { effect := Effect.gainLife 2 }
  }
  let revCostWork : WorkStep :=
    .finishPostStep (.resumeProposalCostAfterLeave p0 (.resolutionChoice p0 (.payProposalCost ⟨0⟩ .discardCard)))
  let gRevBaseP3 :=
    (insertObject (addPermanent (emptyHand g4 p0) forest p0 p0) sorc1Def p0 (.hand p0)).pushTask
      (.driver (.receivePriority p3 .full))
  let tmpForestP3Id := (gRevBaseP3.permanentsOf p0)[0]!.id
  let gRevCastP3 := mustApply gRevBaseP3 p0 (.cast (gRevBaseP3.player p0).hand.back!)
  let (gRevNoLandP3, _) := gRevCastP3.move tmpForestP3Id .exile none (cause := some testCause)
  let gSeqRevP3Run :=
    ((gRevNoLandP3.change (.pending .none)).pushTask (.work revCostWork)).runUntilIdleOrPrompt 0
  let gRevBaseFc :=
    (insertObject (addPermanent (emptyHand g4 p0) forest p0 p0) sorc1Def p0 (.hand p0)).changes #[
      .pushContinuationFrame {},
      .pushTask (.driver (.receivePriority p2 .full)),
      .pushTask (.driver .finishResolution)
    ]
  let tmpForestFcId := (gRevBaseFc.permanentsOf p0)[0]!.id
  let gRevCastFc := mustApply gRevBaseFc p0 (.cast (gRevBaseFc.player p0).hand.back!)
  let (gRevNoLandFc, _) := gRevCastFc.move tmpForestFcId .exile none (cause := some testCause)
  let gSeqRevFcRun :=
    ((gRevNoLandFc.change (.pending .none)).pushTask (.work revCostWork)).runUntilIdleOrPrompt 0
  let seqReversalThreadingOk :=
    gSeqRevP3Run.pending == .none &&
    gSeqRevP3Run.proposedSpell.isNone &&
    !gSeqRevP3Run.hasProposalScope &&
    gSeqRevP3Run.priority == p3 &&
    gSeqRevFcRun.pending == .none &&
    gSeqRevFcRun.proposedSpell.isNone &&
    !gSeqRevFcRun.hasProposalScope &&
    gSeqRevFcRun.priority == p2
  -- 1a(iii). `finishAndGrantPriority` post-drain priority preservation:
  -- Draining `.work (.finishPostCast p1 true)` opens `.chooseLegend p0` while queueing `.driver (.receivePriority p1 .afterSba)`;
  -- calling `finishAndGrantPriority p2` afterwards must NOT overwrite `p1` with `p2`!
  let gPostDrainPrio0 :=
    (addPermanent (addPermanent g4 legBearDef p0 p0) legBearDef p0 p0).changes #[
      .pushContinuationFrame {},
      .pushTask (.work (.finishPostCast p1 true))
    ]
  let gPostDrainPrioPaused := gPostDrainPrio0.runUntilIdleOrPrompt 0
  let gPostDrainPrio1 := gPostDrainPrioPaused.finishAndGrantPriority p2
  let postDrainPrioOk :=
    (match gPostDrainPrio1.pending with | .chooseLegend q _ _ => q == p0 | _ => false) &&
    gPostDrainPrio1.queuedPriorityRecipient? == some p1
  -- 1a(iv). `Decisions.putCardsOnBottom` drains outer `.driver (.receivePriority p3 .full)`
  --         when `mulliganToBottom` is empty:
  let gBot0 :=
    (insertObject (emptyHand g4 p0) bear p0 (.hand p0)).changes #[
      .pending (.putOnBottom p0 1),
      .pushContinuationFrame {},
      .pushTask (.driver (.receivePriority p3 .full))
    ]
  let botCardId := (gBot0.player p0).hand[0]!
  let gBot1 := mustApply gBot0 p0 (.putOnBottom #[botCardId])
  let putBottomOk :=
    gBot1.pending == .none &&
    gBot1.priority == p3 &&
    gBot1.tasks.isEmpty
  -- 1b(i). `.sbaFixpoint` processes pending player loss and preserves fresh `.chooseLegend` prompt:
  let gLegSba0 :=
    (addPermanent (addPermanent g4 legBearDef p0 p0) legBearDef p0 p0).record
      (GameEvent.playerLost g4.turnNumber p2 .lifeZeroOrLess)
  let gLegSbaRun := (gLegSba0.pushTask (.sbaFixpoint {})).runUntilIdleOrPrompt 0
  let freshLegendPreservedOk :=
    (gLegSbaRun.player p2).leftTheGame &&
    (match gLegSbaRun.pending with | .chooseLegend q nm ids => q == p0 && nm == legBearDef.name && ids.size == 2 | _ => false)
  mustHold "1a_seqReversalThreading" seqReversalThreadingOk &&
  mustHold "1.replay" (replayOk #[gSeqRevP3Run]) &&
  mustHold "1.replay" (replayOk #[gSeqRevFcRun]) &&
  mustHold "1a_postDrainPrio" postDrainPrioOk &&
  mustHold "1.replay" (replayOk #[gPostDrainPrio1]) &&
  mustHold "1a_putBottom" putBottomOk &&
  mustHold "1.replay" (replayOk #[gBot1]) &&
  mustHold "1b_freshLegendPreserved" freshLegendPreservedOk &&
  mustHold "1.replay" (replayOk #[gLegSbaRun])

#guard
  let zeroInstDef : CardDef := {
    name := "P55i1 ZeroInst"
    manaCost := ManaCost.zero
    types := #[.instant]
    spellAbility := some { effect := Effect.gainLife 1 }
  }
  -- 1b(ii). Outer `.driver (.receivePriority p2 .full)` wins after inner `.receivePriority p1`,
  --         and `receivePriority p1` reopens deferred `pendingMayCastFromExile` before granting priority:
  let gRecvOuter0 :=
    g4.changes #[
      .pushContinuationFrame {},
      .pushTask (.driver (.receivePriority p2 .full)),
      .pushTask (.driver (.receivePriority p1 .full))
    ]
  let gRecvOuterRun := gRecvOuter0.runUntilIdleOrPrompt 0
  let gRecvNoEntryEx0 := insertObject g4 zeroInstDef p0 .exile
  let exCardId := (gRecvNoEntryEx0.objects.filter (·.zone == .exile)).back!.id
  let gRecvImplicitNoEntry :=
    gRecvNoEntryEx0.changes #[
      .pushContinuationFrame {},
      .pendingMayCastFromExile (some (p0, #[exCardId], 1))
    ]
  let gRecvImplicitRun := gRecvImplicitNoEntry.receivePriority p1
  let receivePriorityParityOk :=
    gRecvOuterRun.pending == .none &&
    gRecvOuterRun.priority == p2 &&
    gRecvOuterRun.tasks.isEmpty &&
    gRecvImplicitRun.pending == .resolutionChoice p0 (.castDuringResolution (.exileCasts #[exCardId] 1)) &&
    gRecvImplicitRun.queuedPriorityRecipient? == some p1
  -- 1b(iii). Mana-ability `.runModalManaEffect` (opens prompt), `.dealDamageToPlayer`, and `.endProposalAction`:
  let gModalMana0 := addPermanent g4 bear p0 p0
  let modalSrcId := (gModalMana0.permanentsOf p0)[0]!.id
  let modalPromptEff : Effect := {
    body := .optional .you none (Effect.gainLife 1).body .noop
  }
  let gModalManaRun :=
    (gModalMana0.changes #[
      .pushTask (.driver (.receivePriority p2 .full)),
      .pushTask (.work (.runModalManaEffect p0 modalSrcId modalPromptEff))
    ]).runUntilIdleOrPrompt 0
  let gPainDmgRun :=
    ((g4.change (.priority p3)).pushTask (.work (.dealDamageToPlayer p1 2 none false (some testCause)))).runUntilIdleOrPrompt 0
  let gEndPropActRun :=
    ((g4.change (.priority p3)).pushTask (.work (.endProposalAction false))).runUntilIdleOrPrompt 0
  let manaProbesOk :=
    (match gModalManaRun.pending with | .resolutionChoice q (.chooseBool ..) => q == p0 | _ => false) &&
    gModalManaRun.queuedPriorityRecipient? == some p2 &&
    gPainDmgRun.pending == .none &&
    gPainDmgRun.tasks.isEmpty &&
    gPainDmgRun.priority == p3 &&
    (gPainDmgRun.player p1).life == (g4.player p1).life - 2 &&
    gEndPropActRun.pending == .none &&
    gEndPropActRun.tasks.isEmpty &&
    gEndPropActRun.priority == p3
  mustHold "1b_receivePriorityParity" receivePriorityParityOk &&
  mustHold "1.replay" (replayOk #[gRecvOuterRun]) &&
  mustHold "1.replay" (replayOk #[gRecvImplicitRun]) &&
  mustHold "1b_manaProbes" manaProbesOk &&
  mustHold "1.replay" (replayOk #[gModalManaRun]) &&
  mustHold "1.replay" (replayOk #[gPainDmgRun]) &&
  mustHold "1.replay" (replayOk #[gEndPropActRun])

#guard
  let ridA : ReplacementId := { kind := .replaceDraw, player := some p0 }
  let ridB : ReplacementId := { kind := .replaceDraw, player := some p1 }
  -- 1b(iv). `WorkStep.restorePending` library-placement choice runs connive on the interp frame (opens discard prompt):
  let gTrick0 := mustApply (addPermanent (insertObject g4 bear p0 (.library p0)) bear p0 p0) p2 .concede
  let trickBearId := (gTrick0.permanentsOf p0)[0]!.id
  let trickRestoreWork : WorkStep :=
    .restorePending (.resolutionChoice p2
      (.chooseOption (.mode (.interp true "second from the top" (some trickBearId) false 0 (some p0))
        #[0, 1] "choose second from the top (mode 1) or bottom (mode 2)")))
  let gTrickRun :=
    (gTrick0.changes #[
      .pushTask (.driver (.receivePriority p1 .full)),
      .pushTask (.interp {
        ctx := { controller := p0, targets := #[Target.permanent trickBearId] }
        queue := #[]
        stack := #[.seqRest #[.player (.connive (.target 0))] 0, .chooseBranch #[.noop, .noop] true]
      }),
      .pushTask (.work trickRestoreWork)
    ]).runUntilIdleOrPrompt 0
  let trickProbeOk :=
    gTrickRun.pending != .none &&
    gTrickRun.queuedPriorityRecipient? == some p1
  -- 1b(v). Concede tail pauses on `.chooseLegend` and grants `savedPriority` once resolved:
  let gConcedeLeg0 := addPermanent (addPermanent g4 legBearDef p0 p0) legBearDef p0 p0
  let gConcedeLegRun := gConcedeLeg0.runConcedeTail { savedPriority := some p1 }
  let legKeepId := (gConcedeLeg0.permanentsOf p0)[0]!.id
  let gConcedeLegDone := mustApply gConcedeLegRun p0 (.keepLegend legKeepId)
  let concedeLegendStopsOk :=
    (match gConcedeLegRun.pending with | .chooseLegend q nm ids => q == p0 && nm == legBearDef.name && ids.size == 2 | _ => false) &&
    gConcedeLegRun.hasControlOwner &&
    gConcedeLegDone.pending == .none &&
    gConcedeLegDone.priority == p1
  -- 1b(vi). `finishPostCast` with `grantPriority := false` on `.chooseReplacement` does not queue a priority grant:
  let gRepNonSettle :=
    g4.changes #[
      .pushContinuationFrame {},
      .pending (.chooseReplacement p0 #[ridA, ridB])
    ]
  let gRepNonSettleRun := gRepNonSettle.finishPostCast p0 (grantPriority := false)
  let postCastNonSettleOk :=
    gRepNonSettleRun.pending == .chooseReplacement p0 #[ridA, ridB] &&
    !gRepNonSettleRun.hasControlOwner &&
    gRepNonSettleRun.tasks.isEmpty
  mustHold "1b_trickProbe" trickProbeOk &&
  mustHold "1.replay" (replayOk #[gTrickRun]) &&
  mustHold "1b_concedeLegendStops" concedeLegendStopsOk &&
  mustHold "1.replay" (replayOk #[gConcedeLegRun]) &&
  mustHold "1.replay" (replayOk #[gConcedeLegDone]) &&
  mustHold "1b_postCastNonSettle" postCastNonSettleOk &&
  mustHold "1.replay" (replayOk #[gRepNonSettleRun])

end Part21G1

end Phase55Item1EventAlignment

/-! ### Phase 55 Item 2: `hasPlayFromExileLoggedInSlice` multi-group & `startIdx`-scoped
`loggedInSlice`, `Concede.stepConcedeTail` SBA-loser `.playFromExile` logs,
`emitExpiredPlayFromExileLogs` pre-priority-grant ordering, `runEndControlExileLoop` `priorCont?`
ordering, multi-move / SBA / turn `deferPlayFromExileLogs` threading, and `.control`-expiry
reconciliation in `restoreControlUntilSourceLeaves` / `expireWhileSourceEffects` / `expireEffectById` -/
section Phase55Item2EventAlignment

namespace Part21G2

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def p3 : PlayerId := ⟨3⟩

private def g4 :=
  (miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })).change
    (.addPlayer { id := p3, name := "Jace" })

#guard
  -- 2a(i). Authoritative `pendingPfeCheck` deduplication & reactivation:
  --        (a) Expiring two same-named exiled cards emits two expiry logs and flushes `pendingPfeCheck`,
  --            so a subsequent `flushPendingPfeCheck` adds 0 duplicates and a 3rd same-named card logs cleanly;
  --        (b) Re-granting and re-expiring a permission on `idA` logs again without false suppression.
  let gEx3 := insertObject (insertObject (insertObject g4 bear p0 .exile) bear p0 .exile) bear p0 .exile
  let exIds := (gEx3.objects.filter (·.zone == .exile)).map (·.id)
  let idA := exIds[0]!
  let idB := exIds[1]!
  let idC := exIds[2]!
  let bearExpMsg := s!"{bear.name} can no longer be played from exile"
  let countBearExpLogs (g : Game) := (g.log.filter (· == bearExpMsg)).size
  let gExGrp1 :=
    (gEx3.createEffect (.permission (some p0) (.playFromExile idA { player := p0 }) .untilEndOfTurn)
      (cause := some testCause)).createEffect
      (.permission (some p0) (.playFromExile idB { player := p0 }) .untilEndOfTurn)
      (cause := some testCause)
  let eidA := gExGrp1.activeEffects[gExGrp1.activeEffects.size - 2]!.1
  let eidB := gExGrp1.activeEffects[gExGrp1.activeEffects.size - 1]!.1
  let gExGrp2 :=
    (gExGrp1.expireEffectById eidA (cause := some testCause)).expireEffectById eidB (cause := some testCause)
  let gExGrp2Check := gExGrp2.flushPendingPfeCheck
  let gExGrp3 :=
    gExGrp2.createEffect (.permission (some p0) (.playFromExile idC { player := p0 }) .untilEndOfTurn)
      (cause := some testCause)
  let eidC := gExGrp3.activeEffects.back!.1
  let gExGrp4 := gExGrp3.expireEffectById eidC (cause := some testCause)
  -- Second expiry of `idA` must NOT be suppressed by its earlier expiry log:
  let gExReact1 :=
    gExGrp4.createEffect (.permission (some p0) (.playFromExile idA { player := p0 }) .untilEndOfTurn)
      (cause := some testCause)
  let eidA2 := gExReact1.activeEffects.back!.1
  let gExReact2 := gExReact1.expireEffectById eidA2 (cause := some testCause)
  let hasLoggedDedupOk :=
    countBearExpLogs gExGrp2 == 2 &&
    countBearExpLogs gExGrp2Check == 2 &&
    countBearExpLogs gExGrp4 == 3 &&
    countBearExpLogs gExReact2 == 4
  -- 2a(ii). Overlapping `.playFromExile` permissions: expiring one while another remains keeps `emitExId`
  --         playable (0 logs), and while paused on `.chooseReplacement`, `pendingPfeCheck` retains `emitExId`
  --         across `flushPendingPfeCheck (keepStillPlayable := true)` until resumed and no longer playable:
  let gEmit0 := insertObject g4 bear p0 .exile
  let emitExId := (gEmit0.objects.filter (·.zone == .exile)).back!.id
  let gEmitPerm :=
    (gEmit0.createEffect (.permission (some p0) (.playFromExile emitExId { player := p0 }) .untilEndOfTurn)
      (cause := some testCause)).createEffect
      (.permission (some p0) (.playFromExile emitExId { player := p0 }) .untilEndOfTurn)
      (cause := some testCause)
  let emitEid1 := gEmitPerm.activeEffects[gEmitPerm.activeEffects.size - 2]!.1
  let emitEid2 := gEmitPerm.activeEffects.back!.1
  let gEmitPaused :=
    (gEmitPerm.changes #[
      .pushContinuationFrame {},
      .pushTask (.driver (.receivePriority p1 .full)),
      .pending (.chooseReplacement p0 #[])
    ]).expireEffectById emitEid2 (cause := some testCause)
  let gEmitDeferred := gEmitPaused.flushPendingPfeCheck (keepStillPlayable := true)
  let gEmitCleared :=
    ((gEmitDeferred.change (.pending .none)).expireEffectById emitEid1 (cause := some testCause)).flushPendingPfeCheck
  let emitPrePrioOk :=
    countBearExpLogs gEmitDeferred == 0 &&
    gEmitDeferred.pendingPfeCheck.contains emitExId &&
    countBearExpLogs gEmitCleared == 1 &&
    gEmitCleared.pendingPfeCheck.isEmpty
  -- 2a(iii). `Concede.stepConcedeTail` emits `.playFromExile` expiry log for SBA-losing player:
  let gConSba0 := insertObject (addPermanent g4 bear p2 p2) bear p0 .exile
  let conSbaSrcId := (gConSba0.permanentsOf p2)[0]!.id
  let conSbaExId := (gConSba0.objects.filter (·.zone == .exile)).back!.id
  let gConSba1 :=
    (gConSba0.createEffect
      (.permission (some p0) (.playFromExile conSbaExId { player := p0 }) (.whileSourceOnBattlefield conSbaSrcId))
      (cause := some testCause)).loseLife p2 20
  let gConSbaDone := mustApply gConSba1 p1 .concede
  let conSbaLogOk :=
    (gConSbaDone.player p1).leftTheGame &&
    (gConSbaDone.player p2).leftTheGame &&
    gConSbaDone.log.contains bearExpMsg
  mustHold "2a_hasPlayFromExileLoggedDedup" hasLoggedDedupOk &&
  mustHold "2.replay" (replayOk #[gExGrp4]) &&
  mustHold "2.replay" (replayOk #[gExReact2]) &&
  mustHold "2a_emitPrePrioPlacement" emitPrePrioOk &&
  mustHold "2.replay" (replayOk #[gEmitDeferred]) &&
  mustHold "2a_finishConcedeSbaLoserLog" conSbaLogOk &&
  mustHold "2.replay" (replayOk #[gConSbaDone])

#guard
  -- 2b(i). `Core.restoreControlUntilSourceLeaves` emits `"returns to <player>'s control"` BEFORE CR 800.4c
  --        exile reconciliation without duplicating return logs:
  let gCtrlOrd0 := addPermanent (addPermanent (addPermanent g4 bear p0 p0) bear p1 p1) bear p2 p2
  let srcP0Id := (gCtrlOrd0.permanentsOf p0)[0]!.id
  let tgtP1Id := (gCtrlOrd0.permanentsOf p1)[0]!.id
  let tgtP2Id := (gCtrlOrd0.permanentsOf p2)[0]!.id
  let gCtrlOrd1 :=
    ((gCtrlOrd0.createEffect
      (.layered (.objects #[tgtP1Id]) (.control p2) (.whileSourceOnBattlefield srcP0Id))
      (cause := some testCause)).createEffect
      (.layered (.objects #[tgtP2Id]) (.control p0) (.whileSourceOnBattlefield tgtP1Id))
      (cause := some testCause))
  let logBefore := gCtrlOrd1.log.size
  let (gCtrlOrd2, _) := gCtrlOrd1.move srcP0Id (.graveyard p0) none (cause := some testCause)
  let newLogs := gCtrlOrd2.log.extract logBefore gCtrlOrd2.log.size
  let returnLogCount :=
    (newLogs.filter (fun s => s.endsWith s!"returns to {(gCtrlOrd2.player p1).name}'s control")).size
  let restoreControlOrderOk :=
    gCtrlOrd2.controlledBy (gCtrlOrd2.object! tgtP1Id) p1 &&
    returnLogCount == 1
  -- 2b(ii). `Core.expireEffectById` on a `.control` effect with `reconcileControl := true` reconciles CR 701.54a
  --         `.ringBearer` loss (not only combat removal):
  let gRing0 := addPermanent g4 bear p0 p0
  let ringBearId := (gRing0.permanentsOf p0)[0]!.id
  let gRing1a := gRing0.createEffect (.control ringBearId p1) (cause := some testCause)
  let ctrlEid := gRing1a.activeEffects.back!.1
  let gRing1 :=
    gRing1a.record
      (GameEvent.designation gRing1a.turnNumber (gRing1a.snapshot (gRing1a.object! ringBearId))
        .ringBearer true (cause := testCause))
  let gRing2 := gRing1.expireEffectById ctrlEid (cause := some testCause) (reconcileControl := true)
  let expireControlRingOk :=
    (gRing1.player p1).ringBearerId == some ringBearId &&
    gRing2.controlledBy (gRing2.object! ringBearId) p0 &&
    (gRing2.player p1).ringBearerId == none
  mustHold "2b_restoreControlReturnLogOrder" restoreControlOrderOk &&
  mustHold "2.replay" (replayOk #[gCtrlOrd2]) &&
  mustHold "2b_expireEffectByIdControlReconcile" expireControlRingOk &&
  mustHold "2.replay" (replayOk #[gRing2])

end Part21G2

end Phase55Item2EventAlignment

/-! ### Phase 55 Item 3: `evalTriggerCond` & `viewHasDesignation` LKI, protection blocking &
player damage & concrete Layer-6 resolution, Layer-7 `liveObjectHasExtraKeyword` parity,
`lkiCombatWindow` & `.permanentLeftBattlefield` `ceasedToExist`, Layer-5 color CDAs &
`spellFaceView` CDAs, `.otherSpellsManaValueThisTurn` `ownFallback` parity, `actualPrintedManaCost?`
MDFC/prepare & `coreSorceryTimingOk`, and copied-spell target LKI -/
section Phase55Item3EventAlignment

namespace Part21G3

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def g0 := miniAfterDraw

-- 3a(ii). `Core.canBlock` CR 702.16f protection & `Damage.replaceDamage` CR 702.16e player protection:
private def redGoblinDef : CardDef := {
  creature "P55i3 RedGoblin" { symbols := #[.colored .red] } #[.goblin] 2 2 with
  types := #[.creature]
}

#guard
  -- 3a(i). `Core.evalTriggerCond` checks `o.isLkiSnapshot` first & preserves `wasPreparedAtDeparture`,
  --        and `EvalExpr.viewHasDesignation` handles `.lki _ / .prepared`:
  let gPrep0 := addPermanent g0 bear p0 p0
  let prepId := (gPrep0.permanentsOf p0)[0]!.id
  let gPrepLive :=
    gPrep0.record
      (GameEvent.designation gPrep0.turnNumber (gPrep0.snapshot (gPrep0.object! prepId))
        .prepared true (cause := testCause))
  let lkiNotPrep : GameObject :=
    { gPrepLive.object! prepId with
      status := { (gPrepLive.object! prepId).status with prepared := false }
      isLkiSnapshot := true }
  let (gPrepLeft, _) := gPrepLive.move prepId (.graveyard p0) none (cause := some testCause)
  let isPrepCond : Condition := .forAll .this (.hasDesignation .prepared)
  let lkiView : ObjectView := .lki (gPrepLive.snapshot (gPrepLive.object! prepId))
  let evalTrigAndDesigOk :=
    -- Explicit `isLkiSnapshot` is NOT overridden by live prepared permanent:
    !gPrepLive.evalTriggerCond p0 (some lkiNotPrep) none isPrepCond &&
    -- Departed prepared permanent's live-miss LKI fallback preserves `.prepared`:
    gPrepLeft.evalTriggerCond p0 (some { gPrepLive.object! prepId with status := {} }) none isPrepCond &&
    -- `viewHasDesignation` checks `wasPreparedAtDeparture` for `.lki`:
    EvalExpr.evalObjectPred gPrepLeft { controller := p0 } lkiView (.hasDesignation .prepared)
  let protRedBearDef : CardDef := {
    bear with
    name := "P55i3 ProtRedBear"
    keywords := #[.protection (.color (.literal .red))]
  }
  let protPlayerRedDef : CardDef := {
    name := "P55i3 RedWard"
    types := #[.enchantment]
    staticAbilities := #[.ruleModifying none (.player (.protectionFrom .you (.color (.literal .red))))]
  }
  let gProt0 := addPermanent (addPermanent g0 protRedBearDef p0 p0) redGoblinDef p1 p1
  let atkProt := (gProt0.permanentsOf p0)[0]!
  let blkRed := (gProt0.permanentsOf p1)[0]!
  let gPlayerProt0 := addPermanent (addPermanent g0 protPlayerRedDef p0 p0) redGoblinDef p1 p1
  let redSrc := (gPlayerProt0.permanentsOf p1)[0]!
  let gPlayerProtDmg := gPlayerProt0.dealDamageToPlayer p0 3 (source := some redSrc) (cause := some testCause)
  let protBlockAndPlayerDmgOk :=
    !gProt0.canBlock blkRed atkProt &&
    (gPlayerProtDmg.player p0).life == (gPlayerProt0.player p0).life
  mustHold "3a_evalTriggerCondAndViewHasDesignation" evalTrigAndDesigOk &&
  mustHold "3.replay" (replayOk #[gPrepLeft]) &&
  mustHold "3a_protBlockAndPlayerDmg" protBlockAndPlayerDmgOk &&
  mustHold "3.replay" (replayOk #[gPlayerProtDmg])

#guard
  -- 3a(iii). Concrete Layer-6 `.protection .chosenCardType` & `.protection (.color .chosenOnSource)`:
  --          `em1` (instant) stripped by Layer-6 ability removal, then `em2` (sorcery) grants
  --          `.protection .chosenCardType` -> permanent has protection from sorcery ONLY (not leaked instant)!
  let grantProtChosenTypeDef : CardDef := {
    name := "P55i3 ProtTypeGrant"
    types := #[.enchantment]
    staticAbilities := #[
      .continuous none { zones := .battlefield, pred := .all #[.hasType .creature, .controlledBy .you] }
        (.grantKeywords #[.protection .chosenCardType])
    ]
  }
  let grantProtChosenColorDef : CardDef := {
    name := "P55i3 ProtColorGrant"
    types := #[.enchantment]
    staticAbilities := #[
      .continuous none { zones := .battlefield, pred := .all #[.hasType .creature, .controlledBy .you] }
        (.grantKeywords #[.protection (.color .chosenOnSource)])
    ]
  }
  let instCardDef : CardDef := { name := "P55i3 Inst", types := #[.instant] }
  let sorcCardDef : CardDef := { name := "P55i3 Sorc", types := #[.sorcery] }
  let (gL6Prot0a, em1) := g0.allocObject grantProtChosenTypeDef p0 .battlefield (some p0) { chosenCardType := some .instant }
  let (gL6Prot0b, _) := gL6Prot0a.allocObject grantProtChosenTypeDef p0 .battlefield (some p0) { chosenCardType := some .sorcery }
  let gL6Prot1 := addPermanent gL6Prot0b bear p0 p0
  let targetBearId := (gL6Prot1.permanentsOf p0).find? (·.name == bear.name) |>.get!.id
  -- Strip `em1`'s abilities via Layer-6 continuous effect:
  let gL6Prot2 :=
    gL6Prot1.createEffect
      (.layered (.objects #[em1.id]) (.abilities {} .all) .indefinite)
      (cause := some testCause)
  let gL6ProtInst := insertObject gL6Prot2 instCardDef p1 .stack
  let gL6ProtSorc := insertObject gL6Prot2 sorcCardDef p1 .stack
  let instObj := (gL6ProtInst.objects.filter (·.zone == .stack)).back!
  let sorcObj := (gL6ProtSorc.objects.filter (·.zone == .stack)).back!
  -- Granting source's `chosenColor` (not target's `chosenColor`):
  let (gL6Col0a, _) := g0.allocObject grantProtChosenColorDef p0 .battlefield (some p0) { chosenColor := some .red }
  let (gL6Col0b, colBear) := gL6Col0a.allocObject bear p0 .battlefield (some p0) { chosenColor := some .blue }
  let gL6Col1 := addPermanent gL6Col0b redGoblinDef p1 p1
  let concreteL6ProtOk :=
    !gL6ProtInst.protectedFrom (gL6ProtInst.object! targetBearId) instObj &&
    gL6ProtSorc.protectedFrom (gL6ProtSorc.object! targetBearId) sorcObj &&
    gL6Col1.protectedFrom (gL6Col1.object! colBear.id) (gL6Col1.permanentsOf p1)[0]! &&
    grantProtChosenTypeDef.hasProtectionFromChosenCardType
  -- 3a(iv). Layer-7 `liveObjectHasExtraKeyword` parity for `.hasKeyword (.param .equip)`:
  let grantEquipAndBuffDef : CardDef := {
    name := "P55i3 EquipL6L7"
    types := #[.enchantment]
    staticAbilities := #[
      .continuous none { zones := .battlefield, pred := .all #[.hasType .artifact, .controlledBy .you] }
        (.grantKeywords #[.equip (.hasType .creature) (CostSpec.ofGeneric 2)]),
      .continuous none { zones := .battlefield, pred := .all #[.hasType .creature, .hasKeyword (.param .equip)] }
        (.modifyPT (.const 2) (.const 2))
    ]
  }
  let artCrDef : CardDef := {
    bear with name := "P55i3 ArtBear", types := #[.artifact, .creature]
  }
  let gL7Kw0 := addPermanent (addPermanent g0 artCrDef p0 p0) grantEquipAndBuffDef p0 p0
  let artBear := (gL7Kw0.permanentsOf p0)[0]!
  let layer7KwOk := gL7Kw0.power artBear == 4 && gL7Kw0.toughness artBear == 4
  -- 3a(v). `.turnHistory (.permanentLeftBattlefield pred)` matches `ZoneEvent.ceasedToExist`:
  let gCease0 := addPermanent g0 bear p1 p1
  let ceaseBearId := (gCease0.permanentsOf p1)[0]!.id
  let gCease1 := gCease0.ceaseToExist ceaseBearId (cause := some (.gameRule .playerLeftGame))
  let leftBfCond : Condition :=
    .turnHistory (.eventOccurredThisTurn { relation := .anyPlayer, pred := .any }
      (.permanentLeftBattlefield (.hasType .creature)))
  let ceasedToExistLeftBfOk :=
    EvalExpr.evalCondition gCease1 { controller := p0 } leftBfCond
  mustHold "3a_concreteL6Prot" concreteL6ProtOk &&
  mustHold "3.replay" (replayOk #[gL6Prot2]) &&
  mustHold "3a_layer7KwParity" layer7KwOk &&
  mustHold "3a_ceasedToExistLeftBf" ceasedToExistLeftBfOk &&
  mustHold "3.replay" (replayOk #[gCease1])

#guard
  -- 3b(i). Layer-5 `.characteristicDefining (.setColors cs)` across all zones & `EvalExpr.spellFaceView` CDAs:
  let blueCdaDef : CardDef := {
    name := "P55i3 BlueCda"
    manaCost := ManaCost.zero
    types := #[.creature]
    power := some (.fixed 2)
    toughness := some (.fixed 2)
    staticAbilities := #[.characteristicDefining (.setColors { blue := true })]
  }
  let gCdaHand := insertObject g0 blueCdaDef p0 (.hand p0)
  let cdaHandObj := gCdaHand.object! (gCdaHand.player p0).hand.back!
  let cdaColorOk :=
    (gCdaHand.colors cdaHandObj).contains .blue &&
    (EvalExpr.viewColors gCdaHand (EvalExpr.spellFaceView gCdaHand cdaHandObj blueCdaDef p0 0)).contains .blue
  -- 3b(ii). `.otherSpellsManaValueThisTurn` opponent `ownFallback` (`st.controllerOf spell == some p`):
  let mv5Def : CardDef := {
    name := "P55i3 Mv5", manaCost := ManaCost.ofGeneric 5, types := #[.instant],
    spellAbility := some { effect := Effect.gainLife 1 }
  }
  let gOppMv0 :=
    (insertObject g0 mv5Def p0 .stack).record
      (GameEvent.spellCast g0.turnNumber p1 { name := "Opp3", manaValue := 3 } (.hand p1))
  let stackMv5Id := (gOppMv0.objects.filter (·.zone == .stack)).back!.id
  let envMv5 : EvalEnv := { controller := p0, sourceId := some stackMv5Id }
  let oppOtherMv :=
    EvalExpr.evalValue gOppMv0 envMv5
      (.playerMetric .otherSpellsManaValueThisTurn (.matching .opponent .any))
  let oppOwnFallbackOk := oppOtherMv == 3
  -- 3b(iii). `Costs.actualPrintedManaCost?` matches MDFC `otherFace`:
  let backFaceDef : CardDef := {
    name := "P55i3 MdfcBack"
    manaCost := ManaCost.ofGenericAndColor 2 .green
    types := #[.sorcery]
    spellAbility := some { effect := Effect.gainLife 2 }
  }
  let mdfcDef : CardDef := {
    name := "P55i3 MdfcFront"
    manaCost := ManaCost.ofGeneric 5
    types := #[.creature]
    power := some (.fixed 4)
    toughness := some (.fixed 4)
    otherFace := some backFaceDef
  }
  let gMdfc0 := insertObject g0 mdfcDef p0 .exile
  let mdfcObj := (gMdfc0.objects.filter (·.zone == .exile)).back!
  let mdfcPrintedOk :=
    gMdfc0.actualPrintedManaCost? mdfcObj backFaceDef == some backFaceDef.manaCost
  -- 3b(iv). Copied stack spell `.targets` / `.targetsOf` LKI via `StackObjectEvent.copied` ancestry:
  let tgtBoltDef : CardDef := {
    name := "P55i3 TgtBolt"
    manaCost := { symbols := #[.colored .red] }
    types := #[.instant]
    spellAbility := some {
      effect := {
        targets := TargetSpec.creature
        body := .damage (.deal .this (.targetSlot 0) (.const 2))
      }
    }
  }
  let gCopy0 := addPermanent (insertObject (emptyHand g0 p0) tgtBoltDef p0 (.hand p0)) bear p1 p1
  let tgtBearId := (gCopy0.permanentsOf p1)[0]!.id
  let gCopy1 := gCopy0.addMana p0 (.colored .red) 1
  let gCopyProposed := mustApply gCopy1 p0 (.cast (gCopy1.player p0).hand.back!)
  let gCopyTargeted := mustApply gCopyProposed p0 (.target (.permanent tgtBearId))
  let gCopyCast := mustApply gCopyTargeted p0 .pay
  let origStackId := gCopyCast.stack.back!.objectId
  let (gCopy2, copyId?) := gCopyCast.copyStackSpellWithId (gCopyCast.object! origStackId) p0 (cause := some testCause)
  let copyId := copyId?.get!
  -- Move the copy off the stack so `.targets` / `.targetsOf` must use LKI:
  let gCopyGone := gCopy2.ceaseToExist copyId (cause := some (.gameRule .instantOrSorceryFinishedResolving))
  let copyTargetsLkiOk :=
    ((EvalExpr.evalObjects gCopyGone { controller := p0, sourceId := some copyId } (.targetsOf .this)).map (·.id?)) ==
      #[some tgtBearId]
  mustHold "3b_cdaColorAndSpellFaceView" cdaColorOk &&
  mustHold "3b_oppOwnFallback" oppOwnFallbackOk &&
  mustHold "3b_mdfcActualPrintedManaCost" mdfcPrintedOk &&
  mustHold "3b_copyTargetsLki" copyTargetsLkiOk &&
  mustHold "3.replay" (replayOk #[gCopyGone])

end Part21G3

end Phase55Item3EventAlignment

/-! ### Phase 55 Item 4a: Remaining non-card / bounced-token hand & graveyard guards
(discard deadlocks, CR 111.8 bypasses, infinite hand/graveyard mana, hand Behold, put-from-hand) -/
section Phase55Item4EventAlignment

#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let g0 := emptyHand (emptyHand miniAfterDraw p0) p1

  -- Create a bounced token in `p0`'s hand (awaiting CR 704.5d SBA) and a dead token in `p0`'s graveyard:
  let tokDef : CardDef := {
    creature "P55i4 BouncedGoblin" ManaCost.empty #[.goblin] 1 1 with
    isToken := true
    activatedAbilities := #[
      -- Hand-discard mana ability (`Discard this card: Add {R}`):
      { ActivatedAbility.manaAbility (.fixedOne (.colored .red))
          (CostSpec.ofItems #[.discard (.exact 1) .self]) with activeZones := #[.hand] },
      -- Graveyard-exile mana ability (`Exile this card from your graveyard: Add {R}`):
      { ActivatedAbility.manaAbility (.fixedOne (.colored .red))
          (CostSpec.ofItems #[.exile (.exact 1) { zones := #[.graveyard], owner := .ofPlayer .you } .self]) with
        activeZones := #[.graveyard] }
    ]
  }
  let (gWithHandTok0, tokHandObj) := g0.createOneToken p0 tokDef (cause := some testCause)
  let (gWithHandTok, tokInHandId) := gWithHandTok0.move tokHandObj.id (.hand p0) none (cause := some testCause)
  let (gWithGyTok0, tokGyObj) := g0.createOneToken p0 tokDef (cause := some testCause)
  let (gWithGyTok, tokInGyId) := gWithGyTok0.move tokGyObj.id (.graveyard p0) none (cause := some testCause)

  -- 4a(i). Discard deadlock & CR 111.8 bypass guards:
  -- With ONLY a bounced token in hand, `beginDiscardCards`, `finishBeginRecruit`, `beginMayDiscardDraw`,
  -- `discardEntireHand`, and `discardFromHand` must NOT open a deadlocked prompt or discard the token!
  let gBeginDisc := gWithHandTok.beginDiscardCards #[p0] 1
  let gRecruit := gWithHandTok.finishBeginRecruit p0
  let gMayDiscDraw := gWithHandTok.beginMayDiscardDraw p0 1
  let gDiscAll := gWithHandTok.applyEffect p0 { body := .moveZone (.inZones (.handOf .you) .anyObject) .graveyard .discard } #[]
  let gDiscFromHand := gWithHandTok.discardFromHand p0 tokInHandId (cause := some testCause)
  let discardTokenGuardsOk :=
    gWithHandTok.discardableHandIds p0 == #[] &&
    gBeginDisc.pending == .none &&
    gRecruit.pending == .none &&
    gMayDiscDraw.pending == .none &&
    (gDiscAll.player p0).hand == #[tokInHandId] &&
    gDiscAll.pending == .none &&
    (gDiscFromHand.player p0).hand == #[tokInHandId] &&
    gDiscFromHand.pending == .none

  -- 4a(ii). Infinite free mana & illegal hand/graveyard self-removal activation guards:
  let handManaBlocked :=
    !(gWithHandTok.activateManaAbility p0 tokInHandId 0 #[.colored .red]).isOk
  let gyManaBlocked :=
    !(gWithGyTok.activateManaAbility p0 tokInGyId 1 #[.colored .red]).isOk
  let manaAbilityTokenGuardsOk := handManaBlocked && gyManaBlocked

  -- 4a(iii). Non-card hand Behold (CR 701.4) guard:
  -- With ONLY a Goblin token in hand (none on battlefield) and 0 mana, beholding a Goblin or paying {2} must NOT succeed!
  let beholdGobSpellDef : CardDef := {
    name := "P55i4 BeholdGoblin"
    manaCost := ManaCost.zero
    types := #[.sorcery]
    spellAbility := some {
      effect := Effect.gainLife 2
      additionalCosts := #[
        AdditionalCostSpec.mandatory (CostSpec.ofItems #[
          .or #[CostSpec.ofItems #[.behold .goblin], CostSpec.ofGeneric 2]
        ])
      ]
    }
  }
  let realGobCardDef : CardDef := creature "P55i4 RealGoblin" ManaCost.empty #[.goblin] 1 1
  let gBeholdTok0 := insertObject gWithHandTok beholdGobSpellDef p0 (.hand p0)
  let beholdSpellId := (gBeholdTok0.player p0).hand.back!
  let gBeholdReal := insertObject gBeholdTok0 realGobCardDef p0 (.hand p0)
  let beholdTokenGuardOk :=
    !gBeholdTok0.canPayAnnouncedAdditional p0 (gBeholdTok0.object! beholdSpellId) (gBeholdTok0.player p0).manaPool &&
    !gBeholdTok0.canPayAnnouncedAdditionalFromSources p0 (gBeholdTok0.object! beholdSpellId) &&
    gBeholdReal.canPayAnnouncedAdditional p0 (gBeholdReal.object! beholdSpellId) (gBeholdReal.player p0).manaPool &&
    gBeholdReal.canPayAnnouncedAdditionalFromSources p0 (gBeholdReal.object! beholdSpellId)

  mustHold "4a_discardTokenGuards" discardTokenGuardsOk &&
  mustHold "4a_manaAbilityTokenGuards" manaAbilityTokenGuardsOk &&
  mustHold "4a_beholdTokenGuard" beholdTokenGuardOk &&
  mustHold "4.replay"
    (replayOk #[gBeginDisc, gRecruit, gMayDiscDraw, gDiscAll, gDiscFromHand])

end Phase55Item4EventAlignment

end Mtg.Engine.EventTests
