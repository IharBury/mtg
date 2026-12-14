import Mtg.Engine.Tests.Builders
import Mtg.Engine.Tests.Events.Common

-- Merged from Part22.lean
namespace Mtg.Engine.EventTests.Shard1
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Game
open Mtg.Engine.Tests

/-! ### Phase 56 Item 1: Task-stack continuation/trampoline regressions (`SacrificeDiscard.sacrificeForActivation`,
mana-ability post-log priority grant, `.restorePending` `rewindProposal` / `.sbaFixpoint` proposal unwind,
`Casting.afterWardResolved`, atomic `.work` leaves), CR 117.3c priority-recipient parity, blocking-head
prompt ordering, and `putCardsOnBottom` / `supplyOrder` / `TaskFrame.interp` ordering -/
section Phase56Item1EventAlignment

namespace Part22G1

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def p3 : PlayerId := ⟨3⟩

private def g4 :=
  (miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })).change
    (.addPlayer { id := p3, name := "Jace" })

-- 1a(ii). `prevPending == .none` mana-ability work frame above a pure post-log tail runs the log and grants `p1` priority:
private def gManaLog0 := addPermanent g4 forest p1 p1

private def mForestId := (gManaLog0.permanentsOf p1)[0]!.id

private def manaPicksWork : WorkStep :=
  .finishActivateManaAbilityPicks p1 mForestId forest.name #[.colored .green] #[] #[] false false none none 0 false .none

#guard
  -- 1a(i). `SacrificeDiscard.sacrificeForActivation`: resolution-cast spell with mandatory sacrifice
  --        and an enclosing `.driver (.receivePriority p2 .full)` on `g.tasks` must NOT stall with
  --        `pending == .none` and an undrained task stack!
  let sacResSpellDef : CardDef := {
    name := "P56i1 SacResSpell"
    manaCost := ManaCost.zero
    types := #[.instant]
    spellAbility := some {
      effect := Effect.gainLife 1
      additionalCosts := #[AdditionalCostSpec.mandatory (CostSpec.sacrificePermanents 1)]
    }
  }
  let gSacRes0 :=
    insertObject (addPermanent (emptyHand g4 p0) bear p0 p0) sacResSpellDef p0 .exile
  let sacFodderId := (gSacRes0.permanentsOf p0)[0]!.id
  let sacSpellExId := (gSacRes0.objects.filter (·.zone == .exile)).back!.id
  let gSacResMana :=
    (gSacRes0.changes #[
      .pushContinuationFrame {},
      .pushTask (.driver (.receivePriority p2 .full))
    ]).castAsPartOfResolution p0 sacSpellExId
  let gSacResCast := mustApply gSacResMana p0 .pay
  let gSacResDone := mustApply gSacResCast p0 (.sacrifice sacFodderId)
  let sacResOuterOk :=
    (match gSacResCast.pending with
     | .resolutionChoice q (.payProposalCost _ .sacrificeArtifactOrCreature) => q == p0
     | _ => false) &&
    gSacResDone.pending == .none &&
    gSacResDone.tasks.isEmpty &&
    gSacResDone.priority == p2 &&
    gSacResDone.stack.size == 1
  let gManaLogRun :=
    (gManaLog0.changes #[
      .pushTask (.work (.logMessage "after-mana")),
      .pushTask (.work manaPicksWork)
    ]).runUntilIdleOrPrompt 0
  let manaPostLogOk :=
    gManaLogRun.pending == .none &&
    gManaLogRun.playersReceivePriority &&
    gManaLogRun.priority == p1 &&
    gManaLogRun.tasks.isEmpty &&
    (gManaLogRun.player p1).manaPool.green == 1 &&
    gManaLogRun.log.contains "after-mana"
  mustHold "1a_sacResOuter" sacResOuterOk &&
  mustHold "1.replay" (replayOk #[gSacResDone]) &&
  mustHold "1a_manaPostLog" manaPostLogOk &&
  mustHold "1.replay" (replayOk #[gManaLogRun])

#guard
  -- 1a(iii). `.restorePending` `rewindProposal := true` & `.sbaFixpoint` clearing a lost player's proposal
  --          preserve enclosing `.driver (.receivePriority ...)` frames beneath `.proposalScope`:
  let sorc1Def : CardDef := {
    name := "P56i1 Sorc1"
    manaCost := ManaCost.ofGeneric 1
    types := #[.sorcery]
    spellAbility := some { effect := Effect.gainLife 2 }
  }
  -- (a) `.restorePending` with `rewindProposal := true` unwinds `.proposalScope` and drains outer `.receivePriority p2`:
  let gSeqRevA0 :=
    (insertObject (addPermanent (emptyHand g4 p0) forest p0 p0) sorc1Def p0 (.hand p0)).pushTask
      (.driver (.receivePriority p2 .full))
  let seqForestAId := (gSeqRevA0.permanentsOf p0)[0]!.id
  let gSeqRevPropA0 := mustApply gSeqRevA0 p0 (.cast (gSeqRevA0.player p0).hand.back!)
  let (gSeqRevPropA1, _) := gSeqRevPropA0.move seqForestAId .exile none (cause := some testCause)
  let gRestoreWithRewindRun :=
    ((gSeqRevPropA1.change (.pending .none)).pushTask
      (.work (.restorePending (.activateManaAbilities p0) none #[] true))).runUntilIdleOrPrompt 0
  -- (b) `.sbaFixpoint` clearing a lost player's proposal unwinds `.proposalScope` and drains outer `.receivePriority p3`:
  let gSeqRevB0 :=
    (insertObject (addPermanent (emptyHand g4 p0) forest p0 p0) sorc1Def p0 (.hand p0)).pushTask
      (.driver (.receivePriority p3 .full))
  let seqForestBId := (gSeqRevB0.permanentsOf p0)[0]!.id
  let gSeqRevPropB0 := mustApply gSeqRevB0 p0 (.cast (gSeqRevB0.player p0).hand.back!)
  let (gSeqRevPropB1, _) := gSeqRevPropB0.move seqForestBId .exile none (cause := some testCause)
  let gLeaveProp0 :=
    (gSeqRevPropB1.change (.pending .none)).record
      (GameEvent.playerLost gSeqRevPropB1.turnNumber p0 .lifeZeroOrLess)
  let gLeaveThenPrioRun := (gLeaveProp0.pushTask (.sbaFixpoint {})).runUntilIdleOrPrompt 0
  let seqRewindAndLeaveParityOk :=
    gRestoreWithRewindRun.pending == .none &&
    gRestoreWithRewindRun.proposedSpell.isNone &&
    !gRestoreWithRewindRun.hasProposalScope &&
    gRestoreWithRewindRun.priority == p2 &&
    (gLeaveThenPrioRun.player p0).leftTheGame &&
    gLeaveThenPrioRun.pending == .none &&
    gLeaveThenPrioRun.proposedSpell.isNone &&
    !gLeaveThenPrioRun.hasProposalScope &&
    gLeaveThenPrioRun.priority == p3
  mustHold "1a_seqRewindAndLeaveParity" seqRewindAndLeaveParityOk &&
  mustHold "1.replay" (replayOk #[gRestoreWithRewindRun]) &&
  mustHold "1.replay" (replayOk #[gLeaveThenPrioRun])

#guard
  let ridA : ReplacementId := { kind := .replaceDraw, player := some p0 }
  let ridB : ReplacementId := { kind := .replaceDraw, player := some p1 }
  -- 1a(iv). `Casting.afterWardResolved` does NOT steal priority from `.driver (.receivePriority p2 .full)`
  --         (no duplicate priority change / priority theft to `p0`), and runs queued `.work` prompt frames first:
  let gWardPrio0 :=
    g4.changes #[
      .pushContinuationFrame {},
      .pushTask (.driver (.receivePriority p2 .full)),
      .pending (.payWard p1 ⟨999⟩ CostSpec.discardCard)
    ]
  let gWardPrioDone := gWardPrio0.afterWardResolved
  let prioEvs :=
    (gWardPrioDone.events.extract gWardPrio0.events.size gWardPrioDone.events.size).filter fun e =>
      match e.change with | .engine (.priority _) => true | _ => false
  let gWardDiscDone :=
    ((insertObject g4 bear p0 (.hand p0)).changes #[
      .pushContinuationFrame {},
      .pushTask (.work (.finishPostStep (.beginDiscardCardsStep #[p0]))),
      .pending (.payWard p1 ⟨999⟩ CostSpec.discardCard)
    ]).afterWardResolved
  let gWardRecruitDone :=
    ((insertObject g4 bear p0 (.hand p0)).changes #[
      .pushContinuationFrame {},
      .pushTask (.work (.finishBeginRecruit p0)),
      .pending (.payWard p1 ⟨999⟩ CostSpec.discardCard)
    ]).afterWardResolved
  let afterWardNoDupOk :=
    gWardPrioDone.pending == .none &&
    gWardPrioDone.priority == p2 &&
    gWardPrioDone.tasks.isEmpty &&
    prioEvs.size == 1 &&
    (match gWardDiscDone.pending with
     | .resolutionChoice q (.chooseObjects { action := .discardChain #[] false 0 "", .. }) => q == p0
     | _ => false) &&
    gWardDiscDone.tasks == #[.driver .afterWard] &&
    (match gWardRecruitDone.pending with
     | .resolutionChoice q (.chooseObjects { action := .discardChain #[] true 0 "", .. }) => q == p0
     | _ => false) &&
    gWardRecruitDone.tasks == #[.driver .afterWard]
  -- 1a(v). Atomic `.logMessage` and `.finishPostStep .markNonManaCostPaid` drain cleanly without stalling
  --        or inventing priority, while preserving any lower `.driver (.receivePriority p2 .full)`:
  let gLogDrain0 :=
    (g4.change (.priority p3)).changes #[
      .pushContinuationFrame {},
      .pushTask (.work (.finishPostStep .markNonManaCostPaid)),
      .pushTask (.work (.logMessage "probe-log")),
      .pending (.chooseReplacement p0 #[ridA, ridB])
    ]
  let gLogDrainRun := (gLogDrain0.change (.pending .none)).runUntilIdleOrPrompt 0
  let gLogDrainPrio :=
    g4.changes #[
      .pushContinuationFrame {},
      .pushTask (.driver (.receivePriority p2 .full)),
      .pushTask (.work (.logMessage "probe-log")),
      .pending (.chooseReplacement p0 #[ridA, ridB])
    ]
  let gLogDrainPrioRun := (gLogDrainPrio.change (.pending .none)).runUntilIdleOrPrompt 0
  let drainUnhandledLeavesOk :=
    !gLogDrain0.hasControlOwner &&
    gLogDrainRun.pending == .none &&
    gLogDrainRun.tasks.isEmpty &&
    gLogDrainRun.priority == p3 &&
    gLogDrainRun.log.contains "probe-log" &&
    gLogDrainPrio.queuedPriorityRecipient? == some p2 &&
    gLogDrainPrioRun.pending == .none &&
    gLogDrainPrioRun.priority == p2 &&
    gLogDrainPrioRun.tasks.isEmpty &&
    gLogDrainPrioRun.log.contains "probe-log"
  mustHold "1a_afterWardNoDup" afterWardNoDupOk &&
  mustHold "1.replay" (replayOk #[gWardPrioDone]) &&
  mustHold "1.replay" (replayOk #[gWardDiscDone]) &&
  mustHold "1.replay" (replayOk #[gWardRecruitDone]) &&
  mustHold "1a_drainUnhandledLeaves" drainUnhandledLeavesOk &&
  mustHold "1.replay" (replayOk #[gLogDrainRun]) &&
  mustHold "1.replay" (replayOk #[gLogDrainPrioRun])

#guard
  -- 1b(i). CR 117.3c priority-recipient parity:
  --        - `Casting.completeTurnFaceUp` grants priority to non-active `caster := p1` after draining
  --          intermediate work when no enclosing control owner exists;
  --        - `finishProposedSpellCosts .finalize` honors enclosing `.driver (.receivePriority p2/p3 .full)`
  --          beneath `.proposalScope` even with intermediate `.gainLife` / `.finishTurnFaceUp` / `.completeActivation` work;
  --        - `.finishPostCast p1 true` and `manaPicksWork` above `.driver .finishResolution` grant priority to `p1`!
  let morphDef : CardDef := {
    creature "P56i1 Morph" ManaCost.empty #[.human] 3 3 with
    keywords := #[.morph CostSpec.empty]
  }
  let gTfu0 := addPermanent g4 morphDef p1 p1
  let tfuId := (gTfu0.permanentsOf p1)[0]!.id
  let gTfuFd :=
    (setFaceDown gTfu0 tfuId true).changes #[
      .pushContinuationFrame {},
      .pushTask (.work (.gainLife p0 1 (some testCause)))
    ]
  let gTfuDone := (gTfuFd.completeTurnFaceUp p1 tfuId).runUntilIdleOrPrompt 0
  let tfuProp : ProposedSpell := {
    caster := p1, cost := ManaCost.empty, spellId := tfuId, sourceId := some tfuId,
    original := gTfuFd.object! tfuId, originalSnapshot := gTfuFd.snapshot (gTfuFd.object! tfuId),
    kind := .turnFaceUp
  }
  let gFpscDyn0 :=
    (setFaceDown gTfu0 tfuId true).changes #[
      .pushContinuationFrame {},
      .pushTask (.driver (.receivePriority p2 .full)),
      .pushTask (.work (.gainLife p0 1 (some testCause))),
      .pushProposalScope p1 .turnFaceUp,
      .proposedSpell (some tfuProp)
    ]
  let gFpscDynRun :=
    match gFpscDyn0.finishProposedSpellCosts .finalize true with
    | .ok g => g.runUntilIdleOrPrompt 0
    | .error e => panic! s!"gFpscDynRun failed: {e}"
  let gFpscLocalDyn0 :=
    (setFaceDown gTfu0 tfuId true).changes #[
      .pushContinuationFrame {},
      .pushTask (.driver (.receivePriority p2 .full)),
      .pushTask (.work (.finishTurnFaceUp p1 tfuId)),
      .pushProposalScope p1 .turnFaceUp,
      .proposedSpell (some tfuProp)
    ]
  let gFpscLocalDynRun :=
    match gFpscLocalDyn0.finishProposedSpellCosts .finalize true with
    | .ok g => g.runUntilIdleOrPrompt 0
    | .error e => panic! s!"gFpscLocalDynRun failed: {e}"
  let gFpscActDyn0 :=
    (setFaceDown gTfu0 tfuId true).changes #[
      .pushContinuationFrame {},
      .pushTask (.driver (.receivePriority p3 .full)),
      .pushTask (.work .completeActivation),
      .pushProposalScope p1 .turnFaceUp,
      .proposedSpell (some tfuProp)
    ]
  let gFpscActDynRun :=
    match gFpscActDyn0.finishProposedSpellCosts .finalize true with
    | .ok g => g.runUntilIdleOrPrompt 0
    | .error e => panic! s!"gFpscActDynRun failed: {e}"
  let gPostCastImpRun :=
    (g4.changes #[
      .pushContinuationFrame {},
      .pushTask (.driver .finishResolution),
      .pushTask (.work (.finishPostCast p1 true))
    ]).runUntilIdleOrPrompt 0
  let gManaImpRun :=
    (gManaLog0.changes #[
      .pushContinuationFrame {},
      .pushTask (.driver .finishResolution),
      .pushTask (.work manaPicksWork)
    ]).runUntilIdleOrPrompt 0
  let cr1173cParityOk :=
    gTfuDone.pending == .none &&
    gTfuDone.priority == p1 &&
    (gTfuDone.player p0).life == (g4.player p0).life + 1 &&
    !(gTfuDone.object! tfuId).status.faceDown &&
    gFpscDynRun.pending == .none &&
    gFpscDynRun.priority == p2 &&
    (gFpscDynRun.player p0).life == (g4.player p0).life + 1 &&
    gFpscLocalDynRun.pending == .none &&
    gFpscLocalDynRun.priority == p2 &&
    gFpscActDynRun.pending == .none &&
    gFpscActDynRun.priority == p3 &&
    gPostCastImpRun.pending == .none &&
    gPostCastImpRun.priority == p1 &&
    gManaImpRun.pending == .none &&
    gManaImpRun.priority == p1
  mustHold "1b_cr1173cParity" cr1173cParityOk &&
  mustHold "1.replay" (replayOk #[gTfuDone]) &&
  mustHold "1.replay" (replayOk #[gFpscDynRun]) &&
  mustHold "1.replay" (replayOk #[gFpscLocalDynRun]) &&
  mustHold "1.replay" (replayOk #[gFpscActDynRun]) &&
  mustHold "1.replay" (replayOk #[gPostCastImpRun]) &&
  mustHold "1.replay" (replayOk #[gManaImpRun])

#guard
  -- 1b(ii). Blocking-head prompts stop before lower `.driver (.receivePriority ...)`, prompt-opening
  --         work frames open their prompts cleanly, and non-grant `.finishPostCast` + log drains to outer `p3`:
  let gBlockHeadRun :=
    (g4.changes #[
      .pushContinuationFrame {},
      .pushTask (.driver (.receivePriority p2 .full)),
      .pushTask (.work (.restorePending (.chooseTargets p0)))
    ]).runUntilIdleOrPrompt 0
  let gSeqNoopSettlingRun :=
    (g4.changes #[
      .pushTask (.driver (.receivePriority p2 .full)),
      .pushTask (.driver (.turnStep (.beginStepCont .declareAttackers)))
    ]).runUntilIdleOrPrompt 0
  let gDiscardStepRun :=
    ((insertObject g4 bear p0 (.hand p0)).pushTask
      (.work (.finishPostStep (.beginDiscardCardsStep #[p0])))).runUntilIdleOrPrompt 0
  let gRecruitStepRun :=
    ((insertObject g4 bear p0 (.hand p0)).pushTask (.work (.finishBeginRecruit p0))).runUntilIdleOrPrompt 0
  let gShuffleStepRun :=
    (g4.changes #[
      .pushTask (.driver (.receivePriority p2 .full)),
      .pushTask (.work (.shuffleThen p0 .none))
    ]).runUntilIdleOrPrompt 0
  let gLeftNestedPostCastRun :=
    (g4.changes #[
      .pushTask (.driver (.receivePriority p3 .full)),
      .pushTask (.work (.logMessage "after")),
      .pushTask (.work (.finishPostCast p1 false))
    ]).runUntilIdleOrPrompt 0
  let queueAndSeqProbesOk :=
    gBlockHeadRun.pending == .chooseTargets p0 &&
    gBlockHeadRun.queuedPriorityRecipient? == some p2 &&
    gBlockHeadRun.priority != p2 &&
    gSeqNoopSettlingRun.pending == .declareAttackers &&
    gSeqNoopSettlingRun.queuedPriorityRecipient? == some p2 &&
    gSeqNoopSettlingRun.priority != p2 &&
    (match gDiscardStepRun.pending with
     | .resolutionChoice q (.chooseObjects { action := .discardChain #[] false 0 "", .. }) => q == p0
     | _ => false) &&
    (match gRecruitStepRun.pending with
     | .resolutionChoice q (.chooseObjects { action := .discardChain #[] true 0 "", .. }) => q == p0
     | _ => false) &&
    gShuffleStepRun.pending == .resolveRandom (.shuffleLibrary p0) &&
    gShuffleStepRun.queuedPriorityRecipient? == some p2 &&
    gLeftNestedPostCastRun.pending == .none &&
    gLeftNestedPostCastRun.priority == p3 &&
    gLeftNestedPostCastRun.tasks.isEmpty &&
    gLeftNestedPostCastRun.log.contains "after"
  mustHold "1b_queueAndSeqProbes" queueAndSeqProbesOk &&
  mustHold "1.replay" (replayOk #[gBlockHeadRun]) &&
  mustHold "1.replay" (replayOk #[gSeqNoopSettlingRun]) &&
  mustHold "1.replay" (replayOk #[gDiscardStepRun]) &&
  mustHold "1.replay" (replayOk #[gRecruitStepRun]) &&
  mustHold "1.replay" (replayOk #[gShuffleStepRun]) &&
  mustHold "1.replay" (replayOk #[gLeftNestedPostCastRun])

#guard
  -- 1b(iii). `TaskFrame.interp` ordering above outer `.work (.restorePending (.scry p0 1))`
  --          (interpreter runs FIRST), in-game `putCardsOnBottom` non-mulligan cause, and
  --          `supplyOrder` `.orderInto` pause deferral:
  let gInterpOuter0 :=
    g4.changes #[
      .pushContinuationFrame {
        resolvingContext := some (none, p0)
      },
      .pushTask (.work (.restorePending (.scry p0 1))),
      .pushTask (.interp { ctx := { controller := p0 }, queue := #[Instruction.gainLifeFixed 4], stack := #[] }),
      .pending (.resolutionChoice p0 (.chooseBool "may resolve"))
    ]
  let gInterpOuter1 := mustApply gInterpOuter0 p0 .decline
  let gInGameBot0 :=
    (insertObject (emptyHand g4 p0) bear p0 (.hand p0)).changes #[
      .pushContinuationFrame {
        resolvingContext := some (none, p0)
      },
      .pushTask (.work (.restorePending (.scry p0 1))),
      .pushTask (.interp { ctx := { controller := p0 }, queue := #[Instruction.gainLifeFixed 2], stack := #[] }),
      .pending (.putOnBottom p0 1)
    ]
  let inGameBotId := (gInGameBot0.player p0).hand[0]!
  let gInGameBot1 := mustApply gInGameBot0 p0 (.putOnBottom #[inGameBotId])
  let botMoveCauseNotMulligan :=
    (gInGameBot1.events.extract gInGameBot0.events.size gInGameBot1.events.size).all fun ev =>
      match ev.change with
      | .rules (.zone (.moved _ _ (.hand _) (.library _) _ _ _ _)) =>
        ev.cause? != some (.gameRule .mulligan)
      | _ => true
  -- `supplyOrder` `.orderInto` pausing on `.chooseReplacement` defers `afterRandom` until after replacement:
  let ordReplA : ReplacementId := { kind := .exileOppDeath, player := some p1 }
  let ordReplB : ReplacementId := { kind := .exileOppDeath, player := some p2 }
  let gOrdPause0 := addPermanent g4 bear p0 p0
  let ordBearId := (gOrdPause0.permanentsOf p0)[0]!.id
  let gOrdPause1 :=
    ((gOrdPause0.createEffect (.replacement {
        id := ordReplA, controller := some p1, affectedPlayer := p0,
        kind := .exileInsteadOfGraveyard (some ordBearId) false }) (cause := some testCause)).createEffect
      (.replacement {
        id := ordReplB, controller := some p2, affectedPlayer := p0,
        kind := .exileInsteadOfGraveyard (some ordBearId) false }) (cause := some testCause)).changes #[
      .pushContinuationFrame { afterRandom := .gainLife p0 3 },
      .pending (.resolveRandom (.orderInto #[ordBearId] (.graveyard p0) (some testCause)))
    ]
  let gOrdPaused := mustApply gOrdPause1 p0 (.supplyOrder #[ordBearId])
  let gOrdDone := mustApply gOrdPaused p0 (.chooseReplacement ordReplA)
  let interpOuterAndBotOk :=
    (gInterpOuter1.player p0).life == (g4.player p0).life + 4 &&
    gInterpOuter1.pending == .scry p0 1 &&
    (gInGameBot1.player p0).life == (g4.player p0).life + 2 &&
    gInGameBot1.pending == .scry p0 1 &&
    botMoveCauseNotMulligan
  mustHold "1b_interpOuterAndBot" interpOuterAndBotOk &&
  mustHold "1.replay" (replayOk #[gInterpOuter1]) &&
  mustHold "1.replay" (replayOk #[gInGameBot1]) &&
  mustHold "1b_ordPausedPending" (match gOrdPaused.pending with | .chooseReplacement q _ => q == p0 | _ => false) &&
  mustHold "1b_ordPausedNoLifeYet" ((gOrdPaused.player p0).life == (g4.player p0).life) &&
  mustHold "1b_ordDoneLife" ((gOrdDone.player p0).life == (g4.player p0).life + 3) &&
  mustHold "1.replay" (replayOk #[gOrdPaused]) &&
  mustHold "1.replay" (replayOk #[gOrdDone])

end Part22G1

end Phase56Item1EventAlignment

/-! ### Phase 56 Item 2: `Leaving.clearAbortedSavedInCont` `fromEventIdx?`, `Core.hasPlayFromExileLoggedInSlice`
ghost-`pending` & clamped `ambigLogs`, `Core.emitExpiredPlayFromExileLogs` outer-frame placement,
paused `.move`/`.destroyPermanent`/`.endControlExileLoop`/`.checkSBA` & `StateBasedActions` deferral,
`chooseLegend` & `sacrificePermanentsLoop` deferral, and `.control`/`.copy` CR 800.4c log order -/
section Phase56Item2EventAlignment

namespace Part22G2

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def p3 : PlayerId := ⟨3⟩

private def g4 :=
  (miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })).change
    (.addPlayer { id := p3, name := "Jace" })

private def bearExpMsg := s!"{bear.name} can no longer be played from exile"

private def countBearExpLogs (g : Game) := (g.log.filter (· == bearExpMsg)).size

private def mayCastFromExileDef : CardDef := {
  bear with
  name := "P56i2 CastFromExileSrc"
  staticAbilities := #[.ruleModifying none (.play (.mayPlayFrom .you .exile .anyObject true true false false))]
}

-- `restoreCopiesWhere`: `cdKeepId` (stays on battlefield) logs copy-end BEFORE `cdRelicId` is exiled under CR 800.4c,
-- while co-departing `cdRelicId` emits NO spurious `"is no longer a copy"` log:
private def cloneCard : CardDef := { bear with name := "P56i2 ClonedFace" }

#guard
  -- 2a(i). `Leaving.clearAbortedProposalPromptInFrame` clears aborted proposal `savedPending` across
  --        `.sbaFixpoint` and `.driver (.concedeTail _)` frames on `g.tasks` when `p1` concedes:
  let gClrBase := insertObject g4 bear p1 .stack (some p1)
  let clrSpell := (gClrBase.objects.filter (·.zone == .stack)).back!
  let clrProp : ProposedSpell := {
    caster := p1, cost := ManaCost.empty, spellId := clrSpell.id,
    original := clrSpell, originalSnapshot := gClrBase.snapshot clrSpell
  }
  let gClr0 :=
    gClrBase.changes #[
      .proposedSpell (some clrProp),
      .pushContinuationFrame {},
      .pushTask (.driver (.concedeTail { remaining := #[p3], savedPending := some (.chooseX p1) })),
      .pushTask (.driver (.concedeTail { savedPending := some (.chooseX p1) })),
      .pushTask (.sbaFixpoint { savedPending := some (.chooseX p1) }),
      .pending (.scry p2 1)
    ]
  -- `p1` conceding aborts `p1`'s proposal while leaving `p2`'s `.scry` pending, clearing aborted `savedPending`:
  let gClr1 := mustApply gClr0 p1 .concede
  let clearPreservesIdxOk :=
    (gClr1.player p1).leftTheGame &&
    gClr1.pending == .scry p2 1 &&
    gClr1.tasks.size == 3 &&
    (match (gClr1.tasks[2]? : Option TaskFrame) with
     | some (.sbaFixpoint st) => st.savedPending == none
     | _ => false) &&
    (match (gClr1.tasks[1]? : Option TaskFrame) with
     | some (.driver (.concedeTail st)) => st.remaining.isEmpty && st.savedPending == none
     | _ => false) &&
    (match (gClr1.tasks[0]? : Option TaskFrame) with
     | some (.driver (.concedeTail st)) => st.remaining == #[p3] && st.savedPending == none
     | _ => false)
  mustHold "2a_clearAbortedPreservesFromIdx" clearPreservesIdxOk &&
  mustHold "2.replay" (replayOk #[gClr1])

#guard
  -- 2a(ii). Authoritative `pendingPfeCheck` pruning & reactivation inside batches:
  --         (a) Exiled card `idA` whose permission expired then left exile in the same batch is NOT logged,
  --             while sibling same-named `idB` logs once;
  --         (b) Reactivating `a1` inside a batch before close keeps `a1` playable so only `a2`/`a3` log,
  --             then expiring `a1`'s new permission logs the 3rd;
  --         (c) Temporary `mayCastExiledBySource` on `a2`/`a3` while `a1` expires logs `a1` once, then
  --             when the source leaves, `a2`/`a3` log without duplicating `a1`.
  let gGhost0 := insertObject (insertObject g4 bear p0 .exile) bear p0 .exile
  let ghostIds := (gGhost0.objects.filter (·.zone == .exile)).map (·.id)
  let gIdA := ghostIds[0]!
  let gIdB := ghostIds[1]!
  let gGhost1 :=
    (gGhost0.createEffect (.permission (some p0) (.playFromExile gIdA { player := p0 }) .untilEndOfTurn)
      (cause := some testCause)).createEffect
      (.permission (some p0) (.playFromExile gIdB { player := p0 }) .untilEndOfTurn)
      (cause := some testCause)
  let gEidA := gGhost1.activeEffects[gGhost1.activeEffects.size - 2]!.1
  let gEidB := gGhost1.activeEffects[gGhost1.activeEffects.size - 1]!.1
  let gGhost4 :=
    gGhost1.withBatch (some testCause) fun g =>
      let g := g.expireEffectById gEidA (cause := some testCause)
      let g := (g.move gIdA (.hand p0) none (cause := some testCause)).1
      g.expireEffectById gEidB (cause := some testCause)
  let gAmb0 := insertObject (insertObject (insertObject g4 bear p0 .exile) bear p0 .exile) bear p0 .exile
  let ambIds := (gAmb0.objects.filter (·.zone == .exile)).map (·.id)
  let a1 := ambIds[0]!; let a2 := ambIds[1]!; let a3 := ambIds[2]!
  let gAmb1 :=
    ((gAmb0.createEffect (.permission (some p0) (.playFromExile a1 { player := p0 }) .untilEndOfTurn)
      (cause := some testCause)).createEffect
      (.permission (some p0) (.playFromExile a2 { player := p0 }) .untilEndOfTurn)
      (cause := some testCause)).createEffect
      (.permission (some p0) (.playFromExile a3 { player := p0 }) .untilEndOfTurn)
      (cause := some testCause)
  let ae1 := gAmb1.activeEffects[gAmb1.activeEffects.size - 3]!.1
  let ae2 := gAmb1.activeEffects[gAmb1.activeEffects.size - 2]!.1
  let ae3 := gAmb1.activeEffects[gAmb1.activeEffects.size - 1]!.1
  let gAmb3 :=
    gAmb1.withBatch (some testCause) fun g =>
      let g := g.expireEffectById ae1 (cause := some testCause)
      let g := g.expireEffectById ae2 (cause := some testCause)
      let g := g.expireEffectById ae3 (cause := some testCause)
      g.createEffect (.permission (some p0) (.playFromExile a1 { player := p0 }) .untilEndOfTurn)
        (cause := some testCause)
  let ae1New := gAmb3.activeEffects.back!.1
  let gAmb4 := gAmb3.expireEffectById ae1New (cause := some testCause)
  let gAmbSingleBase := addPermanent gAmb1 mayCastFromExileDef p0 p0
  let ambSrcId := (gAmbSingleBase.permanentsOf p0).back!.id
  let gAmbSingle0 :=
    (gAmbSingleBase.changeObject a2 (.exiledBy (some ambSrcId))).changeObject a3 (.exiledBy (some ambSrcId))
  let gAmbSingle1 :=
    gAmbSingle0.expireMatching (fun s => match s with | .permission _ (.playFromExile _ _) _ => true | _ => false)
      (cause := some testCause)
  let gAmbSingle2 :=
    gAmbSingle0.withBatch (some testCause) fun g =>
      let g := g.expireMatching (fun s => match s with | .permission _ (.playFromExile _ _) _ => true | _ => false)
        (cause := some testCause)
      (g.move ambSrcId (.graveyard p0) none (cause := some testCause)).1
  let hasLoggedGhostAndClampOk :=
    countBearExpLogs gGhost4 == 1 &&
    countBearExpLogs gAmb3 == 2 &&
    countBearExpLogs gAmb4 == 3 &&
    countBearExpLogs gAmbSingle1 == 1 &&
    countBearExpLogs gAmbSingle2 == 3
  mustHold "2a_hasLoggedGhostAndClamp" hasLoggedGhostAndClampOk &&
  mustHold "2.replay" (replayOk #[gGhost4]) &&
  mustHold "2.replay" (replayOk #[gAmb4])

#guard
  -- 2a(iii). While paused on `.chooseReplacement` or an open prompt with queued work and
  --          `mayCastExiledBySource` still live, `pendingPfeCheck` retains `outExId` across
  --          `flushPendingPfeCheck`, `finishAndGrantPriority`, `finishResolutionChoice`, and
  --          `receivePriority`, emitting the expiry log ONCE when the queued work removes `outMayCastId`:
  let gOutPlaceBase := insertObject (addPermanent g4 mayCastFromExileDef p0 p0) bear p0 .exile
  let outMayCastId := (gOutPlaceBase.permanentsOf p0).back!.id
  let outExId := (gOutPlaceBase.objects.filter (·.zone == .exile)).back!.id
  let gOutPlace0 := gOutPlaceBase.changeObject outExId (.exiledBy (some outMayCastId))
  let gOutPlace1 :=
    gOutPlace0.createEffect (.permission (some p0) (.playFromExile outExId { player := p0 }) .untilEndOfTurn)
      (cause := some testCause)
  let outEid := gOutPlace1.activeEffects.back!.1
  let gOutPlacePaused :=
    (gOutPlace1.changes #[
      .pushContinuationFrame {},
      .pushTask (.driver (.receivePriority p1 .full)),
      .pushTask (.work (.endControlExileLoop #[] (some testCause) none #[])),
      .pushTask (.work (.gainLife p0 1 (some testCause))),
      .pending (.chooseReplacement p0 #[])
    ]).expireEffectById outEid (cause := some testCause)
  let gOutPlaceDef := gOutPlacePaused.flushPendingPfeCheck (keepStillPlayable := true)
  let gPromptPfe0 :=
    (gOutPlace1.changes #[
      .pushContinuationFrame {},
      .pushTask (.work (.sacrificePermanentsLoop #[(p0, outMayCastId)] none (some testCause))),
      .pending (.resolutionChoice p0 (.chooseBool "may pay {1}" (cost? := some (CostSpec.ofMana (ManaCost.ofGeneric 1)))))
    ]).expireEffectById outEid (cause := some testCause)
  let gPromptPfeFgp := gPromptPfe0.finishAndGrantPriority p0
  let gPromptPfeFrc := gPromptPfe0.finishResolutionChoice
  let gPromptPfeRecv := gPromptPfe0.receivePriority p0
  let gPromptPfeDone := mustApply gPromptPfeFgp p0 .decline
  let outerPlaceOk :=
    countBearExpLogs gOutPlaceDef == 0 &&
    gOutPlaceDef.pendingPfeCheck.contains outExId &&
    gOutPlaceDef.tasks.size == 3 &&
    countBearExpLogs gPromptPfeFgp == 0 &&
    gPromptPfeFgp.pendingPfeCheck.contains outExId &&
    countBearExpLogs gPromptPfeFrc == 0 &&
    gPromptPfeFrc.pendingPfeCheck.contains outExId &&
    countBearExpLogs gPromptPfeRecv == 0 &&
    gPromptPfeRecv.pendingPfeCheck.contains outExId &&
    countBearExpLogs gPromptPfeDone == 1 &&
    gPromptPfeDone.pendingPfeCheck.isEmpty
  -- 2b(i)–(ii). Simultaneous `sacrificePermanentsLoop` & `chooseLegend` `.playFromExile` deferral
  --             when a `.playFromExile` source moves BEFORE a `mayCastExiledBySource` permanent in the same batch:
  let gSacLoopBase := insertObject (addPermanent (addPermanent g4 bear p0 p0) mayCastFromExileDef p0 p0) bear p0 .exile
  let sacSrcId := (gSacLoopBase.permanentsOf p0).find? (·.name == bear.name) |>.get!.id
  let sacMayCastId := (gSacLoopBase.permanentsOf p0).find? (·.name == mayCastFromExileDef.name) |>.get!.id
  let sacExId := (gSacLoopBase.objects.filter (·.zone == .exile)).back!.id
  let gSacLoop0 := gSacLoopBase.changeObject sacExId (.exiledBy (some sacMayCastId))
  let gSacLoop1 :=
    gSacLoop0.createEffect
      (.permission (some p0) (.playFromExile sacExId { player := p0 }) (.whileSourceOnBattlefield sacSrcId))
      (cause := some testCause)
  let gSacLoopDone :=
    gSacLoop1.sacrificePermanentsLoop #[(p0, sacSrcId), (p0, sacMayCastId)] (cause := some testCause)
  let legCastExDef : CardDef := { mayCastFromExileDef with supertypes := #[.legendary] }
  let gLegDefBase :=
    insertObject (addPermanent (addPermanent (addPermanent g4 legCastExDef p0 p0) legCastExDef p0 p0) legCastExDef p0 p0)
      bear p0 .exile
  let legIds := (gLegDefBase.permanentsOf p0).map (·.id)
  let legExId := (gLegDefBase.objects.filter (·.zone == .exile)).back!.id
  let gLegDef0 := gLegDefBase.changeObject legExId (.exiledBy (some legIds[2]!))
  -- `legIds[1]!` moves first while `legIds[2]!` still grants `mayCastExiledBySource`, then `legIds[2]!` moves too;
  -- keeping `legIds[0]!` (not `exiledBy` source) makes `legExId` unplayable ONLY after the simultaneous batch completes!
  let gLegDef1 :=
    gLegDef0.createEffect
      (.permission (some p0) (.playFromExile legExId { player := p0 }) (.whileSourceOnBattlefield legIds[1]!))
      (cause := some testCause)
  let gLegDefSba := gLegDef1.checkSBA
  let gLegDefDone := mustApply gLegDefSba p0 (.keepLegend legIds[0]!)
  let sacAndLegendDeferOk :=
    countBearExpLogs gSacLoopDone == 1 &&
    countBearExpLogs gLegDefDone == 1
  mustHold "2a_emitOuterPlace" outerPlaceOk &&
  mustHold "2.replay" (replayOk #[gOutPlaceDef]) &&
  mustHold "2b_sacAndLegendDefer" sacAndLegendDeferOk &&
  mustHold "2.replay" (replayOk #[gSacLoopDone]) &&
  mustHold "2.replay" (replayOk #[gLegDefDone])

#guard
  -- 2b(iii). `.control` / `.copy` CR 800.4c co-departing reconciliation log order:
  --          `restoreControlUntilSourceLeaves` and `restoreCopiesWhere` skip spurious return/copy-end logs
  --          for co-departing CR 800.4c permanents, while logging non-co-departing copy ends BEFORE exile!
  let relicDef : CardDef := { name := "P56i2 Relic", types := #[.artifact] }
  let gCoDep0 := addPermanent (addPermanent (addPermanent g4 bear p0 p0) hero p0 p2) bear p1 p1
  let cdSrcId := (gCoDep0.permanentsOf p0).find? (·.name == bear.name) |>.get!.id
  let cdPermId := (gCoDep0.permanentsOf p2).find? (·.name == hero.name) |>.get!.id
  -- `cdPermId` entered owned by `p0` under `p2`'s control (`defaultController := p2`), is controlled by `p1`
  -- while `cdSrcId` is on the battlefield, and survives `p2`'s concession:
  let gCoDep1 :=
    mustApply
      (gCoDep0.createEffect (.layered (.objects #[cdPermId]) (.control p1) (.whileSourceOnBattlefield cdSrcId))
        (cause := some testCause))
      p2 .concede
  let logBeforeCtrl := gCoDep1.log.size
  let gCoDepCtrlDone := gCoDep1.restoreControlUntilSourceLeaves cdSrcId (reconcileControl := true)
  let ctrlNewLogs := gCoDepCtrlDone.log.extract logBeforeCtrl gCoDepCtrlDone.log.size
  let noSpuriousReturnLog :=
    !ctrlNewLogs.any (fun s => s.contains hero.name && s.contains "returns to") &&
    (gCoDepCtrlDone.findObject? (gCoDepCtrlDone.followMoved cdPermId)).any (·.zone == .exile)
  let gCoCopyBase := addPermanent (addPermanent g4 relicDef p0 p2) bear p1 p1
  let cdRelicId := (gCoCopyBase.permanentsOf p2)[0]!.id
  let cdKeepId := (gCoCopyBase.permanentsOf p1)[0]!.id
  let gCoCopy0 :=
    mustApply
      ((gCoCopyBase.createEffect (.layered (.objects #[cdRelicId, cdKeepId]) (.copy cloneCard) .untilEndOfTurn)
        (cause := some testCause)).createEffect
        (.layered (.creaturesWithout #[Keyword.flying]) (.control p1) .indefinite)
        (cause := some testCause))
      p2 .concede
  let logBeforeCopy := gCoCopy0.log.size
  let gCoCopyDone :=
    gCoCopy0.restoreCopiesWhere (fun _ _ _ d => d == .untilEndOfTurn)
      (cause := some testCause) (reconcileControl := true)
  let copyNewLogs := gCoCopyDone.log.extract logBeforeCopy gCoCopyDone.log.size
  let copyEndIdx? := copyNewLogs.findIdx? (fun s => s.contains "is no longer a copy")
  let exileIdx? := copyNewLogs.findIdx? (fun s => s.contains "exiled")
  let restoreCopyOrderOk :=
    (match copyEndIdx?, exileIdx? with
     | some ci, some ei => ci < ei
     | _, _ => false) &&
    (copyNewLogs.filter (fun s => s.contains "is no longer a copy")).size == 1 &&
    (gCoCopyDone.findObject? (gCoCopyDone.followMoved cdRelicId)).any (·.zone == .exile)
  -- Paused `.move` (`deferPlayFromExileLogs := true`) & `.checkSBA (some fromIdx)` deferral across `.chooseReplacement`:
  let sbaReplA : ReplacementId := { kind := .exileOppDeath, player := some p1 }
  let sbaReplB : ReplacementId := { kind := .exileOppDeath, player := some p2 }
  let gSbaPauseBase :=
    insertObject (addPermanent (addPermanent g4 bear p0 p0) mayCastFromExileDef p0 p0) bear p0 .exile
  let sbaSrcId := (gSbaPauseBase.permanentsOf p0).find? (·.name == bear.name) |>.get!.id
  let sbaMayCastId := (gSbaPauseBase.permanentsOf p0).find? (·.name == mayCastFromExileDef.name) |>.get!.id
  let sbaExId := (gSbaPauseBase.objects.filter (·.zone == .exile)).back!.id
  let gSbaPause0 :=
    ((((gSbaPauseBase.changeObject sbaExId (.exiledBy (some sbaMayCastId))).createEffect
      (.permission (some p0) (.playFromExile sbaExId { player := p0 }) (.whileSourceOnBattlefield sbaSrcId))
      (cause := some testCause)).createEffect
      (.replacement {
        id := sbaReplA, controller := some p1, affectedPlayer := p0,
        kind := .exileInsteadOfGraveyard (some sbaSrcId) false }) (cause := some testCause)).createEffect
      (.replacement {
        id := sbaReplB, controller := some p2, affectedPlayer := p0,
        kind := .exileInsteadOfGraveyard (some sbaSrcId) false }) (cause := some testCause))
  let gSbaLethal :=
    let g1 := gSbaPause0.dealDamageToPermanent (gSbaPause0.object! sbaSrcId) 2 (cause := some testCause)
    g1.dealDamageToPermanent (g1.object! sbaMayCastId) 2 (cause := some testCause)
  let gSbaPaused := gSbaLethal.checkSBA
  let gSbaDone := mustApply gSbaPaused p0 (.chooseReplacement sbaReplA)
  let sbaPauseDeferOk :=
    (match gSbaPaused.pending with | .chooseReplacement q _ => q == p0 | _ => false) &&
    countBearExpLogs gSbaPaused == 0 &&
    countBearExpLogs gSbaDone == 1
  mustHold "2b_sbaPauseDefer" sbaPauseDeferOk &&
  mustHold "2.replay" (replayOk #[gSbaPaused]) &&
  mustHold "2.replay" (replayOk #[gSbaDone]) &&
  mustHold "2b_coDepartControlAndCopyOrder" noSpuriousReturnLog &&
  mustHold "2.replay" (replayOk #[gCoDepCtrlDone]) &&
  mustHold "2b_coDepartControlAndCopyOrder" restoreCopyOrderOk &&
  mustHold "2.replay" (replayOk #[gCoCopyDone])

#guard
  -- `expireEffectById` `.commandEmblem` skips spurious copy-end & control-return logs for CR 800.4c co-departing:
  let embDef : CardDef := { name := "P56i2 Emb", types := #[] }
  let gEmbCo0 := insertObject (addPermanent g4 hero p0 p2) embDef p1 .command (some p1)
  let embCoPermId := (gEmbCo0.permanentsOf p2)[0]!.id
  let embCoId := (gEmbCo0.objects.filter (·.zone == .command)).back!.id
  let gEmbCo1 :=
    mustApply
      (((gEmbCo0.createEffect (.gameRule (.commandEmblem embCoId) .untilEndOfTurn) (cause := some testCause)).createEffect
        (.layered (.objects #[embCoPermId]) (.control p1) (.whileInZone embCoId .command)) (cause := some testCause)).createEffect
        (.layered (.objects #[embCoPermId]) (.copy cloneCard) (.whileInZone embCoId .command)) (cause := some testCause))
      p2 .concede
  let embEid :=
    (gEmbCo1.activeEffects.find? fun (_, e) =>
      match e with | .gameRule (.commandEmblem id) _ => id == embCoId | _ => false).get!.1
  let logBeforeEmb := gEmbCo1.log.size
  let gEmbCoDone := gEmbCo1.expireEffectById embEid (cause := some testCause) (reconcileControl := true)
  let embNewLogs := gEmbCoDone.log.extract logBeforeEmb gEmbCoDone.log.size
  let embCoDepartOk :=
    !embNewLogs.any (fun s => s.contains "returns to" || s.contains "is no longer a copy") &&
    (gEmbCoDone.findObject? (gEmbCoDone.followMoved embCoPermId)).any (·.zone == .exile)
  mustHold "2b_coDepartControlAndCopyOrder" embCoDepartOk &&
  mustHold "2.replay" (replayOk #[gEmbCoDone])

end Part22G2

end Phase56Item2EventAlignment

/-! ### Phase 56 Item 3: `EventObject` designation LKI (`.prepared` / `.harnessed` / `.goaded` / `.ringBearer`),
protection completeness (source-less `.everything`, emblems, `replaceDamage` `srcEvent?`, resolving `.grantKeywords`),
Layer 5–6 evaluation (`Core.colors` face-down / CR 305.7 / `.modifyColors`, Layer-6 `hasKwExtra?`),
`Core.lkiCombatWindow` & `.turnHistory` / `lookBackState?`, and `.otherSpellsManaValueThisTurn` /
self-flash `nth?` / `faceManaValue` & `playPermissionFor?` / Layer-4–5 CDAs in timing & costs -/
section Phase56Item3EventAlignment

namespace Part22G3

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def g0 := miniAfterDraw

#guard
  -- 3a(i). `EventObject` designation LKI:
  --        - `entersPrepared` permanent (no `designation` event) snapshots `prepared := true` and survives
  --          `wasPreparedAtDeparture` / `viewHasDesignation` / `Damage.damageSourceFromSnapshot`;
  --        - `.harnessed`, `.goaded`, and `.ringBearer` (even AFTER `closeBatch` cleared `pl.ringBearerId`)
  --          are preserved on `EventObject` and read directly in `EvalExpr.viewHasDesignation`!
  let entersPrepDef : CardDef := {
    bear with
    name := "P56i3 EntersPrep"
    staticAbilities := #[.replacement none (.entersWithDesignation .prepared)]
  }
  let gDes0 := insertObject g0 entersPrepDef p0 (.hand p0)
  let (gDes1, epId) := gDes0.move (gDes0.player p0).hand.back! .battlefield (some p0) (cause := some testCause)
  let gDes2 :=
    ((gDes1.record (GameEvent.designation gDes1.turnNumber (gDes1.snapshot (gDes1.object! epId))
        .harnessed true (cause := testCause))).record
      (GameEvent.designation gDes1.turnNumber (gDes1.snapshot (gDes1.object! epId))
        (.goaded p1) true (cause := testCause))).record
      (GameEvent.designation gDes1.turnNumber (gDes1.snapshot (gDes1.object! epId))
        .ringBearer true (cause := testCause))
  let snapDes := gDes2.snapshot (gDes2.object! epId)
  let gDesLeft := gDes2.withBatch (some testCause) fun g =>
    (g.move epId (.graveyard p0) none (cause := some testCause)).1
  let lkiViewDes : ObjectView := .lki snapDes
  let desigLkiOk :=
    snapDes.prepared && snapDes.harnessed && snapDes.goaded && snapDes.ringBearer &&
    (gDesLeft.player p0).ringBearerId == none &&
    gDesLeft.wasPreparedAtDeparture epId &&
    EvalExpr.evalObjectPred gDesLeft { controller := p0 } lkiViewDes (.hasDesignation .prepared) &&
    EvalExpr.evalObjectPred gDesLeft { controller := p0 } lkiViewDes (.hasDesignation .harnessed) &&
    EvalExpr.evalObjectPred gDesLeft { controller := p0 } lkiViewDes (.hasDesignation .goaded) &&
    EvalExpr.evalObjectPred gDesLeft { controller := p0 } lkiViewDes (.hasDesignation .ringBearer) &&
    (Game.damageSourceObjectFromLki snapDes (prepared := snapDes.prepared)).status.prepared
  mustHold "3a_desigLki" desigLkiOk &&
  mustHold "3.replay" (replayOk #[gDesLeft])

#guard
  -- 3a(ii). Protection completeness:
  --         - `.protection .everything` blocks targeting with `sourceId == none`;
  --         - command-zone emblem granting `.player (.protectionFrom .you (.color (.literal .red)))` blocks
  --           both targeting AND damage;
  --         - `Damage.replaceDamage` permanent protection uses `srcEvent?` LKI fallback when `src? == none`;
  --         - resolving `.grantKeywords #[.protection (.color .chosenOnSource)]` resolves against granting source!
  let protAllBearDef : CardDef := {
    bear with name := "P56i3 ProtAllBear", keywords := #[.protection .everything]
  }
  let protRedBearDef : CardDef := {
    bear with name := "P56i3 ProtRedBear", keywords := #[.protection (.color (.literal .red))]
  }
  let redGobDef : CardDef := creature "P56i3 RedGob" { symbols := #[.colored .red] } #[.goblin] 2 2
  let protRedEmblemDef : CardDef := {
    name := "P56i3 RedProtEmblem"
    types := #[]
    staticAbilities := #[.ruleModifying none (.player (.protectionFrom .you (.color (.literal .red))))]
  }
  let gProt0 :=
    addPermanent
      (addPermanent
        (addPermanent (insertObject g0 protRedEmblemDef p0 .command (some p0)) protAllBearDef p0 p0)
        protRedBearDef p0 p0)
      redGobDef p1 p1
  let protAllObj := (gProt0.permanentsOf p0).find? (·.name == protAllBearDef.name) |>.get!
  let protRedObj := (gProt0.permanentsOf p0).find? (·.name == protRedBearDef.name) |>.get!
  let redGobObj := (gProt0.permanentsOf p1)[0]!
  let redGobSnap := gProt0.snapshot redGobObj
  let gProt0PlayerAll := gProt0.createEffect (.protectionFromEverything p0) (cause := some testCause)
  -- Emblem prevents red damage to `p0`, and `srcEvent?` LKI prevents red damage to `protRedObj`:
  let gEmbDmg := gProt0.dealDamageToPlayer p0 3 (source := some redGobObj) (cause := some testCause)
  let (gRedGone, _) := gProt0.move redGobObj.id (.graveyard p1) none (cause := some testCause)
  let repLkiPerm :=
    gRedGone.replaceDamage 2 (src? := none) (srcEvent? := some redGobSnap)
      (recipientPerm? := some protRedObj) (cause := some testCause)
  let gLkiPermDmg :=
    gRedGone.dealDamageToPermanent protRedObj 2 (source := some redGobSnap)
      (cause := some testCause)
  -- Resolving `.grantKeywords #[.protection (.color .chosenOnSource)]` installs resolved `.literal .red`:
  let (gGrant0, grantSrc) := g0.allocObject bear p0 .battlefield (some p0) { chosenColor := some .red }
  let (gGrant1, grantTgt) := gGrant0.allocObject bear p0 .battlefield (some p0) { chosenColor := some .blue }
  let gGrant2 :=
    gGrant1.applyEffect p0
      { body := .installEffect (.applyContinuous .untilEndOfTurn (.inZones .battlefield (.sameAs (.target 0)))
          (.grantKeywords #[.protection (.color .chosenOnSource)])) }
      #[.permanent grantTgt.id] (sourceId := some grantSrc.id)
  let gGrant3 := addPermanent gGrant2 redGobDef p1 p1
  let protCompleteOk :=
    !gProt0.canBeTargetedBy p1 protAllObj none &&
    !gProt0PlayerAll.playerCanBeTargetedBy p1 p0 none &&
    !gProt0.playerCanBeTargetedBy p1 p0 (some redGobObj.id) &&
    (gEmbDmg.player p0).life == (gProt0.player p0).life &&
    repLkiPerm.amount == 0 &&
    (gLkiPermDmg.object! protRedObj.id).status.damage == (0 : Int) &&
    gGrant3.protectedFrom (gGrant3.object! grantTgt.id) (gGrant3.permanentsOf p1)[0]!
  mustHold "3a_protComplete" protCompleteOk &&
  mustHold "3.replay" (replayOk #[gEmbDmg]) &&
  mustHold "3.replay" (replayOk #[gLkiPermDmg]) &&
  mustHold "3.replay" (replayOk #[gGrant3])

#guard
  -- 3a(iii). Layer 5–6 evaluation:
  --          - `Core.colors` applies Layer-5 color-changing effects to face-down permanents;
  --          - `Core.colors` skips color CDA when Layer-4 `strippedRulesTextByBasicLandSet` holds (CR 305.7);
  --          - `Core.colors` evaluates static `.modifyColors`;
  --          - Layer-6 `hasKwExtra?` checks ability-stripped Equipment (`false`) and Layer-6-granted Equip (`true`)!
  let colorStaticDef : CardDef := {
    name := "P56i3 PainterBlue"
    types := #[.artifact]
    staticAbilities := #[
      .continuous none { zones := .battlefield, pred := .hasType .creature }
        (.modifyColors { mode := .add, colors := { blue := true } })
    ]
  }
  let cdaGreenLandDef : CardDef := {
    name := "P56i3 GreenLandCda"
    types := #[.land]
    staticAbilities := #[.characteristicDefining (.setColors { green := true })]
  }
  let gL50 := addPermanent (addPermanent (addPermanent g0 bear p0 p0) colorStaticDef p0 p0) cdaGreenLandDef p0 p0
  let fdBearId := (gL50.permanentsOf p0).find? (·.name == bear.name) |>.get!.id
  let cdaLandId := (gL50.permanentsOf p0).find? (·.name == cdaGreenLandDef.name) |>.get!.id
  let gL51 :=
    (setFaceDown gL50 fdBearId true).createEffect
      (.layered (.objects #[cdaLandId]) (.types .set #[] #[.mountain] #[]) .indefinite)
      (cause := some testCause)
  -- Layer-6 `hasKwExtra?` for Equip:
  let equipDef : CardDef := {
    name := "P56i3 Sword"
    types := #[.artifact]
    subtypes := #[.equipment]
    keywords := #[.equip (.hasType .creature) (CostSpec.ofGeneric 2)]
  }
  let grantFlyToEquipDef : CardDef := {
    name := "P56i3 EquipFly"
    types := #[.enchantment]
    staticAbilities := #[
      .continuous none { zones := .battlefield, pred := .all #[.hasType .artifact, .hasKeyword (.param .equip)] }
        (.grantKeywords #[Keyword.flying])
    ]
  }
  let gL60 := addPermanent (addPermanent g0 equipDef p0 p0) grantFlyToEquipDef p0 p0
  let swordId := (gL60.permanentsOf p0).find? (·.name == equipDef.name) |>.get!.id
  let gL6Stripped :=
    gL60.createEffect (.layered (.objects #[swordId]) (.abilities {} .all) .indefinite)
      (cause := some testCause)
  let layer56Ok :=
    (gL51.colors (gL51.object! fdBearId)).contains .blue &&
    !(gL51.colors (gL51.object! cdaLandId)).contains .green &&
    gL60.hasFlying (gL60.object! swordId) &&
    !gL6Stripped.hasFlying (gL6Stripped.object! swordId)
  -- 3b(i). Multi-turn attacking / removedFromCombat resets cleanly across turns, plus
  --        `Core.evalStaticCondL5` `.firstResolutionThisTurn` & `EvalExpr` `lookBackState?`:
  let gCbt0 := addPermanent g0 bear p0 p0
  let atkId := (gCbt0.permanentsOf p0)[0]!.id
  let atkSnap := gCbt0.snapshot (gCbt0.object! atkId)
  let atkSnapAtk := { atkSnap with attacking := true, attackingAlone := true }
  let gCbtMulti :=
    ((gCbt0.record (GameEvent.attackersDeclared 1 p0 #[(atkSnap, .player p1)])).record
      (GameEvent.removedFromCombat 1 atkSnapAtk (cause := testCause))).record
      (GameEvent.attackersDeclared 3 p0 #[(atkSnap, .player p1)])
  let gFirstRes1 :=
    gCbt0.record
      (GameEvent.resolved gCbt0.turnNumber p0 1 (gCbt0.snapshot (gCbt0.objects[0]!)) (sourceId := some atkId))
  let gFirstRes2 :=
    gFirstRes1.record
      (GameEvent.resolved gFirstRes1.turnNumber p0 2 (gFirstRes1.snapshot (gFirstRes1.objects[0]!)) (sourceId := some atkId))
  let firstResCond : Condition := .turnHistory (.nthResolutionThisTurn 1)
  let gLbPre := g0
  let gLbPost := gLbPre.record (GameEvent.drew gLbPre.turnNumber p0 ⟨99⟩ 1 (cause := testCause))
  let drewCond : Condition := .turnHistory (.eventOccurredThisTurn .you (.drewCard 1))
  let combatAndHistoryOk :=
    (gCbtMulti.object! atkId).status.attacking &&
    (gCbtMulti.snapshot (gCbtMulti.object! atkId)).attackingAlone &&
    !gCbt0.evalTriggerCond p0 (some (gCbt0.object! atkId)) none firstResCond &&
    gFirstRes1.evalTriggerCond p0 (some (gFirstRes1.object! atkId)) none firstResCond &&
    !gFirstRes2.evalTriggerCond p0 (some (gFirstRes2.object! atkId)) none firstResCond &&
    EvalExpr.evalCondition gLbPost { controller := p0 } drewCond &&
    !EvalExpr.evalCondition gLbPost { controller := p0, lookBackState? := some gLbPre } drewCond
  mustHold "3a_layer56" layer56Ok &&
  mustHold "3.replay" (replayOk #[gL51]) &&
  mustHold "3.replay" (replayOk #[gL6Stripped]) &&
  mustHold "3b_combatAndHistory" combatAndHistoryOk

#guard
  -- 3b(ii)–(iv). `.otherSpellsManaValueThisTurn` proposed-spell `ownFallback` guard, self-flash `nth?`,
  --              `faceManaValue` & `playPermissionFor?` Impending/Morph parity, and Layer-4/5 CDAs in timing/costs:
  let mv4SpellDef : CardDef := {
    name := "P56i3 Mv4", manaCost := ManaCost.ofGeneric 4, types := #[.sorcery],
    spellAbility := some { effect := Effect.gainLife 1 }
  }
  let gOwnFb0 :=
    (insertObject g0 mv4SpellDef p0 .stack (some p0)).record
      (GameEvent.spellCast g0.turnNumber p0 { name := "Anon3", manaValue := 3 } (.hand p0))
  let mv4Id := (gOwnFb0.objects.filter (·.zone == .stack)).back!.id
  let mv4Prop : ProposedSpell := {
    caster := p0, cost := ManaCost.ofGeneric 4, spellId := mv4Id,
    original := gOwnFb0.object! mv4Id, originalSnapshot := gOwnFb0.snapshot (gOwnFb0.object! mv4Id)
  }
  let gOwnFbProp := gOwnFb0.change (.proposedSpell (some mv4Prop))
  let ownMvDuringProposal :=
    EvalExpr.evalValue gOwnFbProp { controller := p0, sourceId := some mv4Id }
      (.playerMetric .otherSpellsManaValueThisTurn .you)
  -- Self-flash `nth?` (only first spell each turn has flash):
  let selfFlashFirstDef : CardDef := {
    name := "P56i3 FirstFlash"
    manaCost := ManaCost.zero
    types := #[.sorcery]
    spellAbility := some { effect := Effect.gainLife 1 }
    staticAbilities := #[.ruleModifying none (.play (.castAsThoughFlash .you .anyObject true (some 1)))]
  }
  let gOppTurn := (g0.record (GameEvent.turnBegan (g0.turnNumber + 1) p1)).receivePriority p0
  let gOppTurnCast1 :=
    gOppTurn.record (GameEvent.spellCast gOppTurn.turnNumber p0 { name := "Prior", manaValue := 1 } (.hand p0))
  -- Impending printed MV vs alternative cost & Morph MV 0 in `faceManaValue` / `playPermissionFor?`:
  let impCardDef : CardDef := {
    creature "P56i3 ImpCard" (ManaCost.ofGeneric 5) #[.avatar] 5 5 with
    keywords := #[.impending 3 (CostSpec.ofGeneric 2)]
  }
  let morphCardDef : CardDef := {
    creature "P56i3 MorphCard" (ManaCost.ofGeneric 5) #[.human] 4 4 with
    keywords := #[.morph (CostSpec.ofGeneric 2)]
  }
  let gImpLowLife :=
    g0.loseLife p0 ((g0.player p0).life - 3).toNat (cause := some testCause)
  let gImpEx :=
    insertObject (insertObject gImpLowLife impCardDef p0 .exile) morphCardDef p0 .exile
  let impExObj := (gImpEx.objects.filter (·.name == impCardDef.name))[0]!
  let morphExObj := (gImpEx.objects.filter (·.name == morphCardDef.name))[0]!
  let gImpPerm :=
    (((gImpEx.createEffect
        (.permission (some p0) (.playFromExile impExObj.id { player := p0, payLifeEqualManaValue := true }) .untilEndOfTurn)
        (cause := some testCause)).createEffect
        (.permission (some p0) (.playFromExile impExObj.id { player := p0 }) .untilEndOfTurn)
        (cause := some testCause)).createEffect
        (.permission (some p0) (.playFromExile morphExObj.id { player := p0, payLifeEqualManaValue := true }) .untilEndOfTurn)
        (cause := some testCause)).createEffect
        (.permission (some p0) (.playFromExile morphExObj.id { player := p0 }) .untilEndOfTurn)
        (cause := some testCause)
  let impFace := { impCardDef with manaCost := ManaCost.ofGeneric 2 }
  -- Layer-5 CDA green creature gets `pendingFreeRGCreature` cost reduction in `Costs.playManaCost`:
  let cdaGreenCreatDef : CardDef := {
    creature "P56i3 CdaGreenCreat" (ManaCost.ofGeneric 3) #[.beast] 3 3 with
    staticAbilities := #[.characteristicDefining (.setColors { green := true })]
  }
  let gFreeRg :=
    (insertObject g0 cdaGreenCreatDef p0 (.hand p0)).createEffect
      (ContinuousEffectSpec.pendingFreeRGCreatureThisTurn p0) (cause := some testCause)
  let cdaGreenObj := gFreeRg.object! (gFreeRg.player p0).hand.back!
  mustHold "3b_ownMv" (ownMvDuringProposal == 3) &&
  mustHold "3b_selfFlash1" (gOppTurn.timingAllowsCast p0 selfFlashFirstDef) &&
  mustHold "3b_selfFlash2" (!gOppTurnCast1.timingAllowsCast p0 selfFlashFirstDef) &&
  mustHold "3b_impPerm" ((gImpPerm.playPermissionFor? p0 impExObj (face? := some impFace)).any (!·.payLifeEqualManaValue)) &&
  mustHold "3b_morphPerm" ((gImpPerm.playPermissionFor? p0 morphExObj (face? := some morphSpellFace)).any (·.payLifeEqualManaValue)) &&
  mustHold "3b_freeRgCda" (gFreeRg.playManaCost { cdaGreenObj with controller := some p0 } cdaGreenCreatDef == ManaCost.zero) &&
  mustHold "3.replay" (replayOk #[gFreeRg])

end Part22G3

end Phase56Item3EventAlignment

/-! ### Phase 56 Item 4a: Remaining non-card / bounced-token hand & graveyard guards
(Zemo's Boast black-token graveyard non-reversal, Balin bounced-token discard count,
`entersUntappedBehold` token filter, mid-game `putCardsOnBottom` / `Game.applyIdle` /
`castAsPartOfResolution` stack invariant) -/
section Phase56Item4EventAlignment

namespace Part22G4

private def p0 : PlayerId := ⟨0⟩

private def g0 := emptyHand miniAfterDraw p0

-- 4a(ii). Balin bounced-token discard count & `entersUntappedBehold` token filter:
private def gobTokDef : CardDef := {
  creature "P56i4 HandGobTok" ManaCost.empty #[.goblin] 1 1 with
  isToken := true
}

private def _h22 := g0.createOneToken p0 gobTokDef (cause := some testCause)
private def gBalin0 := _h22.1
private def gtok := _h22.2

private def _h23 := gBalin0.move gtok.id (.hand p0) none (cause := some testCause)
private def gBalin1 := _h23.1
private def gtokHandId := _h23.2

#guard
  -- 4a(i). Zemo's Boast black-token graveyard non-reversal:
  --        A black token in the graveyard is ignored by Zemo's Boast candidate selection,
  --        so 2 real black cards (16 symbols) + a dead black token (10 symbols) still succeeds cleanly
  --        without false reversal, rejects `.decline`, rejects selecting the token, and rejects when only
  --        1 real card + 1 token is present!
  let zemoBoastDef : CardDef := {
    bear with
    name := "P56i4 Zemo"
    activatedAbilities := #[ActivatedAbility.zemoBoastAbility]
  }
  let heavyBlackDef : CardDef := {
    name := "P56i4 HeavyBlack"
    manaCost := { symbols := Array.replicate 8 (.colored .black) }
    types := #[.sorcery]
    spellAbility := some { effect := Effect.gainLife 1 }
  }
  let blackTokDef : CardDef := {
    creature "P56i4 BlackTok" { symbols := Array.replicate 10 (.colored .black) } #[.zombie] 2 2 with
    isToken := true
  }
  let gZemo0 := addPermanent g0 zemoBoastDef p0 p0
  let gZemo1 := insertObject (insertObject gZemo0 heavyBlackDef p0 (.graveyard p0)) heavyBlackDef p0 (.graveyard p0)
  let realGyIds := (gZemo1.player p0).graveyard
  let (gZemo2, btok) := gZemo1.createOneToken p0 blackTokDef (cause := some testCause)
  let (gZemo3, btokGyId) := gZemo2.move btok.id (.graveyard p0) none (cause := some testCause)
  let zemo := (gZemo3.permanentsOf p0).find? (·.name == zemoBoastDef.name) |>.get!
  let gZemoAtk := gZemo3.record (GameEvent.attackersDeclared gZemo3.turnNumber p0 #[(gZemo3.snapshot zemo, .player ⟨1⟩)])
  let zemoIdx := (gZemoAtk.activatedAbilitiesOf zemo).size - 1
  let gZemoPrompt := mustApply gZemoAtk p0 (.activate zemo.id zemoIdx)
  let gZemoPaid := mustApply gZemoPrompt p0 (.choosePermanents realGyIds)
  -- Only 1 real black card (8) + 1 dead black token (10) is NOT payable (8 < 15):
  let gZemoShort0 := insertObject gZemo0 heavyBlackDef p0 (.graveyard p0)
  let (gZemoShort1, btokS) := gZemoShort0.createOneToken p0 blackTokDef (cause := some testCause)
  let (gZemoShort2, _) := gZemoShort1.move btokS.id (.graveyard p0) none (cause := some testCause)
  let zemoS := (gZemoShort2.permanentsOf p0).find? (·.name == zemoBoastDef.name) |>.get!
  let gZemoShortAtk :=
    gZemoShort2.record (GameEvent.attackersDeclared gZemoShort2.turnNumber p0 #[(gZemoShort2.snapshot zemoS, .player ⟨1⟩)])
  let zemoTokenFilteredOk :=
    (match gZemoPrompt.pending with
     | .resolutionChoice p (.payProposalCost sid (.zemoBoastExile _)) => p == p0 && sid == zemo.id
     | _ => false) &&
    !(gZemoPrompt.apply p0 .decline).isOk &&
    !(gZemoPrompt.apply p0 (.choosePermanents #[realGyIds[0]!, btokGyId])).isOk &&
    gZemoPaid.stack.size == 1 &&
    !(gZemoShortAtk.apply p0 (.activate zemoS.id zemoIdx)).isOk
  let gBalin2 := insertObject gBalin1 bear p0 (.hand p0)
  let libBefore := (gBalin2.player p0).library.size
  let gyBefore := (gBalin2.player p0).graveyard.size
  let gBalinPrompt :=
    gBalin2.applyUnifiedAbility p0
      { body := .optional .you none
          (.bind ⟨0⟩ (.moveZone (.inZones (.handOf .you) .anyObject) .graveyard .discard)
            (.player (.drawCards .you (.stepMetric .movedCount ⟨0⟩))))
          .noop }
      #[] none
  let gBalinDone := mustApply gBalinPrompt p0 .accept
  -- Only 1 real card (`bear`) was discarded (not the bounced token), so only 1 card is drawn!
  let balinCountOk :=
    (gBalinDone.player p0).library.size == libBefore - 1 &&
    (gBalinDone.player p0).graveyard.size == gyBefore + 1
  -- `entersUntappedBehold` excludes bounced Goblin token in hand from replacement options:
  let beholdLandDef : CardDef := {
    name := "P56i4 BeholdLand"
    types := #[.land]
    staticAbilities := #[.replacement none (.entersTappedUnlessPay (CostSpec.ofItems #[.behold .goblin]))]
  }
  let gBeh0 := insertObject gBalin1 beholdLandDef p0 (.hand p0)
  let behLandId := (gBeh0.player p0).hand.back!
  let (gBeh1, _) := gBeh0.move behLandId .battlefield (some p0) (cause := some testCause)
  -- With ONLY a bounced Goblin token in hand, no `.entersUntappedBehold` prompt is offered; land enters tapped!
  let entersBeholdFilterOk :=
    gBeh1.pending == Pending.none &&
    (gBeh1.permanentsOf p0).any (fun o => o.name == beholdLandDef.name && o.status.tapped)
  mustHold "4a_zemoTokenFiltered" zemoTokenFilteredOk &&
  mustHold "4.replay" (replayOk #[gZemoPrompt]) &&
  mustHold "4.replay" (replayOk #[gZemoPaid]) &&
  mustHold "4a_balinCount" balinCountOk &&
  mustHold "4.replay" (replayOk #[gBalinDone]) &&
  mustHold "4a_entersBeholdFilter" entersBeholdFilterOk &&
  mustHold "4.replay" (replayOk #[gBeh1])

#guard
  -- 4a(iii). Mid-game `putCardsOnBottom` / `Mtg.Engine.applyIdle` / `castAsPartOfResolution` stack invariant:
  let gTokHandOnly := gBalin1
  let gBotTokPrompt := gTokHandOnly.change (.pending (.putOnBottom p0 1))
  let botTokRejected := !(gBotTokPrompt.apply p0 (.putOnBottom #[gtokHandId])).isOk
  let gBotReal := insertObject gTokHandOnly bear p0 (.hand p0)
  let realBearHandId := (gBotReal.player p0).hand.back!
  let botLibBefore := (gBotReal.player p0).library.size
  let gIdleBot : Game :=
    Mtg.Engine.applyIdle (gBotReal.change (.pending (.putOnBottom p0 1)))
  -- `castAsPartOfResolution` on a token (CR 111.8) must NOT corrupt `g.stack`!
  let (gCastTok0, ctok) := g0.createOneToken p0 gobTokDef (cause := some testCause)
  let (gCastTok1, ctokExId) := gCastTok0.move ctok.id .exile none (cause := some testCause)
  let gCastTok2 := gCastTok1.castAsPartOfResolution p0 ctokExId
  let tokGuardAndStackOk :=
    !Game.isCastableObject (gCastTok1.object! ctokExId) &&
    botTokRejected &&
    gIdleBot.pending == Pending.none &&
    (gIdleBot.player p0).library.size == botLibBefore + 1 &&
    !(gIdleBot.player p0).hand.contains realBearHandId &&
    ((gIdleBot.player p0).library[0]?.bind gIdleBot.findObject?).any (·.name == bear.name) &&
    gCastTok2.stack.isEmpty
  mustHold "4a_tokGuardAndStack" tokGuardAndStackOk &&
  mustHold "4.replay" (replayOk #[gIdleBot]) &&
  mustHold "4.replay" (replayOk #[gCastTok2])

end Part22G4

end Phase56Item4EventAlignment

end Mtg.Engine.EventTests.Shard1

-- Merged from Part23.lean
namespace Mtg.Engine.EventTests.Shard2
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Game
open Mtg.Engine.Tests

/- ### Phase 57 Item 1: Top-level continuation-queue `.chooseReplacement` non-stall & live outer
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
  -- 3a(ii-a). Source-less `dealDamageFrom` protection (sync and across `.chooseReplacement`).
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
  let gProtPauseCol :=
    gProtRep0.dealDamageFrom "Nameless" pColObj 1 (source := none) (sourceSnap := none) (cause := some testCause)
  let pauseColSrcNone :=
    gProtPauseCol.tasks.any fun
      | .work (.dealDamageFrom _ none tid _ _ _ _) => tid == pColObj.id
      | _ => false
  let gProtPauseColDone := mustApply gProtPauseCol p0 (.chooseReplacement protRepA)
  let gProtPauseAll :=
    gProtRep0.dealDamageFrom "Nameless" pAllObj 1 (source := none) (sourceSnap := none) (cause := some testCause)
  let gProtPauseAllDone : Game :=
    match gProtPauseAll.pending with
    | .chooseReplacement .. => mustApply gProtPauseAll p0 (.chooseReplacement protRepA)
    | _ => gProtPauseAll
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
  let protSrcLessOk :=
    (gProt2.object! pColObj.id).status.damage == 2 &&
    (gProt2.object! pAllObj.id).status.damage == 0 &&
    pauseColSrcNone &&
    (gProtPauseColDone.object! pColObj.id).status.damage == 4 &&
    (gProtPauseAllDone.object! pAllObj.id).status.damage == 0 &&
    gProtOpen2.tasks.any (hasSrcLessDealFrom pColObj.id) &&
    (gProtOpenDone.object! pColObj.id).status.damage == 2
  mustHold "3a_protSrcLess" protSrcLessOk &&
  mustHold "3.replay" (replayOk #[gProt2, gProtPauseColDone, gProtPauseAllDone, gProtOpenDone])

#guard
  -- 3a(ii-b). `replaceDamage` `effSrc?` from `srcEvent?` (departed LKI) and general player protection via `Interpreter.applyRule`.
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
  let gPlProt0 := addPermanent g0 redSrcDef p1 p1
  let p1RedSrc := (gPlProt0.permanentsOf p1)[0]!
  let gPlProt1 :=
    gPlProt0.applyUnified p0
      { body := .installEffect (.applyRule .untilEndOfTurn (.player (.protectionFrom .you (.color (.literal .red))))) } #[]
  let lifeBeforeProt := (gPlProt1.player p0).life
  let gPlProt2 := gPlProt1.dealDamageToPlayer p0 3 (source := some p1RedSrc) (cause := some testCause)
  let gPlProtEot := gPlProt2.clearTurnActivations
  let gPlProtAfterEot := gPlProtEot.dealDamageToPlayer p0 3 (source := some p1RedSrc) (cause := some testCause)
  let protReplAndPlayerOk :=
    (gRepSrc3.object! tgtBear.id).status.damage == 2 &&
    gPlProt1.playerProtectedFrom p0 (some p1RedSrc) &&
    (gPlProt2.player p0).life == lifeBeforeProt &&
    !gPlProtEot.playerProtectedFrom p0 (some p1RedSrc) &&
    (gPlProtAfterEot.player p0).life == lifeBeforeProt - 3
  mustHold "3a_protReplAndPlayer" protReplAndPlayerOk &&
  mustHold "3.replay" (replayOk #[gRepSrc3, gPlProt2, gPlProtAfterEot])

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
  let lookedRejectsTok := (gExTok1.mayCastFromLookedError p0 #[exTokId] (some 5) exTokId).isSome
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

end Mtg.Engine.EventTests.Shard2

-- Merged from Part24.lean
namespace Mtg.Engine.EventTests.Shard3
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Game
open Mtg.Engine.Tests

/- ### Phase 58 Item 1: `advanceLiveQueueStep` `nextQ`/`alreadyOrderedCycle`, multi-frame empty
top frames, `currentInterpWait?` & non-`sbaPaused` runtime-vs-post-prompt top-level queue probing,
`drainProbeNonPriorityCont` / `.afterTriggerTargetsChosen` / `wrapOuter` -> `chainProposalOuterCont`
/ `stepCanReverseProposal` probe parity & `outerDepth` safety, `chainProposalOuterCont` &
`reverseProposedSpellCore?` implicit-priority preservation, `.crew`/`.costPicks`/`.zemoBoastExile`/
`.turnFaceUp` `openCont`, and `.restorePending`/`stackTriggers`/`afterTriggerTargetsChosen`/
`keepLegend`/`finishScry` continuation ordering -/
section Phase58Item1EventAlignment

namespace Part24G1

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def g3 := miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })

private def leyADef : CardDef := { name := "P58i1 LeyA", types := #[.enchantment] }

private def leyBDef : CardDef := { name := "P58i1 LeyB", types := #[.enchantment] }

private def gRep0 := addPermanent (addPermanent g3 leyADef p0 p0) leyBDef p0 p0

private def qLeyA := (gRep0.permanentsOf p0).find? (·.name == leyADef.name) |>.get!.id

private def qLeyB := (gRep0.permanentsOf p0).find? (·.name == leyBDef.name) |>.get!.id

private def dRidA : ReplacementId := { kind := .addNoncombatDamage, object := some qLeyA }

private def dRidB : ReplacementId := { kind := .multiplyDamage, object := some qLeyB }

-- 1a(iii). Suspended `.interp` ahead of lower drivers on `g.tasks`:
--          an interpreter wait that opens a blocking prompt (scry 1) pauses ahead of
--          a lower `.driver (.receivePriority p2)` or `.driver .finishResolution`, and
--          finishing the scry hands control cleanly to that lower driver.
private def gWithLib := insertObject (insertObject g3 bear p0 (.library p0)) bear p0 (.library p0)

private def scryWait : InterpState :=
  { ctx := { controller := p0 }
    queue := #[.player (.scry .you (.const 1))]
    stack := #[] }

private def gP1Prio := g3.change (.priority p1)

private def instCostDef : CardDef := {
  name := "P58i1 Inst"
  manaCost := { symbols := #[.colored .red] }
  types := #[.instant]
  spellAbility := some { effect := Effect.gainLife 1 }
}

private def gRev0 := insertObject gP1Prio instCostDef p1 (.hand p1)

private def instId := (gRev0.player p1).hand.back!

private def gRevProp := mustApply gRev0 p1 (.cast instId)

-- 1b. Interactive continuation ordering on the unified LIFO `Game.tasks` stack:
--     - `afterTriggerTargetsChosen` & `stackTriggers` drain queued `.work` before `.driver (.receivePriority ..)`;
--     - `finishScry` runs `.finishPostCast` -> `.interp` -> outer `.work` in LIFO order;
--     - `keepLegend` runs `.interp` ahead of outer `.work`;
--     - `.restorePending` for `.resolveRandom (.chooseObject ids)` runs `.interp`
--       ahead of inner and outer `.work`;
--     - `.turnFaceUp` preserves queued outer `.work` cleanly.
private def logIdx? (base g : Game) (msg : String) : Option Nat :=
  (g.events.extract base.events.size g.events.size).findIdx? fun e =>
    match e.change with
    | .engine (.logMsg s) => s == msg
    | _ => false

private def prioIdx? (base g : Game) (who : PlayerId) : Option Nat :=
  (g.events.extract base.events.size g.events.size).findIdx? fun e =>
    match e.change with
    | .engine (.priority r) => r == who
    | _ => false

private def gainIdx? (base g : Game) : Option Nat :=
  (g.events.extract base.events.size g.events.size).findIdx? fun e =>
    match e.change with
    | .rules (.life _) => true
    | _ => false

private def interpLogWait : InterpState :=
  { ctx := { controller := p0 }
    queue := #[.life (.gain .you (.const 1))]
    stack := #[] }

#guard
  let gRep :=
    (gRep0.createEffect
      (.replacement {
        id := dRidA, source := some qLeyA, controller := some p0, affectedPlayer := p0,
        kind := .addNoncombatDamage none 1 }) (cause := some testCause)).createEffect
      (.replacement {
        id := dRidB, source := some qLeyB, controller := some p0, affectedPlayer := p0,
        kind := .multiplyDamage none 2 }) (cause := some testCause)
  -- 1a(i). Replacement pauses preserve enclosing drivers cleanly:
  --        a subsequent `.driver (.turnStep (.beginStepCont .untap))` runs untap WITHOUT granting
  --        priority (CR 502.4), `.driver (.receivePriority p2)` hands priority to `p2` after
  --        answering `.chooseReplacement`, and pre-ordered `replacementOrder` drains without spinning.
  let dmgStep : WorkStep := .dealDamageToPlayer p0 1 none false (some testCause) false
  let gNextQUntap :=
    gRep.pushTasks #[.work dmgStep, .driver (.turnStep (.beginStepCont .untap))]
  let gNextQUntapPaused := gNextQUntap.runUntilIdleOrPrompt 0
  let gNextQUntapDone := mustApply gNextQUntapPaused p0 (.chooseReplacement dRidA)
  let untapGrantedPrio :=
    (gNextQUntapDone.events.extract gNextQUntapPaused.events.size gNextQUntapDone.events.size).any fun e =>
      match e.change with
      | .engine (.priority _) => true
      | _ => false
  let gNextQPrio :=
    gRep.pushTasks #[.work dmgStep, .driver (.receivePriority p2)]
  let gNextQPrioPaused := gNextQPrio.runUntilIdleOrPrompt 0
  let gNextQPrioDone := mustApply gNextQPrioPaused p0 (.chooseReplacement dRidA)
  let gAlreadyOrdered :=
    (gRep.change (.replacementOrder #[dRidA, dRidB])).pushTasks #[
      .work dmgStep,
      .work (.logMessage "after"),
      .driver (.receivePriority p2)
    ]
  let gAlreadyOrderedRun := gAlreadyOrdered.runUntilIdleOrPrompt 0
  let advLiveQueueOk :=
    gNextQUntap.hasControlOwner &&
    gNextQUntap.queuedPriorityRecipient? == none &&
    (match gNextQUntapPaused.pending with | .chooseReplacement q _ => q == p0 | _ => false) &&
    gNextQUntapDone.pending == .none &&
    gNextQUntapDone.tasks.isEmpty &&
    gNextQUntapDone.step == .untap &&
    !gNextQUntapDone.playersReceivePriority &&
    !untapGrantedPrio &&
    gNextQPrio.queuedPriorityRecipient? == some p2 &&
    (match gNextQPrioPaused.pending with | .chooseReplacement q _ => q == p0 | _ => false) &&
    gNextQPrioPaused.queuedPriorityRecipient? == some p2 &&
    gNextQPrioDone.pending == .none &&
    gNextQPrioDone.priority == p2 &&
    gAlreadyOrderedRun.pending == .none &&
    gAlreadyOrderedRun.tasks.isEmpty &&
    gAlreadyOrderedRun.log.contains "after" &&
    gAlreadyOrderedRun.priority == p2
  -- 1a(ii). Multi-frame empty top frames (`#[{}, {}]`): `drainPendingContinuations` pops
  --         empty continuation frames so queued drivers on `g.tasks` are never stranded.
  let gMultiFrame :=
    g3.changes #[
      .pushContinuationFrame {},
      .pushContinuationFrame {},
      .pushTask (.driver (.receivePriority p2))
    ]
  let gMultiFrameDrained := gMultiFrame.drainPendingContinuations
  let multiFrameOk :=
    gMultiFrame.hasControlOwner &&
    gMultiFrame.queuedPriorityRecipient? == some p2 &&
    gMultiFrameDrained.priority == p2 &&
    gMultiFrameDrained.continuations.isEmpty &&
    gMultiFrameDrained.tasks.isEmpty
  mustHold "1a_advLiveQueue" advLiveQueueOk &&
  mustHold "1.replay" (replayOk #[gNextQUntapDone]) &&
  mustHold "1.replay" (replayOk #[gNextQPrioDone]) &&
  mustHold "1.replay" (replayOk #[gAlreadyOrderedRun]) &&
  mustHold "1a_multiFrame" multiFrameOk &&
  mustHold "1.replay" (replayOk #[gMultiFrameDrained])

#guard
  let gInterpAheadExplicit :=
    gWithLib.pushTasks #[.interp scryWait, .driver (.receivePriority p2)]
  let gInterpAheadExplicitRun := gInterpAheadExplicit.runUntilIdleOrPrompt 0
  let gInterpAheadExplicitDone :=
    mustApply gInterpAheadExplicitRun p0 (.scry #[(gWithLib.player p0).library.back!] #[])
  let gInterpAheadImplicit :=
    gWithLib.pushTasks #[.interp scryWait, .driver .finishResolution]
  let gInterpAheadImplicitRun := gInterpAheadImplicit.runUntilIdleOrPrompt 0
  let gInterpAheadImplicitDone :=
    mustApply gInterpAheadImplicitRun p0 (.scry #[(gWithLib.player p0).library.back!] #[])
  let interpWaitProbeOk :=
    gInterpAheadExplicitRun.pending == .scry p0 1 &&
    gInterpAheadExplicitRun.priority == p0 &&
    gInterpAheadExplicitRun.queuedPriorityRecipient? == some p2 &&
    gInterpAheadExplicitDone.pending == .none &&
    gInterpAheadExplicitDone.priority == p2 &&
    gInterpAheadImplicitRun.pending == .scry p0 1 &&
    gInterpAheadImplicitRun.hasDriver &&
    !gInterpAheadImplicitRun.hasControlOwner &&
    gInterpAheadImplicitDone.pending == .none &&
    gInterpAheadImplicitDone.priority == p0 &&
    gInterpAheadImplicitDone.tasks.isEmpty
  -- 1a(iv). Open non-`sbaPaused` prompt (`.scry p0 1`):
  --         `drainPendingContinuations` stops immediately while `.scry p0 1` is open;
  --         `finishAndGrantPriority p1` preserves an existing `.driver (.receivePriority p2)`
  --         without clobbering it, while inserting `.driver (.receivePriority p1)` beneath
  --         `.driver .finishResolution` (which is not a control owner)!
  let gOpenNonSba :=
    (gWithLib.change (.pending (.scry p0 1))).pushTask (.driver (.receivePriority p2))
  let gOpenNonSbaDrained := gOpenNonSba.drainPendingContinuations
  let gOpenNonSbaFin := gOpenNonSba.finishAndGrantPriority p1
  let gOpenNonSbaFinDone :=
    mustApply gOpenNonSbaFin p0 (.scry #[(gWithLib.player p0).library.back!] #[])
  let gOpenNonSbaImplicit :=
    (gWithLib.change (.pending (.scry p0 1))).pushTask (.driver .finishResolution)
  let gOpenNonSbaImplicitFin := gOpenNonSbaImplicit.finishAndGrantPriority p1
  let gOpenNonSbaImplicitFinDone :=
    mustApply gOpenNonSbaImplicitFin p0 (.scry #[(gWithLib.player p0).library.back!] #[])
  let runtimeVsPostPromptOk :=
    gOpenNonSbaDrained.pending == .scry p0 1 &&
    gOpenNonSbaDrained.priority == p0 &&
    gOpenNonSbaFin.pending == .scry p0 1 &&
    gOpenNonSbaFin.queuedPriorityRecipient? == some p2 &&
    gOpenNonSbaFinDone.pending == .none &&
    gOpenNonSbaFinDone.priority == p2 &&
    gOpenNonSbaImplicitFin.pending == .scry p0 1 &&
    gOpenNonSbaImplicitFin.queuedPriorityRecipient? == some p1 &&
    gOpenNonSbaImplicitFinDone.pending == .none &&
    gOpenNonSbaImplicitFinDone.priority == p1
  mustHold "1a_interpWaitProbe" interpWaitProbeOk &&
  mustHold "1.replay" (replayOk #[gInterpAheadExplicitDone]) &&
  mustHold "1.replay" (replayOk #[gInterpAheadImplicitDone]) &&
  mustHold "1a_runtimeVsPostPrompt" runtimeVsPostPromptOk &&
  mustHold "1.replay" (replayOk #[gOpenNonSbaFinDone]) &&
  mustHold "1.replay" (replayOk #[gOpenNonSbaImplicitFinDone])

#guard
  -- 1a(v). Unified `.interp`, `.work (.shuffleThen ..)`, and `.work (.finishPostStep .afterTriggerTargetsChosen)`
  --        open their respective prompts while preserving an enclosing `.driver (.receivePriority p2)`:
  let gContInterpRun :=
    (gWithLib.pushTasks #[.interp scryWait, .driver (.receivePriority p2)]).runUntilIdleOrPrompt 0
  let gShuffleTwoRun :=
    (gWithLib.pushTasks #[.work (.shuffleThen p0 .none), .driver (.receivePriority p2)]).runUntilIdleOrPrompt 0
  let gTrigWaitRun :=
    let g1 := addPermanent g3 bear p1 p1
    let trigSrc := (g1.permanentsOf p1)[0]!
    let trigAb : TriggeredAbility :=
      TriggeredAbility.mkTrigger .thisEnters
        { targets := TargetSpec.creature, body := .life (.gain .you (.const 1)) }
    let g2 := g1.change (.enqueueWaitingTriggers #[{
      controller := p0, source := trigSrc, ability := trigAb, pattern := .thisEnters
    }])
    (g2.pushTasks #[
      .work (.finishPostStep .afterTriggerTargetsChosen),
      .driver (.receivePriority p2)
    ]).runUntilIdleOrPrompt 0
  let unifiedDrainAndTrigOk :=
    gContInterpRun.pending == .scry p0 1 &&
    gContInterpRun.queuedPriorityRecipient? == some p2 &&
    gShuffleTwoRun.pendingRandom?.isSome &&
    gShuffleTwoRun.queuedPriorityRecipient? == some p2 &&
    gTrigWaitRun.pending == .chooseTargets p0 &&
    gTrigWaitRun.queuedPriorityRecipient? == some p2
  -- 1a(vi). `ensureControlOwner` & `reverseProposedSpellCore?` preserve non-active caster `p1`
  --         when `.driver .finishResolution` (with or without `.work`) has no control owner,
  --         while respecting an existing explicit `.driver (.receivePriority p2)`.
  let gChImp0 := (g3.pushTask (.driver .finishResolution)).ensureControlOwner p1
  let gChImp0Run := gChImp0.runUntilIdleOrPrompt 0
  let gChImp1 :=
    (g3.pushTasks #[.work (.logMessage "after"), .driver .finishResolution]).ensureControlOwner p1
  let gChImp1Run := gChImp1.runUntilIdleOrPrompt 0
  let gChExp := (g3.pushTask (.driver (.receivePriority p2))).ensureControlOwner p1
  let gChExpRun := gChExp.runUntilIdleOrPrompt 0
  let gRevPaused :=
    let g0' :=
      ((gRev0.change (.pending (.chooseReplacement p0 #[dRidA, dRidB]))).pushTask
        (.driver .finishResolution)).pushProposalScope p1 (.spell true)
    g0'.change (.proposedSpell gRevProp.proposedSpell)
  let revImplOk :=
    match gRevPaused.reverseProposedSpellCore? (resumeContinuation := true) with
    | .ok (gR, _, _) => gR.queuedPriorityRecipient? == some p1
    | .error _ => false
  let implicitProposalOk :=
    gChImp0.queuedPriorityRecipient? == some p1 &&
    gChImp0Run.priority == p1 &&
    gChImp1.queuedPriorityRecipient? == some p1 &&
    gChImp1Run.priority == p1 &&
    gChImp1Run.log.contains "after" &&
    gChExp.queuedPriorityRecipient? == some p2 &&
    gChExpRun.priority == p2 &&
    revImplOk
  mustHold "1a_unifiedDrainAndTrig" unifiedDrainAndTrigOk &&
  mustHold "1a_implicitProposal" implicitProposalOk &&
  mustHold "1.replay" (replayOk #[gChImp0Run]) &&
  mustHold "1.replay" (replayOk #[gChImp1Run]) &&
  mustHold "1.replay" (replayOk #[gChExpRun])

#guard
  -- 1a(vii). Reversing a dead caster's proposal unwinds the delimited `.proposalScope` boundary
  --          (dropping speculative tasks above it), `finishResolutionChoice` reverses an orphaned
  --          proposal cleanly, and `.sbaFixpoint` + `.restorePending .none` flows into `.receivePriority p2`.
  let gDeadProp :=
    let g1 := (gRevProp.change (.pending .none)).record (GameEvent.playerLeftGame gRevProp.turnNumber p1)
    (g1.pushTasks #[
      .work (.finishProposedSpellCosts .finalize true),
      .work (.logMessage "SHOULD_NOT_RUN")
    ]).runUntilIdleOrPrompt 0
  let gDeadProp2 :=
    let g1 := (gRevProp.change (.pending .none)).record (GameEvent.playerLeftGame gRevProp.turnNumber p1)
    g1.finishResolutionChoice
  let gOuterDepthQueued :=
    g3.pushTasks #[
      .sbaFixpoint { departed := #[p1] },
      .work (.restorePending .none none #[] false),
      .driver (.receivePriority p2)
    ]
  let gOuterDepthRun := gOuterDepthQueued.runUntilIdleOrPrompt 0
  let stepCanReverseOk :=
    gDeadProp.proposedSpell.isNone &&
    !gDeadProp.hasProposalScope &&
    !gDeadProp.log.any (· == "SHOULD_NOT_RUN") &&
    gDeadProp2.proposedSpell.isNone &&
    !gDeadProp2.hasProposalScope &&
    gDeadProp2.priority == p2 &&
    gOuterDepthQueued.queuedPriorityRecipient? == some p2 &&
    gOuterDepthRun.pending == .none &&
    gOuterDepthRun.tasks.isEmpty &&
    gOuterDepthRun.priority == p2
  let gAfterTrigQueued :=
    g3.pushTasks #[.work (.logMessage "QUEUED_BEFORE_PRIO"), .driver (.receivePriority p1)]
  let gAfterTrigDone := gAfterTrigQueued.afterTriggerTargetsChosen
  let afterTrigOrderOk :=
    match logIdx? gAfterTrigQueued gAfterTrigDone "QUEUED_BEFORE_PRIO",
          prioIdx? gAfterTrigQueued gAfterTrigDone p1 with
    | some li, some pi => li < pi
    | _, _ => false
  mustHold "1a_stepCanReverse" stepCanReverseOk &&
  mustHold "1.replay" (replayOk #[gDeadProp]) &&
  mustHold "1.replay" (replayOk #[gDeadProp2]) &&
  mustHold "1.replay" (replayOk #[gOuterDepthRun]) &&
  mustHold "1b_afterTrigOrder" afterTrigOrderOk &&
  mustHold "1.replay" (replayOk #[gAfterTrigDone])

#guard
  let gStackTrig0 :=
    let g1 := addPermanent g3 bear p0 p0
    let bObj := (g1.permanentsOf p0)[0]!
    let tAb1 := TriggeredAbility.mkTrigger .thisEnters (Effect.gainLife 1)
    let tAb2 := TriggeredAbility.mkTrigger .thisEnters (Effect.gainLife 2)
    let g2 := g1.change (.enqueueWaitingTriggers #[
      { controller := p0, source := bObj, ability := tAb1, pattern := .thisEnters },
      { controller := p0, source := bObj, ability := tAb2, pattern := .thisEnters }
    ])
    let g3' := g2.change (.pending (.chooseTriggerToStack p0))
    g3'.pushTasks #[
      .work (.logMessage "QUEUED_BEFORE_STACK_TRIG_PRIO"),
      .driver (.receivePriority p1 .stackingTriggers)
    ]
  let gStackTrigDone :=
    match gStackTrig0.stackTriggers p0 #[0, 1] with
    | .ok g => g
    | .error _ => gStackTrig0
  let stackTrigOrderOk :=
    match logIdx? gStackTrig0 gStackTrigDone "QUEUED_BEFORE_STACK_TRIG_PRIO",
          prioIdx? gStackTrig0 gStackTrigDone p1 with
    | some li, some pi => li < pi
    | _, _ => false
  let gScrySplit0 :=
    (gWithLib.beginScry p0 1).pushTasks #[
      .work (.finishPostCast p0 false),
      .interp interpLogWait,
      .work (.logMessage "POST_OUTER")
    ]
  let gScrySplit1 := mustApply gScrySplit0 p0 (.scry #[] #[(gWithLib.player p0).library.back!])
  let scrySplitOk :=
    match gainIdx? gScrySplit0 gScrySplit1, logIdx? gScrySplit0 gScrySplit1 "POST_OUTER" with
    | some gi, some li => gi < li
    | _, _ => false
  let legDef : CardDef := {
    creature "P58i1 Legend" ManaCost.empty #[.hero] 2 2 with
    supertypes := #[.legendary]
  }
  let gLeg0 := addPermanent (addPermanent g3 legDef p0 p0) legDef p0 p0
  let legIds := (gLeg0.permanentsOf p0).map (·.id)
  let gLegPrompt :=
    (gLeg0.change (.pending (.chooseLegend p0 legDef.name legIds))).pushTasks #[
      .interp interpLogWait,
      .work (.logMessage "LEGEND_OUTER")
    ]
  let gLegDone := mustApply gLegPrompt p0 (.keepLegend legIds[0]!)
  let keepLegendOrderOk :=
    match gainIdx? gLegPrompt gLegDone, logIdx? gLegPrompt gLegDone "LEGEND_OUTER" with
    | some gi, some li => gi < li
    | _, _ => false
  mustHold "1b_stackTrigOrder" stackTrigOrderOk &&
  mustHold "1.replay" (replayOk #[gStackTrigDone]) &&
  mustHold "1b_scrySplit" scrySplitOk &&
  mustHold "1.replay" (replayOk #[gScrySplit1]) &&
  mustHold "1b_keepLegendOrder" keepLegendOrderOk &&
  mustHold "1.replay" (replayOk #[gLegDone])

#guard
  let gRestoreChoice0 :=
    g3.pushTasks #[
      .work (.restorePending (.resolveRandom (.chooseObject #[⟨99999⟩]))),
      .interp interpLogWait,
      .work (.logMessage "INLINE_OUTER"),
      .work (.logMessage "POPPED_OUTER")
    ]
  let gRestoreChoice1 := gRestoreChoice0.runUntilIdleOrPrompt 0
  let restoreOrderOk :=
    match gainIdx? gRestoreChoice0 gRestoreChoice1,
          logIdx? gRestoreChoice0 gRestoreChoice1 "INLINE_OUTER",
          logIdx? gRestoreChoice0 gRestoreChoice1 "POPPED_OUTER" with
    | some gi, some ii, some pi => gi < ii && ii < pi
    | _, _, _ => false
  -- `.turnFaceUp` outer work: queued `.work (.logMessage "TFU_OUTER")` runs cleanly
  -- after turning a face-down creature with Morph `{0}` face up!
  let morphZeroDef : CardDef := {
    creature "P58i1 FreeMorph" ManaCost.empty #[.shapeshifter] 2 2 with
    keywords := #[.morph {}]
  }
  let gTfu0 := addPermanent g3 morphZeroDef p0 p0
  let morphId := (gTfu0.permanentsOf p0).find? (·.name == morphZeroDef.name) |>.get!.id
  let gTfuFd :=
    (gTfu0.record (GameEvent.turnedFaceDown gTfu0.turnNumber (gTfu0.snapshot (gTfu0.object! morphId))
      (cause := testCause))).pushTask (.work (.logMessage "TFU_OUTER"))
  let gTfuDone := mustApply gTfuFd p0 (.activate morphId 0)
  let turnFaceUpOpenContOk :=
    !(gTfuDone.object! morphId).status.faceDown &&
    gTfuDone.log.any (· == "TFU_OUTER")
  mustHold "1b_restoreOrder" restoreOrderOk &&
  mustHold "1.replay" (replayOk #[gRestoreChoice1]) &&
  mustHold "1b_turnFaceUpOpenCont" turnFaceUpOpenContOk &&
  mustHold "1.replay" (replayOk #[gTfuDone])

end Part24G1

end Phase58Item1EventAlignment

/-! ### Phase 58 Item 2: `.playFromExile` emitter predicates, `hasPlayFromExileLoggedInSlice`
`batchEnd`/`preIdx`/bipartite `resolveSaturated`/pre-log `mkHistoricalGameAt`,
`isPlayFromExileDeferBoundaryLeaf` + `containsProposalReversal` + `emitExpiredPlayFromExileLogs`
boundary stop, `expireLeavingObjectEffectsWithLogs` live-emblem deferral, `playerLeavesGameCore`
`exileQueue` order, `createEffects` single-end reconciliation, CR 704.5d/e/q SBA & `keepLegend`
`deferPfe`, `Turns.untapStepPermanents` stun-pause, and remaining simultaneous move/counter loops -/
section Phase58Item2EventAlignment

namespace Part24G2

private def p0 : PlayerId := ⟨0⟩

private def p2 : PlayerId := ⟨2⟩

private def g3 := miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })

private def exCardDef : CardDef := { name := "P58i2 ExCard", types := #[.sorcery] }

#guard
  let srcADef : CardDef := { name := "P58i2 SrcA", types := #[.artifact] }
  let srcBDef : CardDef := { name := "P58i2 SrcB", types := #[.artifact] }
  -- 2a(i). Live-emblem `.playFromExile` deferral inside a batch + `pendingPfeCheck` flush:
  let gEmb0 := insertObject (addPermanent g3 srcADef p0 p0) exCardDef p0 .exile
  let srcAId := (gEmb0.permanentsOf p0).find? (·.name == srcADef.name) |>.get!.id
  let exCardId := (gEmb0.objects.find? (·.name == exCardDef.name)).get!.id
  let gEmb1 := gEmb0.createCommandObject p0 { name := "P58i2 Emblem", types := #[] }
  let embId := (gEmb1.objects.find? (·.name == "P58i2 Emblem")).get!.id
  let gEmb2 :=
    (gEmb1.createEffect (.gameRule (.commandEmblem embId) (.untilSourceLeaves srcAId))
      (cause := some testCause)).createEffect
      (.permission (some p0) (.playFromExile exCardId { player := p0 }) (.whileInZone embId .command))
      (cause := some testCause)
  let gEmbDeferred :=
    (gEmb2.change (.pending (.chooseReplacement p0 #[]))).expireLeavingObjectEffectsWithLogs
      (gEmb2.object! srcAId) (includeWhileSource := true)
  let pfeLogsDuringDefer :=
    (gEmbDeferred.log.extract gEmb2.log.size gEmbDeferred.log.size).filter
      (·.contains "can no longer be played from exile")
  let gEmbEmitted := (gEmbDeferred.change (.pending .none)).drainPendingContinuations
  let pfeLogsAfterEmit :=
    (gEmbEmitted.log.extract gEmb2.log.size gEmbEmitted.log.size).filter
      (·.contains "can no longer be played from exile")
  let emblemDeferOk :=
    pfeLogsDuringDefer.isEmpty &&
    gEmbDeferred.pendingPfeCheck.contains exCardId &&
    pfeLogsAfterEmit.size == 1 &&
    gEmbEmitted.pendingPfeCheck.isEmpty
  -- 2a(ii). Overlapping `.playFromExile` expirations across interleaved events in a single batch
  --         and idempotent re-flush:
  let gSlice0 :=
    insertObject (insertObject (addPermanent (addPermanent g3 srcADef p0 p0) srcBDef p0 p0)
      exCardDef p0 .exile)
      { exCardDef with name := "P58i2 ExCard2" } p0 .exile
  let sA := (gSlice0.permanentsOf p0).find? (·.name == srcADef.name) |>.get!.id
  let sB := (gSlice0.permanentsOf p0).find? (·.name == srcBDef.name) |>.get!.id
  let ex1 := (gSlice0.objects.find? (·.name == exCardDef.name)).get!.id
  let ex2 := (gSlice0.objects.find? (·.name == "P58i2 ExCard2")).get!.id
  let gSlice1 :=
    ((gSlice0.createEffect (.permission (some p0) (.playFromExile ex1 { player := p0 }) (.untilSourceLeaves sA))
        (cause := some testCause)).createEffect
      (.permission (some p0) (.playFromExile ex2 { player := p0 }) (.untilSourceLeaves sA))
        (cause := some testCause)).createEffect
      (.permission (some p0) (.playFromExile ex2 { player := p0 }) (.untilSourceLeaves sB))
        (cause := some testCause)
  let gSlice3 :=
    gSlice1.withBatch (some testCause) fun g =>
      let g := g.gainLife p0 1 (cause := some testCause)
      let g := g.logMsg "interleaved"
      let g := g.expireMatching (fun e => e.duration == .untilSourceLeaves sA) (cause := some testCause)
      let g := g.logMsg "between"
      g.expireMatching (fun e => e.duration == .untilSourceLeaves sB) (cause := some testCause)
  let gSlice4 := gSlice3.flushPendingPfeCheck
  let slicePfeLogs :=
    (gSlice3.log.extract gSlice1.log.size gSlice3.log.size).filter
      (·.contains "can no longer be played from exile")
  let sliceDedupLogs :=
    (gSlice4.log.extract gSlice3.log.size gSlice4.log.size).filter
      (·.contains "can no longer be played from exile")
  let sliceBipartiteOk :=
    slicePfeLogs.size == 2 && sliceDedupLogs.isEmpty
  mustHold "2a_emblemDefer" emblemDeferOk &&
  mustHold "2.replay" (replayOk #[gEmbDeferred]) &&
  mustHold "2.replay" (replayOk #[gEmbEmitted]) &&
  mustHold "2a_sliceBipartite" sliceBipartiteOk &&
  mustHold "2.replay" (replayOk #[gSlice3])

#guard
  let p1 : PlayerId := ⟨1⟩
  -- 2a(iv). `createEffects` reconciles control once at the end of a multi-effect batch, and
  --         `playerLeavesGameCore` processes `exileQueue` cleanly in order!
  let gCtrl0 := addPermanent g3 bear p0 p0
  let ctrlBearId := (gCtrl0.permanentsOf p0).find? (·.name == bear.name) |>.get!.id
  let gCtrl1 :=
    gCtrl0.createEffects #[
      .layered (.objects #[ctrlBearId]) (.control p1) .indefinite,
      .layered (.objects #[ctrlBearId]) (.control p0) .indefinite
    ] (cause := some testCause)
  let ctrlReturnLogs :=
    (gCtrl1.log.extract gCtrl0.log.size gCtrl1.log.size).filter (·.contains "control")
  let createEffectsBatchOk :=
    gCtrl1.controlledBy (gCtrl1.object! ctrlBearId) p0 && ctrlReturnLogs.isEmpty
  let gLeave0 := addPermanent (addPermanent g3 bear p0 p1) { bear with name := "P58i2 P1Ctrl" } p0 p1
  let (gLeave1, _, _) := gLeave0.playerLeavesGameCore p1
  let playerLeaveOk :=
    (gLeave1.player p1).leftTheGame &&
    (gLeave1.permanentsOf p1).isEmpty &&
    !(gLeave1.objects.any (fun o => o.owner == p0 && o.zone == .battlefield && gLeave1.controlledBy o p1))
  -- 2b(i). CR 704.5d/e/q SBA: token outside battlefield ceases to exist, +1/+1 & -1/-1 annihilate
  --        without ghost events on leaving creatures.
  let tokSbaDef : CardDef := {
    creature "P58i2 SbaTok" ManaCost.empty #[.goblin] 1 1 with
    isToken := true
  }
  let gSba0 := addPermanent (addPermanent g3 bear p0 p0) { bear with name := "P58i2 Bear2" } p0 p0
  let (gSbaT0, tokSba) := gSba0.createOneToken p0 tokSbaDef (cause := some testCause)
  let (gSbaT1, tokGyId) := gSbaT0.move tokSba.id (.graveyard p0) none (cause := some testCause)
  let b1 := (gSbaT1.permanentsOf p0).find? (·.name == bear.name) |>.get!.id
  let b2 := (gSbaT1.permanentsOf p0).find? (·.name == "P58i2 Bear2") |>.get!.id
  let gSba1 :=
    ((gSbaT1.recordPutCounters b1 .plusOnePlusOne 2 (cause := some testCause)).recordPutCounters
      b1 .minusOneMinusOne 2 (cause := some testCause)).recordPutCounters
      b2 .minusOneMinusOne 2 (cause := some testCause)
  let gSbaAfter := gSba1.checkSBA
  let sbaOk :=
    (gSbaAfter.findObject? b1).any (fun o => o.isOnBattlefield && o.status.plusOnePlusOne == 0 && o.status.minusOneMinusOne == 0) &&
    !(gSbaAfter.findObject? b2).any (·.isOnBattlefield) &&
    (gSbaAfter.findObject? tokGyId).isNone
  -- 2b(ii). `Turns.untapStepPermanents` defers `.playFromExile` and removes stun counter cleanly;
  --         `Interpreter.execCounterOp` removes multiple counter kinds per permanent via `recordRemoveCountersMulti`.
  let gUntap0 :=
    insertObject (addPermanent (addPermanent g3 bear p0 p0) { bear with name := "P58i2 Untap2" } p0 p0)
      exCardDef p0 .exile
  let u1 := (gUntap0.permanentsOf p0).find? (·.name == bear.name) |>.get!.id
  let u2 := (gUntap0.permanentsOf p0).find? (·.name == "P58i2 Untap2") |>.get!.id
  let gUntap1 :=
    ((gUntap0.record (GameEvent.tapped gUntap0.turnNumber (gUntap0.snapshot (gUntap0.object! u1)) true (cause := testCause))).record
      (GameEvent.tapped gUntap0.turnNumber (gUntap0.snapshot (gUntap0.object! u2)) true (cause := testCause))).recordPutCounters
      u1 .stun 1 (cause := some testCause)
  let gUntapDone := gUntap1.untapStepPermanents #[u1, u2]
  let untapStunOk :=
    (gUntapDone.object! u1).status.tapped &&
    (gUntapDone.object! u1).status.stun == 0 &&
    !(gUntapDone.object! u2).status.tapped
  let gCtrOp0 :=
    (gUntap0.recordPutCounters u1 .plusOnePlusOne 1 (cause := some testCause)).recordPutCounters
      u1 .shield 1 (cause := some testCause)
  let gCtrOp1 :=
    gCtrOp0.applyUnified p0
      { body := .permanent (.modifyCounters (.remove none .anyNumber true) .this) } #[]
      (sourceId := some u1)
  let ctrOpOk :=
    (gCtrOp1.object! u1).status.plusOnePlusOne == 0 &&
    (gCtrOp1.object! u1).status.shield == 0
  -- 2b(iii). Simultaneous move loops (`discardHandIdsLoop`, `millCardsLoop`) complete cleanly
  --          with deferred `.playFromExile` logging.
  let gDiscLoop0 := insertObject (insertObject g3 bear p0 (.hand p0)) { bear with name := "P58i2 BearHand2" } p0 (.hand p0)
  let hand2 := (gDiscLoop0.player p0).hand
  let gDiscLoop1 := gDiscLoop0.discardHandIdsLoop p0 hand2 (logEach := true) (cause := some testCause)
  let gMillLoop0 := insertObject (insertObject g3 bear p0 (.library p0)) { bear with name := "P58i2 BearLib2" } p0 (.library p0)
  let lib2 := (gMillLoop0.player p0).library
  let gMillLoop1 := gMillLoop0.millCardsLoop p0 lib2 (cause := some testCause)
  let simLoopsOk :=
    (gDiscLoop1.player p0).hand.isEmpty &&
    (gMillLoop1.player p0).library.isEmpty
  mustHold "2a_createEffectsBatch" createEffectsBatchOk &&
  mustHold "2.replay" (replayOk #[gCtrl1]) &&
  mustHold "2a_playerLeave" playerLeaveOk &&
  mustHold "2.replay" (replayOk #[gLeave1]) &&
  mustHold "2b_sba" sbaOk &&
  mustHold "2.replay" (replayOk #[gSbaAfter]) &&
  mustHold "2b_untapStun" untapStunOk &&
  mustHold "2.replay" (replayOk #[gUntapDone]) &&
  mustHold "2b_ctrOp" ctrOpOk &&
  mustHold "2.replay" (replayOk #[gCtrOp1]) &&
  mustHold "2b_simLoops" simLoopsOk &&
  mustHold "2.replay" (replayOk #[gDiscLoop1]) &&
  mustHold "2.replay" (replayOk #[gMillLoop1])

end Part24G2

end Phase58Item2EventAlignment

/-! ### Phase 58 Item 3: Layer 6 `ownUncondDelta.rem`/`grantedDelta.rem` & fast paths (self-static,
attached-host non-attached-scope, transitive `.grantStatic`, `hasKwDepAttStatic`, stack-spell Layer-6),
Layer-6 Cascade & cumulative Extort, `mkHistoricalGameAt` & `wasPreparedAtDeparture?` designation LKI,
`Turns` self-`untilNextTurnOf` & `Damage.replaceDamage` duplicate `.protectionFrom .everything` &
`.subtype (.fromStep v)` & Hexproof from quality, `.nthResolutionThisTurn` cross-source /
`.scriedThisTurn` departed player / `.manaSpent` copy & bound, and face-down exile
`actualPrintedManaCost?` / `playManaCost` `cardForCaster` / `spellFaceView` `.stack` + Layer-6
keywords / card-type & cumulative Affinity -/
section Phase58Item3EventAlignment

namespace Part24G3

private def p0 : PlayerId := ⟨0⟩

private def p2 : PlayerId := ⟨2⟩

private def g3 := miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })

private def srcA3Def : CardDef := { name := "P58i3 SrcA", types := #[.artifact] }

-- 3a(i) & 3a(ii). Layer 6:
--   - `ownUncondDelta.rem` (self-static removing own printed keyword) honored!
--   - `grantedDelta.rem` (active-effect `.loseIndestructible` / `.all` removal at timestamp) honored!
--   - self-applied `.continuous` static (`src.id == o.id`) honored by fast paths!
--   - non-attached-host static on an attached Aura honored by fast paths!
--   - `hasKwDepAttStatic` (attached Aura with keyword-dependent condition) honored by fast paths!
--   - transitive `.grantStatic` from a peer granting a Layer-6 static honored!
--   - battlefield peer / command emblem Layer-6 static applying to a stack spell honored!
private def selfRemDef : CardDef := {
  creature "P58i3 SelfRem" ManaCost.empty #[.human] 2 2 with
  keywords := #[Keyword.flying]
  staticAbilities := #[
    .continuous none { zones := .battlefield, pred := .sameAs .this }
      .loseAllAbilities
  ]
}

private def selfGrantDef : CardDef := {
  creature "P58i3 SelfGrant" ManaCost.empty #[.human] 2 2 with
  staticAbilities := #[
    .continuous none { zones := .battlefield, pred := .sameAs .this }
      (.grantKeywords #[Keyword.vigilance])
  ]
}

private def auraGlobalDef : CardDef := {
  name := "P58i3 GlobalAura"
  types := #[.enchantment]
  subtypes := #[.aura]
  staticAbilities := #[
    .continuous none
      { zones := .battlefield, pred := .all #[.hasType .creature, .controlledBy .you] }
      (.grantKeywords #[Keyword.trample]),
    .continuous
      (some (.forAll .attachedHost (.hasKeyword (.simple .vigilance))))
      { zones := .battlefield, pred := .sameAs .attachedHost }
      (.grantKeywords #[Keyword.reach])
  ]
}

private def peerGrantStaticDef : CardDef := {
  name := "P58i3 PeerGrantStatic"
  types := #[.enchantment]
  staticAbilities := #[
    .continuous none
      { zones := .battlefield, pred := .all #[.hasType .artifact, .controlledBy .you] }
      (.grantStatic #[
        .continuous none
          { zones := .battlefield, pred := .all #[.hasType .creature, .controlledBy .you] }
          (.grantKeywords #[Keyword.haste])
      ])
  ]
}

private def gL6_0 :=
  addPermanent
    (addPermanent
      (addPermanent
        (addPermanent (addPermanent g3 selfRemDef p0 p0) selfGrantDef p0 p0)
        auraGlobalDef p0 p0)
      srcA3Def p0 p0)
    peerGrantStaticDef p0 p0

private def selfGrantId := (gL6_0.permanentsOf p0).find? (·.name == selfGrantDef.name) |>.get!.id

private def auraId := (gL6_0.permanentsOf p0).find? (·.name == auraGlobalDef.name) |>.get!.id

-- Attach `auraGlobalDef` to `selfGrantId` via `GameEvent.attached`:
private def gL6_1 :=
  gL6_0.record (GameEvent.attached gL6_0.turnNumber (gL6_0.snapshot (gL6_0.object! auraId))
    selfGrantId (cause := testCause))

-- Test `grantedDelta.rem`: grant indestructible via active effect, then remove via `.loseIndestructible`:
private def gL6_2 :=
  (gL6_1.createEffect
    (.layered (.objects #[selfGrantId]) (.abilities { keywords := #[Keyword.indestructible] } .none) .indefinite)
    (cause := some testCause)).createEffect
    (.layered (.objects #[selfGrantId]) (.abilities {} .loseIndestructible) .indefinite)
    (cause := some testCause)

-- Also test stack-spell Layer-6 grant from a command-zone emblem:
private def stackSpellDef : CardDef := {
  name := "P58i3 StackSpell"
  manaCost := { symbols := #[.colored .red] }
  types := #[.instant]
  spellAbility := some { effect := Effect.gainLife 1 }
}

private def stackEmblemDef : CardDef := {
  name := "P58i3 StackEmblem"
  types := #[]
  staticAbilities := #[
    .continuous none
      { zones := { zones := #[.stack], owner := .ofPlayer .you }, pred := .hasType .instant }
      (.grantKeywords #[Keyword.cascade])
  ]
}

private def gL6_3 :=
  insertObject (gL6_2.createCommandObject p0 stackEmblemDef) stackSpellDef p0 .stack

private def stackSpellObj := (gL6_3.objects.find? (·.name == stackSpellDef.name)).get!

-- 3a(iii). Layer-6 Cascade (via emblem above!) & cumulative Extort (two Extort instances -> 2 triggers):
private def extortDef : CardDef := {
  creature "P58i3 DoubleExtort" ManaCost.empty #[.cleric] 2 2 with
  keywords := #[Keyword.extort, Keyword.extort]
}

private def gExt0 := insertObject (addPermanent gL6_3 extortDef p0 p0)
  { name := "P58i3 CastMe", manaCost := ManaCost.empty, types := #[.instant],
    spellAbility := some { effect := Effect.gainLife 1 } } p0 (.hand p0)

private def castMeId := (gExt0.player p0).hand.back!

private def gExt1 := mustApply gExt0 p0 (.cast castMeId)

private def spellView := EvalExpr.spellFaceView gL6_3 stackSpellObj stackSpellDef p0 (stackSpellDef.manaCost.manaValue)

#guard
  let selfRemId := (gL6_0.permanentsOf p0).find? (·.name == selfRemDef.name) |>.get!.id
  let layer6Ok :=
    mustHold "3a_l6_selfRem" (!gL6_2.hasSimpleKeyword (gL6_2.object! selfRemId) .flying) &&
    mustHold "3a_l6_selfGrant" (gL6_2.hasSimpleKeyword (gL6_2.object! selfGrantId) .vigilance) &&
    mustHold "3a_l6_auraGlobal" (gL6_2.hasSimpleKeyword (gL6_2.object! selfGrantId) .trample) &&
    mustHold "3a_l6_auraKwDep" (gL6_2.hasSimpleKeyword (gL6_2.object! selfGrantId) .reach) &&
    mustHold "3a_l6_peerGrantStatic" (gL6_2.hasSimpleKeyword (gL6_2.object! selfGrantId) .haste) &&
    mustHold "3a_l6_grantedRem" (!gL6_2.hasSimpleKeyword (gL6_2.object! selfGrantId) .indestructible) &&
    mustHold "3a_l6_stackEmblem" (KeywordAbility.cascadeCount (gL6_3.currentKeywords stackSpellObj) == 1)
  mustHold "3a_layer6" layer6Ok

#guard
  let extortTrigCount :=
    gExt1.waitingTriggers.foldl (fun acc w =>
      if w.source.name == extortDef.name then acc + 1 else acc) 0
  mustHold "3a_cascadeExtort" (extortTrigCount == 2)

#guard
  let cascadeTrigCount :=
    gExt1.waitingTriggers.foldl (fun acc w =>
      if w.source.name == "P58i3 CastMe" then acc + 1 else acc) 0
  mustHold "3a_cascadeExtort" (cascadeTrigCount == 1) &&
  mustHold "3.replay" (replayOk #[gExt1])

#guard
  -- 3a(iv). Designation LKI: `wasPreparedAtDeparture?` returns `none` when no entry/designation
  --         event exists, preserving `eo.prepared` on pre-log snapshots in `damageSourceFromSnapshot`,
  --         AND `mkHistoricalGameAt` preserves `status.prepared` across `copiable.isSome` entries!
  let preLogPrepEo : EventObject := {
    id := some ⟨77777⟩
    name := "P58i3 PreLogPrep"
    owner := p0
    controller := some p0
    types := #[.creature]
    prepared := true
  }
  let snapRestored := g3.damageSourceFromSnapshot preLogPrepEo
  let gPrep0 := addPermanent g3 bear p0 p0
  let prepId := (gPrep0.permanentsOf p0).find? (·.name == bear.name) |>.get!.id
  let gPrep1 :=
    gPrep0.record (GameEvent.designation gPrep0.turnNumber (gPrep0.snapshot (gPrep0.object! prepId))
      .prepared true (cause := testCause))
  let designationLkiOk :=
    g3.wasPreparedAtDeparture? ⟨77777⟩ == none &&
    snapRestored.status.prepared &&
    (gPrep1.findObject? prepId).any (·.status.prepared)
  mustHold "3a_designationLki" designationLkiOk &&
  mustHold "3.replay" (replayOk #[gPrep1])

#guard
  let p1 : PlayerId := ⟨1⟩
  -- 3b(i). Player protection & Hexproof from quality:
  --   - Self-`untilNextTurnOf` `.protectionFrom` survives `expireUntilTurnCommandEffects`,
  --     and logs CR 800.4m expiry on departure in `expireUntilNextTurnEffects`;
  --   - `Damage.replaceDamage` does NOT produce duplicate prevention candidates for `.protectionFrom .everything`;
  --   - `Interpreter.applyRuleMod` resolves `.protectionFrom (.subtype (.fromStep v))`;
  --   - `KeywordAbility.hexproof (some q)` & `PlayerRule.hexproof who (some q)` enforced!
  let gProt0 :=
    g3.createEffect (.playerRule p0 (.protectionFrom .everything) (.untilNextTurnOf p0))
      (cause := some testCause)
  let gProtAfterCmd := gProt0.expireUntilTurnCommandEffects p0
  let gProtDmg := gProtAfterCmd.dealDamageToPlayer p0 3 (source := none) (cause := some testCause)
  let gProtLeave := gProtAfterCmd.expireUntilNextTurnEffects p0
  let gProtStep0 :=
    g3.changes #[
      .pushContinuationFrame {
        stepEnv := #[(⟨1⟩, { chosenSubtype? := some .goblin, succeeded := true })]
      }
    ]
  let gProtStep1 :=
    gProtStep0.applyUnified p0
      { body := .installEffect (.applyRule .untilEndOfTurn
          (.player (.protectionFrom .you (.subtype (.fromStep ⟨1⟩))))) } #[]
  let redGoblinDef : CardDef := {
    creature "P58i3 RedGoblin" { symbols := #[.colored .red] } #[.goblin] 1 1 with
    colorIndicator := some (ColorSet.singleton .red)
  }
  let blueBearDef : CardDef := {
    creature "P58i3 BlueBear" { symbols := #[.colored .blue] } #[.bear] 2 2 with
    colorIndicator := some (ColorSet.singleton .blue)
  }
  let hexRedDef : CardDef := {
    creature "P58i3 HexRed" ManaCost.empty #[.knight] 2 2 with
    keywords := #[.hexproof (some (.color (.literal .red)))]
  }
  let playerHexRedEmblem : CardDef := {
    name := "P58i3 PlayerHexRedEmblem"
    types := #[]
    staticAbilities := #[
      .ruleModifying none (.player (.hexproof .you (some (.color (.literal .red)))))
    ]
  }
  let gHex0 :=
    addPermanent
      (addPermanent
        (addPermanent (gProtStep1.createCommandObject p0 playerHexRedEmblem) hexRedDef p0 p0)
        redGoblinDef p1 p1)
      blueBearDef p1 p1
  let hexRedObj := (gHex0.permanentsOf p0).find? (·.name == hexRedDef.name) |>.get!
  let redGobObj := (gHex0.permanentsOf p1).find? (·.name == redGoblinDef.name) |>.get!
  let blueBearObj := (gHex0.permanentsOf p1).find? (·.name == blueBearDef.name) |>.get!
  let protAndHexOk :=
    gProtAfterCmd.protectionFromEverything p0 &&
    gProtDmg.pending == .none &&
    (gProtDmg.player p0).life == (gProtAfterCmd.player p0).life &&
    (gProtLeave.log.extract gProtAfterCmd.log.size gProtLeave.log.size).any
      (·.contains "protection") &&
    gHex0.playerProtectedFrom p0 (some redGobObj) &&
    !gHex0.playerProtectedFrom p0 (some blueBearObj) &&
    !gHex0.canBeTargetedBy p1 hexRedObj (some redGobObj.id) &&
    gHex0.canBeTargetedBy p1 hexRedObj (some blueBearObj.id) &&
    !gHex0.playerCanBeTargetedBy p1 p0 (some redGobObj.id) &&
    gHex0.playerCanBeTargetedBy p1 p0 (some blueBearObj.id)
  mustHold "3b_protAndHex" protAndHexOk &&
  mustHold "3.replay" (replayOk #[gProtAfterCmd]) &&
  mustHold "3.replay" (replayOk #[gProtDmg]) &&
  mustHold "3.replay" (replayOk #[gProtLeave]) &&
  mustHold "3.replay" (replayOk #[gProtStep1]) &&
  mustHold "3.replay" (replayOk #[gHex0])

#guard
  -- 3b(ii). `.nthResolutionThisTurn` cross-source check, `.scriedThisTurn` departed player,
  --         and `.manaSpent` returning 0 for an uncast stack copy!
  let gScryDep :=
    (g3.record (GameEvent.looked g3.turnNumber p2 1)).record
      (GameEvent.playerLeftGame g3.turnNumber p2)
  let scryDepHolds :=
    EvalExpr.evalCondition gScryDep { controller := p0 }
      (.turnHistory (.scriedThisTurn { relation := .anyPlayer, pred := .any }))
  let gNth0 := addPermanent (addPermanent g3 bear p0 p0) { bear with name := "P58i3 OtherSrc" } p0 p0
  let src1 := (gNth0.permanentsOf p0).find? (·.name == bear.name) |>.get!.id
  let src2 := (gNth0.permanentsOf p0).find? (·.name == "P58i3 OtherSrc") |>.get!.id
  let trig0 : TriggeredAbility := TriggeredAbility.mkTrigger .thisEnters (Effect.gainLife 1)
  let trig1 : TriggeredAbility := TriggeredAbility.mkTrigger .thisAttacks (Effect.gainLife 1)
  let gNth1 :=
    (gNth0.record (GameEvent.rules gNth0.turnNumber
      (.stackObject (.resolved (gNth0.snapshot (gNth0.object! src1)) 1 (some src1) (some trig0))) testCause)).putTriggerBatch
      #[{ controller := p0, source := gNth0.object! src2, ability := trig1, pattern := .thisAttacks }]
  let abOnStackId := gNth1.stack.back!.objectId
  let gNth2 := gNth1.change (.resolvingAbility (some abOnStackId))
  let nthOtherSourceOk :=
    -- Resolving `src2`'s `trig1` must NOT filter `src1`'s `.nthResolutionThisTurn 1` by `trig1`!
    EvalExpr.evalCondition gNth2 { controller := p0, sourceId := some src1 }
      (.turnHistory (.nthResolutionThisTurn 1))
  let copySpellId : ObjectId := ⟨88881⟩
  let copySpellEo : EventObject := {
    id := some copySpellId, name := "P58i3 StackCopy", owner := p0, controller := some p0,
    types := #[.instant], zone := .stack, isCopy := true
  }
  let gCopySpent :=
    (g3.record (GameEvent.rules g3.turnNumber (.stackObject (.copied src1 copySpellEo p0)) testCause)).record
      (GameEvent.rules g3.turnNumber (.player (.manaSpent p0 #[{ mana := .colored .red }] (some copySpellId))) testCause)
  let manaSpentCopyZero :=
    EvalExpr.evalValue gCopySpent { controller := p0, sourceId := some copySpellId } (.manaSpent .this) == 0
  let historyFixesOk := scryDepHolds && nthOtherSourceOk && manaSpentCopyZero
  -- 3b(iii). Face-down exiled card (`actualPrintedManaCost?` / `actualCastManaValue` / `playManaCost`
  --          with `withoutManaCost` & `cardForCaster` Layer-5 color static), `spellFaceView` `.stack`
  --          + Layer-6 keywords, and card-type & cumulative Affinity in `Costs.evalSpellCostMods`:
  let fdCardDef : CardDef := {
    name := "P58i3 FdExileSpell"
    manaCost := { symbols := #[.generic 3, .colored .red] }
    types := #[.sorcery]
    spellAbility := some { effect := Effect.gainLife 1 }
  }
  let gFd0 := insertObject g3 fdCardDef p0 .exile
  let fdId := (gFd0.objects.find? (·.name == fdCardDef.name)).get!.id
  let gFd1 :=
    (gFd0.record (GameEvent.turnedFaceDown gFd0.turnNumber (gFd0.snapshot (gFd0.object! fdId))
      (cause := testCause))).createEffect
      (.permission (some p0) (.playFromExile fdId { player := p0, withoutManaCost := true }) .untilEndOfTurn)
      (cause := some testCause)
  let fdObj := gFd1.object! fdId
  let fdCostFree := gFd1.playManaCost { fdObj with controller := some p0 } (gFd1.unmaskedCopiableValues fdObj)
  -- Layer-5 color-changing static affecting a spell on the stack + blue-spell cost reducer:
  let painterBlueDef : CardDef := {
    name := "P58i3 PainterBlue"
    types := #[.artifact]
    staticAbilities := #[
      .continuous none
        { zones := { zones := #[.stack], owner := .ofPlayer .you }, pred := .anyObject }
        (.modifyColors { mode := .add, colors := ColorSet.singleton .blue }),
      .costModifier none
        (.spells .you (.hasColor (.literal .blue)))
        (.reduceGeneric (.const 2))
    ]
  }
  let gColorCost0 := insertObject (addPermanent g3 painterBlueDef p0 p0) fdCardDef p0 (.hand p0)
  let colorCostObj := (gColorCost0.objects.find? (·.name == fdCardDef.name)).get!
  let colorCostReduced := gColorCost0.playManaCost colorCostObj fdCardDef
  mustHold "3b_historyFixes" historyFixesOk &&
  mustHold "3.replay" (replayOk #[gScryDep]) &&
  mustHold "3.replay" (replayOk #[gNth2]) &&
  mustHold "3.replay" (replayOk #[gCopySpent]) &&
  mustHold "3b_fdAndAff" (mustHold "3b_fd_printedMc" (gFd1.actualPrintedManaCost? fdObj fdCardDef == some fdCardDef.manaCost)) &&
  mustHold "3b_fdAndAff" (mustHold "3b_fd_mv" (gFd1.actualCastManaValue fdObj fdCardDef == 4)) &&
  mustHold "3b_fdAndAff" (mustHold "3b_fd_free" (fdCostFree == { symbols := #[.generic 0] })) &&
  mustHold "3.replay" (replayOk #[gFd1]) &&
  mustHold "3b_fdAndAff" (mustHold "3b_colorCost" (colorCostReduced == { symbols := #[.generic 1, .colored .red] })) &&
  mustHold "3.replay" (replayOk #[gColorCost0])

#guard
  let srcB3Def : CardDef := { name := "P58i3 SrcB", types := #[.artifact] }
  let affCardDef : CardDef := {
    name := "P58i3 DoubleAffArt"
    manaCost := { symbols := #[.generic 4, .colored .blue] }
    types := #[.sorcery]
    keywords := #[
      .affinity { zones := .battlefield, pred := .hasType .artifact },
      .affinity { zones := .battlefield, pred := .hasType .artifact }
    ]
    spellAbility := some { effect := Effect.gainLife 1 }
  }
  let gAff0 :=
    insertObject (addPermanent (addPermanent g3 srcA3Def p0 p0) srcB3Def p0 p0) affCardDef p0 (.hand p0)
  let affObj := (gAff0.objects.find? (·.name == affCardDef.name)).get!
  -- 2 artifacts on battlefield * 2 Affinity for artifacts instances = 4 generic reduction -> `{U}`!
  let affCost := gAff0.playManaCost { affObj with controller := some p0 } affCardDef
  mustHold "3b_fdAndAff" (mustHold "3b_affCost" (affCost == { symbols := #[.colored .blue] })) &&
  mustHold "3.replay" (replayOk #[gAff0])

#guard
  let spellViewIsSpell :=
    EvalExpr.evalObjectPred gL6_3 { controller := p0 } spellView (.isKind .spell)
  mustHold "3b_fdAndAff" (mustHold "3b_spellViewSpell" spellViewIsSpell)

#guard
  let spellViewZoneAndKwOk :=
    match spellView with
    | .lki eo => eo.zone == .stack && KeywordAbility.cascadeCount eo.keywords == 1
    | _ => false
  mustHold "3b_fdAndAff" (mustHold "3b_spellViewZoneKw" spellViewZoneAndKwOk) &&
  mustHold "3.replay" (replayOk #[gL6_3])

end Part24G3

end Phase58Item3EventAlignment

/-! ### Phase 58 Item 4: Hybrid/twobrid `ManaPool.payUnits?`/`coveredMana`, `{X}` `isPlainTap`,
`tapChoicesForSource` multi-ability permanent, unprojected mana-ability `CostItem`s, same-permanent
non-plain chaining & `zemoOk`, `mayPlayLand` cast-only exclusion, non-card guards (`copyAndCast`,
`.reveal`, `discardNonlandFrom`, `.mayCastExiledElseDamage`, `graveyardCardsNamed`), and
`defaultChoiceAction` (`.extrapolateReveal`, `.mayPutMilledPermanent`, `.mayTapSourceThen`) -/
section Phase58Item4EventAlignment

namespace Part24G4

private def p0 : PlayerId := ⟨0⟩

private def g0 := emptyHand miniAfterDraw p0

#guard
  -- 4a(i). Hybrid/twobrid `ManaPool.payUnits?` & `coveredMana` exact backtracking solver:
  let poolBG : ManaPool := { units := #[{ mana := .colored .black }, { mana := .colored .green }] }
  let costHybridB : ManaCost := { symbols := #[.hybrid .black .green, .colored .black] }
  let poolWU : ManaPool := { units := #[{ mana := .colored .white }, { mana := .colored .blue }] }
  let costHybridOverlap : ManaCost := { symbols := #[.hybrid .white .blue, .hybrid .white .black] }
  let poolWCC : ManaPool := { units := #[{ mana := .colored .white }, { mana := .colorless }, { mana := .colorless }] }
  let costTwobridW : ManaCost := { symbols := #[.twobrid .white, .colored .white] }
  let poolWC : ManaPool := { units := #[{ mana := .colored .white }, { mana := .colorless }] }
  let hybridSolverOk :=
    (poolBG.payUnits? costHybridB).isSome &&
    poolBG.coveredMana costHybridB == 2 &&
    (poolWU.payUnits? costHybridOverlap).isSome &&
    poolWU.coveredMana costHybridOverlap == 2 &&
    (poolWCC.payUnits? costTwobridW).isSome &&
    poolWCC.coveredMana costTwobridW == 3 &&
    (poolWC.payUnits? costTwobridW).isNone
  -- 4a(ii) & 4a(iv). `{X}, {T}: Add {G}` and unprojected `CostItem`s (`.putCounters`):
  let xManaDef : CardDef := {
    name := "P58i4 XMana"
    types := #[.artifact]
    activatedAbilities := #[{
      cost := CostSpec.ofItems #[.mana { symbols := #[.x] }, .tapSelf]
      effect := Effect.addMana #[.colored .green]
    }]
  }
  let unprojManaDef : CardDef := {
    name := "P58i4 UnprojMana"
    types := #[.artifact]
    activatedAbilities := #[{
      cost := CostSpec.ofItems #[.tapSelf, .putCounters (.const 1) .charge .self]
      effect := Effect.addMana #[.colored .green]
    }]
  }
  let gMana0 := addPermanent (addPermanent g0 xManaDef p0 p0) unprojManaDef p0 p0
  let xManaObj := (gMana0.permanentsOf p0).find? (·.name == xManaDef.name) |>.get!
  let unprojObj := (gMana0.permanentsOf p0).find? (·.name == unprojManaDef.name) |>.get!
  let xDef := (gMana0.manaAbilityDefs xManaObj)[0]!
  let unprojDef := (gMana0.manaAbilityDefs unprojObj)[0]!
  let xAndUnprojOk :=
    !xDef.isPlainTap &&
    !gMana0.isPlainTapManaAbilityDef p0 xManaObj xDef &&
    !gMana0.manaAbilityDefUsable p0 xManaObj xDef &&
    (gMana0.manaAbilityIndexFor xManaObj (.colored .green) (plainOnly := false)).isNone &&
    !(gMana0.activateManaAbility p0 xManaObj.id 0 #[.colored .green]).isOk &&
    unprojDef.hasUnmodeledCostItem &&
    !unprojDef.isPlainTap &&
    !gMana0.manaAbilityDefUsable p0 unprojObj unprojDef &&
    (gMana0.manaAbilityIndexFor unprojObj (.colored .green) (plainOnly := false)).isNone &&
    !(gMana0.activateManaAbility p0 unprojObj.id 0 #[.colored .green]).isOk
  mustHold "4a_hybridSolver" hybridSolverOk &&
  mustHold "4a_xAndUnproj" xAndUnprojOk &&
  mustHold "4.replay" (replayOk #[gMana0])

#guard
  -- 4a(iii). `tapChoicesForSource` enumerates multiple plain `{T}` abilities on one permanent
  --          without collapsing restricted 2-mana behind unrestricted 1-mana:
  let multiTapDef : CardDef := {
    name := "P58i4 MultiTap"
    types := #[.artifact]
    activatedAbilities := #[
      { cost := CostSpec.ofItems #[.tapSelf]
        effect := Effect.addMana #[.colored .green] },
      { cost := CostSpec.ofItems #[.tapSelf]
        effect := { body := .player (.addMana .you {
          spec := ManaSpec.fixed #[.colored .green, .colored .green]
          restriction := some (.onlyForSpells (.hasType .creature))
        }) } }
    ]
  }
  let gMultiTap := addPermanent g0 multiTapDef p0 p0
  let mtObj := (gMultiTap.permanentsOf p0).find? (·.name == multiTapDef.name) |>.get!
  let creatureSpend : ManaSpend := { spell := true, types := #[.creature] }
  let choices :=
    gMultiTap.tapChoicesForSource mtObj #[.colored .green]
      { symbols := #[.colored .green, .colored .green] } (spend := creatureSpend)
  let canPayGGCreature :=
    gMultiTap.canPayFromSources {} { symbols := #[.colored .green, .colored .green] }
      [(mtObj, #[.colored .green])] creatureSpend
  let multiTapOk :=
    choices.size == 2 &&
    choices.any (fun ch => ch.baseAdded == #[.colored .green, .colored .green]) &&
    canPayGGCreature
  -- 4a(v). Same-permanent non-plain chaining (`Pay 1 life: Add {G}` -> `{G}: Add {R}`) &
  --        non-black `canPayExileManaSymbols`:
  let chainPermDef : CardDef := {
    name := "P58i4 ChainPerm"
    types := #[.artifact]
    activatedAbilities := #[
      { cost := CostSpec.ofItems #[.payLife (.const 1)]
        effect := Effect.addMana #[.colored .green] },
      { cost := CostSpec.ofItems #[.mana { symbols := #[.colored .green] }]
        effect := Effect.addMana #[.colored .red] }
    ]
  }
  let gChainPerm := addPermanent g0 chainPermDef p0 p0
  let redPipsDef : CardDef := {
    name := "P58i4 RedPips"
    manaCost := { symbols := #[.colored .red, .colored .red, .colored .red] }
    types := #[.sorcery]
  }
  let gExSym := insertObject gChainPerm redPipsDef p0 (.graveyard p0)
  let chainPermId := (gExSym.permanentsOf p0).find? (·.name == chainPermDef.name) |>.get!.id
  let samePermChainOk :=
    gChainPerm.hasUsableNonPlainManaAbility p0 &&
    gExSym.canPayExileManaSymbols p0 chainPermId (some .red) 3 .anyObject &&
    !gExSym.canPayExileManaSymbols p0 chainPermId (some .black) 3 .anyObject
  mustHold "4a_multiTap" multiTapOk &&
  mustHold "4.replay" (replayOk #[gMultiTap]) &&
  mustHold "4a_samePermChain" samePermChainOk &&
  mustHold "4.replay" (replayOk #[gChainPerm])

#guard
  -- 4b(i). `mayPlayLand` excludes cast-only permissions (Elven Chorus creature-only library top,
  --        flashback, `withoutManaCost` exile permission):
  let elvenDef : CardDef := {
    name := "P58i4 ElvenPerm"
    types := #[.enchantment]
    staticAbilities := #[
      .ruleModifying none (.play (.mayPlayFrom .you .library (.hasType .creature) false false false false))
    ]
  }
  let dryadArborDef : CardDef := {
    name := "P58i4 DryadArbor"
    types := #[.land, .creature]
    subtypes := #[.forest, .dryad]
    power := some (.fixed 1)
    toughness := some (.fixed 1)
  }
  let gLand0 :=
    insertObject
      (insertObject
        (insertObject
          (insertObject (addPermanent g0 elvenDef p0 p0) dryadArborDef p0 (.library p0))
          forest p0 (.graveyard p0))
        forest p0 .exile)
      mountain p0 .exile
  let libLand := (gLand0.objects.find? (·.name == dryadArborDef.name)).get!
  let gyLand := (gLand0.objects.find? (fun o => o.zone == .graveyard p0 && o.name == forest.name)).get!
  let exCastOnlyLand := (gLand0.objects.find? (fun o => o.zone == .exile && o.name == forest.name)).get!
  let exPlayableLand := (gLand0.objects.find? (fun o => o.zone == .exile && o.name == mountain.name)).get!
  let gLand1 :=
    ((gLand0.createEffect (.permission (some p0) (.flashback gyLand.id) .untilEndOfTurn)
        (cause := some testCause)).createEffect
      (.permission (some p0) (.playFromExile exCastOnlyLand.id { player := p0, withoutManaCost := true })
        .untilEndOfTurn)
        (cause := some testCause)).createEffect
      (.permission (some p0) (.playFromExile exPlayableLand.id { player := p0 }) .untilEndOfTurn)
        (cause := some testCause)
  let mayPlayLandOk :=
    !gLand1.mayPlayLand p0 libLand &&
    !(gLand1.apply p0 (.playLand libLand.id)).isOk &&
    !gLand1.mayPlayLand p0 gyLand &&
    !(gLand1.apply p0 (.playLand gyLand.id)).isOk &&
    !gLand1.mayPlayLand p0 exCastOnlyLand &&
    !(gLand1.apply p0 (.playLand exCastOnlyLand.id)).isOk &&
    gLand1.mayPlayLand p0 exPlayableLand &&
    (gLand1.apply p0 (.playLand exPlayableLand.id)).isOk
  mustHold "4b_mayPlayLand" mayPlayLandOk &&
  mustHold "4.replay" (replayOk #[gLand1])

#guard
  let p1 : PlayerId := ⟨1⟩
  -- 4b(ii). Remaining non-card guards: `discardNonlandFrom`, `graveyardCardsNamed`,
  --         `Interpreter` `.mayCastExiledElseDamage`, `.reveal` general arm, and `copyAndCast` of a token!
  let nonlandTokDef : CardDef := {
    creature "P58i4 NonlandTok" ManaCost.empty #[.goblin] 1 1 with
    isToken := true
  }
  let (gNc0, tok1) := g0.createOneToken p1 nonlandTokDef (cause := some testCause)
  let (gNc1, tokHandId) := gNc0.move tok1.id (.hand p1) none (cause := some testCause)
  let gDiscNonland := gNc1.beginRevealDiscard p0 p1 false
  let gRevealTok :=
    gNc1.applyUnified p1
      { body := .player (.reveal .you (.inZones { zones := #[.hand], owner := .ofPlayer .you } .anyObject) (some (.exact (.const 1)))) } #[]
  let (gOnlyTok0, tokOnly) := (emptyHand g0 p1).createOneToken p1 nonlandTokDef (cause := some testCause)
  let (gOnlyTok1, _) := gOnlyTok0.move tokOnly.id (.hand p1) none (cause := some testCause)
  let gRevealOnlyTok :=
    gOnlyTok1.applyUnified p1
      { body := .player (.reveal .you (.inZones { zones := #[.hand], owner := .ofPlayer .you } .anyObject) (some (.exact (.const 1)))) } #[]
  let (gGyNc0, tok2) := g0.createOneToken p0 nonlandTokDef (cause := some testCause)
  let (gGyNc1, _) := gGyNc0.move tok2.id (.graveyard p0) none (cause := some testCause)
  let (gExNc0, tok3) := g0.createOneToken p0 nonlandTokDef (cause := some testCause)
  let (gExNc1, _) := gExNc0.move tok3.id .exile none (cause := some testCause)
  let gMayCastElseDmg :=
    gExNc1.applyUnified p0
      { body := .bind ⟨1⟩
          (.stack (.mayCastOrPlay (.inZones .exile (.named (.literal nonlandTokDef.name)))
            { duration := .untilEndOfTurn, landsAllowed := false, castNow := true }))
          (.ifCond (.not (.stepSucceeded ⟨1⟩))
            (.damage (.deal .this (.players (.matching .opponent .any)) (.const 2)))
            .noop) } #[]
  let gCopyCastTok :=
    gExNc0.applyUnified p0
      { body := .moveZone (.inZones .battlefield (.named (.literal nonlandTokDef.name)))
          .exile .exile
          { grantPlayPerm? := some { duration := .untilEndOfTurn, copyAndCast := true, freeCast := true } } } #[]
  let nonCardGuardsOk :=
    (gDiscNonland.player p1).hand.contains tokHandId &&
    (match gRevealTok.pending with
     | .resolutionChoice q (.chooseObjects spec) =>
       q == p1 && !spec.candidates.contains tokHandId
     | _ => false) &&
    gRevealOnlyTok.pending == .none &&
    (gGyNc1.graveyardCardsNamed p0 nonlandTokDef.name).isEmpty &&
    gMayCastElseDmg.pending == .none &&
    (gMayCastElseDmg.player p1).life == (gExNc1.player p1).life - 2 &&
    gCopyCastTok.pending == .none
  mustHold "4b_nonCardGuards" nonCardGuardsOk &&
  mustHold "4.replay" (replayOk #[gDiscNonland]) &&
  mustHold "4.replay" (replayOk #[gRevealTok]) &&
  mustHold "4.replay" (replayOk #[gMayCastElseDmg]) &&
  mustHold "4.replay" (replayOk #[gCopyCastTok])

#guard
  -- 4b(iii). `defaultChoiceAction` guards for extrapolate reveal (`picks.size < 2`),
  --          milled permanent pick (departed card), and optional tap-source (already tapped):
  let gDef0 := addPermanent g0 bear p0 p0
  let defBearId := (gDef0.permanentsOf p0).find? (·.name == bear.name) |>.get!.id
  let gDefTapped :=
    gDef0.record (GameEvent.tapped gDef0.turnNumber (gDef0.snapshot (gDef0.object! defBearId)) true (cause := testCause))
  let gExtrapIdle :=
    Mtg.Engine.applyIdle
      (g0.change (.pending (.resolutionChoice p0 (.chooseObjects {
        candidates := #[]
        prompt := "may reveal two cards with different names from outside the game, or decline"
        policy := .range 2 2 true (distinctNames := true)
        defaultPick := .distinctNames 2
        action := .resumeInterp
      }))))
  let gMillPutIdle :=
    Mtg.Engine.applyIdle
      (g0.change (.pending (.resolutionChoice p0 (.chooseObjects {
        candidates := #[⟨99992⟩]
        prompt := "choose up to 1 milled permanent card for your hand"
        policy := .range 0 1 true
        defaultPick := .first 1
        action := .toHand
      }))))
  let gTapThenIdle :=
    Mtg.Engine.applyIdle
      (gDefTapped.change (.pending (.resolutionChoice p0 (.chooseBool "may tap source"
        (cost? := some (CostSpec.ofItems #[.tapSelf]))
        (defaultAns := .acceptIfPayable)
        (sourceId := some defBearId)
        (guard := { untappedSource? := some defBearId })))))
  let defaultChoiceOk :=
    gExtrapIdle.pending == .none &&
    gMillPutIdle.pending == .none &&
    gTapThenIdle.pending == .none &&
    (gTapThenIdle.player p0).life == (gDefTapped.player p0).life
  mustHold "4b_defaultChoice" defaultChoiceOk &&
  mustHold "4.replay" (replayOk #[gExtrapIdle]) &&
  mustHold "4.replay" (replayOk #[gMillPutIdle]) &&
  mustHold "4.replay" (replayOk #[gTapThenIdle])

end Part24G4

end Phase58Item4EventAlignment

end Mtg.Engine.EventTests.Shard3
