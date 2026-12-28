import Mtg.Engine.Game.Leaving.Redirect

/-!
# CR 800.4 Player Departure Cleanup & Mana Pool Emptying (`Game.Leaving.PlayerLeave`)

Paused-batch restoration, aborted-proposal rewind on leave,
`playerLeavesGameCore` / `playerLeavesGame`, `leavePlayersWhoLost*`,
and `emptyManaPools`.
-/

namespace Mtg.Engine
namespace Game

/-- Re-pause a saved `currentBatch` snapshot once a departing player's leave /
linked-exile batch has closed, or finish `batchId` immediately when
`redirectPendingAfterLeave` ended the batch's awaiting prompt while the leave
batch owned `currentBatch` (CR 603.2c / 701.9b / 800.4a). -/
def restorePausedBatch (g : Game) (batchId : BatchId) (startIdx : Nat) (wasDiscard : Bool)
    (cause : Option EventCause) (snapshot : OpenBatchSnapshot)
    (closeIfOrphaned : Bool := true) (queuedLinkedExile : Array ObjectId := #[]) : Game :=
  let g := g.pauseBatchWithSnapshot batchId cause snapshot
  let g :=
    if queuedLinkedExile.isEmpty then g else g.change (.queueLinkedExile queuedLinkedExile)
  if !closeIfOrphaned then g
  else if (wasDiscard && g.discardBatch.isNone) || (!wasDiscard && !hasCloseBatchFor g batchId) then
    g.finishOpenBatchAndLinkedExile batchId startIdx
  else g

/-- Whether a saved `Pending.chooseReplacement q choices` prompt remains valid in
`g`: `q` is still in the game and every choice's referenced subject, grantor,
and kind-specific object IDs still exist (and any `.asEntersAttachAura` host is
still on the battlefield) (CR 616.1 / 800.4a). -/
def replacementChoiceValid (g : Game) (q : PlayerId) (choices : Array ReplacementId)
    (allowLost : Bool := false) : Bool :=
  (if allowLost then (g.findPlayer? q).any (!·.leftTheGame) else g.stillInGame q) &&
    choices.all fun c =>
      c.object.all (fun oid => (g.findObject? oid).isSome) &&
        c.grantor.all (fun gid => (g.findObject? gid).isSome) &&
        match c.kind with
        | .entersUntappedBehold boId _ => (g.findObject? boId).isSome
        | .entersUntappedRevealHand revId => (g.findObject? revId).isSome
        | .amplifyReveal _ cid => (g.findObject? cid).isSome
        | .entersTappedAndAttacking (some tgt) => (g.legalEnteringAttackTargets q).contains tgt
        | .entersAsCopyCreatureUntilEot cid => (g.findObject? cid).isSome
        | .mimeoplasmExileCopy c1 c2 => (g.findObject? c1).isSome && (g.findObject? c2).isSome
        | .asEntersAttachAura hid => (g.findObject? hid).any (·.isOnBattlefield)
        | _ => true

/-- Whether `p` is a still-valid batch-pausing prompt (`.chooseReplacement` or
`.chooseLegend`) whose enclosing batch should stay paused (CR 616.1 / 704.5j). -/
def batchPausePromptValid (g : Game) : Pending → Bool
  | .chooseReplacement q ch => g.replacementChoiceValid q ch
  | .chooseLegend q name ids => (g.validLegendChoiceIds q name ids).size ≥ 2
  | _ => false

/-- Whether a saved pause prompt is gone (`.none`) or an invalidated
`.chooseReplacement` / `.chooseLegend` prompt, returning `false` for ordinary
live prompts so live cost/mana batches are not closed prematurely. -/
def batchPausePromptGoneOrInvalid (g : Game) : Pending → Bool
  | .none => true
  | p@(.chooseReplacement ..) | p@(.chooseLegend ..) => !g.batchPausePromptValid p
  | _ => false

/-- Whether `g.currentBatch` is a paused batch that was awaiting a batch-pausing
prompt (`.chooseReplacement` or `.chooseLegend`), rather than an open resolving
or discard batch whose prompt was a non-pause choice (CR 608.2 / 616.1 / 704.3 /
704.5j / 800.4a). -/
def openBatchAwaitedPausePrompt (g : Game) : Bool :=
  let isPausePrompt : Pending → Bool
    | .chooseReplacement .. | .chooseLegend .. => true
    | _ => false
  match g.currentBatch with
  | none => false
  | some (curBid, _) =>
    if isPausePrompt g.openBatch.pending then true
    else Id.run do
      let earliestBatchIdx := findEarliestBatchIdx g curBid
      let startIdx :=
        if g.discardBatch.map Prod.fst == some curBid then
          min ((g.discardBatch.map Prod.snd).getD earliestBatchIdx) earliestBatchIdx
        else
          let closeIdx? := g.findPausedCloseBatchStartIdx? curBid
          min (closeIdx?.getD earliestBatchIdx) earliestBatchIdx
      let endIdx :=
        match g.targetProposalCheckpoint? with
        | some ckpt =>
          if ckpt.state.currentBatch.map Prod.fst == some curBid then
            min ckpt.eventsSize g.events.size
          else g.events.size
        | none => g.events.size
      let mut inCurBid := true
      let mut lastNonNone? : Option Pending := none
      for i in [startIdx : endIdx] do
        let some ev := g.events[i]? | continue
        match ev with
        | .engine _ .clearPausedBatch _ =>
          inCurBid := false
        | .engine _ (.pauseBatch bid ..) _ =>
          inCurBid := bid == curBid
        | .rules _ (.player (.leftGame _)) _ batch =>
          if batch != some curBid then
            inCurBid := false
        | .engine _ (.pending p) _ =>
          if inCurBid && p != .none then
            lastNonNone? := some p
        | _ => pure ()
      return lastNonNone?.any isPausePrompt

/-- True when `g` has an active proposal checkpoint eligible for post-leave CR 734.1 reversal
(either a spell/ability/turn-face-up proposal or a CR 509.1e–f `.declareBlockers` block-tax window). -/
def hasRewindableProposalScope (g : Game) : Bool :=
  g.hasProposalScope &&
    (g.proposedSpell.isSome ||
      g.currentProposalScope?.any (fun (_, _, onComp) => onComp == .declareBlockers))

/-- Roll back an active proposal aborted by a player's departure using
`reverseToProposalCheckpoint?With`, the reversal log, and `runPostCastCleanup`
without granting priority or resuming outer tasks early (CR 601.2 / 602.2 /
509.1e–h / 734.1 / 800.4a,j). -/
def rewindAbortedProposalOnLeaveWith (g : Game) (drain : TrampolineDrain)
    (departed : Array PlayerId := #[]) : Game :=
  match g.proposedSpell with
  | none =>
    let g := g.popNestedManaProposalScope
    if !g.currentProposalScope?.any (fun (_, _, onComp) => onComp == .declareBlockers) then g
    else
      let allDeparted : Array PlayerId :=
        match g.currentProposalCheckpoint? with
        | some ckpt => g.playersDepartedSinceCheckpoint ckpt departed
        | none => departed
      let postScopeDepFrames : Array TaskFrame :=
        match g.currentProposalScope? with
        | none => #[]
        | some (scopeEvSz, _, _) => Id.run do
          let mut scopeIdx := g.tasks.size
          for i in [0:g.tasks.size] do
            let some f := g.tasks[i]? | continue
            if f.proposalScopeEventsSize? == some scopeEvSz then
              scopeIdx := i
          let mut out : Array TaskFrame := #[]
          for i in [scopeIdx + 1 : g.tasks.size] do
            let some f := g.tasks[i]? | continue
            match f with
            | .sbaFixpoint _ | .driver (.concedeTail _) =>
              out := out.push (f.appendDepartedMany allDeparted)
            | _ => pure ()
          return out
      match g.reverseToProposalCheckpoint?With drain with
      | .error _ => g.clearProposalScope
      | .ok g =>
        let g :=
          let filteredTasks := g.tasks.filter fun
            | .work (.restorePending .declareBlockers ..) => false
            | _ => true
          if filteredTasks.size != g.tasks.size then
            g.change (.setTasks filteredTasks)
          else g
        let g := if g.pending != .none then g.change (.pending .none) else g
        let (g, finalPend) :=
          if g.over then (g, .none)
          else
            allDeparted.foldl (fun (acc, curP) dp =>
              match curP with
              | .declareBlockers => acc.redirectDeclareBlockersAfterLeave dp
              | _ => (acc, curP)) (g, .declareBlockers)
        let g := if !g.over && finalPend != .none then g.change (.pending finalPend) else g
        let g :=
          if !allDeparted.isEmpty then g.appendDepartedManyToTasks allDeparted else g
        postScopeDepFrames.foldl (fun acc f =>
          if acc.sbaPaused then
            match acc.currentBatch with
            | some (curBid, _) =>
              match acc.indexBelowCloseBatch? curBid with
              | some _ => acc.insertRestoreAfterOpenBatch f
              | none => acc.chainTask f
            | none => acc.chainTask f
          else acc.pushTask f) g
  | some prop =>
    let g := g.popNestedManaProposalScope
    let allDeparted : Array PlayerId :=
      match g.currentProposalCheckpoint? with
      | some ckpt => g.playersDepartedSinceCheckpoint ckpt departed
      | none => departed
    let ckptPending : Pending := (g.currentProposalCheckpoint?.map (·.state.pending)).getD .none
    -- Preserve any active departure fixpoint/concede frames stacked above the
    -- target `.proposalScope` so unwinding the proposal does not lose an outer
    -- multi-player departure driver.
    let postScopeDepFrames : Array TaskFrame :=
      match g.currentProposalScope? with
      | none => #[]
      | some (scopeEvSz, _, _) => Id.run do
        let mut scopeIdx := g.tasks.size
        for i in [0:g.tasks.size] do
          let some f := g.tasks[i]? | continue
          if f.proposalScopeEventsSize? == some scopeEvSz then
            scopeIdx := i
        let mut out : Array TaskFrame := #[]
        for i in [scopeIdx + 1 : g.tasks.size] do
          let some f := g.tasks[i]? | continue
          match f with
          | .sbaFixpoint _ | .driver (.concedeTail _) =>
            out := out.push (f.appendDepartedMany allDeparted)
          | _ => pure ()
        return out
    let wasSuppressed := g.suppressInteractiveReplay
    match g.reverseToProposalCheckpoint?With drain with
    | .error _ => g
    | .ok g =>
      let name := (g.playerName prop.caster)
      let reversed :=
        match prop.kind with
        | .spell => "the casting is reversed (CR 601.2 / 734.1)"
        | .activatedAbility => "the activation is reversed (CR 602.2 / 734.1)"
        | .turnFaceUp => "turning it face up is reversed (CR 116.2b / 702.37e / 734.1)"
        | .unlockDoor _ => "unlocking the door is reversed (CR 116.2m / 709.5 / 734.1)"
      let g := g.logMsg s!"{name} cannot pay {prop.cost}; {reversed}"
      let g :=
        if g.over || wasSuppressed || g.suppressInteractiveReplay then g
        else g.runPostCastCleanup
      let g :=
        if !g.over && g.afterRandom.player?.any (fun r => allDeparted.contains r || !g.stillInGame r) then
          g.change (.afterRandom .none)
        else g
      let g :=
        if !allDeparted.isEmpty then g.appendDepartedManyToTasks allDeparted else g
      let g :=
        if !g.over && !g.sbaPaused && ckptPending != .none && g.pending == ckptPending &&
            !allDeparted.isEmpty then
          (g.change (.pending .none)).chainWork (.restorePending ckptPending none allDeparted)
        else g
      postScopeDepFrames.foldl (fun acc f =>
        if acc.sbaPaused then
          match acc.currentBatch with
          | some (curBid, _) =>
            match acc.indexBelowCloseBatch? curBid with
            | some _ => acc.insertRestoreAfterOpenBatch f
            | none => acc.chainTask f
          | none => acc.chainTask f
        else acc.pushTask f) g

/-- If `rewindAbortedProposalOnLeaveWith` opened a non-replacement prompt (such as
`.resolveRandom (.orderInto …)` from `runPostCastCleanup`), capture it into
`saved?` and queue any prior saved prompt `oldP` onto `g.tasks` so neither
prompt is dropped (CR 608.2 / 800.4a). -/
def stashPostRewindPending (g : Game)
    (saved? : Option Pending) (departed : Array PlayerId) :
    Game × Option Pending :=
  if !g.sbaPaused && g.pending != .none then
    let sp := g.pending
    let g := g.change (.pending .none)
    match saved? with
    | some oldP =>
      if oldP == .none then (g, some sp)
      else
        let g := g.insertRestoreAfterOpenBatch (.work (.restorePending oldP none departed))
        (g, some sp)
    | none => (g, some sp)
  else
    (g, saved?)

/-- Apply a deferred aborted-proposal rewind once a departure's replacement
pause finishes, capturing any restored post-cast cleanup prompt into `saved?`
(CR 734.1 / 800.4a). -/
def applyDeferredProposalRewindWith (g : Game) (drain : TrampolineDrain)
    (saved? : Option Pending) (departed : Array PlayerId) :
    Game × Option Pending :=
  let g := g.rewindAbortedProposalOnLeaveWith drain departed
  g.stashPostRewindPending saved? departed

/-- If `g.currentBatch` holds a restored paused batch `curBid` whose awaiting
pause prompt was already dismissed (`!g.sbaPaused && g.pending == .none` and
`saved?.all g.batchPausePromptGoneOrInvalid`), drain the prefix of `g.tasks`
through `.closeBatch curBid _` so `curBid` closes cleanly before any deferred
proposal rewind or post-departure SBA pass runs (CR 616.1 / 704.5j / 734.1 /
800.4a). -/
def flushDismissedPausedBatchWith (g : Game) (drain : TrampolineDrain) (saved? : Option Pending)
    (hasDeferredRewind : Bool := false) : Game :=
  if g.over || g.sbaPaused || g.pending != .none then g
  else if hasDeferredRewind && g.isPreProposalCheckpointBatch then g
  else if !g.openBatchAwaitedPausePrompt then g
  else if !saved?.all g.batchPausePromptGoneOrInvalid then g
  else
    match g.currentBatch with
    | none => g
    | some (curBid, _) =>
      match g.indexBelowCloseBatch? curBid with
      | none => g
      | some stopDepth => drain g stopDepth

/-- Restore a non-SBA pending decision saved across `playerLeavesGameCoreWith` once
any leave pause completes (CR 800.4a). -/
def restoreSavedPostLeaveWith (g : Game) (drain : TrampolineDrain) (saved? : Option Pending)
    (departed : Array PlayerId := #[]) (rewindProposal : Bool := false) : Game :=
  match saved? with
  | none =>
    if !rewindProposal then
      let g := g.flushDismissedPausedBatchWith drain none false
      if !g.over && g.pending == .none && g.afterRandom == .none then
        match g.tasks.back? with
        | some (.work (.restorePending ..)) | some (.interp _) =>
          drain g (g.tasks.size - 1)
        | _ => g
      else g
    else if g.sbaPaused then
      g.chainWork (.restorePending .none none departed true)
    else
      let base := g.tasks.size
      drain (g.pushTask (.work (.restorePending .none none departed true))) base
  | some saved =>
    if g.sbaPaused then
      g.chainWork (.restorePending saved none departed rewindProposal)
    else
      let base := g.tasks.size
      drain (g.pushTask (.work (.restorePending saved none departed rewindProposal))) base

/-- Core implementation of `playerLeavesGameWith` (CR 800.4 / 800.4a). When
`deferRestore` is `true`, returns `(g, savedPreLeavePending?, deferredRewind)`
instead of chaining `.restorePending` immediately so multi-player departure
loops (`leavePlayersWhoLostWith`, `concede`) can finish remaining departures and
post-departure SBAs before restoring `savedPreLeavePending?`. -/
def playerLeavesGameCoreWith (g : Game) (drain : TrampolineDrain) (p : PlayerId)
    (deferRestore : Bool := false)
    (pendingIn : Option Pending := none)
    (departedIn : Array PlayerId := #[])
    (rewindProposalIn : Bool := false) :
    Game × Option Pending × Bool :=
  if (g.findPlayer? p).all (·.leftTheGame) then (g, none, rewindProposalIn)
  else
    let preLeaveState := g
    let departed := if departedIn.contains p then departedIn else departedIn.push p
    let cause := some (EventCause.gameRule .playerLeftGame)
    let wasMonarch := (g.findPlayer? p).any (·.isMonarch)
    let owned := g.objects.filter (fun o =>
      o.owner == p && o.zone != .ante &&
        (o.zone != .stack || representedByCard o || g.controlledBy o p))
    let linkedExileIds := owned.foldl (fun acc o =>
      if o.zone == .battlefield then acc ++ o.linkedExile else acc) #[]
    let savedPausedBatch? :=
      match g.currentBatch with
      | some (origBid, origCause) =>
        let wasDiscard := g.discardBatch.map Prod.fst == some origBid
        let origStartIdx :=
          if wasDiscard then
            (g.discardBatch.map Prod.snd).getD 0
          else
            (g.findPausedCloseBatchStartIdx? origBid).getD (findEarliestBatchIdx g origBid)
        some (origBid, origStartIdx, wasDiscard, origCause, g.openBatch)
      | none => none
    let savedQueuedLinkedExile :=
      if savedPausedBatch?.isSome then g.queuedLinkedExile else #[]
    let g := if savedPausedBatch?.isSome then g.change .clearPausedBatch else g
    let g := if !savedQueuedLinkedExile.isEmpty then g.change .clearQueuedLinkedExile else g
    let wasAbortedProposal := g.isProposalAbortedByLeave p
    let rewindAbortedProposal :=
      wasAbortedProposal && g.hasProposalScope &&
        g.proposedSpell.any (fun prop => prop.caster != p && g.stillInGame prop.caster)
    let preBodyPending := pendingIn.getD g.pending
    let abortedCaster? := if wasAbortedProposal then g.proposedSpell.map (·.caster) else none
    let nonProposalSavedBatchRepl :=
      savedPausedBatch?.any (fun info => isNonProposalPausedBatch g abortedCaster? info.1)
    let abortingReplacementProposal :=
      wasAbortedProposal &&
        (match preBodyPending with | .chooseReplacement .. => true | _ => false) &&
        !nonProposalSavedBatchRepl
    let clearingAtStart := abortingReplacementProposal && !rewindAbortedProposal
    let g :=
      if wasAbortedProposal && !rewindAbortedProposal then
        match abortedCaster? with
        | some c => stripAbortedProposalTasks g c (clearScopes := clearingAtStart)
        | none => g
      else g
    let clearedAbortedCkpt0 := clearingAtStart
    let g :=
      if clearingAtStart && g.proposedSpell.isSome then g.change (.proposedSpell none) else g
    let g := if g.pending != .none then g.change (.pending .none) else g
    let g := g.appendDepartedManyToTasks departed
    let prevBase := g.taskInsertBase
    let startTaskSize := g.tasks.size
    let g := { g with taskInsertBase := some startTaskSize }
    let (g, savedPreLeavePending?) := g.withBatchCoreReturn cause fun g =>
      let preLeave : Game :=
        if (g.findPlayer? p).any (·.lost) then
          { g with players := g.players.modify p.idx (fun pl => { pl with lost := false }) }
        else g
      let g := g.record (GameEvent.playerLeftGame g.turnNumber p (cause := cause))
      let g := g.logMsg s!"{g.playerName p} leaves the game"
      let g := g.revealFaceDownForetold (some p) (.gameRule .playerLeftGame) " upon leaving the game"
      let g := g.revealFaceDownObjects (some p) (.gameRule .faceDownReveal) " upon leaving the game"
      let g :=
        match g.findPlayer? p with
        | some pl =>
          if !pl.manaPool.isEmpty then
            g.record (GameEvent.manaEmptied g.turnNumber p pl.manaPool.toUnits false (cause := cause))
          else g
        | none => g
      let g :=
        if wasMonarch && !g.over && g.livingPlayers.size > 1 then
          let heir :=
            if g.stillInGame g.activePlayer && g.activePlayer != p then g.activePlayer
            else if !g.isSharedTurnFinalSeat then g.nextLiving g.activePlayer
            else g.nextLiving p
          let g := (g.record (GameEvent.becameMonarch g.turnNumber heir (some p) (cause := cause))).logMsg
            s!"{g.playerName heir} becomes the monarch (CR 726.4)"
          g.returnExiledOnOpponentMonarch heir (cause := cause)
        else g
      let ctrlEids :=
        g.activeEffects.filterMap fun (eid, e) =>
          match e with
          | .layered _ (.control c) d =>
            let durDeparts :=
              match d with
              | .whileControlledBy _ ctrl => ctrl == p
              | .whilePlayerHasCounter q _ | .whilePlayerIsMonarch q => q == p
              | _ => false
            if c == p || durDeparts then some eid else none
          | _ => none
      let withoutDepartingCtrl (g0 : Game) : Game :=
        if ctrlEids.isEmpty then g0
        else { g0 with activeEffects := g0.activeEffects.filter (fun (eid, _) => !ctrlEids.contains eid) }
      let expireControlsPlayers (g0 : Game) : Game :=
        g0.activeEffects.foldl (fun acc (eid, e) =>
          match e with
          | .playerRule you (.controlsPlayer them _ _ _) _ =>
            if you == p || them == p || (acc.areTeammates them p && !acc.stillInGame them) then
              acc.expireEffectById eid (cause := cause)
            else acc
          | _ => acc) g0
      let ownedIds := owned.map (·.id)
      let stackCmdCeaseIds :=
        let postCtrlG := withoutDepartingCtrl g
        g.objects.filterMap fun o =>
          if !ownedIds.contains o.id && !representedByCard o &&
              ((o.zone == .stack && postCtrlG.controlledBy o p) ||
               (o.zone == .command && (o.owner == p || postCtrlG.controlledBy o p))) then
            some o.id
          else none
      let coDepartingIds : Array ObjectId :=
        g.coDepartingIds (ownedIds ++ stackCmdCeaseIds)
          (endingCtrlEids := ctrlEids) (departingPlayer? := some p)
          (includePhasedOut := true)
      let preExpireLeave (g0 : Game) : Game :=
        let stackCmdCeaseObjs :=
          g0.objects.filter (fun o => stackCmdCeaseIds.contains o.id)
        let allLeavingObjs := owned ++ stackCmdCeaseObjs
        let seedEmbs : Array ObjectId :=
          let fromObjs :=
            allLeavingObjs.filterMap (fun o => if o.zone == .command then some o.id else none)
          g0.activeEffects.foldl (fun acc (_, s) =>
            match s with
            | .gameRule (.commandEmblem embId) d =>
              let matchesPlayer :=
                match d with
                | .whileControlledBy _ ctrl => ctrl == p
                | .whilePlayerHasCounter q _ | .whilePlayerIsMonarch q => q == p
                | _ => false
              let matchesAny :=
                matchesPlayer ||
                allLeavingObjs.any fun o =>
                  (o.zone == .battlefield &&
                    match d with
                    | .whileSourceOnBattlefield src | .whileTapped src | .whileAttached src _ | .untilSourceLeaves src
                    | .whileSourceHasCounter src _ | .whileControlledBy src _ => src == o.id
                    | _ => false) ||
                  g0.effectExpiresWithLeavingObj o.id o.zone (ownedIds ++ stackCmdCeaseIds) s
              if matchesAny && !acc.contains embId then acc.push embId else acc
            | _ => acc) fromObjs
        let allEmbs := g0.expandTransitiveCommandEmblems seedEmbs
        let allCoLeaving :=
          allEmbs.foldl (fun acc id => if acc.contains id then acc else acc.push id)
            (ownedIds ++ stackCmdCeaseIds)
        let g0 :=
          g0.expireEffectSet
            (fun acc _ ce =>
              (match ce.duration with
               | .whileControlledBy _ ctrl => ctrl == p
               | .whilePlayerHasCounter q _ | .whilePlayerIsMonarch q => q == p
               | _ => false) ||
              allLeavingObjs.any (fun o =>
                (o.zone == .battlefield &&
                  match ce.duration with
                  | .whileSourceOnBattlefield src | .whileTapped src | .whileAttached src _ | .untilSourceLeaves src
                  | .whileSourceHasCounter src _ | .whileControlledBy src _ => src == o.id
                  | _ => false) ||
                acc.effectExpiresWithLeavingObj o.id o.zone allCoLeaving ce) ||
              (!allEmbs.isEmpty &&
                allEmbs.any (acc.effectExpiresWithLeavingObj · .command allEmbs ce)))
            { cause := cause
              preState? := some preLeave
              extraSkipIds := coDepartingIds
              computeCoDeparting := false
              openBatch := false
              reconcileControl := false
              flushLinkedExile := false
              controlLogStyle := .none
              expireControl := false
              expireEmblems := false
              expireRemaining := false }
        let g1 :=
          (owned.foldl (fun acc o =>
            match acc.findObject? o.id with
            | none => acc
            | some o =>
              acc.objectLeavesTheGame o p (reconcileControl := false)
                (returnLinkedExile := false) (preState? := some preLeave)
                (skipUnattachIds := coDepartingIds)) g0).unattachFromPlayer p
            (skipIds := coDepartingIds) (preState? := some preLeave)
        let g2 := expireControlsPlayers g1
        let g3 :=
          g2.objects.foldl (fun acc o =>
            if o.zone == .stack && (withoutDepartingCtrl acc).controlledBy o p && !representedByCard o then
              acc.ceaseToExist o.id (cause := cause) (reconcileControl := false)
                (suppressReturnLog := true) (preState? := some preLeave)
                (skipLogIds := coDepartingIds) (coLeavingIds := allCoLeaving)
            else acc) g2
        let g4 :=
          g3.objects.foldl (fun acc o =>
            if o.zone == .command &&
                (o.owner == p || (withoutDepartingCtrl acc).controlledBy o p) &&
                !representedByCard o then
              acc.ceaseToExist o.id (cause := cause) (reconcileControl := false)
                (suppressReturnLog := true) (preState? := some preLeave)
                (skipLogIds := coDepartingIds) (coLeavingIds := allCoLeaving)
            else acc) g3
        g4.expireEffectSet
          (fun _ _ ce =>
            match ce.duration with
            | .whileControlledBy _ ctrl => ctrl == p
            | .whilePlayerHasCounter q _ | .whilePlayerIsMonarch q => q == p
            | _ => false)
          { cause := cause
            preState? := some preLeave
            extraSkipIds := coDepartingIds
            computeCoDeparting := false
            openBatch := false
            reconcileControl := false
            flushLinkedExile := false
            controlLogStyle := .none
            expireCopy := false
            expireControl := false
            expireEmblems := true
            expireRemaining := true }
      let g :=
        g.endControlEffectsSimultaneously ctrlEids (cause := cause)
          (preExpire := preExpireLeave) (preState? := some preLeave)
          (extraSkipIds := coDepartingIds)
      let bodyExilePending? := if g.pending != .none then some g.pending else none
      let bodyExileBase := g.taskInsertBase.getD g.tasks.size
      let bodyExileTasks := g.tasks.extract bodyExileBase g.tasks.size
      let g :=
        g.changes
          ((if bodyExilePending?.isSome then #[EngineChange.pending .none] else #[]) ++
           (if !bodyExileTasks.isEmpty then #[EngineChange.setTasks (g.tasks.extract 0 bodyExileBase)] else #[]))
      let g :=
        g.objects.foldl (fun acc o =>
          if o.zone == .stack && acc.controlledBy o p && !representedByCard o then
            acc.ceaseToExist o.id (cause := cause) (reconcileControl := false)
              (preState? := some preLeave) (skipLogIds := coDepartingIds)
          else acc) g
      let g :=
        g.objects.foldl (fun acc o =>
          if o.zone == .command && (o.owner == p || acc.controlledBy o p) && !representedByCard o then
            acc.ceaseToExist o.id (cause := cause) (reconcileControl := false)
              (preState? := some preLeave) (skipLogIds := coDepartingIds)
          else acc) g
      let still := g.objects.filter (fun o =>
        let fallback := (o.defaultController.orElse (fun _ => o.controller)).getD o.owner
        !bodyExileTasks.any (inActiveEndControlExile o.id) &&
          !g.tasks.any (inActiveEndControlExile o.id) &&
          (g.controlledBy o p ||
            ((o.isOnBattlefield || (o.isBattlefieldObject && fallback == p)) &&
              (g.appliedControlEffectIds o).isEmpty &&
              (g.findPlayer? fallback).any (·.leftTheGame))))
      let exileQueue := still.filterMap fun o =>
        (g.findObject? o.id).map fun cur =>
          let fallback := (cur.defaultController.orElse (fun _ => cur.controller)).getD cur.owner
          let prevCtrl := prePhaseOutLkiCtrl? preLeave ((preLeave.findObject? cur.id).getD cur) fallback
          (cur.id, s!"{g.name cur} is exiled (CR 800.4a)", prevCtrl)
      let g :=
        if g.mulliganToDeclare.contains p then
          g.change (.mulliganToDeclare (g.mulliganToDeclare.filter (· != p)))
        else g
      let g :=
        if g.willMulligan.contains p then
          g.change (.willMulligan (g.willMulligan.filter (· != p)))
        else g
      let g :=
        if g.mulliganToBottom.contains p then
          g.change (.mulliganToBottom (g.mulliganToBottom.filter (· != p)))
        else g
      let g :=
        if g.priority == p then g.change (.priority (g.nextLiving p)) else g
      let runPostCastAndPropCleanup (g : Game) (curPending : Pending := g.pending)
          (alreadyClearedCkpt : Bool := false) : Game × Pending :=
        let clearPropInCleanup : Array EngineChange :=
          if !rewindAbortedProposal then
            clearAbortedProposalChanges g alreadyClearedCkpt
          else #[]
        let orderBottomInCleanup (g : Game) (ids : Array ObjectId) (dest : Zone)
            (log : String) (cause : Option EventCause := none) : Game × Pending :=
          let (g, cause) : Game × Option EventCause :=
            match cause with
            | some c => (g, some c)
            | none =>
              if ids.isEmpty then (g, none)
              else
                match g.currentResolvingContext? with
                | some (src, ctrl) =>
                  let (g, c) := g.allocDelayedCause ctrl src
                  (g, some c)
                | none => (g, none)
          if let .chooseReplacement .. := g.pending then
            let g := g.withFreshScope fun g => g.requestOrderInto ids dest log (cause := cause)
            (g, curPending)
          else if curPending != .none then
            let g := g.withFreshScope fun g => g.moveIdsInOrder ids dest (cause := cause) (log := log)
            (g, curPending)
          else if ids.size > 1 then
            (g.logMsg log, .resolveRandom (.orderInto ids dest cause))
          else
            let g := g.withFreshScope fun g => g.requestOrderInto ids dest log (cause := cause)
            (g, g.pending)
        let prePostCastEvCount := g.events.size
        let (g, curPending) :=
          match g.postCastCleanup with
          | some (.grimaBottom owner cardId others)
          | some (.cascadeBottom owner cardId others) =>
            if p == owner then
              (g.change (.postCastCleanup none), curPending)
            else if wasAbortedProposal && !rewindAbortedProposal then
              let g := g.changes (clearPropInCleanup ++ #[EngineChange.postCastCleanup none])
              if g.stillInGame owner then
                let landed := g.followMoved cardId
                let uncast :=
                  if (g.findObject? cardId).any (fun (o : GameObject) => o.zone == Zone.exile) then #[cardId]
                  else if (g.findObject? landed).any (fun (o : GameObject) => o.zone == Zone.exile) then #[landed]
                  else #[]
                let live := (others ++ uncast).filter (fun id =>
                  (g.findObject? id).any (fun (o : GameObject) => o.zone == Zone.exile))
                if live.isEmpty then (g, curPending)
                else
                  let c := g.lastMoveCauseOf? cardId
                  orderBottomInCleanup g live (.library owner)
                    s!"{g.playerName owner} puts the exiled cards on the bottom of their library in a random order"
                    (cause := c)
              else (g, curPending)
            else (g, curPending)
          | some (.copyCeaseToExist copyId) =>
            let landed := g.followMoved copyId
            if (wasAbortedProposal && !rewindAbortedProposal) ||
                ((g.findObject? copyId).isNone && (g.findObject? landed).isNone) then
              let g := g.changes (#[EngineChange.postCastCleanup none] ++
                (if wasAbortedProposal then clearPropInCleanup else #[]))
              let copyCause := some (EventCause.stateBased .copyOutsideStackOrBf)
              let g :=
                match g.findObject? copyId with
                | some o =>
                  if o.isCopy then (g.ceaseToExist o.id (cause := copyCause)).logMsg s!"The copy of {g.name o} ceases to exist"
                  else g
                | none =>
                  match g.findObject? landed with
                  | some o =>
                    if o.isCopy then (g.ceaseToExist o.id (cause := copyCause)).logMsg s!"The copy of {g.name o} ceases to exist"
                    else g
                  | none => g
              (g, curPending)
            else (g, curPending)
          | some (.lookedBottom caster _cardId allLooked) =>
            if p == caster then
              (g.change (.postCastCleanup none), curPending)
            else if wasAbortedProposal && !rewindAbortedProposal then
              let g := g.changes (clearPropInCleanup ++ #[EngineChange.postCastCleanup none])
              if g.stillInGame caster then
                let unchosen := allLooked.filter (fun id =>
                  (g.findObject? id).any (fun (o : GameObject) => o.zone == Zone.library caster))
                if unchosen.isEmpty then (g, curPending)
                else
                  orderBottomInCleanup g unchosen (.library caster)
                    s!"{g.playerName caster} puts the rest on the bottom of their library in a random order"
              else (g, curPending)
            else (g, curPending)
          | none => (g, curPending)
        let postCastSlice := g.events.extract prePostCastEvCount g.events.size
        let postCastTouchedPending :=
          postCastSlice.any fun ev =>
            match ev with
            | .engine _ (.pending _) _ => true
            | _ => false
        let postCastClearedCkpt :=
          alreadyClearedCkpt ||
            postCastSlice.any fun ev =>
              match ev.change with
              | .engine .clearProposalScope => true
              | _ => false
        let curPending := if curPending == .none && postCastTouchedPending then g.pending else curPending
        let g :=
          if (!rewindAbortedProposal && wasAbortedProposal &&
                (g.proposedSpell.isSome || (!postCastClearedCkpt && g.hasProposalScope))) ||
              g.proposedSpell.any (fun (prop : ProposedSpell) => prop.caster == p) then
            let cs := clearAbortedProposalChanges g postCastClearedCkpt
            if cs.isEmpty then g else g.changes cs
          else g
        let (g, curPending) :=
          match g.pendingMayCastFromExile with
          | some (q, ids, left) =>
            let baseSpec? := g.pendingMayCastSpec
            let spec0 := nextMultiExileSpec baseSpec? ids left
            let alive := g.filterLiveResolutionCastIds spec0 ids
            if q == p || !g.stillInGame q then
              let g := if spec0.ceaseCopiesOnFinish then g.ceaseExiledCopies ids else g
              (g.change (.pendingMayCastFromExile none), curPending)
            else if !(wasAbortedProposal && rewindAbortedProposal) then
              if alive.isEmpty || left == 0 then
                let g := if spec0.ceaseCopiesOnFinish then g.ceaseExiledCopies ids else g
                (g.change (.pendingMayCastFromExile none), curPending)
              else if wasAbortedProposal && curPending == Pending.none then
                let spec := nextMultiExileSpec baseSpec? alive left
                let nextP := Pending.resolutionChoice q (.castDuringResolution spec)
                let msg :=
                  match baseSpec? with
                  | none =>
                    s!"{g.playerName q} may cast up to {left} more spells from among the exiled cards without paying their mana costs"
                  | some _ =>
                    let payDesc := if spec.withoutPaying then " without paying their mana costs" else ""
                    let verb := if spec.landsAllowed then "play" else "cast"
                    s!"{g.playerName q} may {verb} up to {left} more cards{payDesc}"
                let g := (g.change (.pendingMayCastFromExile none)).logMsg msg
                (g, nextP)
              else if alive != ids then
                (g.change (.pendingMayCastFromExile (some (q, alive, left)) baseSpec?), curPending)
              else (g, curPending)
            else (g, curPending)
          | none => (g, curPending)
        match g.pendingFreeCopies with
        | some (q, ids, budget, castsLeft) =>
          let baseSpec? := g.pendingFreeCopiesSpec
          let alive := ids.filter (fun id =>
            (g.findObject? id).any (fun (o : GameObject) => o.zone == Zone.exile))
          if q == p || !g.stillInGame q then
            let g :=
              if alive.isEmpty then g
              else
                g.withBatch (some (.stateBased .copyOutsideStackOrBf)) fun g =>
                  alive.foldl (fun g id =>
                    g.ceaseToExist id (cause := some (.stateBased .copyOutsideStackOrBf))) g
            (g.change (.pendingFreeCopies none), curPending)
          else if wasAbortedProposal && !rewindAbortedProposal then
            let spec := nextFreeCopiesSpec baseSpec? alive budget castsLeft
            let castable := alive.filter (fun id =>
              (g.findObject? id).any (fun o => g.hasCastableFaceWithinBudget o budget (some spec)))
            if castable.isEmpty || castsLeft == 0 then
              let g :=
                if alive.isEmpty then g
                else
                  g.withBatch (some (.stateBased .copyOutsideStackOrBf)) fun g =>
                    alive.foldl (fun g id =>
                      g.ceaseToExist id (cause := some (.stateBased .copyOutsideStackOrBf))) g
              (g.change (.pendingFreeCopies none), curPending)
            else if curPending == Pending.none then
              let nextP := Pending.resolutionChoice q (.castDuringResolution spec)
              let g := g.change (.pendingFreeCopies none)
              (g, nextP)
            else if alive != ids then
              (g.change (.pendingFreeCopies (some (q, alive, budget, castsLeft)) (baseSpec?.map fun _ => spec)), curPending)
            else (g, curPending)
          else if !wasAbortedProposal then
            if alive.isEmpty then
              (g.change (.pendingFreeCopies none), curPending)
            else if alive != ids then
              let nextSpec? := baseSpec?.map fun _ => nextFreeCopiesSpec baseSpec? alive budget castsLeft
              (g.change (.pendingFreeCopies (some (q, alive, budget, castsLeft)) nextSpec?), curPending)
            else (g, curPending)
          else (g, curPending)
        | none => (g, curPending)
      let origBid? : Option BatchId := savedPausedBatch?.map (·.1)
      let deferPostCleanupAfterOrigBatch (gCur : Game) (preDismissed : Bool)
          (postPrompt : Pending) (saved? : Option Pending) : Game × Option Pending :=
        if preDismissed && postPrompt != .none &&
            (match postPrompt with | .chooseReplacement .. => false | _ => true) then
          match origBid? with
          | some origBid =>
            match gCur.indexBelowCloseBatch? origBid with
            | some idx =>
              let restorePost : TaskFrame :=
                .work (.restorePending postPrompt none departed)
              (gCur.change (.insertTask idx restorePost), none)
            | none => (gCur, saved?)
          | none => (gCur, saved?)
        else
          (gCur, saved?)
      let ensureDeferredExileReopen (gCur : Game) (hasActivePrompt : Bool) : Game :=
        let canReopen :=
          (if wasAbortedProposal then !rewindAbortedProposal else gCur.proposedSpell.isNone) &&
            (gCur.pendingMayCastFromExile.isSome || gCur.pendingFreeCopies.isSome)
        if canReopen && !gCur.hasControlOwner &&
            (hasActivePrompt || preBodyPending != .none || !gCur.tasks.isEmpty) then
          gCur.insertBottomDriver .finishResolution
        else
          gCur
      let reattachBodyExile (gCur : Game) : Game :=
        -- Any tasks already on `gCur.tasks` (pre-body tasks + redirected cleanup
        -- tasks) belong to the pre-leave layer; advance `taskInsertBase` above
        -- them so `bodyExileTasks`, `exileQueue`, `closeBatch`, and post-leave
        -- work all run before them.
        let gCur := { gCur with taskInsertBase := some gCur.tasks.size }
        let gCur :=
          match bodyExilePending? with
          | some bp =>
            let gCur := gCur.change (.pending bp)
            bodyExileTasks.foldl (fun (acc : Game) f => acc.pushTask f) gCur
          | none => gCur
        gCur.runEndControlExileLoop exileQueue (cause := cause) (extraSkipIds := coDepartingIds)
      let reattachOpenedReplacement (gCur : Game) (redirP : Pending) : Game :=
        let gCur := ensureDeferredExileReopen gCur true
        match bodyExilePending? with
        | some bp =>
          let savedBase := gCur.taskInsertBase
          let gCur := gCur.pushTask (.work (.restorePending redirP none departed))
          let exileBase := gCur.tasks.size
          let gCur := bodyExileTasks.foldl (fun (acc : Game) f => acc.pushTask f) gCur
          let gCur := gCur.change (.pending bp)
          let gCur :=
            ({ gCur with taskInsertBase := some exileBase }).runEndControlExileLoop
              exileQueue (cause := cause) (extraSkipIds := coDepartingIds)
          { gCur with taskInsertBase := savedBase.map (min · gCur.tasks.size) }
        | none =>
          gCur.runEndControlExileLoop exileQueue (cause := cause) (extraSkipIds := coDepartingIds)
      let finalizePostRedirect (g : Game) (postPending : Pending) (preDismissed : Bool) :
          Game × Option Pending :=
        match postPending with
        | .chooseReplacement .. => (reattachOpenedReplacement g postPending, none)
        | _ =>
          let saved0? : Option Pending := if postPending != .none then some postPending else none
          let g := if g.pending != .none then g.change (.pending .none) else g
          let g := ensureDeferredExileReopen g (postPending != .none || bodyExilePending?.isSome)
          let (g, saved?) := deferPostCleanupAfterOrigBatch g preDismissed postPending saved0?
          (reattachBodyExile g, saved?)
      match preBodyPending with
      | .chooseReplacement q choices =>
        if q != p && !abortingReplacementProposal then
          let choicesStillValidPre := g.replacementChoiceValid q choices (allowLost := true)
          let (g, postCleanupPending) :=
            runPostCastAndPropCleanup g (if choicesStillValidPre then preBodyPending else .none)
              (alreadyClearedCkpt := clearedAbortedCkpt0)
          let g := if g.pending != .none then g.change (.pending .none) else g
          let g :=
            ensureDeferredExileReopen g
              (choicesStillValidPre || postCleanupPending != .none || bodyExilePending?.isSome)
          let postSaved0? : Option Pending :=
            if postCleanupPending != .none && postCleanupPending != preBodyPending then
              some postCleanupPending
            else none
          let (g, deferredPost?) :=
            deferPostCleanupAfterOrigBatch g
              (!choicesStillValidPre && postCleanupPending != preBodyPending)
              postCleanupPending postSaved0?
          let g := reattachBodyExile g
          let choicesStillValid := g.replacementChoiceValid q choices (allowLost := true)
          let savedPreLeavePending? : Option Pending :=
            if choicesStillValid then some preBodyPending else deferredPost?
          (g, savedPreLeavePending?)
        else
          let (g, postCleanupPending) :=
            runPostCastAndPropCleanup g .none (alreadyClearedCkpt := clearedAbortedCkpt0)
          finalizePostRedirect g postCleanupPending true
      | _ =>
        let preRedirEvSize := g.events.size
        let (g, redirPending) : Game × Pending :=
          match preBodyPending, savedPausedBatch? with
          | .chooseLegend q name ids,
              some (origBid, origStartIdx, _, origCause, origSnap) =>
            if q == p then
              g.redirectPendingAfterLeaveWith drain p (abortedProposal := wasAbortedProposal)
                (pending := preBodyPending) (alreadyClearedProposalCkpt := clearedAbortedCkpt0)
                (preLeave? := some preLeaveState)
            else
              let gView : Game :=
                { g with
                  currentBatch := some (origBid, origCause)
                  openBatch := origSnap }
              let liveIds :=
                gView.validLegendChoiceIds q name ids (startIdxOverride? := some origStartIdx)
              if liveIds.size < 2 then
                let gCleared := if g.pending != .none then g.change (.pending .none) else g
                (gCleared, .none)
              else if liveIds != ids then
                (g, .chooseLegend q name liveIds)
              else
                (g, preBodyPending)
          | _, _ =>
            g.redirectPendingAfterLeaveWith drain p (abortedProposal := wasAbortedProposal)
              (pending := preBodyPending) (alreadyClearedProposalCkpt := clearedAbortedCkpt0)
              (preLeave? := some preLeaveState)
        let redirClearedCkpt :=
          clearedAbortedCkpt0 ||
            (g.events.extract preRedirEvSize g.events.size).any fun ev =>
              match ev.change with
              | .engine .clearProposalScope => true
              | _ => false
        let (g, postRedirPending) :=
          runPostCastAndPropCleanup g redirPending (alreadyClearedCkpt := redirClearedCkpt)
        finalizePostRedirect g postRedirPending (preBodyPending == .none || redirPending == .none)
    let allLinked := linkedExileIds ++ g.queuedLinkedExile
    let g := if g.queuedLinkedExile.isEmpty then g else g.change .clearQueuedLinkedExile
    let g :=
      if allLinked.isEmpty then g
      else if g.sbaPaused || g.currentBatch.isSome then
        g.chainWork (.finishLinkedExileMove allLinked)
      else
        g.returnLinkedExileMoves allLinked
    let abortedBlockTaxProposal : Bool :=
      g.hasProposalScope &&
        match preBodyPending with
        | .resolutionChoice q (.chooseOption (.payBlockTax declarer assignments _ remTaxes _)) =>
          wasAbortedProposal || isPayBlockTaxInvalidatedByLeave (some preLeaveState) g p q declarer assignments remTaxes
        | _ => false
    let shouldRewindProposal :=
      (rewindAbortedProposal &&
        g.hasProposalScope &&
        g.proposedSpell.any (fun prop => g.stillInGame prop.caster)) ||
      abortedBlockTaxProposal
    let depPaused0 := g.sbaPaused || g.currentBatch.isSome
    let keptPausedBatch? :=
      match savedPausedBatch? with
      | some (origBid, origStartIdx, wasDiscard, origCause, origSnap) =>
        let hasQueuedClose := g.hasCloseBatchFor origBid
        if !shouldRewindProposal || hasQueuedClose then
          some (origBid, origStartIdx, wasDiscard, origCause, origSnap)
        else none
      | none => none
    let g :=
      match keptPausedBatch? with
      | some (origBid, origStartIdx, wasDiscard, origCause, origSnap) =>
        if depPaused0 then
          g.chainWork
            (.restorePausedBatch origBid origStartIdx wasDiscard origCause origSnap true savedQueuedLinkedExile)
        else
          g.restorePausedBatch origBid origStartIdx wasDiscard origCause origSnap true savedQueuedLinkedExile
      | none => g
    let isPreCkptBatch :=
      keptPausedBatch?.any fun info =>
        g.targetProposalCheckpoint?.any fun ckpt =>
          ckpt.state.currentBatch.map Prod.fst == some info.1
    let depPaused := depPaused0 || g.sbaPaused || (g.currentBatch.isSome && !isPreCkptBatch)
    let g :=
      if depPaused && !g.over && !g.suppressInteractiveReplay &&
          (if wasAbortedProposal then !rewindAbortedProposal else g.proposedSpell.isNone) &&
          (g.pendingMayCastFromExile.isSome || g.pendingFreeCopies.isSome) &&
          !g.hasControlOwner then
        g.insertBottomDriver .finishResolution
      else g
    let (g, savedPreLeavePending?, deferredRewind) :=
      if shouldRewindProposal then
        if !depPaused then
          let g := g.rewindAbortedProposalOnLeaveWith drain departed
          let (g, savedPreLeavePending?) := g.stashPostRewindPending savedPreLeavePending? departed
          (g, savedPreLeavePending?, false)
        else
          (g, savedPreLeavePending?, true)
      else
        (g, savedPreLeavePending?, false)
    let leaveBase := g.taskInsertBase.getD g.tasks.size
    let preLeaveShift := if leaveBase >= startTaskSize then leaveBase - startTaskSize else 0
    if deferRestore then
      let g :=
        { g with
          taskInsertBase := prevBase.map (fun b => min (b + preLeaveShift) g.tasks.size) }
      (g, savedPreLeavePending?, deferredRewind)
    else
      let g :=
        g.restoreSavedPostLeaveWith drain savedPreLeavePending?
          (departed := departed) (rewindProposal := deferredRewind)
      let g := { g with taskInsertBase := prevBase.map (min · g.tasks.size) }
      (g, none, false)

/-- `p` loses and leaves the game (CR 800.4 / 800.4a). Owned objects leave
immediately (until-leaves one-shots return); control-changing effects that
gave them control end; their non-card stack objects cease; remaining objects
they control are exiled. This is not a state-based action. -/
def playerLeavesGameWith (g : Game) (drain : TrampolineDrain) (p : PlayerId) : Game :=
  (g.playerLeavesGameCoreWith drain p false).1

/-- Core of `leavePlayersWhoLostWith`: returns `(g, saved?, departed, rewindProposal)`
without immediately restoring `saved?`, so `stepSbaFixpointWith` / `checkSBACountedWith`
can thread them across the post-departure SBA pass and only restore after all
SBAs finish (CR 104.5 / 800.4a). -/
def leavePlayersWhoLostCoreWith (g : Game) (drain : TrampolineDrain)
    (savedIn : Option Pending := none)
    (departedIn : Array PlayerId := #[])
    (rewindProposalIn : Bool := false)
    (flushDismissed : Bool := true) :
    Game × Option Pending × Array PlayerId × Bool :=
  if g.over then (g, none, departedIn, false)
  else if g.sbaPaused then
    (g, savedIn, departedIn, rewindProposalIn)
  else if !flushDismissed && !rewindProposalIn && !g.players.any (·.lost) && g.pending == .none then
    (g.flushPendingPfeCheck (keepStillPlayable := g.hasPendingPfeWork), savedIn, departedIn, rewindProposalIn)
  else Id.run do
    let mut g := g
    let mut saved? := savedIn
    let mut departed := departedIn
    let mut rewindProposal := rewindProposalIn
    if flushDismissed then
      g := g.flushDismissedPausedBatchWith drain saved? (hasDeferredRewind := rewindProposal)
    if g.over then
      return (g, none, departed, false)
    if g.sbaPaused then
      return (g, saved?, departed, rewindProposal)
    if rewindProposal then
      if !g.sbaPaused && (g.currentBatch.isNone || g.isPreProposalCheckpointBatch) then
        let (g', s') := g.applyDeferredProposalRewindWith drain saved? departed
        g := g'
        saved? := s'
        rewindProposal := false
        if g.sbaPaused then
          return (g, saved?, departed, false)
    for pl in g.players do
      if g.over then
        return (g, none, departed, false)
      if pl.lost && (g.findPlayer? pl.id).any (!·.leftTheGame) then
        if flushDismissed then
          g := g.flushDismissedPausedBatchWith drain saved? (hasDeferredRewind := rewindProposal)
        if g.over then
          return (g, none, departed, false)
        if g.sbaPaused then
          return (g, saved?, departed, rewindProposal)
        if rewindProposal then
          if !g.sbaPaused && (g.currentBatch.isNone || g.isPreProposalCheckpointBatch) then
            let (g', s') := g.applyDeferredProposalRewindWith drain saved? departed
            g := g'
            saved? := s'
            rewindProposal := false
            if g.sbaPaused then
              return (g, saved?, departed, false)
        let pendingIn := if g.pending == .none then saved? else none
        if pendingIn.isSome then
          saved? := none
        else if g.isProposalAbortedByLeave pl.id then
          if let some prop := g.proposedSpell then
            if saved?.any (isProposalPromptFor prop.caster) then
              saved? := none
        let (g', newlySaved?, rw) :=
          g.playerLeavesGameCoreWith drain pl.id (deferRestore := true) (pendingIn := pendingIn)
            (departedIn := departed) (rewindProposalIn := rewindProposal)
        g := g'
        departed := if departed.contains pl.id then departed else departed.push pl.id
        match saved?, newlySaved? with
        | none, s => saved? := s
        | some .none, s => saved? := s.orElse (fun _ => some .none)
        | some oldP, some newP =>
          if newP != .none then
            g := g.insertRestoreAfterOpenBatch (.work (.restorePending oldP none departed))
            saved? := some newP
        | some _, none => pure ()
        rewindProposal := rw || (rewindProposal && g.hasRewindableProposalScope)
        if g.sbaPaused then
          return (g, saved?, departed, rewindProposal)
    if flushDismissed then
      g := g.flushDismissedPausedBatchWith drain saved? (hasDeferredRewind := rewindProposal)
    if g.over then
      return (g, none, departed, false)
    if g.sbaPaused then
      return (g, saved?, departed, rewindProposal)
    if rewindProposal then
      if !g.sbaPaused && (g.currentBatch.isNone || g.isPreProposalCheckpointBatch) then
        let (g', s') := g.applyDeferredProposalRewindWith drain saved? departed
        g := g'
        saved? := s'
        rewindProposal := false
        if g.sbaPaused then
          return (g, saved?, departed, false)
    if !g.sbaPaused && g.pending != .none then
      let (g', s') := g.stashPostRewindPending saved? departed
      g := g'
      saved? := s'
    g := g.flushPendingPfeCheck (keepStillPlayable := g.hasPendingPfeWork)
    return (g, saved?, departed, rewindProposal)

/-- Perform CR 800.4a for every player who has lost but has not yet left.
Skipped when the game has already ended (two-player games, CR 104.2a). If a
departing player's departure pauses on `Pending.chooseReplacement`, chains
`.sbaFixpoint` for any remaining losers, post-departure SBAs, and deferred
`savedPending` (CR 104.5 / 800.4a). -/
def leavePlayersWhoLostWith (g : Game) (drain : TrampolineDrain)
    (savedIn : Option Pending := none)
    (departedIn : Array PlayerId := #[])
    (rewindProposalIn : Bool := false) : Game :=
  let (g, (saved?, departed, rewindProposal)) := g.withTaskScopeReturn fun g =>
    let (g, saved?, departed, rewindProposal) :=
      g.leavePlayersWhoLostCoreWith drain savedIn departedIn rewindProposalIn
    let g :=
      if g.sbaPaused then
        if g.players.any (fun r => r.lost && !r.leftTheGame) || saved?.isSome ||
            !departed.isEmpty || rewindProposal then
          g.chainTask (.sbaFixpoint {
            savedPending := saved?
            departed := departed
            rewindProposal := rewindProposal
            deferRestore := false })
        else g
      else g
    (g, (saved?, departed, rewindProposal))
  if g.sbaPaused then g
  else
    let g := g.flushPendingPfeCheck (keepStillPlayable := g.hasPendingPfeWork)
    g.restoreSavedPostLeaveWith drain saved? (departed := departed) (rewindProposal := rewindProposal)

end Game
end Mtg.Engine
