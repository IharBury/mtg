import Mtg.Engine.Game.SpellResolution
import Mtg.Engine.Game.StateBasedActions

/-!
# Concession Tail Driver (CR 104.3a / 800.4a / 810.8a)

Pause-safe multi-player concession and post-departure SBA / priority handoff,
stepped uniformly by `TaskFrame.driver (.concedeTail st)` on the trampoline.
-/

namespace Mtg.Engine
namespace Game

/-- Extract the priority recipient from any queued `.driver (.receivePriority q _)`
frame on `g.tasks`. -/
def queuedPriorityRecipient? (g : Game) : Option PlayerId :=
  g.tasks.findSome? fun
    | .driver (.receivePriority q _) => some q
    | _ => none

/-- Complete the post-departure SBA / restore / combat-assignment / priority tail
of a concession once all conceding players in `st.remaining` have left the game
(CR 104.3a / 704.3 / 800.4a). -/
private def finishConcedeTail (g : Game) (drain : TrampolineDrain) (st : ConcedeTailState)
    (saved? : Option Pending) (departed : Array PlayerId)
    (rewindProposal : Bool) (runSba : Bool) : Game :=
  let g := g.popEmptyContinuationFrames
  let g :=
    if runSba && !g.over then g
    else g.flushDismissedPausedBatchWith drain saved? (hasDeferredRewind := rewindProposal)
  let (g, saved?, rewindProposal) :=
    if rewindProposal && !g.sbaPaused &&
        (g.currentBatch.isNone || g.isPreProposalCheckpointBatch) then
      let (g', s') := g.applyDeferredProposalRewindWith drain saved? departed
      (g', s', false)
    else
      (g, saved?, rewindProposal)
  let (g, saved?, departed, rewindProposal, sbaDone) :=
    if runSba && !g.over then
      let (g', stSba, done) := g.runSbaFixpointCoreWith drain {
        savedPending := saved?
        departed := departed
        rewindProposal := rewindProposal
        deferRestore := true }
      (g', stSba.savedPending, stSba.departed, stSba.rewindProposal, done)
    else
      (g, saved?, departed, rewindProposal, true)
  if g.over then g.completeActiveResolutions
  else if g.sbaPaused || !sbaDone then
    g.chainTask (.driver (.concedeTail { st with
      remaining := #[]
      midResolutionOrBatch := false
      savedPending := saved?
      departed := departed
      rewindProposal := rewindProposal
      didSba := false }))
  else
    let g := g.flushPendingPfeCheck (keepStillPlayable := g.hasPendingPfeWork)
    let g := g.restoreSavedPostLeaveWith drain saved? (departed := departed) (rewindProposal := rewindProposal)
    if g.over then g.completeActiveResolutions
    else if g.pending != .none then g
    else if let some fa := st.wasAssigningCombatDamage then
      if fa then g.beginCombatDamageAssignmentWith drain else g.continueBlockerCombatAssignmentWith drain
    else
      let g := g.popEmptyContinuationFrames
      let hasDeferredCasts :=
        g.proposedSpell.isNone &&
          (g.pendingMayCastFromExile.isSome || g.pendingFreeCopies.isSome)
      if !g.continuations.isEmpty || hasDeferredCasts then
        (g.ensureControlOwner (st.savedPriority.getD g.activePlayer)).ensureFinishResolutionDriver
      else if !g.tasks.isEmpty then
        g.ensureControlOwner (st.savedPriority.getD g.activePlayer)
      else if st.wasIdlePriority && g.playersReceivePriority && !g.hasWaitingTriggers &&
          g.consecutivePasses ≥ g.livingPlayers.size then
        let g := g.change (.consecutivePasses 0)
        if !g.stack.isEmpty then
          (g.resolveTopWith drain).ensureControlOwner g.activePlayer
        else
          g.chainTask (.driver (.turnStep .advanceStep))
      else if g.playersReceivePriority then
        let rawPrio := st.savedPriority.getD g.priority
        let nextP := if g.stillInGame rawPrio then rawPrio else g.nextLiving rawPrio
        g.chainTask (.driver (.receivePriority nextP .full))
      else g

/-- Single-step executor for `TaskFrame.driver (.concedeTail st)`: processes
remaining conceding players (including teammates under CR 810.8a), defers
restoration of non-departed players' prompts until all departing teammates and
post-departure SBAs finish, and hands control cleanly back to pregame, active
resolution, combat assignment, or priority (CR 104.3a / 608.2c / 704.3–4 /
800.4a,f / 810.8a). -/
def stepConcedeTailWith (g : Game) (drain : TrampolineDrain) (st : ConcedeTailState) : Game := Id.run do
  if g.over then
    return g.completeActiveResolutions
  let mut g := g
  let mut saved? := st.savedPending
  let mut departed := st.departed
  let mut rewindProposal := st.rewindProposal
  for h : i in [0:st.remaining.size] do
    if g.over then
      return g.completeActiveResolutions
    let pid := st.remaining[i]'h.upper
    if (g.findPlayer? pid).any (!·.leftTheGame) then
      let wasSbaPaused := g.sbaPaused
      g := g.flushDismissedPausedBatchWith drain saved? (hasDeferredRewind := rewindProposal)
      if g.over then
        return g.completeActiveResolutions
      if !wasSbaPaused then
        match g.pending with
        | .chooseReplacement r _ | .chooseLegend r _ _ =>
          let remHere := st.remaining.extract i st.remaining.size
          if !remHere.contains r then
            return g.chainTask (.driver (.concedeTail { st with
              remaining := remHere
              savedPending := saved?
              departed := departed
              rewindProposal := rewindProposal }))
        | _ => pure ()
      if rewindProposal && !g.sbaPaused &&
          (g.currentBatch.isNone || g.isPreProposalCheckpointBatch) then
        let (g', s') := g.applyDeferredProposalRewindWith drain saved? departed
        g := g'
        saved? := s'
        rewindProposal := false
        match g.pending with
        | .chooseReplacement r _ | .chooseLegend r _ _ =>
          let remHere := st.remaining.extract i st.remaining.size
          if !remHere.contains r then
            return g.chainTask (.driver (.concedeTail { st with
              remaining := remHere
              savedPending := saved?
              departed := departed
              rewindProposal := false }))
        | _ => pure ()
      let pendingIn := if g.pending == .none then saved? else none
      if pendingIn.isSome then
        saved? := none
      else if g.isProposalAbortedByLeave pid then
        if let some prop := g.proposedSpell then
          if saved?.any (isProposalPromptFor prop.caster) then
            saved? := none
      let (g', newlySaved?, rw) :=
        g.playerLeavesGameCoreWith drain pid (deferRestore := true) (pendingIn := pendingIn)
          (departedIn := departed) (rewindProposalIn := rewindProposal)
      g := g'
      departed := if departed.contains pid then departed else departed.push pid
      match saved?, newlySaved? with
      | none, s => saved? := s
      | some .none, s => saved? := s.orElse (fun _ => some .none)
      | some oldP, some newP =>
        if newP != .none then
          g := g.insertRestoreAfterOpenBatch (.work (.restorePending oldP none departed))
          saved? := some newP
      | some _, none => pure ()
      rewindProposal :=
        if rw then true
        else if rewindProposal then g.proposedSpell.isSome && g.hasProposalScope
        else false
      let rem := st.remaining.extract (i + 1) st.remaining.size
      match g.pending with
      | .chooseReplacement r _ | .chooseLegend r _ _ =>
        if !rem.contains r then
          return g.chainTask (.driver (.concedeTail { st with
            remaining := rem
            savedPending := saved?
            departed := departed
            rewindProposal := rewindProposal }))
      | _ => pure ()
  g := g.flushDismissedPausedBatchWith drain saved? (hasDeferredRewind := rewindProposal)
  if g.over then
    return g.completeActiveResolutions
  if rewindProposal && !g.sbaPaused &&
      (g.currentBatch.isNone || g.isPreProposalCheckpointBatch) then
    let (g', s') := g.applyDeferredProposalRewindWith drain saved? departed
    g := g'
    saved? := s'
    rewindProposal := false
  if saved?.isNone && !g.sbaPaused && g.pending != .none then
    saved? := some g.pending
    g := g.change (.pending .none)
  if st.wasPregame then
    if g.sbaPaused then
      return g.chainTask (.driver (.concedeTail { st with
        remaining := #[]
        savedPending := saved?
        departed := departed
        rewindProposal := rewindProposal }))
    g := g.flushPendingPfeCheck (keepStillPlayable := g.hasPendingPfeWork)
    g := g.restoreSavedPostLeaveWith drain saved? (departed := departed) (rewindProposal := rewindProposal)
    if g.over then return g.completeActiveResolutions
    else if g.pending != .none then return g
    else if g.pregameRandom != .none then return finishAfterRandomWith g drain true
    else
      match g.mulliganToDeclare[0]? with
      | some p => return g.promptMulligan p
      | none =>
        if !g.willMulligan.isEmpty then return g.resolveDeclaredMulligansWith drain
        else
          match g.mulliganToBottom[0]? with
          | some p => return g.promptBottom p
          | none =>
            if g.awaitingOpeningBegin then return g.continueOpeningBeginWith drain #[]
            else return g.beginMulliganRoundWith drain
  else if st.midResolutionOrBatch then
    if g.sbaPaused then
      return g.chainTask (.driver (.concedeTail { st with
        remaining := #[]
        savedPending := saved?
        departed := departed
        rewindProposal := rewindProposal }))
    g := g.flushPendingPfeCheck (keepStillPlayable := g.hasPendingPfeWork)
    g := g.restoreSavedPostLeaveWith drain saved? (departed := departed) (rewindProposal := rewindProposal)
    if g.over then return g.completeActiveResolutions
    else if g.pending != .none then
      return g.flushPendingPfeCheck (keepStillPlayable := g.hasPendingPfeWork)
    else
      g := g.popEmptyContinuationFrames
      let runSba := g.continuations.isEmpty && g.currentBatch.isNone && g.tasks.isEmpty
      return g.finishConcedeTail drain st none departed false (runSba := runSba)
  else if g.sbaPaused then
    return g.chainTask (.driver (.concedeTail { st with
      remaining := #[]
      midResolutionOrBatch := false
      savedPending := saved?
      departed := departed
      rewindProposal := rewindProposal
      didSba := false }))
  else
    return g.finishConcedeTail drain st saved? departed rewindProposal (runSba := !st.didSba)

/-- Step `st` synchronously inside a fresh task scope (handling concessions even
while a `Pending` prompt is open) and drive the trampoline until idle or a
prompt opens (CR 104.3a / 800.4a / 810.8a). -/
def runConcedeTailWith (g : Game) (drain : TrampolineDrain) (st : ConcedeTailState) : Game :=
  let (g1, _) := g.withFreshTaskScope fun g => (g.stepConcedeTailWith drain st, ())
  drain g1 0

end Game
end Mtg.Engine
