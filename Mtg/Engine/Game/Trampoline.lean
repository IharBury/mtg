import Mtg.Engine.Game.Continuations

/-!
# Unified `TaskFrame` Stack Trampoline

Single trampoline (`runUntilIdleOrPrompt`) stepping `Game.tasks` in LIFO order
across atomic `WorkStep` frames, suspended `Instruction` interpreter frames,
CR 704.3 / 800.4a SBA + player-departure fixpoints, and explicit control-flow
drivers (`ControlDriver`), stopping at delimited `.proposalScope` boundaries,
open prompts, or `stopDepth`.
-/

namespace Mtg.Engine
namespace Game

/-- Execute one popped `TaskFrame` inside a fresh synchronous task-chaining scope. -/
def stepTaskFrame (g : Game) (frame : TaskFrame) : Game :=
  match frame with
  | .work step => g.stepWorkStep step
  | .interp st => g.stepInterpreter st
  | .proposalScope .. => g
  | .sbaFixpoint st => g.stepSbaFixpoint st
  | .driver owner =>
    match owner with
    | .receivePriority p stage => g.stepReceivePriority p stage
    | .finishResolution => g.stepFinishResolution
    | .turnStep st => g.stepTurnMachine st
    | .afterWard => g.stepAfterWard
    | .concedeTail st => g.stepConcedeTail st

/-- Tail-recursive core trampoline loop: steps `Game.tasks` in LIFO order until
the game ends (after finishing any pending checkpoint replay), a player/random
prompt opens, a delimited `.proposalScope` boundary is reached, or
`g.tasks.size ≤ g.activeStopDepth`. Compiles to a constant-space loop with no
artificial step cap. -/
private partial def runTrampolineLoop (g : Game) : Game :=
  let stop := g.activeStopDepth
  if g.over then
    match g.tasks.back? with
    | some (.work (.continueCheckpointReplay st)) =>
      if g.tasks.size > stop && g.pending == .none && g.afterRandom == .none then
        let g := g.change .popTask
        let (g, _) := g.withFreshTaskScope fun g =>
          (g.stepWorkStep (.continueCheckpointReplay st), ())
        runTrampolineLoop g
      else g
    | _ =>
      let g :=
        if !g.suppressInteractiveReplay &&
            g.proposedSpell.any (fun prop =>
              !g.stillInGame prop.caster || (g.findObject? prop.spellId).isNone) then
          (if g.pending == .none then g else g.change (.pending .none)).reverseProposedSpell
            (resumeContinuation := true) (alwaysGrantPriority := true)
        else g
      if g.activeStopDepth == 0 && !g.suppressInteractiveReplay &&
          (!g.continuations.isEmpty || !g.tasks.isEmpty) then
        g.completeActiveResolutions
      else g
  else if g.pending != .none || g.afterRandom != .none || g.tasks.size ≤ stop then
    g
  else
    match g.tasks.back? with
    | none | some (.proposalScope ..) => g
    | some frame =>
      let gBefore := g
      let g := g.popEmptyTopContinuationFrames.change .popTask
      let (g, _) := g.withFreshTaskScope fun g => (g.stepTaskFrame frame, ())
      let newlyDeparted :=
        g.players.foldl (fun acc pl =>
          if pl.leftTheGame && !(gBefore.player pl.id).leftTheGame && !acc.contains pl.id then
            acc.push pl.id
          else acc) #[]
      let g := if newlyDeparted.isEmpty then g else g.appendDepartedManyToTasks newlyDeparted
      runTrampolineLoop g

/-- Step `Game.tasks` until the game ends, a player/random prompt opens, a
delimited `.proposalScope` boundary is reached, or `g.tasks.size ≤ g.activeStopDepth`.
Tracks `stopDepth` live on `Game.taskStopDepths` (clamped at or above any
enclosing stop depth), saves and restores `Game.taskInsertBase`, propagates
newly departed players to lower waiting frames, and flushes `pendingPfeCheck` at
the top-level exit boundary. -/
@[export mtg_game_run_until_idle_or_prompt]
partial def runUntilIdleOrPrompt (g : Game) (stopDepth : Nat := 0) : Game :=
  let prevBase := g.taskInsertBase
  let preTasks := g.tasks
  let g := ({ g with taskInsertBase := none }).pushStopDepth stopDepth
  let g := runTrampolineLoop g
  let finalStop := g.activeStopDepth
  let g := g.popStopDepth
  let g := { g with taskInsertBase := prevBase.map (Game.remapTaskInsertBase preTasks g.tasks) }
  if finalStop != 0 || g.suppressInteractiveReplay then g
  else
    let g :=
      if !g.over && g.pending == .none && g.afterRandom == .none then
        g.popEmptyContinuationFrames
      else g
    if !g.over && g.pending == .none && g.afterRandom == .none &&
        g.proposedSpell.any (fun prop =>
          !g.stillInGame prop.caster || (g.findObject? prop.spellId).isNone) then
      let g' := g.reverseProposedSpell (resumeContinuation := true) (alwaysGrantPriority := true)
      if !g'.over && g'.pending == .none && g'.afterRandom == .none &&
          !g'.tasks.isEmpty && !(g'.tasks.back?.any TaskFrame.isProposalScope) then
        g'.runUntilIdleOrPrompt 0
      else
        g'.flushPendingPfeCheck (keepStillPlayable := g'.hasPendingPfeWork)
    else
      g.flushPendingPfeCheck (keepStillPlayable := g.hasPendingPfeWork)

/-- Drain all ready task frames on `g.tasks` until idle or a prompt opens. -/
def drainPendingContinuations (g : Game) : Game :=
  g.runUntilIdleOrPrompt 0

private def finishOverWithOrphanedProposal (g : Game) : Game :=
  let g :=
    if !g.suppressInteractiveReplay &&
        g.proposedSpell.any (fun prop =>
          !g.stillInGame prop.caster || (g.findObject? prop.spellId).isNone) then
      (if g.pending == .none then g else g.change (.pending .none)).reverseProposedSpell
        (resumeContinuation := true) (alwaysGrantPriority := true)
    else g
  g.completeActiveResolutions

/-- Ensure a bottom-most priority owner (unless inside an active proposal),
complete any active resolutions, and drive the trampoline until idle or a prompt opens. -/
def finishAndGrantPriority (g : Game)
    (p : PlayerId := (g.queuedPriorityRecipient?).getD g.activePlayer) : Game :=
  if g.over then g.finishOverWithOrphanedProposal
  else if g.proposedSpell.isSome then
    g.runUntilIdleOrPrompt 0
  else
    let g := g.ensureControlOwner p
    let g :=
      if g.continuations.any (· != {}) ||
          (g.proposedSpell.isNone &&
            (g.pendingMayCastFromExile.isSome || g.pendingFreeCopies.isSome)) then
        g.ensureFinishResolutionDriver
      else g
    g.runUntilIdleOrPrompt 0

/-- Run pending tasks and suspended interpreter waits, then give priority when idle. -/
def resumeSequenceThenPriority (g : Game) : Game :=
  g.finishAndGrantPriority

/-- Finish a `Pending.resolutionChoice` and let the trampoline continue through
any open replacement, active resolution, or enclosing priority owner. -/
def finishResolutionChoice (g : Game) : Game :=
  if g.over then g.finishOverWithOrphanedProposal
  else if g.pending != .none && !g.sbaPaused then g
  else if g.proposedSpell.isSome then
    if g.pending == .none && g.afterRandom == .none then g.runUntilIdleOrPrompt 0
    else g
  else
    let g := g.ensureControlOwner ((g.queuedPriorityRecipient?).getD g.activePlayer)
    let g :=
      if g.continuations.any (· != {}) ||
          (g.proposedSpell.isNone &&
            (g.pendingMayCastFromExile.isSome || g.pendingFreeCopies.isSome)) then
        g.ensureFinishResolutionDriver
      else g
    if g.pending != .none || g.afterRandom != .none then g
    else g.runUntilIdleOrPrompt 0

/-- Clear `.payWard` and drain any queued tasks on the trampoline. -/
def finishWardAndDrain (g : Game) : Game :=
  let g := g.afterWardResolved
  g.runUntilIdleOrPrompt 0

end Game
end Mtg.Engine
