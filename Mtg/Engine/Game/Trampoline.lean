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

/-- Step `Game.tasks` until the game ends, a player/random prompt opens, a
delimited `.proposalScope` boundary is reached, or `g.tasks.size ≤ stopDepth`.
Saves and restores `Game.taskInsertBase` so nested local drains never clobber an
enclosing scope, propagates newly departed players to lower waiting frames, and
flushes `pendingPfeCheck` at the top-level exit boundary. -/
@[export mtg_game_run_until_idle_or_prompt]
partial def runUntilIdleOrPrompt (g : Game) (stopDepth : Nat := 0) : Game :=
  let prevBase := g.taskInsertBase
  let g := Id.run do
    let mut g := { g with taskInsertBase := none }
    let mut stop := min stopDepth g.tasks.size
    let mut fuel : Nat := 100000
    let mut finished := false
    while fuel > 0 do
      fuel := fuel - 1
      if g.over then
        match g.tasks.back? with
        | some (.work (.continueCheckpointReplay st)) =>
          if g.tasks.size > stop && g.pending == .none && g.afterRandom == .none then
            g := g.change .popTask
            let preStepTasks := g.tasks
            let preStepEvIdx := g.events.size
            let (g1, _) := g.withFreshTaskScope fun g =>
              (g.stepWorkStep (.continueCheckpointReplay st), ())
            g := g1
            if stop > 0 then
              stop := Game.adjustStopDepth preStepTasks g.events preStepEvIdx stop
          else
            finished := true
            break
        | _ =>
          if !g.suppressInteractiveReplay &&
              g.proposedSpell.any (fun prop =>
                !g.stillInGame prop.caster || (g.findObject? prop.spellId).isNone) then
            g := (if g.pending == .none then g else g.change (.pending .none)).reverseProposedSpell
              (resumeContinuation := true) (alwaysGrantPriority := true)
          if stop == 0 && !g.suppressInteractiveReplay &&
              (!g.continuations.isEmpty || !g.tasks.isEmpty) then
            g := g.completeActiveResolutions
          finished := true
          break
      if g.pending != .none || g.afterRandom != .none || g.tasks.size ≤ stop then
        finished := true
        break
      match g.tasks.back? with
      | none =>
        finished := true
        break
      | some (.proposalScope ..) =>
        finished := true
        break
      | some frame =>
        let gBefore := g
        g := g.popEmptyTopContinuationFrames.change .popTask
        let preStepTasks := g.tasks
        let preStepEvIdx := g.events.size
        let (g1, _) := g.withFreshTaskScope fun g => (g.stepTaskFrame frame, ())
        g := g1
        if stop > 0 then
          stop := Game.adjustStopDepth preStepTasks g.events preStepEvIdx stop
        let newlyDeparted :=
          g.players.foldl (fun acc pl =>
            if pl.leftTheGame && !(gBefore.player pl.id).leftTheGame && !acc.contains pl.id then
              acc.push pl.id
            else acc) #[]
        if !newlyDeparted.isEmpty then
          g := g.appendDepartedManyToTasks newlyDeparted
    if !finished then
      let stillRunnable : Bool :=
        if g.over then
          match g.tasks.back? with
          | some (.work (.continueCheckpointReplay _)) =>
            g.tasks.size > stop && g.pending == .none && g.afterRandom == .none
          | _ => false
        else
          g.pending == .none && g.afterRandom == .none && g.tasks.size > stop &&
            !(g.tasks.back?.any TaskFrame.isProposalScope)
      if stillRunnable then
        panic! s!"Trampoline.runUntilIdleOrPrompt: exhausted step budget with {g.tasks.size} task(s) remaining (stopDepth={stop})"
      else if g.over then
        if !g.suppressInteractiveReplay &&
            g.proposedSpell.any (fun prop =>
              !g.stillInGame prop.caster || (g.findObject? prop.spellId).isNone) then
          g := (if g.pending == .none then g else g.change (.pending .none)).reverseProposedSpell
            (resumeContinuation := true) (alwaysGrantPriority := true)
        if stop == 0 && !g.suppressInteractiveReplay &&
            (!g.continuations.isEmpty || !g.tasks.isEmpty) then
          g := g.completeActiveResolutions
    return g
  let g := { g with taskInsertBase := prevBase.map (min · g.tasks.size) }
  if stopDepth != 0 || g.suppressInteractiveReplay then g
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
