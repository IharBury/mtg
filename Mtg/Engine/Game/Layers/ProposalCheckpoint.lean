import Mtg.Engine.Game.State.Core
import Mtg.Engine.Game.State.Changes

/-!
# CR 734.1 Proposal Checkpoints & `EngineChange` Reducers (`Layers.ProposalCheckpoint`)

Pre-proposal checkpoint capture/restore (`captureProposalCheckpoint`,
`remapTaskDepth`, `remapTaskInsertBase`, `restoreProposalCheckpoint`,
`playersDepartedSinceCheckpoint`), `applyDelayedTriggerEvent`, and
`applyEngineChange` — depending solely on `Mtg.Engine.Game.State.Core` and
`Mtg.Engine.Game.State.Changes` so this module compiles in parallel with
`Event.{Constructors,Queries}`, `State/*Reducers`, and `Layers/History` through
`Layers/Layer7`.
-/

namespace Mtg.Engine
namespace Game

/-- Process one `DelayedTriggerEvent` in isolation (CR 603.7). -/
def applyDelayedTriggerEvent (g : Game) (e : DelayedTriggerEvent) : Game :=
  match e with
  | .created dt =>
    { g with delayedTriggers := g.delayedTriggers.push dt }
  | .consumed dt | .expired dt =>
    match g.delayedTriggers.findIdx? (fun x =>
        x.controller == dt.controller && x.kind == dt.kind && x.cause == dt.cause) with
    | some idx => { g with delayedTriggers := g.delayedTriggers.eraseIdx! idx }
    | none => g

/-- Capture a CR 734.1 pre-proposal checkpoint at event index `eventsSize`. -/
def captureProposalCheckpoint (g : Game) (eventsSize : Nat) : ProposalCheckpoint :=
  { eventsSize, state := g.toCoreGameState }

/-- Remap a protected prefix boundary `stop` from `curTasks` to `nextTasks`,
keeping every surviving frame from `curTasks[0..stop)` protected at or below
the returned boundary. -/
def remapTaskDepth (curTasks nextTasks : Array TaskFrame) (stop : Nat) : Nat := Id.run do
  let curStop := min stop curTasks.size
  if curStop == 0 || nextTasks.isEmpty then
    return 0
  if nextTasks.size ≤ curTasks.size && curTasks.extract 0 nextTasks.size == nextTasks then
    return min curStop nextTasks.size
  if nextTasks.size + 1 == curTasks.size then
    let mut diff := nextTasks.size
    for k in [0 : nextTasks.size] do
      if curTasks[k]! != nextTasks[k]! then
        diff := k
        break
    if curTasks.extract (diff + 1) curTasks.size == nextTasks.extract diff nextTasks.size then
      return if diff < curStop then curStop - 1 else curStop
  let sameSlot (a b : TaskFrame) : Bool :=
    a == b ||
    match a, b with
    | .interp _, .interp _ => true
    | .sbaFixpoint _, .sbaFixpoint _ => true
    | .driver (.concedeTail _), .driver (.concedeTail _) => true
    | .work (.restorePending ..), .work (.restorePending ..) => true
    | _, _ => false
  let mut fi := 0
  for k in [0 : curStop] do
    let orig := curTasks[k]!
    let mut scan := fi
    while scan < nextTasks.size do
      if sameSlot orig nextTasks[scan]! then
        fi := scan + 1
        break
      scan := scan + 1
  return min fi nextTasks.size

/-- Remap a saved outer `taskInsertBase` across task-stack mutations, shifting `0`
past any newly inserted bottom `.driver` frames so work chained in the outer
scope still runs before bottom-most drivers. -/
def remapTaskInsertBase (preTasks nextTasks : Array TaskFrame) (b : Nat) : Nat :=
  if b > 0 then
    remapTaskDepth preTasks nextTasks b
  else
    let countLeadingDrivers (ts : Array TaskFrame) : Nat := Id.run do
      let mut i := 0
      while i < ts.size && ts[i]!.isDriver do
        i := i + 1
      return i
    let preD := countLeadingDrivers preTasks
    let nextD := countLeadingDrivers nextTasks
    if nextD > preD then nextD - preD else 0

/-- Restore `g` from `ckpt`, truncating `g.events` back to `ckpt.eventsSize`,
unwinding `g.tasks` back to `ckpt.state.tasks`, preserving and remapping active
`taskStopDepths`, and retaining only outer `ProposalCheckpoint`s still referenced
by `.proposalScope` frames in `ckpt.state.tasks` (CR 734.1). -/
def restoreProposalCheckpoint (g : Game) (ckpt : ProposalCheckpoint) : Game :=
  let activeEvSizes := ckpt.state.tasks.filterMap TaskFrame.proposalScopeEventsSize?
  let evs := g.events.extract 0 (min ckpt.eventsSize g.events.size)
  { ckpt.state with
    openBatchSuppressInteractive := false
    taskInsertBase := none
    taskStopDepths := g.taskStopDepths.map (remapTaskDepth g.tasks ckpt.state.tasks)
    proposalCheckpoints := g.proposalCheckpoints.filter (fun c => activeEvSizes.contains c.eventsSize)
    events := evs
    stateIndex := (g.stateIndex.truncateEvents evs.size).rebuildObjects ckpt.state.objects }

/-- Players who have left the game since `ckpt` was captured (`pl.leftTheGame` now,
not at `ckpt`), deduplicated and merged with `extra` (CR 734.1 / 800.4a). -/
def playersDepartedSinceCheckpoint (g : Game) (ckpt : ProposalCheckpoint)
    (extra : Array PlayerId := #[]) : Array PlayerId :=
  let since := g.players.foldl (fun acc pl =>
    if pl.leftTheGame && !ckpt.state.players.any (fun cpl => cpl.id == pl.id && cpl.leftTheGame) &&
        !acc.contains pl.id then
      acc.push pl.id
    else acc) #[]
  extra.foldl (fun acc p => if acc.contains p then acc else acc.push p) since

@[noinline] private def applyContinuationChange (f : ContinuationFrame)
    (cc : ContinuationChange) : ContinuationFrame :=
  match cc with
  | .pendingDrawAfterScry v => { f with pendingDrawAfterScry := v }
  | .recentTokenIds v => { f with recentTokenIds := v }
  | .pendingFreeCopies v => { f with pendingFreeCopies := v }
  | .pendingMayCastFromExile v spec? =>
    { f with
      pendingMayCastFromExile := v
      pendingMayCastSpec := if v.isSome then spec? else none }
  | .postCastCleanup v => { f with postCastCleanup := v }
  | .surveilReturnMvAtMost v => { f with surveilReturnMvAtMost := v }
  | .conniveSource v => { f with conniveSource := v }
  | .thirstDiscardsLeft v => { f with thirstDiscardsLeft := v }
  | .thirstDiscardType v => { f with thirstDiscardType := v }
  | .pendingDiscardsLeft v => { f with pendingDiscardsLeft := v }
  | .discardCountPerPlayer v => { f with discardCountPerPlayer := v }
  | .discardBatch v => { f with discardBatch := v }
  | .stagedAttackTokenBatches v => { f with stagedAttackTokenBatches := v }
  | .stashedCause v => { f with stashedCause := v }
  | .resolvingSpell v => { f with resolvingSpell := v }
  | .resolvingAbility v => { f with resolvingAbility := v }
  | .resolvingDivision v => { f with resolvingDivision := v }
  | .resolvingSkippedSlots v => { f with resolvingSkippedSlots := v }
  | .afterRandom v => { f with afterRandom := v }
  | .resolutionFinish v => { f with resolutionFinish := v }
  | .pendingResolvedEvent v => { f with pendingResolvedEvent := v }
  | .stepEnv v => { f with stepEnv := v }
  | .bindStepOutcome v o =>
    { f with stepEnv := (f.stepEnv.filter (·.1 != v)).push (v, o) }

private def applyMaterializeObject (g : Game) (obj : GameObject)
    (libPos : Option LibraryPosition) (evIdx? : Option Nat) : Game :=
  let ts : Nat := if obj.timestamp > 0 then obj.timestamp else g.timestamp + 1
  let defaultCtrl : Option PlayerId :=
    if obj.zone == .battlefield then obj.defaultController.orElse (fun _ => obj.controller)
    else none
  let attached : Option ObjectId :=
    if obj.zone == .battlefield then obj.attachedTo else none
  let chosenX : Option Nat :=
    if obj.zone == .stack then obj.chosenX else none
  let fresh : GameObject :=
    { obj with
      timestamp := ts
      defaultController := defaultCtrl
      attachedTo := attached
      chosenX := chosenX
      entryEventIdx := evIdx?.orElse (fun _ => obj.entryEventIdx)
      attachedEventIdx :=
        match evIdx? with
        | some idx =>
          if obj.zone == .battlefield then attached.map (·, idx) else none
        | none => if obj.zone == .battlefield then obj.attachedEventIdx else none
      counterEventIdx :=
        match evIdx? with
        | some idx => GameObject.initCounterEventIdx obj.status.counters idx
        | none => obj.counterEventIdx }
  let g := g.putObject fresh
  let g :=
    { g with
      nextObjectId := max g.nextObjectId (fresh.id.raw + 1)
      timestamp := max g.timestamp ts }
  g.insertIntoZoneList fresh.id fresh.zone libPos

private def applyStackEntryChange (g : Game) (oid : ObjectId) (sc : StackEntryChange) : Game :=
  match g.stack.findIdx? (·.objectId == oid) with
  | some i =>
    let e := g.stack[i]!
    let e' :=
      match sc with
      | .skipOptionalSlot slot =>
        if e.skippedOptionalSlots.contains slot then e
        else { e with skippedOptionalSlots := e.skippedOptionalSlots.push slot }
      | .targetsAnnounced done => { e with targetsAnnounced := done }
      | .lastKnownPT pw tg =>
        { e with
          lastKnownPower := pw.orElse (fun _ => e.lastKnownPower)
          lastKnownToughness := tg.orElse (fun _ => e.lastKnownToughness) }
      | .clearChosenModes => { e with chosenMode := none, extraModes := #[] }
    { g with stack := g.stack.set! i e' }
  | none => g

@[noinline] private def applyObjectOrStackChange (g : Game) (c : EngineChange) (evIdx? : Option Nat) : Game :=
  match c with
  | .player p pc =>
    if h : p.idx < g.players.size then
      let pl := g.players[p.idx]
      { g with players := g.players.set! p.idx (pl.applyChange pc) }
    else g
  | .addPlayer pl => { g with players := g.players.push pl }
  | .materializeObject obj libPos _ => applyMaterializeObject g obj libPos evIdx?
  | .object id oc =>
    match g.findObjectIdx? id with
    | some i =>
      let o := g.objects[i]!
      g.setObjectAt i (o.applyChange oc)
    | none => g
  | .removeStackEntry oid => { g with stack := g.stack.filter (·.objectId != oid) }
  | .pushStack e => { g with stack := g.stack.push e }
  | .popStack => { g with stack := g.stack.pop }
  | .stackEntry oid sc => applyStackEntryChange g oid sc
  | _ => g

@[noinline] private def applyProposalOrScopeChange (g : Game) (c : EngineChange) : Game :=
  match c with
  | .proposedSpell v => { g with proposedSpell := v }
  | .proposal pc =>
    match g.proposedSpell with
    | some prop => { g with proposedSpell := some (prop.applyChange pc) }
    | none => g
  | .proposalChanges pcs =>
    match g.proposedSpell with
    | some prop => { g with proposedSpell := some (pcs.foldl ProposedSpell.applyChange prop) }
    | none => g
  | .pushProposalScope caster onComplete =>
    let evSz := g.events.size - 1
    let ckpt := g.captureProposalCheckpoint evSz
    let frame : TaskFrame := .proposalScope evSz caster onComplete
    { g with
      tasks := g.tasks.push frame
      proposalCheckpoints := g.proposalCheckpoints.push ckpt }
  | .clearProposalScope =>
    let idx? : Option Nat := Id.run do
      let mut i := g.tasks.size
      while i > 0 do
        i := i - 1
        if g.tasks[i]!.isProposalScope then
          return some i
      return none
    match idx? with
    | none => g
    | some idx =>
      let evSz? := g.tasks[idx]!.proposalScopeEventsSize?
      let nextTasks := g.tasks.eraseIdx! idx
      let nextBase := g.taskInsertBase.map fun b => if idx < b then b - 1 else b
      let nextStopDepths := g.taskStopDepths.map fun s =>
        min (if idx < s then s - 1 else s) nextTasks.size
      let nextCkpts :=
        match evSz? with
        | some evSz =>
          match g.proposalCheckpoints.findIdx? (·.eventsSize == evSz) with
          | some ci => g.proposalCheckpoints.eraseIdx! ci
          | none => g.proposalCheckpoints
        | none => g.proposalCheckpoints
      { g with
        tasks := nextTasks
        taskInsertBase := nextBase
        taskStopDepths := nextStopDepths
        proposalCheckpoints := nextCkpts }
  | _ => g

@[noinline] private def applyTaskOrBatchChange (g : Game) (c : EngineChange) : Game :=
  match c with
  | .pushTask frame =>
    { g with tasks := g.tasks.push frame }
  | .popTask =>
    let nextTasks := g.tasks.pop
    let nextBase := g.taskInsertBase.map (min · nextTasks.size)
    let nextStopDepths := g.taskStopDepths.map (min · nextTasks.size)
    { g with tasks := nextTasks, taskInsertBase := nextBase, taskStopDepths := nextStopDepths }
  | .insertTask idx frame =>
    let pos := min idx g.tasks.size
    let nextTasks := g.tasks.extract 0 pos ++ #[frame] ++ g.tasks.extract pos g.tasks.size
    let nextBase := g.taskInsertBase.map fun b => if pos < b then b + 1 else b
    let nextStopDepths := g.taskStopDepths.map fun s => if pos < s then s + 1 else s
    { g with tasks := nextTasks, taskInsertBase := nextBase, taskStopDepths := nextStopDepths }
  | .setTasks frames =>
    let nextBase := g.taskInsertBase.map (min · frames.size)
    let nextStopDepths := g.taskStopDepths.map (remapTaskDepth g.tasks frames)
    let liveScopeEvSizes := frames.filterMap TaskFrame.proposalScopeEventsSize?
    let nextCkpts := g.proposalCheckpoints.filter (fun ck => liveScopeEvSizes.contains ck.eventsSize)
    { g with
      tasks := frames
      taskInsertBase := nextBase
      taskStopDepths := nextStopDepths
      proposalCheckpoints := nextCkpts }
  | .pauseBatch batchId cause startIdx? snap? =>
    let snap : OpenBatchSnapshot :=
      match snap? with
      | some s => s
      | none =>
        match startIdx? with
        | some sIdx =>
          if g.openBatch.startIdx? == some sIdx then g.openBatch
          else if sIdx + 1 == g.events.size then
            { objects := g.objects
              players := g.players
              effects := g.activeEffects
              pending := g.pending
              stack := g.stack
              startIdx? := some sIdx }
          else g.openBatch
        | none => g.openBatch
    { g with
      currentBatch := some (batchId, cause)
      nextBatchId := max g.nextBatchId (batchId.raw + 1)
      openBatch := snap }
  | .setPausedBatchCause cause =>
    match g.currentBatch with
    | some (bid, _) => { g with currentBatch := some (bid, cause) }
    | none => g
  | .clearPausedBatch =>
    { g with
      currentBatch := none
      openBatch := {}
      openBatchSuppressInteractive := false }
  | .pushContinuationFrame frame =>
    { g with continuations := g.continuations.push frame }
  | .popContinuationFrame =>
    { g with continuations := g.continuations.pop }
  | .continuation cc =>
    g.modifyTopFrame (applyContinuationChange · cc)
  | _ => g

@[noinline] private def applyTurnPregameChange (g : Game) (c : EngineChange) : Game :=
  match c with
  | .priority v => { g with priority := v }
  | .pendingBlockerAssignments v => { g with pendingBlockerAssignments := v }
  | .startingPlayer v => { g with startingPlayer := v, activePlayer := v }
  | .pending v => { g with pending := v }
  | .nextEffectId v => { g with nextEffectId := v }
  | .pregameRandom v => { g with pregameRandom := v }
  | .format v => { g with format := v }
  | .brawl v => { g with brawl := v }
  | .consecutivePasses v => { g with consecutivePasses := v }
  | .cleanupGivesPriority v => { g with cleanupGivesPriority := v }
  | .awaitingOpeningBegin v => { g with awaitingOpeningBegin := v }
  | .mulliganToDeclare v => { g with mulliganToDeclare := v }
  | .willMulligan v => { g with willMulligan := v }
  | .pushWillMulligan p => { g with willMulligan := g.willMulligan.push p }
  | .mulliganToBottom v => { g with mulliganToBottom := v }
  | .blockersQueue v => { g with blockersQueue := v }
  | _ => g

@[noinline] private def applyQueueLogPfeChange (g : Game) (c : EngineChange) : Game :=
  match c with
  | .log v => { g with log := v }
  | .logMsg msg => { g with log := g.log.push msg }
  | .waitingTriggers v => { g with waitingTriggers := v }
  | .enqueueWaitingTriggers wts =>
    if wts.isEmpty then g else { g with waitingTriggers := g.waitingTriggers ++ wts }
  | .queueLinkedExile ids =>
    if ids.isEmpty then g
    else
      let merged := ids.foldl (fun acc id => if acc.contains id then acc else acc.push id) g.queuedLinkedExile
      { g with queuedLinkedExile := merged }
  | .clearQueuedLinkedExile => { g with queuedLinkedExile := #[] }
  | .replacementOrder ids => { g with replacementOrder := ids }
  | .castingFromTop v => { g with castingFromTop := v }
  | .sbaChecked => g
  | .queuePfeCheck oid =>
    if g.pendingPfeCheck.contains oid then g
    else { g with pendingPfeCheck := g.pendingPfeCheck.push oid }
  | .clearPfeCheck oids =>
    if oids.isEmpty then g
    else { g with pendingPfeCheck := g.pendingPfeCheck.filter (fun id => !oids.contains id) }
  | .logPlayFromExileExpired oid cardName =>
    { g with
      pendingPfeCheck := g.pendingPfeCheck.filter (· != oid)
      log := g.log.push s!"{cardName} can no longer be played from exile" }
  | _ => g

/-- Process one `EngineChange` in isolation. -/
def applyEngineChange (g : Game) (c : EngineChange) (evIdx? : Option Nat := none) : Game :=
  match c with
  | .player .. | .addPlayer .. | .materializeObject .. | .object ..
  | .removeStackEntry .. | .pushStack .. | .popStack | .stackEntry .. =>
    applyObjectOrStackChange g c evIdx?
  | .proposedSpell .. | .proposal .. | .proposalChanges ..
  | .pushProposalScope .. | .clearProposalScope =>
    applyProposalOrScopeChange g c
  | .beginProposalAction _ | .endProposalAction => g
  | .pushTask .. | .popTask | .insertTask .. | .setTasks ..
  | .pauseBatch .. | .setPausedBatchCause .. | .clearPausedBatch
  | .pushContinuationFrame .. | .popContinuationFrame | .continuation .. =>
    applyTaskOrBatchChange g c
  | .priority .. | .pendingBlockerAssignments .. | .startingPlayer ..
  | .pending .. | .nextEffectId .. | .pregameRandom .. | .format ..
  | .brawl .. | .consecutivePasses .. | .cleanupGivesPriority ..
  | .awaitingOpeningBegin .. | .mulliganToDeclare .. | .willMulligan ..
  | .pushWillMulligan .. | .mulliganToBottom .. | .blockersQueue .. =>
    applyTurnPregameChange g c
  | _ => applyQueueLogPfeChange g c


end Game
end Mtg.Engine
