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
    match h : g.delayedTriggers.findIdx? (fun x =>
        x.controller == dt.controller && x.kind == dt.kind && x.cause == dt.cause) with
    | some idx =>
      { g with delayedTriggers := g.delayedTriggers.eraseIdx idx (Array.findIdx?_eq_some_iff_getElem.mp h).1 }
    | none => g

/-- Capture a CR 734.1 pre-proposal checkpoint at event index `eventsSize`. -/
def captureProposalCheckpoint (g : Game) (eventsSize : Nat) : ProposalCheckpoint :=
  { eventsSize, state := g.toCoreGameState }

private def findFirstTaskDiffIdx (curTasks nextTasks : Array TaskFrame) (k : Nat)
    (hsz : nextTasks.size ≤ curTasks.size) : Nat :=
  if hk : k < nextTasks.size then
    if curTasks[k]'(by omega) != nextTasks[k] then k
    else findFirstTaskDiffIdx curTasks nextTasks (k + 1) hsz
  else nextTasks.size
termination_by nextTasks.size - k

private def remapTaskSameSlot (a b : TaskFrame) : Bool :=
  a == b ||
  match a, b with
  | .interp _, .interp _ => true
  | .sbaFixpoint _, .sbaFixpoint _ => true
  | .driver (.concedeTail _), .driver (.concedeTail _) => true
  | .work (.restorePending ..), .work (.restorePending ..) => true
  | _, _ => false

private def scanMatchingTaskSlot (nextTasks : Array TaskFrame) (orig : TaskFrame)
    (scan : Nat) : Option Nat :=
  if hs : scan < nextTasks.size then
    if remapTaskSameSlot orig nextTasks[scan] then some (scan + 1)
    else scanMatchingTaskSlot nextTasks orig (scan + 1)
  else none
termination_by nextTasks.size - scan

private def remapTaskDepthScan (curTasks nextTasks : Array TaskFrame) (curStop : Nat)
    (hstop : curStop ≤ curTasks.size) (k fi : Nat) : Nat :=
  if hk : k < curStop then
    let orig := curTasks[k]'(by omega)
    let fi' := (scanMatchingTaskSlot nextTasks orig fi).getD fi
    remapTaskDepthScan curTasks nextTasks curStop hstop (k + 1) fi'
  else min fi nextTasks.size
termination_by curStop - k

/-- Remap a protected prefix boundary `stop` from `curTasks` to `nextTasks`,
keeping every surviving frame from `curTasks[0..stop)` protected at or below
the returned boundary. -/
def remapTaskDepth (curTasks nextTasks : Array TaskFrame) (stop : Nat) : Nat :=
  let curStop := min stop curTasks.size
  if curStop == 0 || nextTasks.isEmpty then
    0
  else if nextTasks.size ≤ curTasks.size && curTasks.extract 0 nextTasks.size == nextTasks then
    min curStop nextTasks.size
  else if hsz : nextTasks.size + 1 == curTasks.size then
    let diff := findFirstTaskDiffIdx curTasks nextTasks 0 (by
      have := beq_iff_eq.mp hsz; omega)
    if curTasks.extract (diff + 1) curTasks.size == nextTasks.extract diff nextTasks.size then
      if diff < curStop then curStop - 1 else curStop
    else
      remapTaskDepthScan curTasks nextTasks curStop (Nat.min_le_right _ _) 0 0
  else
    remapTaskDepthScan curTasks nextTasks curStop (Nat.min_le_right _ _) 0 0

private theorem findFirstTaskDiffIdx_le (curTasks nextTasks : Array TaskFrame) (k : Nat)
    (hsz : nextTasks.size ≤ curTasks.size) :
    findFirstTaskDiffIdx curTasks nextTasks k hsz ≤ nextTasks.size := by
  unfold findFirstTaskDiffIdx
  split
  · split
    · omega
    · exact findFirstTaskDiffIdx_le curTasks nextTasks (k + 1) hsz
  · exact Nat.le_refl _
termination_by nextTasks.size - k

private theorem remapTaskDepthScan_le (curTasks nextTasks : Array TaskFrame) (curStop : Nat)
    (hstop : curStop ≤ curTasks.size) (k fi : Nat) :
    remapTaskDepthScan curTasks nextTasks curStop hstop k fi ≤ nextTasks.size := by
  unfold remapTaskDepthScan
  split
  · exact remapTaskDepthScan_le curTasks nextTasks curStop hstop (k + 1) _
  · exact Nat.min_le_right _ _
termination_by curStop - k

theorem remapTaskDepth_le (curTasks nextTasks : Array TaskFrame) (stop : Nat) :
    remapTaskDepth curTasks nextTasks stop ≤ nextTasks.size := by
  unfold remapTaskDepth
  dsimp only
  split
  · exact Nat.zero_le _
  · split
    · exact Nat.min_le_right _ _
    · split
      · rename_i hsz
        have hszEq : nextTasks.size + 1 = curTasks.size := beq_iff_eq.mp hsz
        split
        · split
          · omega
          · have hdiff := findFirstTaskDiffIdx_le curTasks nextTasks 0 (by omega)
            omega
        · exact remapTaskDepthScan_le curTasks nextTasks _ _ 0 0
      · exact remapTaskDepthScan_le curTasks nextTasks _ _ 0 0

private def countLeadingDriversLoop (ts : Array TaskFrame) (i : Nat) : Nat :=
  if hi : i < ts.size then
    if ts[i].isDriver then countLeadingDriversLoop ts (i + 1)
    else i
  else i
termination_by ts.size - i

/-- Remap a saved outer `taskInsertBase` across task-stack mutations, shifting `0`
past any newly inserted bottom `.driver` frames so work chained in the outer
scope still runs before bottom-most drivers. -/
def remapTaskInsertBase (preTasks nextTasks : Array TaskFrame) (b : Nat) : Nat :=
  if b > 0 then
    remapTaskDepth preTasks nextTasks b
  else
    let preD := countLeadingDriversLoop preTasks 0
    let nextD := countLeadingDriversLoop nextTasks 0
    if nextD > preD then nextD - preD else 0

/-- Restore `g` from `ckpt`, truncating `g.events` back to `ckpt.eventsSize`,
unwinding `g.tasks` back to `ckpt.state.tasks`, preserving and remapping active
`taskStopDepths`, and retaining only outer `ProposalCheckpoint`s still referenced
by `.proposalScope` frames in `ckpt.state.tasks` (CR 734.1). -/
def restoreProposalCheckpoint (g : Game) (ckpt : ProposalCheckpoint) : Game :=
  let activeEvSizes := ckpt.state.tasks.filterMap TaskFrame.proposalScopeEventsSize?
  let evs := g.events.extract 0 (min ckpt.eventsSize g.events.size)
  let ix0 :=
    if h : evs.size ≤ g.stateIndex.indexedEventsSize then
      let truncated := g.stateIndex.truncateEvents evs.size h
      if truncated.indexedEventsSize == evs.size then truncated
      else g.stateIndex.rebuildEvents evs
    else g.stateIndex.rebuildEvents evs
  { ckpt.state with
    openBatchSuppressInteractive := false
    taskInsertBase := none
    taskStopDepths := g.taskStopDepths.map (remapTaskDepth g.tasks ckpt.state.tasks)
    proposalCheckpoints := g.proposalCheckpoints.filter (fun c => activeEvSizes.contains c.eventsSize)
    events := evs
    stateIndex := ix0.rebuildObjects ckpt.state.objects }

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

@[noinline] private def applyContinuationChangeA (f : ContinuationFrame)
    (cc : ContinuationChange) : ContinuationFrame :=
  match cc with
  | .pendingDrawAfterScry v => { f with pendingDrawAfterScry := v }
  | .recentTokenIds v => { f with recentTokenIds := v }
  | .pendingFreeCopies v spec? =>
    { f with
      pendingFreeCopies := v
      pendingFreeCopiesSpec := if v.isSome then spec? else none }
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
  | _ => f

@[noinline] private def applyContinuationChangeB (f : ContinuationFrame)
    (cc : ContinuationChange) : ContinuationFrame :=
  match cc with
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
  | _ => f

@[noinline] def applyContinuationChange (f : ContinuationFrame)
    (cc : ContinuationChange) : ContinuationFrame :=
  match cc with
  | .pendingDrawAfterScry .. | .recentTokenIds .. | .pendingFreeCopies ..
  | .pendingMayCastFromExile .. | .postCastCleanup .. | .surveilReturnMvAtMost ..
  | .conniveSource .. | .thirstDiscardsLeft .. | .thirstDiscardType ..
  | .pendingDiscardsLeft .. | .discardCountPerPlayer .. =>
    applyContinuationChangeA f cc
  | _ => applyContinuationChangeB f cc

def applyMaterializeObject (g : Game) (obj : GameObject)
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

def applyStackEntryChange (g : Game) (oid : ObjectId) (sc : StackEntryChange) : Game :=
  match h : g.stack.findIdx? (·.objectId == oid) with
  | some i =>
    have hi : i < g.stack.size := (Array.findIdx?_eq_some_iff_getElem.mp h).1
    let e := g.stack[i]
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
    { g with stack := g.stack.set i e' hi }
  | none => g

@[noinline] def applyObjectOrStackChange (g : Game) (c : EngineChange) (evIdx? : Option Nat) : Game :=
  match c with
  | .player p pc =>
    if h : p.idx < g.players.size then
      let pl := g.players[p.idx]
      { g with players := g.players.set p.idx (pl.applyChange pc) h }
    else g
  | .addPlayer pl => { g with players := g.players.push pl }
  | .materializeObject obj libPos _ => applyMaterializeObject g obj libPos evIdx?
  | .object id oc =>
    match h : g.findObjectIdx? id with
    | some i =>
      have hi : i < g.objects.size := g.findObjectIdx?_lt id i h
      let o := g.objects[i]
      g.setObjectAt i (o.applyChange oc) hi (o.applyChange_id oc).symm (o.applyChange_zone oc).symm
    | none => g
  | .removeStackEntry oid => { g with stack := g.stack.filter (·.objectId != oid) }
  | .pushStack e => { g with stack := g.stack.push e }
  | .popStack => { g with stack := g.stack.pop }
  | .stackEntry oid sc => applyStackEntryChange g oid sc
  | _ => g

private def findLastProposalScopeIdx (tasks : Array TaskFrame) (i : Nat)
    (hi : i ≤ tasks.size) : Option (Fin tasks.size) :=
  match i with
  | 0 => none
  | i' + 1 =>
    if (tasks[i']'(by omega)).isProposalScope then some ⟨i', by omega⟩
    else findLastProposalScopeIdx tasks i' (by omega)

@[noinline] def applyProposalOrScopeChange (g : Game) (c : EngineChange) : Game :=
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
    match findLastProposalScopeIdx g.tasks g.tasks.size (Nat.le_refl _) with
    | none => g
    | some idx =>
      let evSz? := g.tasks[idx].proposalScopeEventsSize?
      let nextTasks := g.tasks.eraseIdx idx.val idx.isLt
      let nextBase := g.taskInsertBase.map fun b => if idx.val < b then b - 1 else b
      let nextStopDepths := g.taskStopDepths.map fun s =>
        min (if idx.val < s then s - 1 else s) nextTasks.size
      let nextCkpts :=
        match evSz? with
        | some evSz =>
          match hci : g.proposalCheckpoints.findIdx? (·.eventsSize == evSz) with
          | some ci =>
            g.proposalCheckpoints.eraseIdx ci (Array.findIdx?_eq_some_iff_getElem.mp hci).1
          | none => g.proposalCheckpoints
        | none => g.proposalCheckpoints
      { g with
        tasks := nextTasks
        taskInsertBase := nextBase
        taskStopDepths := nextStopDepths
        proposalCheckpoints := nextCkpts }
  | _ => g

@[noinline] def applyTaskChange (g : Game) (c : EngineChange) : Game :=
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
  | _ => g

@[noinline] def applyBatchOrContChange (g : Game) (c : EngineChange) : Game :=
  match c with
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

@[noinline] def applyTaskOrBatchChange (g : Game) (c : EngineChange) : Game :=
  match c with
  | .pushTask .. | .popTask | .insertTask .. | .setTasks .. =>
    applyTaskChange g c
  | _ => applyBatchOrContChange g c

@[noinline] def applyTurnPregameChangeA (g : Game) (c : EngineChange) : Game :=
  match c with
  | .priority v => { g with priority := v }
  | .pendingBlockerAssignments v => { g with pendingBlockerAssignments := v }
  | .startingPlayer v => { g with startingPlayer := v, activePlayer := v }
  | .pending v => { g with pending := v }
  | .nextEffectId v => { g with nextEffectId := v }
  | .pregameRandom v => { g with pregameRandom := v }
  | .format v => { g with format := v }
  | .brawl v => { g with brawl := v }
  | _ => g

@[noinline] def applyTurnPregameChangeB (g : Game) (c : EngineChange) : Game :=
  match c with
  | .consecutivePasses v => { g with consecutivePasses := v }
  | .cleanupGivesPriority v => { g with cleanupGivesPriority := v }
  | .dropFirstExtraTurn =>
    let trimmed := (g.extraTurns.toList.dropWhile (fun q =>
      if q.player.idx < g.players.size then !g.stillInGame q.player else true)).toArray
    { g with extraTurns := trimmed.extract 1 trimmed.size }
  | .consumeSkippedCombatPhase =>
    if g.step.phase == .combat && g.additionalCombatPhases > 0 then
      let remPreds :=
        if g.additionalCombatAttackerPreds.isEmpty then #[]
        else g.additionalCombatAttackerPreds.pop
      { g with
        additionalCombatPhases := g.additionalCombatPhases - 1
        additionalCombatAttackerPreds := remPreds
        activeCombatAttackerPred? := none
        extraCombatUntapAttacked := false
        extraCombatUntapAllControlled := false }
    else if hp : (g.step == .precombatMain || g.step == .postcombatMain ||
        (g.step == .endOfCombat && g.pendingExtraMainAfterCombat == 0)) &&
        0 < g.pendingAfterCurrentMainCombats.size then
      let entry := g.pendingAfterCurrentMainCombats[g.pendingAfterCurrentMainCombats.size - 1]'(by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hp; omega)
      { g with
        pendingAfterCurrentMainCombats := g.pendingAfterCurrentMainCombats.pop
        pendingExtraMainAfterCombat := g.pendingExtraMainAfterCombat + (if entry.followedByMain then 1 else 0)
        activeCombatAttackerPred? := none
        extraCombatUntapAttacked := false
        extraCombatUntapAllControlled := false }
    else if g.step == .postcombatMain && !g.regularCombatPending &&
        !g.scheduledPostMainCombats.isEmpty then
      { g with
        scheduledPostMainCombats := g.scheduledPostMainCombats.extract 1 g.scheduledPostMainCombats.size
        pendingExtraMainAfterCombat := g.pendingExtraMainAfterCombat + 1
        activeCombatAttackerPred? := none
        extraCombatUntapAttacked := false
        extraCombatUntapAllControlled := false }
    else
      { g with
        regularCombatPending := false
        activeCombatAttackerPred? := none
        extraCombatUntapAttacked := false
        extraCombatUntapAllControlled := false }
  | .awaitingOpeningBegin v => { g with awaitingOpeningBegin := v }
  | .mulliganToDeclare v => { g with mulliganToDeclare := v }
  | .willMulligan v => { g with willMulligan := v }
  | .pushWillMulligan p => { g with willMulligan := g.willMulligan.push p }
  | .mulliganToBottom v => { g with mulliganToBottom := v }
  | .blockersQueue v => { g with blockersQueue := v }
  | _ => g

@[noinline] def applyTurnPregameChange (g : Game) (c : EngineChange) : Game :=
  match c with
  | .priority .. | .pendingBlockerAssignments .. | .startingPlayer .. | .pending ..
  | .nextEffectId .. | .pregameRandom .. | .format .. | .brawl .. =>
    applyTurnPregameChangeA g c
  | _ => applyTurnPregameChangeB g c

@[noinline] def applyQueueLogChange (g : Game) (c : EngineChange) : Game :=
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
  | .retargetEffect eid spec =>
    { g with activeEffects := g.activeEffects.map fun (id, cur) =>
        if id == eid then (id, spec) else (id, cur) }
  | _ => g

@[noinline] def applyPfeChange (g : Game) (c : EngineChange) : Game :=
  match c with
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

@[noinline] def applyQueueLogPfeChange (g : Game) (c : EngineChange) : Game :=
  match c with
  | .queuePfeCheck .. | .clearPfeCheck .. | .logPlayFromExileExpired .. =>
    applyPfeChange g c
  | _ => applyQueueLogChange g c

@[noinline] def applyRestartGame (g : Game) (startingPlayer : PlayerId)
    (keepExiled : Array (ObjectId × PlayerId)) (evIdx? : Option Nat := none) : Game := Id.run do
  let keepIds := keepExiled.map Prod.fst
  let mut libIdsPerPlayer : Array (Array ObjectId) := Array.replicate g.players.size #[]
  let mut newObjs : Array GameObject := #[]
  for o in g.objects do
    let ownerLiving := g.stillInGame o.owner
    let isRealCard :=
      !o.printed.isToken && !o.isCopy && o.abilityEffect.isNone && o.triggeredAbility.isNone &&
        (o.zone != .command || !o.printed.types.isEmpty)
    if ownerLiving && isRealCard then
      let origPrinted := o.unprototypedCard.getD o.printed
      let baseObj : GameObject := {
        id := o.id
        printed := origPrinted
        owner := o.owner
        controller := none
        zone := .library o.owner
        status := {}
        timestamp := o.timestamp
        isCommander := o.isCommander
        adventurerCard := o.adventurerCard
      }
      if keepIds.contains o.id then
        newObjs := newObjs.push { baseObj with zone := .exile }
      else if o.isCommander then
        newObjs := newObjs.push { baseObj with zone := .command }
      else if o.zone == .outside o.owner then
        newObjs := newObjs.push { baseObj with zone := .outside o.owner }
      else
        newObjs := newObjs.push baseObj
        if h : o.owner.idx < libIdsPerPlayer.size then
          libIdsPerPlayer := libIdsPerPlayer.set o.owner.idx (libIdsPerPlayer[o.owner.idx].push o.id) h
  let newPlayers : Array Player :=
    g.players.map fun pl =>
      if pl.lost then
        { pl with library := #[], hand := #[], graveyard := #[], manaPool := {}, counters := #[] }
      else
        let lib := libIdsPerPlayer[pl.id.idx]?.getD #[]
        { pl with
          life := pl.startingLife
          maxHandSize := some 7
          manaPool := {}
          counters := #[]
          mulligansTaken := 0
          keptOpeningHand := false
          library := lib
          hand := #[]
          graveyard := #[]
          enduringStory := false
          theRingAbilities := 0
          ringBearerId := none
          citysBlessing := false
          hasInitiative := false
          buddyList := #[]
          hasTheBall := false
          isMonarch := false
          speed := none
          skippedTurns := 0
          paradigmResolvedNames := #[]
          companionUsed := false
          skipAllCombatNextTurn := false
          skipAllCombatThisTurn := false
          lastChosenAnchor := none }
  let sp :=
    if g.stillInGame startingPlayer then startingPlayer
    else ((g.players.find? (!·.lost)).map (·.id)).getD startingPlayer
  let gReset : Game := {
    g with
    players := newPlayers
    stack := #[]
    activePlayer := sp
    priority := sp
    step := .untap
    turnNumber := 1
    startingPlayer := sp
    isFirstTurn := true
    pending := .none
    currentBatch := none
    openBatch := {}
    activeEffects := #[]
    pregameRandom := .none
    result := none
    consecutivePasses := 0
    cleanupGivesPriority := false
    proposedSpell := none
    awaitingOpeningBegin := false
    mulliganToDeclare := #[]
    willMulligan := #[]
    mulliganToBottom := #[]
    assignedCombatDamage := #[]
    pendingBlockerAssignments := #[]
    blockersQueue := #[]
    waitingTriggers := #[]
    queuedLinkedExile := #[]
    pendingPfeCheck := #[]
    isNight := false
    continuations := #[]
    tasks := #[]
    replacementOrder := #[]
    castingFromTop := false
    delayedTriggers := #[]
    extraTurns := #[]
    additionalCombatPhases := 0
    additionalCombatAttackerPreds := #[]
    activeCombatAttackerPred? := none
    scheduledPostMainCombats := #[]
    pendingExtraBeginningPhases := 0
    inExtraBeginningPhase := false
    pendingAfterCurrentMainCombats := #[]
    pendingExtraMainAfterCombat := 0
    firstPostcombatMainEnded := false
    regularCombatPending := true
    extraCombatUntapAttacked := false
    extraCombatUntapAllControlled := false
    pendingExtraSteps := #[]
    pendingAfterPhaseStack := #[]
    inUpkeepOnlyBeginningPhase := false
    inCombatExtraBeginningPhase := false
    turnOrderReversed := false
    restartEventIdx := evIdx?.getD g.events.size
    postRestartEnter := keepExiled
    proposalCheckpoints := #[]
  }
  return gReset.withObjects newObjs

/-- Process one `EngineChange` in isolation. -/
def applyEngineChange (g : Game) (c : EngineChange) (evIdx? : Option Nat := none) : Game :=
  match c with
  | .restartGame sp keepExiled => applyRestartGame g sp keepExiled evIdx?
  | .clearPostRestartEnter => { g with postRestartEnter := #[] }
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
  | .brawl .. | .consecutivePasses .. | .cleanupGivesPriority .. | .dropFirstExtraTurn
  | .consumeSkippedCombatPhase
  | .awaitingOpeningBegin .. | .mulliganToDeclare .. | .willMulligan ..
  | .pushWillMulligan .. | .mulliganToBottom .. | .blockersQueue .. =>
    applyTurnPregameChange g c
  | _ => applyQueueLogPfeChange g c

/-! ### Composable Tier-A `HasObject` & `HasPlayer` Lemmas -/

private theorem insertIntoZoneList_hasObject_iff (g : Game) (oid : ObjectId) (dest : Zone)
    (libPos : Option LibraryPosition) (id : ObjectId) :
    (g.insertIntoZoneList oid dest libPos).HasObject id ↔ g.HasObject id := by
  unfold insertIntoZoneList
  cases dest with
  | library p | hand p | graveyard p => exact g.modifyPlayer_hasObject_iff p _ id
  | stack | battlefield | exile | command | ante | outside _ => exact Iff.rfl

theorem applyMaterializeObject_hasObject (g : Game) (obj : GameObject)
    (libPos : Option LibraryPosition) (evIdx? : Option Nat) :
    (applyMaterializeObject g obj libPos evIdx?).HasObject obj.id := by
  unfold applyMaterializeObject
  dsimp only
  rw [insertIntoZoneList_hasObject_iff]
  refine (hasObject_iff_of_sameObjIds rfl (fun _ _ => rfl) rfl rfl rfl obj.id).mpr ?_
  exact g.putObject_hasObject _

theorem applyMaterializeObject_preserves_hasObject (g : Game) (obj : GameObject)
    (libPos : Option LibraryPosition) (evIdx? : Option Nat) (id : ObjectId) (h : g.HasObject id) :
    (applyMaterializeObject g obj libPos evIdx?).HasObject id := by
  unfold applyMaterializeObject
  dsimp only
  rw [insertIntoZoneList_hasObject_iff]
  refine (hasObject_iff_of_sameObjIds rfl (fun _ _ => rfl) rfl rfl rfl id).mpr ?_
  exact g.putObject_hasObject_of_hasObject _ id h

theorem applyEngineChange_logMsg_hasObject_iff (g : Game) (msg : String)
    (evIdx? : Option Nat) (id : ObjectId) :
    (g.applyEngineChange (.logMsg msg) evIdx?).HasObject id ↔ g.HasObject id :=
  hasObject_iff_of_sameObjIds rfl (fun _ _ => rfl) rfl rfl rfl id

theorem applyEngineChange_logMsg_hasPlayer_iff (g : Game) (msg : String)
    (evIdx? : Option Nat) (p : PlayerId) :
    (g.applyEngineChange (.logMsg msg) evIdx?).HasPlayer p ↔ g.HasPlayer p :=
  Iff.rfl

theorem applyEngineChange_pending_hasObject_iff (g : Game) (pend : Pending)
    (evIdx? : Option Nat) (id : ObjectId) :
    (g.applyEngineChange (.pending pend) evIdx?).HasObject id ↔ g.HasObject id :=
  hasObject_iff_of_sameObjIds rfl (fun _ _ => rfl) rfl rfl rfl id

theorem applyEngineChange_pending_hasPlayer_iff (g : Game) (pend : Pending)
    (evIdx? : Option Nat) (p : PlayerId) :
    (g.applyEngineChange (.pending pend) evIdx?).HasPlayer p ↔ g.HasPlayer p :=
  Iff.rfl

theorem applyEngineChange_nextEffectId_hasObject_iff (g : Game) (n : Nat)
    (evIdx? : Option Nat) (id : ObjectId) :
    (g.applyEngineChange (.nextEffectId n) evIdx?).HasObject id ↔ g.HasObject id :=
  hasObject_iff_of_sameObjIds rfl (fun _ _ => rfl) rfl rfl rfl id

theorem applyEngineChange_waitingTriggers_hasObject_iff (g : Game) (wts : Array WaitingTrigger)
    (evIdx? : Option Nat) (id : ObjectId) :
    (g.applyEngineChange (.waitingTriggers wts) evIdx?).HasObject id ↔ g.HasObject id :=
  hasObject_iff_of_sameObjIds rfl (fun _ _ => rfl) rfl rfl rfl id

theorem applyEngineChange_enqueueWaitingTriggers_hasObject_iff (g : Game) (wts : Array WaitingTrigger)
    (evIdx? : Option Nat) (id : ObjectId) :
    (g.applyEngineChange (.enqueueWaitingTriggers wts) evIdx?).HasObject id ↔ g.HasObject id := by
  unfold applyEngineChange applyQueueLogPfeChange applyQueueLogChange
  dsimp only
  split
  · exact Iff.rfl
  · exact hasObject_iff_of_sameObjIds rfl (fun _ _ => rfl) rfl rfl rfl id

theorem applyEngineChange_logPlayFromExileExpired_hasObject_iff (g : Game) (oid : ObjectId)
    (nm : String) (evIdx? : Option Nat) (id : ObjectId) :
    (g.applyEngineChange (.logPlayFromExileExpired oid nm) evIdx?).HasObject id ↔ g.HasObject id :=
  hasObject_iff_of_sameObjIds rfl (fun _ _ => rfl) rfl rfl rfl id

theorem applyEngineChange_clearPfeCheck_hasObject_iff (g : Game) (oids : Array ObjectId)
    (evIdx? : Option Nat) (id : ObjectId) :
    (g.applyEngineChange (.clearPfeCheck oids) evIdx?).HasObject id ↔ g.HasObject id := by
  unfold applyEngineChange applyQueueLogPfeChange applyPfeChange
  dsimp only
  split
  · exact Iff.rfl
  · exact hasObject_iff_of_sameObjIds rfl (fun _ _ => rfl) rfl rfl rfl id

theorem applyEngineChange_object_hasObject_iff (g : Game) (oid : ObjectId)
    (oc : ObjectChange) (evIdx? : Option Nat) (id : ObjectId) :
    (g.applyEngineChange (.object oid oc) evIdx?).HasObject id ↔ g.HasObject id := by
  unfold applyEngineChange applyObjectOrStackChange
  dsimp only
  split
  · exact setObjectAt_hasObject_iff ..
  · exact Iff.rfl

private theorem findLastProposalScopeIdx_some_of_any (tasks : Array TaskFrame)
    (i : Nat) (hi : i ≤ tasks.size)
    (hany : ∃ k : Nat, ∃ hk : k < i, (tasks[k]'(Nat.lt_of_lt_of_le hk hi)).isProposalScope = true) :
    (findLastProposalScopeIdx tasks i hi).isSome = true := by
  induction i with
  | zero =>
    rcases hany with ⟨k, hk, _⟩
    omega
  | succ i' ih =>
    unfold findLastProposalScopeIdx
    cases hlast : (tasks[i']'(by omega)) with
    | proposalScope _ _ _ => rfl
    | work _ | interp _ | sbaFixpoint _ | driver _ =>
      dsimp only [TaskFrame.isProposalScope]
      simp only [Bool.false_eq_true, ↓reduceIte]
      apply ih (by omega)
      rcases hany with ⟨k, hk, hps⟩
      by_cases hkeq : k = i'
      · subst hkeq
        rw [hlast] at hps
        cases hps
      · exact ⟨k, by omega, hps⟩

/-- Clearing a proposal scope strictly decreases `g.tasks.size` whenever any
`.proposalScope` frame is present in `g.tasks`. -/
theorem applyEngineChange_clearProposalScope_tasks_size_lt (g : Game) (evIdx? : Option Nat)
    (hany : g.tasks.any TaskFrame.isProposalScope = true) :
    (g.applyEngineChange .clearProposalScope evIdx?).tasks.size < g.tasks.size := by
  rw [Array.any_eq_true] at hany
  have hsome : (findLastProposalScopeIdx g.tasks g.tasks.size (Nat.le_refl _)).isSome = true :=
    findLastProposalScopeIdx_some_of_any g.tasks g.tasks.size (Nat.le_refl _) hany
  unfold applyEngineChange applyProposalOrScopeChange
  dsimp only
  cases hfind : findLastProposalScopeIdx g.tasks g.tasks.size (Nat.le_refl _) with
  | none =>
    rw [hfind] at hsome
    cases hsome
  | some idx =>
    dsimp only
    rw [Array.size_eraseIdx]
    have hlt := idx.isLt
    omega

end Game
end Mtg.Engine
