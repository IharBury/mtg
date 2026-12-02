import Mtg.Engine.Game.Layers.Layer7

/-!
# Event Application (`applyChange` / `applyRulesEvent`) & Play Permissions

Deterministic state reducers for `TurnEvent`, `DelayedTriggerEvent`, `EngineChange`,
`CastEvent`, `RulesEvent`, and `GameChange` (including CR 613.7 timestamp indexing,
phased-out controller tracking, and incremental CR 302.6 `summoningSick`/`controlChanged`
updates), proposal checkpoint save/restore, and exile/graveyard play-permission queries.
-/

namespace Mtg.Engine
namespace Game

/-- Clear `summoningSick` on every battlefield permanent controlled by `ap` or
any teammate on `ap`'s team as their shared turn or first-seat untap step begins
(CR 302.6 / 805.4a / 810.2). Includes phased-out permanents (CR 702.26d) and
permanents controlled via Layer 2 effects. -/
private def clearSummoningSickFor (g : Game) (ap : PlayerId) : Game :=
  let team := g.teamMembers ap
  { g with
    objects := g.objects.map fun o =>
      if o.zone == .battlefield && o.status.summoningSick &&
          team.any (fun tm => g.controlledBy o tm) then
        { o with status := { o.status with summoningSick := false } }
      else o }

/-- Apply a `TurnEvent` to `g` (CR 500 / 302.6 / 805.4 / 805.8 / 810.2). -/
def applyTurnEvent (g : Game) (e : TurnEvent) : Game :=
  let priorLimit : Nat :=
    match g.events.back? with
    | some last =>
      if last.change == .rules (.turn e) then g.events.size - 1 else g.events.size
    | none => 0
  match e with
  | .turnBegan player extra =>
    let (seats, seatsExtra) := g.currentSharedTurnState (some priorLimit)
    let sameShared :=
      extra == seatsExtra && !seats.isEmpty &&
        g.areTeammates seats[0]! player && !seats.contains player
    let dropLost (xs : Array QueuedExtraTurn) : Array QueuedExtraTurn :=
      (xs.toList.dropWhile (fun q =>
        if q.player.idx < g.players.size then !g.stillInGame q.player else true)).toArray
    let restExtra :=
      if extra then
        let trimmed := dropLost g.extraTurns
        if trimmed[0]?.map (·.player) == some player then trimmed.extract 1 trimmed.size
        else trimmed
      else if sameShared then
        g.extraTurns
      else
        dropLost g.extraTurns
    let g :=
      { g with
        turnNumber := if sameShared then g.turnNumber else g.turnNumber + 1
        activePlayer := player
        isFirstTurn := g.isFirstTurn && sameShared
        extraTurns := restExtra
        additionalCombatPhases := if sameShared then g.additionalCombatPhases else 0
        scheduledPostMainCombats := if sameShared then g.scheduledPostMainCombats else #[]
        pendingAfterCurrentMainCombats := if sameShared then g.pendingAfterCurrentMainCombats else #[]
        pendingExtraMainAfterCombat := if sameShared then g.pendingExtraMainAfterCombat else 0
        firstPostcombatMainEnded := if sameShared then g.firstPostcombatMainEnded else false
        regularCombatPending := if sameShared then g.regularCombatPending else true
        extraCombatUntapAttacked := if sameShared then g.extraCombatUntapAttacked else false }
    if sameShared then g else g.clearSummoningSickFor player
  | .phaseBegan phase =>
    if phase == .combat then
      if g.step.phase == .combat && g.additionalCombatPhases > 0 then
        { g with additionalCombatPhases := g.additionalCombatPhases - 1, extraCombatUntapAttacked := false }
      else if (g.step == .precombatMain || g.step == .postcombatMain) && !g.pendingAfterCurrentMainCombats.isEmpty then
        let u := g.pendingAfterCurrentMainCombats[0]!
        { g with
          pendingAfterCurrentMainCombats := g.pendingAfterCurrentMainCombats.extract 1 g.pendingAfterCurrentMainCombats.size
          pendingExtraMainAfterCombat := g.pendingExtraMainAfterCombat + 1
          extraCombatUntapAttacked := u }
      else if g.step == .postcombatMain && !g.regularCombatPending && !g.scheduledPostMainCombats.isEmpty then
        let u := g.scheduledPostMainCombats[0]!
        { g with
          scheduledPostMainCombats := g.scheduledPostMainCombats.extract 1 g.scheduledPostMainCombats.size
          pendingExtraMainAfterCombat := g.pendingExtraMainAfterCombat + 1
          extraCombatUntapAttacked := u }
      else
        { g with regularCombatPending := false, extraCombatUntapAttacked := false }
    else if phase == .postcombatMain && g.pendingExtraMainAfterCombat > 0 then
      { g with pendingExtraMainAfterCombat := g.pendingExtraMainAfterCombat - 1 }
    else g
  | .stepBegan st _ =>
    { g with step := st, assignedCombatDamage := #[] }
  | .stepEnded st =>
    if st == .combatDamage then { g with assignedCombatDamage := #[] } else g
  | .phaseEnded phase =>
    if phase == .combat then
      { g with assignedCombatDamage := #[], extraCombatUntapAttacked := false }
    else if phase == .postcombatMain && !g.regularCombatPending then
      { g with firstPostcombatMainEnded := true }
    else g
  | .extraStepAdded step where_ =>
    if step == .combatDamage && where_ == .afterCurrent then
      { g with assignedCombatDamage := #[] }
    else g
  | .turnEnded _ => g
  | .dayNightChanged night =>
    { g with isNight := night }
  | .extraTurnAdded player _ rule? =>
    let cause := (g.events.back?.bind GameEvent.cause?).getD (.gameRule .continuousEffect)
    let (seats, seatsExtra) := g.currentSharedTurnState (some priorLimit)
    let team := (g.teamMembers player).map fun seat => ({ player := seat, cause, rule? } : QueuedExtraTurn)
    let inProgress :=
      if !seatsExtra || seats.isEmpty then 0
      else Id.run do
        let curTeam := g.teamMembers seats[0]!
        let lastSeat := seats.back!
        let mut remIdx : Nat :=
          match curTeam.findIdx? (· == lastSeat) with
          | some k => k + 1
          | none => curTeam.size
        let mut cnt : Nat := 0
        for entry in g.extraTurns do
          let q := entry.player
          match (curTeam.extract remIdx curTeam.size).findIdx? (· == q) with
          | some rel =>
            remIdx := remIdx + rel + 1
            cnt := cnt + 1
          | none =>
            return cnt
        return cnt
    { g with
      extraTurns :=
        g.extraTurns.extract 0 inProgress ++ team ++
          g.extraTurns.extract inProgress g.extraTurns.size }
  | .departedTurnSkipped _ => g
  | .extraPhaseAdded phase afterPhase followedByMain untapAttackedAtStart =>
    if phase == .combat then
      match afterPhase with
      | .after .postcombatMain =>
        if !g.firstPostcombatMainEnded then
          { g with scheduledPostMainCombats := g.scheduledPostMainCombats.push untapAttackedAtStart }
        else g
      | .current =>
        if followedByMain then
          { g with pendingAfterCurrentMainCombats := g.pendingAfterCurrentMainCombats.push untapAttackedAtStart }
        else
          { g with additionalCombatPhases := g.additionalCombatPhases + 1 }
      | _ =>
        { g with additionalCombatPhases := g.additionalCombatPhases + 1 }
    else g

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

/-- Process one `EngineChange` in isolation. -/
def applyEngineChange (g : Game) (c : EngineChange) (evIdx? : Option Nat := none) : Game :=
  match c with
  | .player p pc =>
    if h : p.idx < g.players.size then
      let pl := g.players[p.idx]
      { g with players := g.players.set! p.idx (pl.applyChange pc) }
    else g
  | .addPlayer pl => { g with players := g.players.push pl }
  | .materializeObject obj libPos _ =>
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
  | .object id oc =>
    match g.findObjectIdx? id with
    | some i =>
      let o := g.objects[i]!
      g.setObjectAt i (o.applyChange oc)
    | none => g
  | .removeStackEntry oid => { g with stack := g.stack.filter (·.objectId != oid) }
  | .pushStack e => { g with stack := g.stack.push e }
  | .popStack => { g with stack := g.stack.pop }
  | .stackEntry oid sc =>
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
  | .beginProposalAction _ | .endProposalAction => g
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
  | .priority v => { g with priority := v }
  | .pendingBlockerAssignments v => { g with pendingBlockerAssignments := v }
  | .startingPlayer v => { g with startingPlayer := v, activePlayer := v }
  | .pending v => { g with pending := v }
  | .nextEffectId v => { g with nextEffectId := v }
  | .pregameRandom v => { g with pregameRandom := v }
  | .log v => { g with log := v }
  | .logMsg msg => { g with log := g.log.push msg }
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

/-- Apply a `CastEvent` to `g` (CR 601.2 / 602.2 / 605.3b). -/
def applyCastEvent (g : Game) (e : CastEvent) (evIdx? : Option Nat := none) : Game :=
  match e with
  | .proposed .. => g
  | .announced obj modes x costs =>
    let g :=
      match g.findObjectIdx? obj with
      | some i =>
        let o := g.objects[i]!
        let chosenX := x.orElse (fun _ => o.chosenX)
        let status :=
          match costs.findSome? (fun | .impending n => some n | _ => none) with
          | some n => { o.status with counters := o.status.counters.set .time n }
          | none => o.status
        let status :=
          if costs.contains .morph then { status with faceDown := true }
          else status
        g.setObjectAt i { o with status := status, chosenX := chosenX }
      | none => g
    if modes.isEmpty then g
    else
      match g.stack.findIdx? (·.objectId == obj) with
      | some i =>
        let se := g.stack[i]!
        { g with stack := g.stack.set! i { se with
            chosenMode := some modes[0]!
            extraModes := modes.extract 1 modes.size } }
      | none => g
  | .targeted obj targets division skipped =>
    match g.stack.findIdx? (·.objectId == obj) with
    | some i =>
      let se := g.stack[i]!
      { g with stack := g.stack.set! i { se with
          targets := targets
          dividedDamage := division
          skippedOptionalSlots :=
            if skipped.isEmpty then se.skippedOptionalSlots else skipped
          targetsAnnounced := true } }
    | none => g
  | .spellCast .. => g
  | .abilityActivated ability source player kind =>
    match kind with
    | .nonMana _ _ _ _ abilityIdx _ =>
      if (g.findObject? ability).isSome then g
      else
        let ts : Nat := g.timestamp + 1
        let ab? : Option ActivatedAbility :=
          match abilityIdx with
          | some idx =>
            match source.id.bind g.findObject? with
            | some liveSrc => (g.activatedAbilitiesOf liveSrc)[idx]?
            | none =>
              (source.copiable.orElse (fun _ => source.printed)).bind (fun c => c.allActivatedAbilities[idx]?)
          | none => none
        let abilityEffect : Option Effect :=
          match ab? with
          | some ab => if ab.isModal then none else some ab.effect
          | none => none
        let fresh : GameObject :=
          { id := ability
            printed := { name := s!"{source.name}'s ability", types := #[] }
            owner := source.owner
            controller := some player
            zone := .stack
            timestamp := ts
            abilityEffect := abilityEffect
            sourceId := source.id
            entryEventIdx := if source.id != some ability then evIdx? else none }
        let se : StackEntry :=
          { objectId := ability
            controller := player
            targets := #[] }
        let g := g.putObject fresh
        { g with
          stack := g.stack.push se
          nextObjectId := max g.nextObjectId (ability.raw + 1)
          timestamp := max g.timestamp ts
          consecutivePasses := 0 }
    | .mana .. => g

private def latestExileToStackAfter? (g : Game) (id : ObjectId) :
    Option (Option ObjectId × Option PlayerId) := Id.run do
  let mut i := g.events.size
  while i > 0 do
    i := i - 1
    match g.events[i]!.change with
    | .rules (.zone (.moved before after fromZ toZ ..)) =>
      if fromZ == .exile && toZ == .stack && (before.id == some id || after.id == some id) then
        return some (after.id, after.controller)
      if (fromZ == .exile && toZ != .stack && (before.id == some id || after.id == some id)) ||
          (toZ != .stack && after.id == some id) then
        return none
    | .rules (.zone (.created obj _)) =>
      if obj.id == some id && obj.zone != .stack then
        return none
    | .engine (.materializeObject obj _ _) =>
      if obj.id == id && obj.zone != .stack then
        return none
    | _ => pure ()
  return none

/-- Null Summoner: `p` may cast a card it exiled via a `.play (.mayPlayFrom .you .exile .. (linkedExile := true))` static. -/
def mayCastExiledBySource (g : Game) (p : PlayerId) (o : GameObject) : Bool :=
  o.zone == .exile &&
    match o.exiledBy.bind g.findObject? with
    | some src =>
      src.isOnBattlefield && g.controlledBy src p &&
        (g.staticAbilities src).any fun ab =>
          ab.anyRule fun cond? r =>
            cond?.all (fun c => g.evalStaticCondFull src p c) &&
              match r with
              | .play (.mayPlayFrom who .exile pred _ true _ _ _ _ _ _ _) =>
                g.matchStaticPlayerFilterFull src p who p &&
                  g.evalStaticPredFull src p o pred
              | _ => false
    | none => false

/-- Check subtype and general `Condition` gates on an exile play permission
(using saved departure permissions once the card leaves exile for the stack). -/
private def playPermConditionHolds (g : Game) (o : GameObject) (perm : PlayPermission)
    (liveInExile : Bool) (savedDeparturePerms? : Option (Array PlayPermission)) : Bool :=
  let evalCond (cond : Condition) (srcId? : Option ObjectId) : Bool :=
    let srcObj? : Option GameObject :=
      srcId?.bind fun sid =>
        (g.findLiveSourceObject? sid).orElse fun _ =>
          (g.lastKnownBefore? sid).map (fun eo =>
            lkiEventObjectAsGameObject eo
              (prepared := if eo.copiable.isSome then none else g.wasPreparedAtDeparture? sid))
    g.evalTriggerCond perm.player (srcObj?.orElse (fun _ => some o)) none cond
  let subOk :=
    match perm.requireSubtype with
    | none => true
    | some t =>
      if liveInExile then g.controlsAnySubtype perm.player #[t]
      else
        match savedDeparturePerms? with
        | some sp => sp.any (fun q => q.player == perm.player && q.requireSubtype == some t)
        | none => g.controlsAnySubtype perm.player #[t]
  let condOk :=
    match perm.requireCondition? with
    | none => true
    | some (cond, srcId?) =>
      if liveInExile then evalCond cond srcId?
      else
        match savedDeparturePerms? with
        | some sp =>
          sp.any (fun q => q.player == perm.player && q.requireCondition? == some (cond, srcId?))
        | none => evalCond cond srcId?
  subOk && condOk

/-- Active or pre-departure `.playFromExile` permissions granting `p` permission
to play `o` from exile (CR 601.1a / 611.2a). -/
def playPermissionsFor (g : Game) (p : PlayerId) (o : GameObject) : Array PlayPermission :=
  if !g.stillInGame p then #[]
  else
    let entries := g.playPermissionEntriesOf o.id
    if entries.isEmpty then #[]
    else
      let liveObj? := g.findObject? o.id
      let liveInExile := liveObj?.any (·.zone == .exile)
      let latestAfter? := if liveInExile then none else g.latestExileToStackAfter? o.id
      let stackCtrl? : Option PlayerId :=
        match liveObj? with
        | some live => if live.zone == .stack then live.controller.orElse (fun _ => o.controller) else none
        | none => latestAfter?.bind Prod.snd
      let savedDeparturePerms? : Option (Array PlayPermission) :=
        if liveInExile then none
        else
          (liveObj?.bind (·.exilePlayPermissions)).orElse fun _ =>
            o.exilePlayPermissions.orElse fun _ =>
              (latestAfter?.bind Prod.fst).bind g.findObject? |>.bind (·.exilePlayPermissions)
      let matching :=
        entries.filterMap fun (_, grantee, perm, _) =>
          let ok : Bool :=
            match perm.prepareSource with
            | some src =>
              if liveInExile then
                (g.findObject? src).any (fun prm =>
                  prm.isOnBattlefield && prm.status.prepared && g.controlledBy prm p)
              else
                match stackCtrl? with
                | some c => c == p
                | none =>
                  match savedDeparturePerms? with
                  | some sp => sp.any (fun q => q.player == p && q.prepareSource == some src)
                  | none =>
                    (g.findObject? src).any (fun prm =>
                      prm.isOnBattlefield && prm.status.prepared && g.controlledBy prm p)
            | none => grantee == p
          if ok then some { perm with player := p } else none
      matching.filter fun perm =>
        g.playPermConditionHolds o perm liveInExile savedDeparturePerms?

/-- Un-substituted printed mana cost of `card` when cast as `face` (`none` when
cast face-down via Morph, whose mana value is `0` per CR 702.37c / 708.2a). -/
def actualPrintedManaCost? (g : Game) (card : GameObject) (face : CardDef) : Option ManaCost :=
  if (card.zone != .exile && card.status.faceDown) || face.name == "" then none
  else
    let bc :=
      if card.zone == .exile && card.status.faceDown then g.unmaskedCopiableValues card
      else g.baseCard card
    match bc.adventure.filter (·.name == face.name) with
    | some adv => some adv.manaCost
    | none =>
      match bc.prepareFace.filter (·.name == face.name) with
      | some pf => some pf.manaCost
      | none =>
        match bc.otherFace with
        | some of =>
          if of.name == face.name then some of.manaCost
          else
            match of.adventure.filter (·.name == face.name) with
            | some adv => some adv.manaCost
            | none =>
              match of.prepareFace.filter (·.name == face.name) with
              | some pf => some pf.manaCost
              | none => some bc.manaCost
        | none => some bc.manaCost

/-- Layer-3 text-changed, CR 604.3 / 613.3 CDA-evaluated, and Layer-5 color-evaluated
`(types, supertypes, colors)` of `card` when cast as `face` (CR 601.2a,f / 613.1c–e / 708.2a). -/
def faceCdaCharacteristics (g : Game) (card : GameObject) (face : CardDef) :
    Array CardType × Array Supertype × ColorSet :=
  let base := g.faceCdaBase card face
  (base.types, base.supertypes, g.colors base.spellObj)

/-- Active or pre-departure `.playFromExile` permissions across all living players
(and live prepared `prepareSource` controllers while `o` is in exile). -/
def activePlayPermissions (g : Game) (o : GameObject) : Array PlayPermission :=
  let entries := g.playPermissionEntriesOf o.id
  if entries.isEmpty then #[]
  else
    let liveObj? := g.findObject? o.id
    let liveInExile := liveObj?.any (·.zone == .exile)
    let latestAfter? := if liveInExile then none else g.latestExileToStackAfter? o.id
    let stackCtrl? : Option PlayerId :=
      match liveObj? with
      | some live => if live.zone == .stack then live.controller <|> o.controller else none
      | none => latestAfter?.bind Prod.snd
    let savedDeparturePerms? : Option (Array PlayPermission) :=
      if liveInExile then none
      else
        (liveObj?.bind (·.exilePlayPermissions)).orElse fun _ =>
          o.exilePlayPermissions.orElse fun _ =>
            (latestAfter?.bind Prod.fst).bind g.findObject? |>.bind (·.exilePlayPermissions)
    let matching :=
      entries.filterMap fun (_, grantee, perm, _) =>
        let ctrl? : Option PlayerId :=
          match perm.prepareSource with
          | some src =>
            if liveInExile then
              match g.findObject? src with
              | some prm =>
                if prm.isOnBattlefield && prm.status.prepared then g.controllerOf prm else none
              | none => none
            else
              stackCtrl? <|>
                match savedDeparturePerms? with
                | some sp => (sp.find? (fun q => q.prepareSource == some src)).map (·.player)
                | none =>
                  match g.findObject? src with
                  | some prm =>
                    if prm.isOnBattlefield && prm.status.prepared then g.controllerOf prm else none
                  | none => none
          | none => some grantee
        match ctrl? with
        | some c => if g.stillInGame c then some { perm with player := c } else none
        | none => none
    matching.filter fun perm =>
      g.playPermConditionHolds o perm liveInExile savedDeparturePerms?

/-- Process one `RulesEvent` in isolation, optionally stamping CR 613.7 event-index
timestamps from `evIdx?`. -/
def applyRulesEvent (g : Game) (r : RulesEvent) (evIdx? : Option Nat := none) : Game :=
  match r with
  | .zone e => g.applyZoneEvent e evIdx?
  | .permanent e => g.applyPermanentEvent e evIdx?
  | .damage e => g.applyDamageEvent e
  | .life e => g.applyLifeEvent e
  | .player e => g.applyPlayerEvent e
  | .turn e => g.applyTurnEvent e
  | .cast e => g.applyCastEvent e evIdx?
  | .triggerQueue e => g.applyTriggerQueueEvent e evIdx?
  | .stackObject e => g.applyStackObjectEvent e evIdx?
  | .combat e => g.applyCombatEvent e
  | .continuousEffect e => g.applyContinuousEffectEvent e
  | .delayedTrigger e => g.applyDelayedTriggerEvent e

/-- Process one `GameChange` in isolation, maintaining authoritative
`exilePlayPermissions`, `phasedOutController`/`phasedOutEventIdx`, $O(1)$
CR 613.7 timestamp indices, and incremental CR 302.6 `summoningSick`/`controlChanged`
status deterministically across live execution and `replayEvent`. -/
def applyChange (g : Game) (c : GameChange) (evIdx? : Option Nat := none) : Game :=
  let capturedExilePerms? : Option (ObjectId × Array PlayPermission) :=
    match c with
    | .rules (.zone (.moved before after .exile _ ..)) =>
      let newId : ObjectId := after.id.getD ⟨g.nextObjectId⟩
      match before.id.bind (fun bid => (g.findObject? bid).filter (·.zone == .exile)) with
      | some oldEx =>
        if g.activeEffects.any (fun (_, s) =>
            match s with
            | .permission _ (.playFromExile oid _) _ => oid == oldEx.id
            | _ => false) then
          some (newId, g.activePlayPermissions oldEx)
        else none
      | none => none
    | _ => none
  let hasLayer2Ctrl (st : Game) : Bool :=
    st.activeEffects.any fun (_, s) =>
      match s with
      | .layered _ (.control _) _ => true
      | _ => false
  let mayAffectLayer2 : Bool :=
    match c with
    | .rules (.continuousEffect (.created _ sp)) =>
      match sp with
      | .layered _ (.control _) _ | .layered _ (.copy _) _ => true
      | _ => false
    | .rules (.continuousEffect (.expired _ _)) =>
      g.activeEffects.any fun (_, s) =>
        match s with
        | .layered _ (.control _) _ | .layered _ (.copy _) _ => true
        | _ => false
    | .rules (.player (.leftGame _)) | .rules (.player (.lost _ _)) => true
    | .engine (.materializeObject obj _ _) =>
      obj.zone == .battlefield ||
        (g.findObject? obj.id).any (·.zone == .battlefield) ||
        hasLayer2Ctrl g
    | .rules (.zone _) => hasLayer2Ctrl g
    | .rules (.permanent (.tapped _ _))
    | .rules (.permanent (.untapped _))
    | .rules (.permanent (.phasedOut _ _))
    | .rules (.permanent (.phasedIn _ _))
    | .rules (.permanent (.transformed _ _))
    | .rules (.permanent (.turnedFaceUp _))
    | .rules (.permanent (.turnedFaceDown _))
    | .rules (.permanent (.attached ..))
    | .rules (.permanent (.unattached ..))
    | .rules (.permanent (.counters (.object _) _ _ _)) =>
      hasLayer2Ctrl g
    | _ => false
  let preBf : Array (ObjectId × Option PlayerId) :=
    if !mayAffectLayer2 then #[]
    else
      (g.zoneObjects .battlefield).map fun o => (o.id, g.controllerOf o)
  let g1 :=
    match c with
    | .rules r => g.applyRulesEvent r evIdx?
    | .engine e => g.applyEngineChange e evIdx?
  let g1 :=
    match capturedExilePerms? with
    | some (newId, perms) =>
      match g1.findObjectIdx? newId with
      | some i =>
        let o := g1.objects[i]!
        g1.setObjectAt i { o with exilePlayPermissions := some perms }
      | none => g1
    | none => g1
  let setPhasedFields (st : Game) (oid : ObjectId) (pIdx? : Option Nat)
      (pCtrl? : Option PlayerId) : Game :=
    match st.findObjectIdx? oid with
    | some i =>
      let o := st.objects[i]!
      st.setObjectAt i
        { o with status := { o.status with phasedOutEventIdx := pIdx?, phasedOutController := pCtrl? } }
    | none => st
  let g2 :=
    match c with
    | .rules (.permanent (.phasedOut object _)) =>
      match object.id with
      | some oid =>
        let preObj? := g.findObject? oid
        let postObj? := g1.findObject? oid
        let pCtrl? :=
          object.controller
            |>.orElse (fun _ => preObj?.bind g.controllerOf)
            |>.orElse (fun _ => postObj?.bind (·.defaultController))
            |>.orElse (fun _ => postObj?.bind (·.controller))
            |>.orElse (fun _ => postObj?.map (·.owner))
        setPhasedFields g1 oid evIdx? pCtrl?
      | none => g1
    | .rules (.zone (.moved before after _ .battlefield ..)) =>
      if !after.phasedOut then g1
      else
        let newId : ObjectId := after.id.getD ⟨g.nextObjectId⟩
        let prevSame? :=
          before.id.bind fun bid =>
            if after.id == some bid then g.findObject? bid else none
        match prevSame? with
        | some prev =>
          if prev.zone == .battlefield && prev.status.phasedOut then
            setPhasedFields g1 newId prev.status.phasedOutEventIdx prev.status.phasedOutController
          else
            let gIdx := setPhasedFields g1 newId evIdx? none
            let pCtrl? :=
              match gIdx.findObject? newId with
              | some fresh =>
                (gIdx.controllerOf fresh)
                  |>.orElse (fun _ => after.controller)
                  |>.orElse (fun _ => fresh.defaultController)
                  |>.orElse (fun _ => fresh.controller)
                  |>.orElse (fun _ => some fresh.owner)
              | none => after.controller
            setPhasedFields gIdx newId evIdx? pCtrl?
        | none =>
          let gIdx := setPhasedFields g1 newId evIdx? none
          let pCtrl? :=
            match gIdx.findObject? newId with
            | some fresh =>
              (gIdx.controllerOf fresh)
                |>.orElse (fun _ => after.controller)
                |>.orElse (fun _ => fresh.defaultController)
                |>.orElse (fun _ => fresh.controller)
                |>.orElse (fun _ => some fresh.owner)
            | none => after.controller
          setPhasedFields gIdx newId evIdx? pCtrl?
    | .rules (.zone (.created object controller)) =>
      if object.zone != .battlefield || !object.phasedOut then g1
      else
        let newId : ObjectId := object.id.getD ⟨g.nextObjectId⟩
        let gIdx := setPhasedFields g1 newId evIdx? none
        let pCtrl? :=
          match gIdx.findObject? newId with
          | some fresh =>
            (gIdx.controllerOf fresh)
              |>.orElse (fun _ => object.controller)
              |>.orElse (fun _ => some controller)
          | none => object.controller.orElse (fun _ => some controller)
        setPhasedFields gIdx newId evIdx? pCtrl?
    | .engine (.materializeObject obj _ isInitial) =>
      if obj.zone == .battlefield && obj.status.phasedOut then
        let prev? := g.findObject? obj.id
        if !isInitial && prev?.any (fun p => p.zone == .battlefield && p.status.phasedOut) then
          let pIdx? := obj.status.phasedOutEventIdx.orElse (fun _ => prev?.bind (·.status.phasedOutEventIdx))
          let pCtrl? := obj.status.phasedOutController.orElse (fun _ => prev?.bind (·.status.phasedOutController))
          setPhasedFields g1 obj.id pIdx? pCtrl?
        else
          let pIdx? := obj.status.phasedOutEventIdx.orElse (fun _ => evIdx?)
          let gIdx := setPhasedFields g1 obj.id pIdx? obj.status.phasedOutController
          let pCtrl? :=
            obj.status.phasedOutController.orElse fun _ =>
              match gIdx.findObject? obj.id with
              | some fresh =>
                (gIdx.controllerOf fresh)
                  |>.orElse (fun _ => fresh.defaultController)
                  |>.orElse (fun _ => fresh.controller)
                  |>.orElse (fun _ => some fresh.owner)
              | none => obj.controller.orElse (fun _ => some obj.owner)
          setPhasedFields gIdx obj.id pIdx? pCtrl?
      else
        if obj.status.phasedOutController.isSome || obj.status.phasedOutEventIdx.isSome then
          setPhasedFields g1 obj.id none none
        else g1
    | _ => g1
  if !mayAffectLayer2 then g2
  else
    let nonInitMatId? : Option ObjectId :=
      match c with
      | .engine (.materializeObject obj _ false) => some obj.id
      | _ => none
    Id.run do
      let mut gOut := g2
      for o' in g2.zoneObjects .battlefield do
        let (postCtrl, applied) := g2.effectiveControllerWithApplied o'
        let (sick', cc') :=
          match preBf.find? (·.1 == o'.id) with
          | some (_, preCtrl) =>
            let ctrlChangedNow := preCtrl != postCtrl
            (o'.status.summoningSick || ctrlChangedNow,
             o'.status.controlChanged || ctrlChangedNow || !applied.isEmpty)
          | none =>
            let matArrival := nonInitMatId? == some o'.id
            (o'.status.summoningSick || matArrival,
             o'.status.controlChanged || !applied.isEmpty)
        if sick' != o'.status.summoningSick || cc' != o'.status.controlChanged then
          if let some idx := gOut.findObjectIdx? o'.id then
            gOut := gOut.setObjectAt idx
              { o' with status := { o'.status with summoningSick := sick', controlChanged := cc' } }
      return gOut

end Game
end Mtg.Engine
