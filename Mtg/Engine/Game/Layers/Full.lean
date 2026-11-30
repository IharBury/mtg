import Mtg.Engine.Game.Layers.EvalExpr

/-!
# CR 613 Layers 5–7d, State Change Application, Combat Queries, and `Game.snapshot`

Color-changing effects (Layer 5, CR 613.1e), authoritative single-path Layer 6
ability adding/removing (CR 613.1f / 613.7–8), cycle-guarded Layer 7a–7d power/
toughness evaluation (CR 613.4), `applyChange` / `applyRulesEvent`, shared
CR 616.1 replacement loop combinators, combat/protection queries, and
single-pass `Game.snapshot`.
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
    let dropLost (xs : Array (PlayerId × EventCause)) : Array (PlayerId × EventCause) :=
      (xs.toList.dropWhile (fun q =>
        if q.1.idx < g.players.size then !g.stillInGame q.1 else true)).toArray
    let restExtra :=
      if extra then
        let trimmed := dropLost g.extraTurns
        if trimmed[0]?.map Prod.fst == some player then trimmed.extract 1 trimmed.size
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
  | .extraTurnAdded player _ =>
    let cause := (g.events.back?.bind GameEvent.cause?).getD (.gameRule .continuousEffect)
    let (seats, seatsExtra) := g.currentSharedTurnState (some priorLimit)
    let team := (g.teamMembers player).map (·, cause)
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
        for (q, _) in g.extraTurns do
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
  | .pendingMayCastFromExile v => { f with pendingMayCastFromExile := v }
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

-- Game-wide rule queries (CR 611.2c / 613.11)

def creaturesWithoutFlyingCantBlock (g : Game) : Bool :=
  g.activeEffects.any fun (_, s) =>
    match s with
    | .gameRule .creaturesWithoutFlyingCantBlock d => g.durationActive d
    | _ => false

def powerUpsForbidden (g : Game) : Bool :=
  g.activeEffects.any fun (_, s) =>
    match s with
    | .gameRule .powerUpsForbidden d => g.durationActive d
    | _ => false

def assignCombatDamageEqualToughness (g : Game) : Option PlayerId :=
  g.activeEffects.foldl (fun acc (_, s) =>
    match s with
    | .playerRule p .assignCombatDamageEqualToughness d =>
      if g.durationActive d then some p else acc
    | _ => acc) none

def playerControl (g : Game) : Option (PlayerId × PlayerId) :=
  g.activeEffects.foldl (fun acc (eid, s) =>
    match s with
    | .playerRule you (.controlsPlayer them onNextTurn) d =>
      let inWindow := !onNextTurn || (g.hasTurnBegunSince eid them && !g.hasTurnAfterBegunSince eid them)
      if g.durationActive d && inWindow then some (you, them) else acc
    | _ => acc) none

def controlOnNextTakenTurn (g : Game) : Array (PlayerId × PlayerId) :=
  g.activeEffects.filterMap fun (eid, s) =>
    match s with
    | .playerRule you (.controlsPlayer them true) d =>
      if g.durationActive d && !g.hasTurnAfterBegunSince eid them then some (you, them) else none
    | _ => none

def pendingFreeRGCreature (g : Game) : Option PlayerId :=
  g.activeEffects.foldl (fun acc (_, s) =>
    match s with
    | .playerRule p .pendingFreeRGCreature d =>
      if g.durationActive d then some p else acc
    | _ => acc) none

-- Player-rule queries (CR 611.2c / 613.11)

def additionalLandsThisTurn (g : Game) (p : PlayerId) : Nat :=
  g.activeEffects.foldl (fun acc (_, s) =>
    match s with
    | .playerRule q (.additionalLands n) d =>
      if q == p && g.durationActive d then acc + n else acc
    | _ => acc) 0

def protectionFromEverything (g : Game) (p : PlayerId) : Bool :=
  g.activeEffects.any fun (_, s) =>
    match s with
    | .playerRule q .protectionFromEverything d
    | .playerRule q (.protectionFrom .everything _ _) d => q == p && g.durationActive d
    | _ => false

def cantCastSpellsThisTurn (g : Game) (p : PlayerId) : Bool :=
  g.activeEffects.any fun (_, s) =>
    match s with
    | .playerRule q .cantCastSpells d => q == p && g.durationActive d
    | _ => false

def lifeLocked (g : Game) (p : PlayerId) : Bool :=
  g.activeEffects.any fun (_, s) =>
    match s with
    | .playerRule q .lifeLocked d =>
      (q == p || g.areTeammates q p) && g.durationActive d
    | _ => false

def lifeCantChange (g : Game) (p : PlayerId) : Bool :=
  g.activeEffects.any fun (_, s) =>
    match s with
    | .playerRule q .lifeCantChange d =>
      (q == p || g.areTeammates q p) && g.durationActive d
    | _ => false

def typeSpellCostLessThisTurn (g : Game) (p : PlayerId) : Array (CardType × Nat) :=
  g.activeEffects.filterMap fun (_, s) =>
    match s with
    | .playerRule q (.typeSpellCostLess t n) d =>
      if q == p && g.durationActive d then some (t, n) else none
    | _ => none

def supertypeSpellCostLessThisTurn (g : Game) (p : PlayerId) : Array (Supertype × Nat) :=
  g.activeEffects.filterMap fun (_, s) =>
    match s with
    | .playerRule q (.supertypeSpellCostLess st n) d =>
      if q == p && g.durationActive d then some (st, n) else none
    | _ => none

def jaceLoyaltyAtInstantSpeed (g : Game) (p : PlayerId) : Bool :=
  g.activeEffects.any fun (_, s) =>
    match s with
    | .playerRule q .jaceLoyaltyAtInstantSpeed d => q == p && g.durationActive d
    | _ => false

def legendRuleOffThisTurn (g : Game) (p : PlayerId) : Bool :=
  g.activeEffects.any fun (_, s) =>
    match s with
    | .playerRule q .legendRuleOff d => q == p && g.durationActive d
    | _ => false

def mountainExtraRedThisTurn (g : Game) (p : PlayerId) : Nat :=
  g.activeEffects.foldl (fun acc (_, s) =>
    match s with
    | .playerRule q (.mountainExtraRed n) d =>
      if q == p && g.durationActive d then acc + n else acc
    | _ => acc) 0

/-- Active `.mountainExtraRed` delayed triggered mana entries for `p` paired
with the resolving source `ObjectId` that created each effect (CR 106.12b / 603.7). -/
def mountainExtraRedEntriesThisTurn (g : Game) (p : PlayerId) : Array (Nat × Option ObjectId) :=
  g.activeEffects.foldl (fun acc (eid, s) =>
    match s with
    | .playerRule q (.mountainExtraRed n) d =>
      if q == p && g.durationActive d && n > 0 then
        let src? := (g.effectCreatedInfo? eid).bind (fun (_, c) => c.oneShotSourceId?)
        acc.push (n, src?)
      else acc
    | _ => acc) #[]

def nextSpellCantBeCountered (g : Game) (p : PlayerId) : Bool :=
  g.activeEffects.any fun (_, s) =>
    match s with
    | .playerRule q .nextSpellCantBeCountered d => q == p && g.durationActive d
    | _ => false


-- Layer 5: Full color-changing effect evaluation (CR 613.1e / 613.3 / 613.7 / 613.8)

private structure Layer5Entry where
  idx : Nat
  ts : Nat × Nat
  applies : ColorSet → Bool
  mod : ColorSetMod
deriving Inhabited

private def staticHasColorMod (ab : StaticAbility) : Bool :=
  match ab with
  | .continuous _ _ mod =>
    mod.flatten.any fun
      | .modifyColors _ => true
      | _ => false
  | _ => false

private def evalLayer5Aux (g : Game) : Nat → GameObject → ColorSet
  | peerFuel, o =>
    if o.isLkiSnapshot then o.printed.colors
    else
      let initCols := g.baseColorsL5 o
      let ls := g.layerSummary
      let hasCopy := ls.hasCopy
      let hasActiveCol := ls.hasColor
      let bf := g.battlefield
      let cmds := g.zoneObjects .command
      let hasStaticCol :=
        bf.any (fun src =>
          !src.status.faceDown &&
            let bc := if hasCopy then g.baseCard src else src.printed
            !bc.staticAbilities.isEmpty && bc.staticAbilities.any fun ab =>
              let hostOnly := match ab with
                | .continuous _ sc _ => StaticAbility.isAttachedHostScope sc
                | _ => false
              (!hostOnly || src.attachedTo == some o.id) && staticHasColorMod ab) ||
        cmds.any (fun src =>
          !src.printed.staticAbilities.isEmpty &&
            (if hasCopy then g.baseCard src else src.printed).types.isEmpty &&
            src.printed.staticAbilities.any staticHasColorMod)
      if !hasActiveCol && !hasStaticCol then initCols
      else
        let bc := g.baseCard o
        let peerColorOf (x : GameObject) : ColorSet :=
          if x.isLkiSnapshot then x.printed.colors
          else match peerFuel with
            | fuel' + 1 => evalLayer5Aux g fuel' x
            | 0 => g.baseColorsL5 x
        let scopeMatchesObjScope (sc : ObjectScope) : Bool :=
          match sc with
          | .objects ids => ids.contains o.id
          | .creaturesControlledBy p => o.isOnBattlefield && g.controlledBy o p && g.isCreature o
          | .creaturesWithout kw =>
            o.isOnBattlefield && g.isCreature o && kw.any (fun k => o.status.faceDown || !bc.keywords.contains k)
          | .permanentsOfSubtype p s => o.isOnBattlefield && g.controlledBy o p && g.hasSubtype o s
        let isStrippedL4 (x : GameObject) : Bool :=
          x.isOnBattlefield && (g.evalLayer4Full x).strippedRulesTextByBasicLandSet
        let applyStep (cur : ColorSet) (e : Layer5Entry) : ColorSet :=
          e.mod.apply cur
        Id.run do
          let mut raw : Array Layer5Entry := #[]
          let pushStaticEntries (accIn : Array Layer5Entry) (src : GameObject)
              (srcCtrl : PlayerId) (srcTs : Nat × Nat) (sas : Array StaticAbility) :
              Array Layer5Entry := Id.run do
            let mut acc := accIn
            for ab in sas do
              match ab with
              | .continuous cond? sc mod =>
                if sc.zones.zones.contains o.zone.kind then
                  for m in mod.flatten do
                    match m with
                    | .modifyColors cm =>
                      acc := acc.push {
                        idx := acc.size
                        ts := srcTs
                        applies := fun cur =>
                          let colorFn : GameObject → ColorSet := fun x =>
                            if x.id == o.id then cur else peerColorOf x
                          g.matchesStaticScopeCore src srcCtrl o sc colorFn &&
                            cond?.all (fun c => g.evalStaticCondCore src srcCtrl c colorFn)
                        mod := cm
                      }
                    | _ => pure ()
              | _ => pure ()
            return acc
          if hasStaticCol then
            if o.isOnBattlefield && !o.status.faceDown && !isStrippedL4 o then
              let (oBc, oTs) := g.baseCardWithTs o
              if oBc.staticAbilities.any staticHasColorMod then
                let oTcs := g.evalLayer3 o
                let sas :=
                  if oTcs.isEmpty then oBc.staticAbilities
                  else oBc.staticAbilities.map (TextChange.applyStaticAbility oTcs)
                let oCtrl := (g.controllerOf o).getD o.owner
                raw := pushStaticEntries raw o oCtrl oTs sas
            for src in bf do
              if src.id != o.id && !src.status.faceDown then
                let srcBc := if hasCopy then g.baseCard src else src.printed
                if !srcBc.staticAbilities.isEmpty && srcBc.staticAbilities.any staticHasColorMod && !isStrippedL4 src then
                  let srcTcs := g.evalLayer3 src
                  let sas :=
                    if srcTcs.isEmpty then srcBc.staticAbilities
                    else srcBc.staticAbilities.map (TextChange.applyStaticAbility srcTcs)
                  let srcCtrl := (g.controllerOf src).getD src.owner
                  let (_, baseTs) := g.baseCardWithTs src
                  let srcTs :=
                    if o.isOnBattlefield && src.attachedTo == some o.id then
                      maxTs (g.attachmentTimestamp src o.id) baseTs
                    else baseTs
                  raw := pushStaticEntries raw src srcCtrl srcTs sas
            for src in cmds do
              if !src.printed.staticAbilities.isEmpty &&
                  (if hasCopy then g.baseCard src else src.printed).types.isEmpty &&
                  src.printed.staticAbilities.any staticHasColorMod then
                let srcCtrl := (g.controllerOf src).getD src.owner
                raw := pushStaticEntries raw src srcCtrl (g.objectEntryTimestamp src)
                  src.printed.staticAbilities
          if hasActiveCol then
            for pos in [0:g.activeEffects.size] do
              let (eid, s) := g.activeEffects[pos]!
              match s with
              | .layered sc (.colors mode cols remCols) d =>
                if g.durationActive d && g.effectPhasingAllows o eid sc d then
                  raw := raw.push {
                    idx := raw.size
                    ts := g.effectTimestamp eid pos
                    applies := fun _ => scopeMatchesObjScope sc
                    mod := { mode := mode, colors := cols, removeColors := remCols }
                  }
              | _ => pure ()
          if raw.isEmpty then return initCols
          let sorted := raw.qsort fun a b =>
            if a.ts.1 != b.ts.1 then a.ts.1 < b.ts.1
            else if a.ts.2 != b.ts.2 then a.ts.2 < b.ts.2
            else a.idx < b.idx
          let mut rem := sorted
          let mut cur := initCols
          for _ in [0:sorted.size] do
            let applicable := rem.filter (fun e => e.applies cur)
            if applicable.isEmpty then break
            let dependsOn (a b : Layer5Entry) : Bool :=
              a.idx != b.idx &&
                a.applies cur != a.applies (applyStep cur b)
            let chosen :=
              (applicable.find? (fun a => !applicable.any (fun b => dependsOn a b))).getD applicable[0]!
            cur := applyStep cur chosen
            rem := rem.filter (fun e => e.idx != chosen.idx)
          return cur

/-- Evaluated colors of `o` in Layer 5 across active effects and static `.modifyColors`
abilities in CR 613.7 timestamp and CR 613.8 dependency order, after Layer 1 copy/face-down
and Layer 4 CR 305.7 basic-land stripping (CR 202.2 / 305.7 / 612.1 / 613.1e / 613.3 / 708.2a). -/
def colors (g : Game) (o : GameObject) : ColorSet :=
  g.evalLayer5Aux 1 o

/-- Colorless nonland permanent evaluated through Layer 4 and Layer 5 (CR 613.1d–e). -/
def isColorlessNonland (g : Game) (o : GameObject) : Bool :=
  o.isOnBattlefield && !g.isLand o && (g.colors o).isColorless

private def evalStaticPlayerPredL5 (g : Game) (src : GameObject) (srcCtrl : PlayerId)
    (p : PlayerId) (pred : PlayerPred) (ok : GameObject → Bool)
    (ptOf? : Option (GameObject → Int × Int) := none)
    (kwOf? : Option (GameObject → Array KeywordAbility) := none)
    (triggerSubject? : Option GameObject := none)
    (hasKwExtra? : Option (GameObject → KeywordTag → Bool) := none)
    (eventIdx? : Option Nat := none) : Bool :=
  g.evalStaticPlayerPredCore src srcCtrl p pred g.colors ok ptOf? kwOf? triggerSubject? hasKwExtra? eventIdx?

private def matchStaticPlayerFilterL5 (g : Game) (src : GameObject) (srcCtrl : PlayerId)
    (pf : PlayerFilter) (p : PlayerId) (ok : GameObject → Bool)
    (ptOf? : Option (GameObject → Int × Int) := none)
    (kwOf? : Option (GameObject → Array KeywordAbility) := none)
    (triggerSubject? : Option GameObject := none)
    (hasKwExtra? : Option (GameObject → KeywordTag → Bool) := none)
    (eventIdx? : Option Nat := none) : Bool :=
  g.matchStaticPlayerFilterCore src srcCtrl pf p g.colors ok ptOf? kwOf? triggerSubject? hasKwExtra? eventIdx?

def evalStaticPlayerExprL5 (g : Game) (src : GameObject) (srcCtrl : PlayerId)
    (pe : PlayerExpr) (ok : GameObject → Bool)
    (ptOf? : Option (GameObject → Int × Int) := none)
    (kwOf? : Option (GameObject → Array KeywordAbility) := none)
    (triggerSubject? : Option GameObject := none)
    (hasKwExtra? : Option (GameObject → KeywordTag → Bool) := none)
    (eventIdx? : Option Nat := none) : Array PlayerId :=
  g.evalStaticPlayerExprCore src srcCtrl pe g.colors ok ptOf? kwOf? triggerSubject? hasKwExtra? eventIdx?

private def evalStaticPredL5 (g : Game) (src : GameObject) (srcCtrl : PlayerId)
    (target : GameObject) (pred : ObjectPred) (ok : GameObject → Bool)
    (ptOf? : Option (GameObject → Int × Int) := none)
    (kwOf? : Option (GameObject → Array KeywordAbility) := none)
    (triggerSubject? : Option GameObject := none)
    (hasKwExtra? : Option (GameObject → KeywordTag → Bool) := none)
    (eventIdx? : Option Nat := none) : Bool :=
  g.evalStaticPredCore src srcCtrl target pred g.colors ok ptOf? kwOf? triggerSubject? hasKwExtra? eventIdx?

private def evalStaticObjsL5 (g : Game) (src : GameObject) (srcCtrl : PlayerId)
    (expr : ObjectExpr) (ok : GameObject → Bool)
    (ptOf? : Option (GameObject → Int × Int) := none)
    (kwOf? : Option (GameObject → Array KeywordAbility) := none)
    (triggerSubject? : Option GameObject := none)
    (hasKwExtra? : Option (GameObject → KeywordTag → Bool) := none)
    (eventIdx? : Option Nat := none) : Array GameObject :=
  g.evalStaticObjsCore src srcCtrl expr g.colors ok ptOf? kwOf? triggerSubject? hasKwExtra? eventIdx?

private def evalStaticValL5 (g : Game) (src : GameObject) (srcCtrl : PlayerId)
    (v : ValueExpr) (ok : GameObject → Bool)
    (ptOf? : Option (GameObject → Int × Int) := none)
    (kwOf? : Option (GameObject → Array KeywordAbility) := none)
    (triggerSubject? : Option GameObject := none)
    (hasKwExtra? : Option (GameObject → KeywordTag → Bool) := none)
    (eventIdx? : Option Nat := none) : Int :=
  g.evalStaticValCore src srcCtrl v g.colors ok ptOf? kwOf? triggerSubject? hasKwExtra? eventIdx?

private def evalStaticCondL5 (g : Game) (src : GameObject) (srcCtrl : PlayerId)
    (c : Condition) (ok : GameObject → Bool := fun _ => true)
    (ptOf? : Option (GameObject → Int × Int) := none)
    (kwOf? : Option (GameObject → Array KeywordAbility) := none)
    (triggerSubject? : Option GameObject := none)
    (hasKwExtra? : Option (GameObject → KeywordTag → Bool) := none)
    (eventIdx? : Option Nat := none) : Bool :=
  g.evalStaticCondCore src srcCtrl c g.colors ok ptOf? kwOf? triggerSubject? hasKwExtra? eventIdx?

private def matchesStaticScopeL5 (g : Game) (src : GameObject) (srcCtrl : PlayerId)
    (target : GameObject) (sc : ObjectFilter)
    (ptOf? : Option (GameObject → Int × Int) := none)
    (kwOf? : Option (GameObject → Array KeywordAbility) := none)
    (hasKwExtra? : Option (GameObject → KeywordTag → Bool) := none) : Bool :=
  g.matchesStaticScopeCore src srcCtrl target sc g.colors ptOf? kwOf? hasKwExtra?

/-- Three-valued pre-filter for Layer 6 scope predicates: returns `some true` when
`pred` definitely matches `target` regardless of `target`'s Layer 6 keywords,
`some false` when it definitely cannot match, and `none` when it depends on
`target`'s in-progress Layer 6 keywords (including `.hasKeyword` under `.not` / `.any`). -/
private partial def evalStaticPredMaybeTargetKw (g : Game) (src : GameObject) (srcCtrl : PlayerId)
    (target : GameObject) (pred : ObjectPred) (ok : GameObject → Bool)
    (ptOf? : Option (GameObject → Int × Int) := none)
    (peerKwOf? : Option (GameObject → Array KeywordAbility) := none)
    (peerHasKwExtra? : Option (GameObject → KeywordTag → Bool) := none) : Option Bool :=
  match pred with
  | .hasKeyword kw =>
    if target.isLkiSnapshot then some (staticLkiHasKeyword target kw)
    else none
  | .all ps =>
    ps.foldl (fun acc q =>
      match acc with
      | some false => some false
      | _ =>
        match g.evalStaticPredMaybeTargetKw src srcCtrl target q ok ptOf? peerKwOf? peerHasKwExtra? with
        | some false => some false
        | some true => acc
        | none => none) (some true)
  | .any ps =>
    ps.foldl (fun acc q =>
      match acc with
      | some true => some true
      | _ =>
        match g.evalStaticPredMaybeTargetKw src srcCtrl target q ok ptOf? peerKwOf? peerHasKwExtra? with
        | some true => some true
        | some false => acc
        | none => none) (some false)
  | .not inner =>
    (g.evalStaticPredMaybeTargetKw src srcCtrl target inner ok ptOf? peerKwOf? peerHasKwExtra?).map (!·)
  | other =>
    if predMentionsKeyword other then none
    else some (g.evalStaticPredL5 src srcCtrl target other ok ptOf? peerKwOf? none peerHasKwExtra?)

/-- Complete Layer 6 state of a game object (CR 613.1f / 613.7 / 613.8). -/
structure Layer6State where
  retainsBase : Bool := false
  activeGrantedIdx : Array Nat := #[]
  kw : Array KeywordAbility := #[]
  staticsWithTs : Array (StaticAbility × (Nat × Nat)) := #[]
  triggers : Array TriggeredAbility := #[]
  activated : Array ActivatedAbility := #[]
  wards : Array CostSpec := #[]
  prowessCount : Nat := 0
  ironFistCount : Nat := 0
  manaGrants : Array ManaType := #[]
  lanternGrant : Bool := false
  colorlessGrant : Bool := false
deriving Inhabited

private def layer6StateHasExtraKeyword (g : Game) (x : GameObject) (st : Layer6State)
    (kw : KeywordTag) : Bool :=
  match kw with
  | .ward => !st.wards.isEmpty || !(KeywordAbility.wardCosts st.kw).isEmpty
  | .param .equip =>
    (st.retainsBase && !isFaceDownMasked x && (g.baseCard x).allActivatedAbilities.any (·.isEquip)) ||
      st.activated.any (·.isEquip)
  | _ => false

private def isSourceBoundProtection : KeywordAbility → Bool
  | .protection .chosenCardType
  | .protection (.color .chosenOnSource)
  | .protection (.subtype .chosenOnSource)
  | .hexproof (some (.color .chosenOnSource))
  | .hexproof (some (.subtype .chosenOnSource)) => true
  | _ => false

/-- Expand keyword-defined triggered abilities (`exalted`, `decayed`, `myriad`, `undying`)
that do not have separate dedicated trigger pipelines, preserving multiplicity for
cumulative keywords (CR 702.83 / 702.93 / 702.116 / 702.147). -/
private def expandedKeywordTriggers (ks : Array KeywordAbility) : Array TriggeredAbility :=
  ks.foldl (fun acc k =>
    match k with
    | .simple .exalted | .simple .decayed | .simple .myriad | .simple .undying
    | .simple .battleCry | .simple .melee
    | .squad _ | .hideaway _ | .suspend _ _ | .replicate _ =>
      acc ++ (KeywordAbility.expand k).triggeredAbilities
    | _ => acc) #[]

private def oneShotCauseSourceId? : EventCause → Option ObjectId
  | .oneShotEffect _ src _ => src
  | .replaced _ orig => oneShotCauseSourceId? orig
  | _ => none

private structure Layer6Delta where
  kwDepCheck? : Option (Layer6State → Bool) := none
  rem : AbilityRemoval := .none
  addKw : Array KeywordAbility := #[]
  addStatics : Array StaticAbility := #[]
  addTriggers : Array TriggeredAbility := #[]
  addActivated : Array ActivatedAbility := #[]
  addWards : Array CostSpec := #[]
  addProwess : Nat := 0
  addMana : Array ManaType := #[]
  addLantern : Bool := false
deriving Inhabited

private def Layer6Delta.isEmpty (d : Layer6Delta) : Bool :=
  d.rem == .none && d.addKw.isEmpty && d.addStatics.isEmpty && d.addTriggers.isEmpty &&
    d.addActivated.isEmpty && d.addWards.isEmpty && d.addProwess == 0 &&
    d.addMana.isEmpty && !d.addLantern

private inductive Layer6Mode where
  | full
  | keywords
  | statics
deriving BEq

/-- Extract Layer 6 deltas (keywords, wards, prowess, granted static/triggered/activated/mana
abilities, graveyard-copied abilities, and ability removal) from a single stratified
`StaticAbility` `ab` on `src` (controlled by `srcCtrl`) as it applies to `target`. -/
private def extractContinuousL6 (g : Game) (src : GameObject) (srcCtrl : PlayerId)
    (target : GameObject) (ab : StaticAbility) (mode : Layer6Mode := .full)
    (trackKw : Bool := mode != .statics)
    (peerKwOf? : Option (GameObject → Array KeywordAbility) := none)
    (peerHasKwExtra? : Option (GameObject → KeywordTag → Bool) := none) : Option Layer6Delta :=
  match ab with
  | .continuous cond? sc mod =>
    let isFastScope :=
      StaticAbility.isScopeSelf sc || StaticAbility.isScopeEquippedCreature sc ||
        StaticAbility.isScopeEnchantedCreature sc || StaticAbility.isScopeEnchantedPermanent sc
    let scopeMayMatch : Option Bool :=
      if isFastScope then
        some (g.matchesStaticScopeL5 src srcCtrl target sc none peerKwOf? peerHasKwExtra?)
      else if !(sc.zones.zones.contains target.zone.kind &&
          (target.zone != .battlefield || !target.status.phasedOut || EvalExpr.predMentionsPhasedOut sc.pred)) then
        some false
      else
        let ownerMayMatch : Option Bool :=
          match sc.zones.owner with
          | .any => some true
          | .matching pf =>
            if playerPredMentionsKeyword pf.pred then none
            else some (g.matchStaticPlayerFilterL5 src srcCtrl pf target.owner (fun _ => true) none peerKwOf? none peerHasKwExtra?)
          | .ofPlayer pe =>
            if playerExprMentionsKeyword pe then none
            else some ((g.evalStaticPlayerExprL5 src srcCtrl pe (fun _ => true) none peerKwOf? none peerHasKwExtra?).contains target.owner)
        match ownerMayMatch with
        | some false => some false
        | some true =>
          if predMentionsKeyword sc.pred then
            g.evalStaticPredMaybeTargetKw src srcCtrl target sc.pred (fun _ => true) none peerKwOf? peerHasKwExtra?
          else
            some (g.evalStaticPredL5 src srcCtrl target sc.pred (fun _ => true) none peerKwOf? none peerHasKwExtra?)
        | none =>
          match g.evalStaticPredMaybeTargetKw src srcCtrl target sc.pred (fun _ => true) none peerKwOf? peerHasKwExtra? with
          | some false => some false
          | _ => none
    match scopeMayMatch with
    | some false => none
    | _ =>
      let scopeNeedsDep := scopeMayMatch.isNone
      let condNeedsDep := cond?.any condMentionsKeyword
      let condOkNow :=
        condNeedsDep || cond?.all (fun c => g.evalStaticCondL5 src srcCtrl c (fun _ => true) none peerKwOf? none peerHasKwExtra?)
      if !condOkNow then none
      else
        let kwDep : Option (Layer6State → Bool) :=
          if !scopeNeedsDep && !condNeedsDep then none
          else
            let peerFn := peerKwOf?.getD g.baseKeywordsWithCounters
            let peerExtraFn : GameObject → KeywordTag → Bool :=
              peerHasKwExtra?.getD fun x kw =>
                match kw with
                | .ward => !(KeywordAbility.wardCosts (peerFn x)).isEmpty
                | .param .equip => !isFaceDownMasked x && (g.baseCard x).allActivatedAbilities.any (·.isEquip)
                | _ => false
            some fun curSt =>
              let kwFn : GameObject → Array KeywordAbility := fun x =>
                if x.id == target.id then curSt.kw else peerFn x
              let extraFn : GameObject → KeywordTag → Bool := fun x kw =>
                if x.id == target.id then g.layer6StateHasExtraKeyword target curSt kw
                else peerExtraFn x kw
              (!scopeNeedsDep || g.matchesStaticScopeL5 src srcCtrl target sc none (some kwFn) (some extraFn)) &&
                (!condNeedsDep ||
                  cond?.all (fun c => g.evalStaticCondL5 src srcCtrl c (fun _ => true) none (some kwFn) none (some extraFn)))
        let isFull := mode == .full
        let isLanternScope := isFull && sc == StaticAbility.scopeLandsYouControl
        let d := mod.flatten.foldl (fun (acc : Layer6Delta) m =>
          match m with
          | .loseAllAbilities => { acc with rem := .all }
          | .grantKeywords ks =>
            if !trackKw then acc
            else
              let effKs := resolveProtectionKeywords src ks (dropUnchosen := true)
              if effKs.isEmpty then acc
              else
                let expAct := (KeywordAbility.expandAll effKs).activatedAbilities
                { acc with
                  addKw := KeywordAbility.merge acc.addKw effKs
                  addTriggers :=
                    if isFull then acc.addTriggers ++ expandedKeywordTriggers effKs
                    else acc.addTriggers
                  addActivated :=
                    if isFull then acc.addActivated ++ expAct
                    else acc.addActivated ++ expAct.filter (·.isEquip)
                  addWards := acc.addWards ++ KeywordAbility.wardCosts effKs
                  addProwess := if isFull then acc.addProwess + KeywordAbility.prowessCount effKs else acc.addProwess }
          | .grantStatic sas =>
            if sas.isEmpty then acc
            else { acc with addStatics := acc.addStatics ++ sas }
          | .grantTriggered trs =>
            if !isFull || trs.isEmpty then acc
            else { acc with addTriggers := acc.addTriggers ++ trs }
          | .grantActivated abs =>
            if abs.isEmpty || (!isFull && !trackKw) then acc
            else if !isFull then
              let eqAbs := abs.filter (·.isEquip)
              if eqAbs.isEmpty then acc
              else { acc with addActivated := acc.addActivated ++ eqAbs }
            else
              let (mAdd, lAdd) := abs.foldl (fun (ms, lt) act =>
                match act.manaProduction? with
                | some mp =>
                  match mp.spec with
                  | .oneOf .anyColor (.const 1) =>
                    if isLanternScope then (ms, true)
                    else (ms ++ anyColorMana, lt)
                  | .oneOf (.explicit ts) (.const 1) => (ms ++ ts, lt)
                  | .sequence items =>
                    let fixedTs := items.filterMap fun (t, v) =>
                      match v with | .const 1 => some t | _ => none
                    (ms ++ fixedTs, lt)
                  | _ => (ms, lt)
                | none => (ms, lt)) (#[], false)
              { acc with
                addActivated := acc.addActivated ++ abs
                addMana := acc.addMana ++ mAdd
                addLantern := acc.addLantern || lAdd }
          | .copyActivatedFrom filter =>
            if !target.isOnBattlefield || (!isFull && !trackKw) then acc
            else
              let copied := (g.evalStaticObjsL5 src srcCtrl filter.toExpr (fun _ => true) none peerKwOf? none peerHasKwExtra?).foldl
                (fun a card =>
                  let acts := (g.baseCard card).allActivatedAbilities
                  a ++ (if isFull then acts else acts.filter (·.isEquip))) #[]
              if copied.isEmpty then acc
              else { acc with addActivated := acc.addActivated ++ copied }
          | _ => acc) ({ kwDepCheck? := kwDep } : Layer6Delta)
        if d.isEmpty then none else some d
  | _ => none

/-- True when `ab` either strips abilities or grants a static ability (CR 613.1f). -/
private def staticGrantsOrStripsStatic (ab : StaticAbility) : Bool :=
  match ab with
  | .continuous _ _ mod =>
    modAnyLeaf (fun
      | .loseAllAbilities => true
      | .grantStatic sas => !sas.isEmpty
      | _ => false) mod
  | _ => false

/-- True when `ab` grants or removes keywords, wards, Equip abilities, or grants/strips statics in Layer 6. -/
private def staticAffectsKeywordsL6 (ab : StaticAbility) : Bool :=
  match ab with
  | .continuous _ _ mod =>
    modAnyLeaf (fun
      | .loseAllAbilities => true
      | .grantKeywords ks => !ks.isEmpty
      | .grantStatic sas => !sas.isEmpty
      | .grantActivated abs => abs.any (·.isEquip)
      | .copyActivatedFrom _ => true
      | _ => false) mod
  | _ => false

/-- True when `ab` can affect any Layer 6 characteristic (CR 613.1f). -/
private def staticAffectsAnyL6 (ab : StaticAbility) : Bool :=
  match ab with
  | .continuous _ _ mod =>
    modAnyLeaf (fun
      | .loseAllAbilities => true
      | .grantKeywords ks => !ks.isEmpty
      | .grantStatic sas => !sas.isEmpty
      | .grantTriggered trs => !trs.isEmpty
      | .grantActivated abs => !abs.isEmpty
      | .copyActivatedFrom _ => true
      | _ => false) mod
  | _ => false

/-- True when `ab` is a `.continuous` static ability scoped solely to the
permanent `src` is attached to (CR 301.5 / 303.4 / 613.1f). -/
private def isAttachedHostStatic : StaticAbility → Bool
  | .continuous _ sc _ => StaticAbility.isAttachedHostScope sc
  | _ => false

/-- True when `o` is a stacked activated or triggered ability (not a spell or permanent). -/
private def isStackAbilityObj (o : GameObject) : Bool :=
  o.zone == .stack && (o.abilityEffect.isSome || o.triggeredAbility.isSome)

/-- True when `ab` is a `.continuous` static ability whose zone scope includes `zk`. -/
private def staticMayAffectZone (zk : ZoneKind) : StaticAbility → Bool
  | .continuous _ sc _ => sc.zones.zones.contains zk
  | _ => false

/-- True when `ab` directly satisfies `pred` or transitively grants (via `.grantStatic`)
a static ability satisfying `pred`. -/
private def staticDirectlyOrTransitivelyMatches (pred : StaticAbility → Bool) :
    Nat → StaticAbility → Bool
  | 0, ab => pred ab
  | fuel + 1, ab =>
    pred ab ||
      match ab with
      | .continuous _ _ mod =>
        modAnyLeaf (fun
          | .grantStatic sas => sas.any (staticDirectlyOrTransitivelyMatches pred fuel)
          | _ => false) mod
      | _ => false

/-- True when `ab` transitively grants (via `.grantStatic`) a static ability matching `pred`. -/
private def staticTransitivelyGrants (pred : StaticAbility → Bool) (fuel : Nat) :
    StaticAbility → Bool
  | .continuous _ _ mod =>
    modAnyLeaf (fun
      | .grantStatic sas => sas.any (staticDirectlyOrTransitivelyMatches pred fuel)
      | _ => false) mod
  | _ => false

/-- True when `ab` on `src` directly matches `pred` for `target` (respecting attached-host
or non-battlefield zone scope) or transitively grants a static ability matching `pred`. -/
private def staticMayAffectTargetLayer6 (src target : GameObject) (pred : StaticAbility → Bool)
    (ab : StaticAbility) : Bool :=
  if target.isOnBattlefield then
    ((src.attachedTo == some target.id || !isAttachedHostStatic ab) && pred ab) ||
      staticTransitivelyGrants pred 3 ab
  else if !isStackAbilityObj target then
    let zk := target.zone.kind
    (staticMayAffectZone zk ab && pred ab) ||
      staticTransitivelyGrants (fun s => staticMayAffectZone zk s && pred s) 3 ab
  else false

private def zoneOwnerMentionsKeyword : ZoneOwnerSpec → Bool
  | .any => false
  | .matching pf => playerPredMentionsKeyword pf.pred
  | .ofPlayer pe => playerExprMentionsKeyword pe

private def isKwDepL6Static : Nat → StaticAbility → Bool
  | 0, _ => false
  | fuel + 1, .continuous cond? sc mod =>
    let mentionsKw :=
      zoneOwnerMentionsKeyword sc.zones.owner || predMentionsKeyword sc.pred ||
        cond?.any condMentionsKeyword
    let affectsL6 :=
      modAnyLeaf (fun
        | .loseAllAbilities => true
        | .grantStatic sas => !sas.isEmpty
        | _ => false) mod
    (mentionsKw && affectsL6) ||
      modAnyLeaf (fun
        | .grantStatic sas => sas.any (isKwDepL6Static fuel)
        | _ => false) mod
  | _, _ => false

/-- True when any battlefield permanent (including `target` itself) or command-zone
emblem has a static ability satisfying `pred` (directly or transitively via `.grantStatic`)
that could apply to `target` in any non-stack-ability zone (CR 114.4 / 613.1f). -/
private def hasPeerOrEmblemStaticLayer6 (g : Game) (target : GameObject)
    (pred : StaticAbility → Bool) (hasCopy? : Option Bool := none) : Bool :=
  if isStackAbilityObj target then false
  else
    let zk := target.zone.kind
    let hasCopy := hasCopy?.getD g.layerSummary.hasCopy
    g.battlefield.any (fun src =>
      !src.status.faceDown &&
        let bc := if hasCopy then g.baseCard src else src.printed
        !bc.staticAbilities.isEmpty &&
          bc.staticAbilities.any (staticMayAffectTargetLayer6 src target pred)) ||
    (g.zoneObjects .command).any (fun src =>
      !src.printed.staticAbilities.isEmpty &&
        (if hasCopy then g.baseCard src else src.printed).types.isEmpty &&
        src.printed.staticAbilities.any fun ab =>
          if target.isOnBattlefield then
            pred ab || staticTransitivelyGrants pred 3 ab
          else
            (staticMayAffectZone zk ab && pred ab) ||
              staticTransitivelyGrants (fun s => staticMayAffectZone zk s && pred s) 3 ab)

private inductive L6TsSource where
  | fixed (ts : Nat × Nat)
  | base
  | counter (k : CounterKind)
  | attachBase (att : GameObject)
  | peerBase (src : GameObject)
  | objEntry (emb : GameObject)
  | eff (eid : EffectId) (pos : Nat)
  | grantedOnTarget (inner : L6TsSource)
deriving Inhabited

private structure Layer6UnifiedEntry where
  idx : Nat
  ts : Nat × Nat := (0, 0)
  scope : ObjectScope := .objects #[]
  kwDepCheck? : Option (Layer6State → Bool) := none
  requiresRetainsBase : Bool := false
  requiresGrantedIdx? : Option Nat := none
  setsGrantedIdx : Bool := false
  rem : AbilityRemoval := .none
  addKw : Array KeywordAbility := #[]
  addStaticsRaw : Array StaticAbility := #[]
  addStatics : Array (StaticAbility × (Nat × Nat)) := #[]
  addTriggers : Array TriggeredAbility := #[]
  addActivated : Array ActivatedAbility := #[]
  addWards : Array CostSpec := #[]
  addProwess : Nat := 0
  addIronFist : Nat := 0
  addMana : Array ManaType := #[]
  addLantern : Bool := false
  addColorlessGrant : Bool := false
deriving Inhabited

/-- Authoritative single Layer 6 evaluator across keywords, static abilities,
triggered abilities, prowess, Iron Fist tap grants, ward costs, graveyard-copied /
loyalty activated abilities, and mana grants, ordered by CR 613.7 / 613.7a / 613.7e
timestamps and CR 613.8 dependencies. Guarded by `g.layerSummary` and a single pass
over `g.battlefield` + `g.zoneObjects .command`. -/
private def evalLayer6Aux (g : Game) (needStaticsTs : Bool) (mode : Layer6Mode) :
    Nat → GameObject → Layer6State
  | peerFuel, o =>
    if o.isLkiSnapshot then
      let ts := if needStaticsTs then g.objectEntryTimestamp o else (0, 0)
      let retains := (o.lkiLayer6.map (·.retainsPrintedAbilities)).getD (!isFaceDownMasked o)
      let acts :=
        match o.lkiLayer6 with
        | some l6 => l6.activatedAbilities
        | none => if isFaceDownMasked o then #[] else o.printed.allActivatedAbilities
      { retainsBase := retains
        kw := if mode == .statics then #[] else resolveProtectionKeywords o o.printed.keywords (dropUnchosen := false)
        staticsWithTs := if mode == .keywords then #[] else o.printed.staticAbilities.map (·, ts)
        triggers := if mode != .full then #[] else o.printed.triggeredAbilities
        activated :=
          if mode == .full then acts
          else if mode == .keywords then acts.filter (·.isEquip)
          else #[]
        wards := if mode == .statics then #[] else (o.lkiLayer6.map (·.wardCosts)).getD #[]
        prowessCount := if mode != .full then 0 else (o.lkiLayer6.map (·.prowessCount)).getD 0
        ironFistCount := if mode != .full then 0 else (o.lkiLayer6.map (·.ironFistTapGrants)).getD 0
        manaGrants := #[]
        lanternGrant := false
        colorlessGrant := false }
    else
    let ls := g.layerSummary
    let hasCopy := ls.hasCopy
    let bf := g.battlefield
    let cmds := g.zoneObjects .command
    let isStackAb := isStackAbilityObj o
    let isFull : Bool := mode == .full
    let isKwMode : Bool := mode == .keywords
    -- Single pass over battlefield + command zone to collect attachments, emblems,
    -- basic-land-set presence, Layer-6 static grant/strip presence, and kw-dependent L6 statics.
    let (attachedHostIds, hasBoardBasicLandSet, hasBoardStaticGrant, hasPeerStaticOrStrip,
         hasBoardStripOrGrant, hasBoardKwDepL6, hasBoardAnyL6, hasBoardKwL6, oAttachments, emblems) := Id.run do
      if isStackAb then
        return (#[], false, false, false, false, false, false, false, #[], #[])
      let mut hostIds : Array ObjectId := #[]
      let mut boardBasic := ls.hasBasicLandSet
      let mut boardGrant := false
      let mut peerGrantOrStrip := false
      let mut boardStripOrGrant := false
      let mut boardKwDep := ls.hasCwAbilities
      let mut boardAnyL6 := false
      let mut boardKwL6 := false
      let mut oAtts : Array GameObject := #[]
      let mut embs : Array GameObject := #[]
      let checkBasic := !boardBasic
      let checkKwDep := mode == .statics && !boardKwDep
      if checkKwDep && ls.hasGrantedStaticAbilities then
        for (_, s) in g.activeEffects do
          match s with
          | .layered _ (.abilities add _) d =>
            if !boardKwDep && g.durationActive d && add.staticAbilities.any (isKwDepL6Static 3) then
              boardKwDep := true
          | _ => pure ()
      for src in bf do
        if let some hid := src.attachedTo then
          if !hostIds.contains hid then hostIds := hostIds.push hid
          if o.isOnBattlefield && hid == o.id && src.id != o.id then
            oAtts := oAtts.push src
        if !src.status.faceDown then
          let srcBc := if hasCopy then g.baseCard src else src.printed
          if !srcBc.staticAbilities.isEmpty then
            for ab in srcBc.staticAbilities do
              if let .continuous .. := ab then
                if checkBasic && !boardBasic && staticIsBasicLandSet 3 ab then
                  boardBasic := true
                if !boardAnyL6 && staticAffectsAnyL6 ab then
                  boardAnyL6 := true
                if !boardKwL6 && staticAffectsKeywordsL6 ab then
                  boardKwL6 := true
                if !boardGrant && staticTransitivelyGrants staticAffectsAnyL6 3 ab then
                  boardGrant := true
                if !boardStripOrGrant && staticGrantsOrStripsStatic ab then
                  boardStripOrGrant := true
                if !peerGrantOrStrip &&
                    ((!isAttachedHostStatic ab && staticGrantsOrStripsStatic ab) ||
                      staticTransitivelyGrants staticGrantsOrStripsStatic 3 ab) then
                  peerGrantOrStrip := true
                if checkKwDep && !boardKwDep && isKwDepL6Static 3 ab then
                  boardKwDep := true
      for emb in cmds do
        if !emb.printed.staticAbilities.isEmpty &&
            (if hasCopy then g.baseCard emb else emb.printed).types.isEmpty then
          embs := embs.push emb
          for ab in emb.printed.staticAbilities do
            if let .continuous .. := ab then
              if checkBasic && !boardBasic && staticIsBasicLandSet 3 ab then
                boardBasic := true
              if !boardAnyL6 && staticAffectsAnyL6 ab then
                boardAnyL6 := true
              if !boardKwL6 && staticAffectsKeywordsL6 ab then
                boardKwL6 := true
              if !boardGrant && staticTransitivelyGrants staticAffectsAnyL6 3 ab then
                boardGrant := true
              if !boardStripOrGrant && staticGrantsOrStripsStatic ab then
                boardStripOrGrant := true
              if !peerGrantOrStrip &&
                  (staticGrantsOrStripsStatic ab ||
                    staticTransitivelyGrants staticGrantsOrStripsStatic 3 ab) then
                peerGrantOrStrip := true
              if checkKwDep && !boardKwDep && isKwDepL6Static 3 ab then
                boardKwDep := true
      return (hostIds, boardBasic, boardGrant, peerGrantOrStrip, boardStripOrGrant,
        boardKwDep, boardAnyL6, boardKwL6, oAtts, embs)
    let hasBasicLandSet := o.isOnBattlefield && hasBoardBasicLandSet
    let trackKw : Bool := mode != .statics || hasBoardKwDepL6
    let srcRelPred : StaticAbility → Bool :=
      if isFull then staticAffectsAnyL6
      else if trackKw then staticAffectsKeywordsL6
      else staticGrantsOrStripsStatic
    let effGrantsRelStatic : Bool :=
      ls.hasGrantedStaticAbilities && g.activeEffects.any fun (_, s) =>
        match s with
        | .layered _ (.abilities add _) d =>
          !add.staticAbilities.isEmpty && g.durationActive d &&
            add.staticAbilities.any (fun ab => srcRelPred ab || staticTransitivelyGrants srcRelPred 3 ab)
        | _ => false
    let hasStaticEff := ls.hasAbilityRemovalAll || effGrantsRelStatic
    let hasAnyStaticGrant := effGrantsRelStatic || hasBoardStaticGrant
    let hasBoardRelL6 : Bool :=
      if isFull then hasBoardAnyL6
      else if trackKw then hasBoardKwL6
      else hasBoardStripOrGrant
    let pushUniqMana (acc xs : Array ManaType) : Array ManaType :=
      xs.foldl (fun a t => if a.contains t then a else a.push t) acc
    let peerL6Of (x : GameObject) : Layer6State :=
      match peerFuel with
      | fuel' + 1 => evalLayer6Aux g false .keywords fuel' x
      | 0 =>
        let stripped := x.isOnBattlefield && hasBoardBasicLandSet &&
          (g.evalLayer4Full x (some ls)).strippedRulesTextByBasicLandSet
        if isFaceDownMasked x || stripped then
          let ckws := keywordCounterAbilities x
          { kw := ckws, wards := KeywordAbility.wardCosts ckws }
        else
          let kws := g.baseKeywordsWithCounters x
          { retainsBase := true
            kw := kws
            wards := KeywordAbility.wardCosts kws
            activated := (g.baseCard x).allActivatedAbilities.filter (·.isEquip) }
    let peerKwOf (x : GameObject) : Array KeywordAbility :=
      if x.isLkiSnapshot then resolveProtectionKeywords x x.printed.keywords (dropUnchosen := false)
      else match peerFuel with
        | fuel' + 1 => (evalLayer6Aux g false .keywords fuel' x).kw
        | 0 => (peerL6Of x).kw
    let peerHasKwExtra (x : GameObject) (kw : KeywordTag) : Bool :=
      match kw with
      | .ward | .param .equip =>
        if x.isLkiSnapshot then staticLkiHasKeyword x kw
        else g.layer6StateHasExtraKeyword x (peerL6Of x) kw
      | _ => false
    let peerStaticsWithTs (x : GameObject) : Array (StaticAbility × (Nat × Nat)) :=
      match peerFuel with
      | fuel' + 1 => (evalLayer6Aux g true .statics fuel' x).staticsWithTs
      | 0 =>
        let xStripped := x.isOnBattlefield && hasBoardBasicLandSet &&
          (g.evalLayer4Full x (some ls)).strippedRulesTextByBasicLandSet
        if isFaceDownMasked x || xStripped then #[]
        else
          let (xBc, xTs) := g.baseCardWithTs x
          if xBc.staticAbilities.isEmpty then #[]
          else
            let xTcs := g.evalLayer3 x
            let sas := if xTcs.isEmpty then xBc.staticAbilities
              else xBc.staticAbilities.map (TextChange.applyStaticAbility xTcs)
            sas.map (·, xTs)
    let grantedColorlessTwoAct : ActivatedAbility :=
      ActivatedAbility.manaAbility (.fixed #[.colorless, .colorless])
    let (bc, initBaseTs) :=
      if needStaticsTs then g.baseCardWithTs o else (g.baseCard o, (0, 0))
    let oTcs := g.evalLayer3 o
    let ctrl? := g.controllerOf o
    let oCtrl := ctrl?.getD o.owner
    let needL4 := hasBasicLandSet || (isFull && o.isOnBattlefield) || ls.hasAbilities
    let l4 : Layer4Result :=
      if !needL4 then { types := #[], subtypes := #[], supertypes := #[] }
      else if o.isOnBattlefield then g.evalLayer4Full o (some ls)
      else
        let (ts, subs, sups) := g.evalLayer4 o
        { types := ts, subtypes := subs, supertypes := sups }
    let oIsCreature := o.isOnBattlefield && l4.types.contains .creature
    let oIsLand := isFull && o.isOnBattlefield && l4.types.contains .land
    let strippedByL4 := hasBasicLandSet && l4.strippedRulesTextByBasicLandSet
    -- CR 305.6: A land on the battlefield with a basic land type has the intrinsic
    -- mana ability `{T}: Add {color}` for each of its basic land types.
    let intrinsicLandMana : Array ActivatedAbility :=
      if oIsLand then
        l4.subtypes.filterMap fun sub =>
          sub.basicLandManaColor?.map ActivatedAbility.intrinsicBasicLandMana
      else #[]
    let mappedOwnStatics : Array StaticAbility :=
      if isFaceDownMasked o || strippedByL4 || bc.staticAbilities.isEmpty then #[]
      else if oTcs.isEmpty then bc.staticAbilities
      else bc.staticAbilities.map (TextChange.applyStaticAbility oTcs)
    let ownSelfDeltas : Array Layer6Delta :=
      if !o.isOnBattlefield || mappedOwnStatics.isEmpty then #[]
      else
        mappedOwnStatics.filterMap fun ab =>
          if srcRelPred ab then
            g.extractContinuousL6 o oCtrl o ab mode trackKw (some peerKwOf) (some peerHasKwExtra)
          else none
    let initState : Layer6State :=
      if isFaceDownMasked o || strippedByL4 then
        if isFull then { activated := intrinsicLandMana }
        else {}
      else if mode == .statics && !trackKw then
        { retainsBase := true
          staticsWithTs :=
            if mappedOwnStatics.isEmpty then #[] else mappedOwnStatics.map (·, initBaseTs) }
      else
        let printedKw : Array KeywordAbility :=
          let rawKw :=
            if oTcs.isEmpty then bc.keywords
            else HasTextChange.applyTextChanges oTcs bc.keywords
          resolveProtectionKeywords o rawKw (dropUnchosen := false)
        if !isFull then
          { retainsBase := true
            kw := printedKw
            staticsWithTs :=
              if isKwMode || mappedOwnStatics.isEmpty then #[]
              else mappedOwnStatics.map (·, initBaseTs)
            wards := KeywordAbility.wardCosts printedKw }
        else
          let ownAct : Array ActivatedAbility :=
            if oTcs.isEmpty then bc.activatedAbilities
            else bc.activatedAbilities.map (TextChange.applyActivatedAbility oTcs)
          let expandedKwAct : Array ActivatedAbility :=
            (KeywordAbility.expandAll printedKw).activatedAbilities.filter fun ab =>
              !ownAct.contains ab
          let dedupIntrinsicLandMana : Array ActivatedAbility :=
            intrinsicLandMana.filter fun ab => !ownAct.contains ab
          let impTrig : Array TriggeredAbility :=
            if bc.impending.isSome then #[TriggeredAbility.impendingEndStep]
            else #[]
          { retainsBase := true
            kw := printedKw
            staticsWithTs :=
              if mappedOwnStatics.isEmpty then #[] else mappedOwnStatics.map (·, initBaseTs)
            triggers :=
              let rawPrintedTrigs :=
                if bc.isMarduOrJeskaiChoice && o.status.chosenAnchor != some "Jeskai" then
                  bc.triggeredAbilities.filter fun ab =>
                    match ab.effect.body with
                    | .ifCond (.exists (.filter .this (.chosenAnchorIs "Jeskai"))) _ _ => false
                    | _ => true
                else bc.triggeredAbilities
              (if oTcs.isEmpty then rawPrintedTrigs
               else rawPrintedTrigs.map (TextChange.applyTriggeredAbility oTcs)) ++
                impTrig ++ expandedKeywordTriggers printedKw
            activated :=
              ownAct ++
                expandedKwAct ++
                dedupIntrinsicLandMana
            wards := KeywordAbility.wardCosts printedKw
            prowessCount := KeywordAbility.prowessCount printedKw }
    let scopeMatchesL6 (cur : Layer6State) (sc : ObjectScope) : Bool :=
      match sc with
      | .objects ids => ids.contains o.id
      | .creaturesControlledBy p => oIsCreature && g.controlledBy o p
      | .creaturesWithout kw =>
        oIsCreature && kw.any (fun k => !cur.kw.contains k)
      | .permanentsOfSubtype p s => o.isOnBattlefield && g.controlledBy o p && l4.subtypes.contains s
    let entryApplies (cur : Layer6State) (e : Layer6UnifiedEntry) : Bool :=
      (!e.requiresRetainsBase || cur.retainsBase) &&
      (match e.requiresGrantedIdx? with
       | some gi => cur.activeGrantedIdx.contains gi
       | none => true) &&
      (match e.kwDepCheck? with | some f => f cur | none => true) &&
      scopeMatchesL6 cur e.scope
    let applyStep (cur : Layer6State) (e : Layer6UnifiedEntry) : Layer6State :=
      let base : Layer6State :=
        match e.rem with
        | .none => cur
        | .loseIndestructible =>
          if o.isOnBattlefield && trackKw then
            { cur with kw := cur.kw.filter (· != Keyword.indestructible) }
          else cur
        | .all => {}
      let nextGranted :=
        if e.setsGrantedIdx then base.activeGrantedIdx.push e.idx else base.activeGrantedIdx
      if isKwMode then
        { retainsBase := base.retainsBase
          activeGrantedIdx := nextGranted
          kw := KeywordAbility.merge base.kw e.addKw
          activated := base.activated ++ e.addActivated
          wards := base.wards ++ e.addWards }
      else if mode == .statics then
        { retainsBase := base.retainsBase
          activeGrantedIdx := nextGranted
          kw := if trackKw then KeywordAbility.merge base.kw e.addKw else base.kw
          staticsWithTs := base.staticsWithTs ++ e.addStatics
          activated := if trackKw then base.activated ++ e.addActivated else base.activated
          wards := if trackKw then base.wards ++ e.addWards else base.wards }
      else
        { retainsBase := base.retainsBase
          activeGrantedIdx := nextGranted
          kw := KeywordAbility.merge base.kw e.addKw
          staticsWithTs := base.staticsWithTs ++ e.addStatics
          triggers := base.triggers ++ e.addTriggers
          activated := base.activated ++ e.addActivated
          wards := base.wards ++ e.addWards
          prowessCount := base.prowessCount + e.addProwess
          ironFistCount := base.ironFistCount + e.addIronFist
          manaGrants := pushUniqMana base.manaGrants e.addMana
          lanternGrant := base.lanternGrant || e.addLantern
          colorlessGrant := base.colorlessGrant || e.addColorlessGrant }
    let rec pushDeltaAux : Nat → Array (L6TsSource × Layer6UnifiedEntry) →
        L6TsSource → Layer6Delta → ObjectScope → Bool → Option Nat →
        Array (L6TsSource × Layer6UnifiedEntry)
      | depth, pending, tsSrc, d, sc, requiresRetainsBase, requiresGrantedIdx? =>
        let grantedDeltas : Array Layer6Delta :=
          match depth with
          | 0 => #[]
          | _ + 1 =>
            if !o.isOnBattlefield || d.addStatics.isEmpty then #[]
            else
              d.addStatics.filterMap fun ab =>
                if srcRelPred ab then
                  g.extractContinuousL6 o oCtrl o ab mode trackKw (some peerKwOf) (some peerHasKwExtra)
                else none
        let hasSelf := !grantedDeltas.isEmpty
        let hasDirect :=
          d.rem != .none || !d.addKw.isEmpty || (!isKwMode && !d.addStatics.isEmpty) ||
            !d.addTriggers.isEmpty || !d.addActivated.isEmpty || !d.addWards.isEmpty ||
            d.addProwess > 0 || !d.addMana.isEmpty || d.addLantern
        if !hasDirect && !hasSelf then pending
        else
          let gi := pending.size
          let pending := pending.push (tsSrc, {
            idx := gi
            scope := sc
            kwDepCheck? := d.kwDepCheck?
            requiresRetainsBase := requiresRetainsBase
            requiresGrantedIdx? := requiresGrantedIdx?
            setsGrantedIdx := hasSelf
            rem := d.rem
            addKw := d.addKw
            addStaticsRaw := if !isKwMode && needStaticsTs then d.addStatics else #[]
            addStatics :=
              if isKwMode || needStaticsTs || d.addStatics.isEmpty then #[]
              else d.addStatics.map (·, (0, 0))
            addTriggers := d.addTriggers
            addActivated := d.addActivated
            addWards := d.addWards
            addProwess := d.addProwess
            addMana := d.addMana
            addLantern := d.addLantern
          })
          match depth with
          | 0 => pending
          | depth' + 1 =>
            if hasSelf then
              grantedDeltas.foldl (fun p dl =>
                pushDeltaAux depth' p (.grantedOnTarget tsSrc) dl (.objects #[o.id]) false (some gi)) pending
            else pending
    let pushDelta (pending : Array (L6TsSource × Layer6UnifiedEntry)) (tsSrc : L6TsSource)
        (d : Layer6Delta) (sc : ObjectScope := .objects #[o.id])
        (requiresRetainsBase : Bool := false) (requiresGrantedIdx? : Option Nat := none) :
        Array (L6TsSource × Layer6UnifiedEntry) :=
      pushDeltaAux 3 pending tsSrc d sc requiresRetainsBase requiresGrantedIdx?
    Id.run do
      let mut pending : Array (L6TsSource × Layer6UnifiedEntry) := #[]
      -- 0. Own printed self statics gated on `retainsBase` in CR 613.7 / 613.8 order.
      for d in ownSelfDeltas do
        pending := pushDelta pending .base d (requiresRetainsBase := true)
      -- 1. All 15 CR 122.1b keyword counters (CR 613.7c), replicating cumulative counters.
      if trackKw && !o.status.counters.isEmpty then
        for (k, kw) in CounterKind.keywordCounters do
          let cnt := o.status.counterCount k
          if cnt > 0 then
            let kwArr := if kw.isCumulative then Array.replicate cnt kw else #[kw]
            pending := pending.push (.counter k, {
              idx := pending.size
              scope := .objects #[o.id]
              addKw := kwArr
              addTriggers := if isFull then expandedKeywordTriggers kwArr else #[]
              addProwess := if isFull then KeywordAbility.prowessCount kwArr else 0
            })
      if !isStackAb && (hasAnyStaticGrant || hasBoardRelL6) then
        let globalSimple := !hasStaticEff && !hasBoardBasicLandSet && !hasPeerStaticOrStrip
        if o.isOnBattlefield then
          -- 2. Attached Auras and Equipment at CR 613.7a / 613.7e timestamp (`max(attachmentTs, abTs)`).
          for att in oAttachments do
            let attBc := if hasCopy then g.baseCard att else att.printed
            let attSkip :=
              !hasAnyStaticGrant &&
                (att.status.faceDown || attBc.staticAbilities.isEmpty ||
                  !attBc.staticAbilities.any srcRelPred)
            if !attSkip then
              let attCtrl := g.controllerOf att |>.getD att.owner
              let attSimple := globalSimple && !att.status.faceDown && !attachedHostIds.contains att.id
              if attSimple then
                let attTcs := g.evalLayer3 att
                for ab0 in attBc.staticAbilities do
                  if srcRelPred ab0 then
                    let ab := if attTcs.isEmpty then ab0 else TextChange.applyStaticAbility attTcs ab0
                    if let some d := g.extractContinuousL6 att attCtrl o ab mode trackKw (some peerKwOf) (some peerHasKwExtra) then
                      pending := pushDelta pending (.attachBase att) d
              else
                let attStatics := peerStaticsWithTs att
                if !attStatics.isEmpty then
                  let attAttachTs := g.attachmentTimestamp att o.id
                  for (ab, abTs) in attStatics do
                    if srcRelPred ab then
                      if let some d := g.extractContinuousL6 att attCtrl o ab mode trackKw (some peerKwOf) (some peerHasKwExtra) then
                        pending := pushDelta pending (.fixed (maxTs attAttachTs abTs)) d
          -- 3. Peer battlefield permanents and command-zone emblems (CR 114.4 / 613.7a / 613.7d).
          for src in bf do
            if src.id != o.id && src.attachedTo != some o.id then
              let srcBc := if hasCopy then g.baseCard src else src.printed
              let srcSkip :=
                !hasAnyStaticGrant &&
                  (src.status.faceDown || srcBc.staticAbilities.isEmpty ||
                    !srcBc.staticAbilities.any (fun ab => !isAttachedHostStatic ab && srcRelPred ab))
              if !srcSkip then
                let srcCtrl := g.controllerOf src |>.getD src.owner
                let srcSimple := globalSimple && !src.status.faceDown && !attachedHostIds.contains src.id
                if srcSimple then
                  let srcTcs := g.evalLayer3 src
                  for ab0 in srcBc.staticAbilities do
                    if !isAttachedHostStatic ab0 && srcRelPred ab0 then
                      let ab := if srcTcs.isEmpty then ab0 else TextChange.applyStaticAbility srcTcs ab0
                      if let some d := g.extractContinuousL6 src srcCtrl o ab mode trackKw (some peerKwOf) (some peerHasKwExtra) then
                        pending := pushDelta pending (.peerBase src) d
                else
                  let srcStatics := peerStaticsWithTs src
                  for (ab, abTs) in srcStatics do
                    if srcRelPred ab then
                      if let some d := g.extractContinuousL6 src srcCtrl o ab mode trackKw (some peerKwOf) (some peerHasKwExtra) then
                        pending := pushDelta pending (.fixed abTs) d
          for emb in emblems do
            if emb.printed.staticAbilities.any srcRelPred then
              let srcCtrl := g.controllerOf emb |>.getD emb.owner
              for ab in emb.printed.staticAbilities do
                if srcRelPred ab then
                  if let some d := g.extractContinuousL6 emb srcCtrl o ab mode trackKw (some peerKwOf) (some peerHasKwExtra) then
                    pending := pushDelta pending (.objEntry emb) d
        else
          -- 3b. Non-battlefield non-stack-ability objects receiving abilities from battlefield
          -- statics and command-zone emblems, preserving granted timestamps (CR 114.4 / 613.7a).
          let zk := o.zone.kind
          for src in bf do
            let srcBc := if hasCopy then g.baseCard src else src.printed
            let srcSkip :=
              !hasAnyStaticGrant &&
                (src.status.faceDown || srcBc.staticAbilities.isEmpty ||
                  !srcBc.staticAbilities.any (fun ab => staticMayAffectZone zk ab && srcRelPred ab))
            if !srcSkip then
              let srcCtrl := g.controllerOf src |>.getD src.owner
              let srcSimple := globalSimple && !src.status.faceDown && !attachedHostIds.contains src.id
              if srcSimple then
                let srcTcs := g.evalLayer3 src
                for ab0 in srcBc.staticAbilities do
                  if staticMayAffectZone zk ab0 && srcRelPred ab0 then
                    let ab := if srcTcs.isEmpty then ab0 else TextChange.applyStaticAbility srcTcs ab0
                    if let some d := g.extractContinuousL6 src srcCtrl o ab mode trackKw (some peerKwOf) (some peerHasKwExtra) then
                      pending := pushDelta pending (.peerBase src) d
              else
                let srcStatics := peerStaticsWithTs src
                for (ab, abTs) in srcStatics do
                  if staticMayAffectZone zk ab && srcRelPred ab then
                    if let some d := g.extractContinuousL6 src srcCtrl o ab mode trackKw (some peerKwOf) (some peerHasKwExtra) then
                      pending := pushDelta pending (.fixed abTs) d
          for emb in emblems do
            if emb.printed.staticAbilities.any (fun ab => staticMayAffectZone zk ab && srcRelPred ab) then
              let srcCtrl := g.controllerOf emb |>.getD emb.owner
              for ab in emb.printed.staticAbilities do
                if staticMayAffectZone zk ab && srcRelPred ab then
                  if let some d := g.extractContinuousL6 emb srcCtrl o ab mode trackKw (some peerKwOf) (some peerHasKwExtra) then
                    pending := pushDelta pending (.objEntry emb) d
      -- 4. Active Layer 6 continuous effects and Emrakul colorless mana grants (CR 613.7b).
      if ls.hasAbilities || (isFull && ls.hasColorlessGrant) then
        for pos in [0:g.activeEffects.size] do
          let (eid, s) := g.activeEffects[pos]!
          match s with
          | .layered sc (.abilities add rem) d =>
            if (isFull || trackKw || rem == .all || !add.staticAbilities.isEmpty) &&
                g.durationActive d && g.effectPhasingAllows o eid sc d then
              let grantedStatics := add.staticAbilities
              let fsKw : Array KeywordAbility :=
                if trackKw && add.firstStrikeOnYourTurn && ctrl?.any g.isOnActiveTeam then
                  #[Keyword.firstStrike]
                else #[]
              let grantedDeltas : Array Layer6Delta :=
                if !o.isOnBattlefield || grantedStatics.isEmpty then #[]
                else
                  grantedStatics.filterMap fun ab =>
                    if srcRelPred ab then
                      g.extractContinuousL6 o oCtrl o ab mode trackKw (some peerKwOf) (some peerHasKwExtra)
                    else none
              let splitGrantedDeltas := !grantedDeltas.isEmpty
              let resolvedAddKw : Array KeywordAbility :=
                if !trackKw || add.keywords.isEmpty then #[]
                else if add.keywords.any isSourceBoundProtection then
                  let durSrcId? : Option ObjectId :=
                    match d with
                    | .whileSourceOnBattlefield sid
                    | .whileTapped sid
                    | .untilSourceLeaves sid
                    | .whileSourceHasCounter sid _
                    | .whileInZone sid _ => some sid
                    | _ => none
                  let grantorId? : Option ObjectId :=
                    ((g.effectCreatedInfo? eid).bind (fun (_, c) => oneShotCauseSourceId? c)).orElse
                      (fun _ => durSrcId?)
                  match grantorId?.bind g.damageSourceById? with
                  | some grantor => resolveProtectionKeywords grantor add.keywords (dropUnchosen := true)
                  | none => add.keywords.filter (!isSourceBoundProtection ·)
                else add.keywords
              let addKw := KeywordAbility.merge resolvedAddKw fsKw
              let mut grantIdx? : Option Nat := none
              if !isFull then
                let addAct :=
                  if trackKw then
                    (KeywordAbility.expandAll resolvedAddKw).activatedAbilities.filter (·.isEquip)
                  else #[]
                let addWards := if trackKw then KeywordAbility.wardCosts resolvedAddKw else #[]
                let keepStatics := !isKwMode && !grantedStatics.isEmpty
                if rem != .none || !addKw.isEmpty || keepStatics || !addAct.isEmpty ||
                    !addWards.isEmpty || splitGrantedDeltas then
                  let gi := pending.size
                  if splitGrantedDeltas then grantIdx? := some gi
                  pending := pending.push (.eff eid pos, {
                    idx := gi
                    scope := sc
                    setsGrantedIdx := splitGrantedDeltas
                    rem := rem
                    addKw := addKw
                    addStaticsRaw := if keepStatics && needStaticsTs then grantedStatics else #[]
                    addStatics :=
                      if !keepStatics || needStaticsTs then #[]
                      else grantedStatics.map (·, (0, 0))
                    addActivated := addAct
                    addWards := addWards
                  })
              else
                let grantedTrigs := add.triggeredAbilities ++ expandedKeywordTriggers resolvedAddKw
                let addAct := (KeywordAbility.expandAll resolvedAddKw).activatedAbilities
                let addWards := KeywordAbility.wardCosts resolvedAddKw
                let addProw := KeywordAbility.prowessCount resolvedAddKw
                if rem != .none || !addKw.isEmpty || !grantedStatics.isEmpty ||
                    !grantedTrigs.isEmpty || !addAct.isEmpty || !addWards.isEmpty ||
                    addProw > 0 || add.ironFistTapGrants > 0 || splitGrantedDeltas then
                  let gi := pending.size
                  if splitGrantedDeltas then grantIdx? := some gi
                  pending := pending.push (.eff eid pos, {
                    idx := gi
                    scope := sc
                    setsGrantedIdx := splitGrantedDeltas
                    rem := rem
                    addKw := addKw
                    addStaticsRaw := if needStaticsTs then grantedStatics else #[]
                    addStatics :=
                      if needStaticsTs || grantedStatics.isEmpty then #[]
                      else grantedStatics.map (·, (0, 0))
                    addTriggers := grantedTrigs
                    addActivated := addAct
                    addWards := addWards
                    addProwess := addProw
                    addIronFist := add.ironFistTapGrants
                  })
              if let some gi := grantIdx? then
                for dl in grantedDeltas do
                  pending := pushDelta pending (.grantedOnTarget (.eff eid pos)) dl (requiresGrantedIdx? := some gi)
          | .permission _ (.colorlessGrant landId _) d =>
            if isFull && o.isOnBattlefield && landId == o.id && g.durationActive d then
              pending := pending.push (.eff eid pos, {
                idx := pending.size
                scope := .objects #[o.id]
                addActivated := #[grantedColorlessTwoAct]
                addColorlessGrant := true
              })
          | _ => pure ()
      if pending.isEmpty then return initState
      if pending.size == 1 && !needStaticsTs then
        let e := pending[0]!.2
        if entryApplies initState e then return applyStep initState e
        else return initState
      let oObjTs := g.objectEntryTimestamp o
      let baseTs := if needStaticsTs then initBaseTs else (g.baseCardWithTs o).2
      let rec resolveTs : L6TsSource → Nat × Nat
        | .fixed t => t
        | .base => baseTs
        | .counter k => g.counterTimestamp o.id k
        | .attachBase att => maxTs (g.attachmentTimestamp att o.id) (g.baseCardWithTs att).2
        | .peerBase peer => (g.baseCardWithTs peer).2
        | .objEntry emb => g.objectEntryTimestamp emb
        | .eff eid pos => g.effectTimestamp eid pos
        | .grantedOnTarget inner => maxTs oObjTs (resolveTs inner)
      let raw : Array Layer6UnifiedEntry := pending.map fun (src, e) =>
        let ts := resolveTs src
        let statics :=
          if e.addStaticsRaw.isEmpty then e.addStatics
          else
            let grantTs := maxTs oObjTs ts
            e.addStaticsRaw.map (·, grantTs)
        { e with ts := ts, addStatics := statics }
      let sorted := raw.qsort fun a b =>
        if a.ts.1 != b.ts.1 then a.ts.1 < b.ts.1
        else if a.ts.2 != b.ts.2 then a.ts.2 < b.ts.2
        else a.idx < b.idx
      let mut rem := sorted
      let mut cur := initState
      for _ in [0:sorted.size] do
        let applicable := rem.filter (fun e => entryApplies cur e)
        if applicable.isEmpty then break
        let dependsOn (a b : Layer6UnifiedEntry) : Bool :=
          a.idx != b.idx &&
            entryApplies cur a != entryApplies (applyStep cur b) a
        let chosen :=
          (applicable.find? (fun a => !applicable.any (fun b => dependsOn a b))).getD applicable[0]!
        cur := applyStep cur chosen
        rem := rem.filter (fun e => e.idx != chosen.idx)
      return cur

/-- Evaluate `o`'s Layer 6 state without computing static-ability timestamps when
only triggers, activated abilities, wards, or flags are needed. -/
private def evalLayer6Fast (g : Game) (o : GameObject) : Layer6State :=
  evalLayer6Aux g false .full 2 o

/-- Evaluate `o`'s complete Layer 6 state including CR 613.7a static-ability
timestamps (CR 613.1f / 613.7 / 613.8). -/
def evalLayer6 (g : Game) (o : GameObject) : Layer6State :=
  evalLayer6Aux g true .full 2 o

/-- Evaluated static abilities of `o` in Layer 6 (CR 613.1f / 613.7 / 613.8). -/
def staticAbilities (g : Game) (o : GameObject) : Array StaticAbility :=
  (evalLayer6Aux g false .statics 2 o).staticsWithTs.map Prod.fst

/-- Whether `o` currently has hexproof and indestructible from a Saga lore-threshold
static ability (Tom Bombadil, CR 604.2 / 613.1f). -/
def loreThresholdProtection (g : Game) (o : GameObject) : Bool :=
  match g.controllerOf o with
  | none => false
  | some p =>
    (g.staticAbilities o).any fun
      | .continuous (some (.cmp .ge (.aggregate .sum (.counterCount (some .lore))
            (.inZones .battlefield (.all #[.hasSubtype (.literal .saga), .controlledBy .you]))) (.const n))) sc _ =>
        StaticAbility.isScopeSelf sc && g.loreAmongSagas p ≥ n.toNat
      | _ => false

/-- Whether `o`'s base/printed abilities still apply after Layer 6 ability
removals in CR 613.7 / 613.8 order (CR 613.1f). -/
def retainsPrintedAbilities (g : Game) (o : GameObject) : Bool :=
  (evalLayer6Aux g false .statics 2 o).retainsBase

/-- Evaluated keywords of `o` in Layer 6 (CR 613.1f / 613.7 / 613.8). -/
def currentKeywords (g : Game) (o : GameObject) : Array KeywordAbility :=
  (evalLayer6Aux g false .keywords 2 o).kw

@[inline] def effectiveKeywords (g : Game) (o : GameObject) : Array KeywordAbility :=
  g.currentKeywords o

/-- Whether `o` matches `scope` using evaluated Layer 2, Layer 4, and Layer 6
characteristics (CR 611.2b–c / 611.3 / 613.8). -/
def scopeMatches (g : Game) (scope : ObjectScope) (o : GameObject)
    (eid? : Option EffectId := none) (dur? : Option EffectDuration := none) : Bool :=
  let phasingOk : Bool :=
    match eid?, dur? with
    | some eid, some d => g.effectPhasingAllows o eid scope d
    | _, _ => true
  match scope with
  | .objects ids => ids.contains o.id
  | .creaturesControlledBy p =>
    phasingOk && o.isOnBattlefield && g.controlledBy o p && g.isCreature o
  | .creaturesWithout kw =>
    phasingOk && o.isOnBattlefield && g.isCreature o &&
      let curKw := g.currentKeywords o
      kw.any (fun k => !curKw.contains k)
  | .permanentsOfSubtype p s =>
    phasingOk && o.isOnBattlefield && g.controlledBy o p && g.hasSubtype o s

/-- True when `o` currently has `SimpleKeyword` `sk` in Layer 6 (CR 613.1f). -/
def hasSimpleKeyword (g : Game) (o : GameObject) (sk : SimpleKeyword) : Bool :=
  KeywordAbility.hasSimple (g.currentKeywords o) sk

/-- True when any current keyword on `o` in Layer 6 satisfies `pred` (CR 613.1f). -/
def hasKeyword (g : Game) (o : GameObject) (pred : KeywordAbility → Bool) : Bool :=
  (g.currentKeywords o).any pred

def hasHaste (g : Game) (o : GameObject) : Bool :=
  g.hasSimpleKeyword o .haste

def hasShadow (g : Game) (o : GameObject) : Bool :=
  g.hasSimpleKeyword o .shadow

def hasVigilance (g : Game) (o : GameObject) : Bool :=
  g.hasSimpleKeyword o .vigilance

def hasFlying (g : Game) (o : GameObject) : Bool :=
  g.hasSimpleKeyword o .flying

def hasFirstStrike (g : Game) (o : GameObject) : Bool :=
  let kw := g.currentKeywords o
  KeywordAbility.hasSimple kw .firstStrike || KeywordAbility.hasSimple kw .doubleStrike

def hasDoubleStrike (g : Game) (o : GameObject) : Bool :=
  g.hasSimpleKeyword o .doubleStrike

def hasIslandwalk (g : Game) (o : GameObject) : Bool :=
  (g.currentKeywords o).any (· == Keyword.islandwalk)

def hasHexproof (g : Game) (o : GameObject) : Bool :=
  KeywordAbility.hasHexproof (g.currentKeywords o)

def hasShroud (g : Game) (o : GameObject) : Bool :=
  g.hasSimpleKeyword o .shroud

def hasFear (g : Game) (o : GameObject) : Bool :=
  g.hasSimpleKeyword o .fear

def hasRebound (g : Game) (o : GameObject) : Bool :=
  g.hasSimpleKeyword o .rebound

def hasDeathtouch (g : Game) (o : GameObject) : Bool :=
  g.hasSimpleKeyword o .deathtouch

def hasIndestructible (g : Game) (o : GameObject) : Bool :=
  g.hasSimpleKeyword o .indestructible

def hasTrample (g : Game) (o : GameObject) : Bool :=
  g.hasSimpleKeyword o .trample

def hasLifelink (g : Game) (o : GameObject) : Bool :=
  g.hasSimpleKeyword o .lifelink

def hasMenace (g : Game) (o : GameObject) : Bool :=
  g.hasSimpleKeyword o .menace

def hasReach (g : Game) (o : GameObject) : Bool :=
  g.hasSimpleKeyword o .reach

def hasDefender (g : Game) (o : GameObject) : Bool :=
  g.hasSimpleKeyword o .defender

def hasDecayed (g : Game) (o : GameObject) : Bool :=
  g.hasSimpleKeyword o .decayed

def hasExalted (g : Game) (o : GameObject) : Bool :=
  g.hasSimpleKeyword o .exalted

def hasFlash (g : Game) (o : GameObject) : Bool :=
  g.hasSimpleKeyword o .flash

def hasChangeling (g : Game) (o : GameObject) : Bool :=
  g.hasSimpleKeyword o .changeling

def hasStoried (g : Game) (o : GameObject) : Bool :=
  g.hasSimpleKeyword o .storied

def hasAscend (g : Game) (o : GameObject) : Bool :=
  g.hasSimpleKeyword o .ascend

def hasSplitSecond (g : Game) (o : GameObject) : Bool :=
  g.hasSimpleKeyword o .splitSecond

def hasConvoke (g : Game) (o : GameObject) : Bool :=
  g.hasSimpleKeyword o .convoke

/-- True when summoning sickness currently prevents `o` from attacking or
paying a `{T}` cost (CR 302.6), using Layer 4 `isCreature`, authoritative
`o.status.summoningSick` maintained across Layer 2 control changes, and Layer 6 `hasHaste`. -/
def hasSummoningSickness (g : Game) (o : GameObject) : Bool :=
  o.isOnBattlefield && g.isCreature o && !g.hasHaste o && o.status.summoningSick

/-- Evaluated triggered abilities of `o` in Layer 6 (CR 613.1f / 613.7 / 613.8). -/
def triggeredAbilities (g : Game) (o : GameObject) : Array TriggeredAbility :=
  (g.evalLayer6Fast o).triggers

/-- Greatest chapter number among the Layer-6 chapter abilities currently on `o`
(CR 715.2d / 613.1f). Returns `0` when `o` has no chapter abilities (including
after Layer-6 ability removal or while face down). -/
def finalChapterNumber (g : Game) (o : GameObject) : Nat :=
  TriggeredAbility.finalChapterNumberOf (g.triggeredAbilities o)

/-- Prowess triggers of `o`, one for each instance evaluated in Layer 6
timestamp order (CR 613.1f / 613.7 / 702.108). -/
def prowessTriggers (g : Game) (o : GameObject) : Array TriggeredAbility :=
  if !o.isOnBattlefield && !o.isLkiSnapshot then #[]
  else
    let cnt := (g.evalLayer6Fast o).prowessCount
    if cnt == 0 then #[]
    else
      Array.replicate cnt (TriggeredAbility.ofPattern .youCastNoncreature
        (Instruction.pumpFixed .this 1 1))

/-- Number of Iron Fist tap abilities currently granted to `o` in Layer 6. -/
def ironFistTapGrants (g : Game) (o : GameObject) : Nat :=
  if o.isLkiSnapshot then
    (o.lkiLayer6.map (·.ironFistTapGrants)).getD 0
  else if !g.layerSummary.hasIronFist then 0
  else (g.evalLayer6Fast o).ironFistCount

/-- Printed and granted ward costs currently on `o` in Layer 6 (CR 613.1f / 702.21). -/
def wardCostsOn (g : Game) (o : GameObject) : Array CostSpec :=
  (evalLayer6Aux g false .keywords 2 o).wards

/-- Append face-down turn-face-up special actions (morph / manifest, CR 702.37e / 701.40b)
and normalize Equip target effects on Layer-6 activated abilities `l6Activated`. -/
def finishActivatedAbilities (g : Game) (o : GameObject)
    (l6Activated : Array ActivatedAbility) : Array ActivatedAbility :=
  let normalizeEquip (ab : ActivatedAbility) : ActivatedAbility :=
    if ab.effect == Effect.attachToTargetCreatureYouControl &&
        (ab.equipSubtype?.isSome || ab.isEquipWorthy) then
      { ab with effect := Effect.equipEffect ab.equipSubtype? ab.isEquipWorthy }
    else ab
  let raw :=
    if o.isLkiSnapshot || !isFaceDownMasked o then l6Activated
    else
      let faceUpAbs : Array ActivatedAbility :=
        if o.isOnBattlefield then
          let unmasked := g.unmaskedCopiableValues o
          let morphAb :=
            match unmasked.morphCost? with
            | some cost =>
              #[{ effect := { body := .permanent (.turnFaceUp .this) }
                  cost := cost }]
            | none => #[]
          -- CR 701.40b: A manifested creature card can be turned face up by paying its mana cost.
          let manifestAb :=
            if o.status.manifested && unmasked.types.contains .creature && !unmasked.manaCost.symbols.isEmpty then
              #[{ effect := { body := .permanent (.turnFaceUp .this) }
                  cost := CostSpec.ofMana unmasked.manaCost }]
            else #[]
          morphAb ++ manifestAb
        else #[]
      faceUpAbs ++ l6Activated
  if raw.any (fun ab => ab.effect == Effect.attachToTargetCreatureYouControl &&
      (ab.equipSubtype?.isSome || ab.isEquipWorthy)) then
    raw.map normalizeEquip
  else raw

/-- Activated abilities of `o` evaluated in Layer 6 (plus special-action morph
turn-face-up when `o.status.faceDown`, CR 613.1f / 702.37e). Includes CR 305.6
intrinsic basic-land mana abilities and Layer-6 granted mana abilities. -/
def activatedAbilitiesOf (g : Game) (o : GameObject) : Array ActivatedAbility :=
  g.finishActivatedAbilities o (g.evalLayer6Fast o).activated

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

def controlChanged (g : Game) (o : GameObject) : Bool :=
  if !o.isBattlefieldObject then false
  else
    let defCtrl := o.defaultController.getD o.owner
    o.status.controlChanged ||
      g.controllerOf o != some defCtrl ||
      (o.controller.isSome && o.controller != some defCtrl) ||
      !(g.appliedControlEffectIds o).isEmpty

/-- Hidden Lair's colored add ability: this land entered this turn, or you
control a basic land. -/
def canUseEnteredOrBasicAdd (g : Game) (o : GameObject) : Bool :=
  g.loggedEntered o.id ||
    match g.controllerOf o with
    | some p => g.controlsBasicLand p
    | none => false

/-- Mana types granted to `o` (`{T}: Add`) evaluated in Layer 6 (CR 605.1a / 613.1f). -/
def grantedManaAbilities (g : Game) (o : GameObject) : Array ManaType :=
  if !o.isOnBattlefield || o.isLkiSnapshot then #[] else (g.evalLayer6Fast o).manaGrants

/-- Whether `o` is a battlefield land with an active Chromatic Lantern mana grant in Layer 6. -/
def landHasLanternGrant (g : Game) (o : GameObject) : Bool :=
  if !o.isOnBattlefield || o.isLkiSnapshot || !g.isLand o then false
  else
    let isLanternStatic : StaticAbility → Bool
      | .continuous _ sc mod =>
        sc == StaticAbility.scopeLandsYouControl &&
          mod.flatten.any (fun | .grantActivated abs => abs.any (·.isManaAbility) | _ => false)
      | _ => false
    let ls := g.layerSummary
    let hasGrantedLantern :=
      ls.hasGrantedStaticAbilities && g.activeEffects.any fun (_, s) =>
        match s with
        | .layered _ (.abilities add _) d =>
          g.durationActive d && add.staticAbilities.any isLanternStatic
        | _ => false
    if !hasGrantedLantern && !g.hasPeerOrEmblemStaticLayer6 o isLanternStatic (some ls.hasCopy) then
      false
    else (g.evalLayer6Fast o).lanternGrant

/-- Whether `p` controls a permanent with storied in Layer 6. -/
def controlsStoried (g : Game) (p : PlayerId) : Bool :=
  (g.permanentsOf p).any (fun o => g.hasStoried o)

/-- Whether `p` controls a permanent with ascend in Layer 6 (CR 702.131b). -/
def controlsAscend (g : Game) (p : PlayerId) : Bool :=
  (g.permanentsOf p).any (fun o => g.hasAscend o)

/-- Apply `f` to each living opponent of `controller`. -/
def forEachOpponent (g : Game) (controller : PlayerId) (f : Game → PlayerId → Game) :
    Game :=
  g.livingOpponents controller |>.foldl (fun g pl => f g pl.id) g

/-- Player targets for every member of `ps` who does not have protection
from everything. -/
def playerTargets (g : Game) (ps : Array Player) : Array Target :=
  ps.filter (fun pl => !(g.protectionFromEverything pl.id)) |>.map (fun pl =>
    Target.player pl.id)

/-- Whether `id` (or the spell it resolved from, CR 400.7d) was cast and is not an uncast stack copy (CR 707.10 / 707.12). -/
def wasCast (g : Game) (id : ObjectId) : Bool :=
  GameEvent.wasCast g.events id

/-- Whether `id` (or the spell it resolved from, CR 400.7d) was cast from a graveyard. -/
def castFromGraveyard (g : Game) (id : ObjectId) : Bool :=
  GameEvent.castFromGraveyard g.events id

/-- Whether `id` (or the spell it resolved from, CR 400.7d) was cast from a hand. -/
def castFromHand (g : Game) (id : ObjectId) : Bool :=
  GameEvent.castFromHand g.events id

/-- Whether `id` was proposed as a prepared spell copy (`way == .alternative "prepare"`). -/
def isPreparedSpell (g : Game) (id : ObjectId) : Bool :=
  GameEvent.isPreparedSpell g.events id

/-- Whether `id` was kicked (or copied from a kicked spell, CR 707.10 / 400.7d). -/
def wasKicked (g : Game) (id : ObjectId) : Bool :=
  GameEvent.wasKicked g.events id

/-- Opponent promised a gift when `id` was cast (or copied, CR 707.10 / 400.7d). -/
def giftPromisedTo? (g : Game) (id : ObjectId) : Option PlayerId :=
  GameEvent.giftPromisedTo? g.events id

/-- Whether `id` was cast using teamwork (or copied from a teamwork spell, CR 707.10 / 400.7d). -/
def teamworkPaid (g : Game) (id : ObjectId) : Bool :=
  GameEvent.teamwork g.events id

/-- Whether `id` was cast for its sneak cost (or copied from a sneak spell, CR 707.10 / 400.7d). -/
def sneakPaid (g : Game) (id : ObjectId) : Bool :=
  (GameEvent.sneakAttackTarget? g.events id).isSome

/-- Attack target of the creature returned to pay `id`'s sneak cost (CR 508.4 / 707.10). -/
def sneakAttackTarget? (g : Game) (id : ObjectId) : Option AttackTarget :=
  (GameEvent.sneakAttackTarget? g.events id).join

/-- Defending player of the creature returned to pay `id`'s sneak cost. -/
def sneakAttackWhom? (g : Game) (id : ObjectId) : Option PlayerId :=
  match g.sneakAttackTarget? id with
  | some (.player p) => some p
  | _ => none

/-- Whether mana from a Treasure was spent to cast `id` (CR 106.6 / 400.7d / 707.10 / 707.12). -/
def treasureManaSpent (g : Game) (id : ObjectId) : Bool :=
  if !g.wasCast id then false
  else
    let spellId := GameEvent.stackSpellIdOf g.events id
    if GameEvent.isUncastStackCopy g.events spellId || GameEvent.isUncastStackCopy g.events id then false
    else GameEvent.treasureManaSpentOn g.events spellId

/-- Cards exiled from a graveyard to pay the boast activation cost of `abilityId` (MSH 227). -/
def boastExiledOf (g : Game) (abilityId : ObjectId) : Array ObjectId :=
  GameEvent.boastExiledOf g.events abilityId

/-- Whether a first-strike combat damage step has completed in the current
combat phase (CR 510.4 / 702.7b), derived from `TurnEvent.extraStepAdded .combatDamage .afterCurrent`. -/
def firstStrikeDamageDone (g : Game) : Bool :=
  Id.run do
    let mut i := g.events.size
    while i > 0 do
      i := i - 1
      match g.events[i]!.change with
      | .rules (.turn (.extraStepAdded .combatDamage .afterCurrent)) =>
        return true
      | .rules (.turn (.phaseBegan _))
      | .rules (.turn (.phaseEnded _))
      | .rules (.turn (.turnBegan _ _))
      | .rules (.turn (.turnEnded _)) =>
        return false
      | _ => pure ()
    return false

/-- Whether the second (regular) combat damage step added by CR 510.4 / 702.7b
has not yet begun in the current combat phase. -/
def pendingRegularCombatDamage (g : Game) : Bool :=
  Id.run do
    let mut i := g.events.size
    while i > 0 do
      i := i - 1
      match g.events[i]!.change with
      | .rules (.turn (.extraStepAdded .combatDamage .afterCurrent)) =>
        return true
      | .rules (.turn (.stepBegan .combatDamage _))
      | .rules (.turn (.phaseBegan _))
      | .rules (.turn (.phaseEnded _))
      | .rules (.turn (.turnBegan _ _))
      | .rules (.turn (.turnEnded _)) =>
        return false
      | _ => pure ()
    return false

/-- Creatures that assigned combat damage in the first-strike combat damage step
of the current combat phase, once that step's deal has completed (CR 702.7b). -/
def firstStrikeAssignedThisCombat (g : Game) : Array ObjectId :=
  if !g.firstStrikeDamageDone then #[]
  else Id.run do
    let mut out : Array ObjectId := #[]
    let mut i := g.events.size
    while i > 0 do
      i := i - 1
      match g.events[i]!.change with
      | .rules (.combat (.damageAssigned true _ batch)) =>
        for a in batch do
          if !out.contains a.source then
            out := out.push a.source
      | .rules (.turn (.phaseBegan _))
      | .rules (.turn (.phaseEnded _))
      | .rules (.turn (.turnBegan _ _))
      | .rules (.turn (.turnEnded _)) =>
        return out
      | _ => pure ()
    return out

/-- Whether `CombatEvent.damageAssigned (firstStrike := true)` was recorded in
the current step. -/
def hasFirstStrikeAssignmentInCurrentStep (g : Game) : Bool :=
  Id.run do
    let mut i := g.events.size
    while i > 0 do
      i := i - 1
      match g.events[i]!.change with
      | .rules (.combat (.damageAssigned true _ _)) =>
        return true
      | .rules (.turn (.stepBegan _ _))
      | .rules (.turn (.stepEnded _))
      | .rules (.turn (.phaseBegan _))
      | .rules (.turn (.phaseEnded _))
      | .rules (.turn (.turnBegan _ _))
      | .rules (.turn (.turnEnded _)) =>
        return false
      | _ => pure ()
    return false

/-- Whether `srcId` has (or last had on the battlefield before leaving or phasing
out, CR 106.6 / 608.2h / 702.26b / 707.2) Path of Ancestry's mana-spent
commander creature-type scry trigger. -/
def isAncestrySourceId (g : Game) (srcId : ObjectId) : Bool :=
  let fromBattlefieldLki : Bool :=
    (g.lastKnownBefore? srcId).any (fun snap =>
      snap.zone == .battlefield && snap.triggeredAbilities.any (·.isManaSpentCastScry))
  match g.findLiveSourceObject? srcId with
  | some l =>
    if l.isOnBattlefield then
      (g.triggeredAbilities l).any (·.isManaSpentCastScry)
    else
      fromBattlefieldLki
  | none =>
    fromBattlefieldLki

/-- Whether mana produced by a permanent with Path of Ancestry's
mana-spent commander creature-type scry trigger was spent to cast `spellId`,
resolving `ManaUnit.source` on the battlefield or via its pre-departure /
pre-phase-out battlefield LKI (CR 106.6 / 608.2h / 702.26b / 707.2). -/
def ancestryManaSpentOn (g : Game) (spellId : ObjectId) : Bool :=
  let preCast := g.events.extract 0 (GameEvent.castEventBound g.events spellId)
  preCast.any fun e =>
    match e.change, e.cause? with
    | .rules (.player (.manaSpent _ units forObj)), some (.costPayment .mana _ oid?) =>
      (forObj == some spellId || oid? == some spellId) &&
        units.any (fun u => u.source.any g.isAncestrySourceId)
    | .rules (.player (.manaSpent _ units forObj)), _ =>
      forObj == some spellId && units.any (fun u => u.source.any g.isAncestrySourceId)
    | _, _ => false

/-- Last-known power for `id`: stack entry parameter if `id` is on the stack, or else `before.power` from `ZoneEvent.moved` (CR 113.7a / 608.2h). -/
def lastKnownPowerOf? (g : Game) (id : ObjectId) : Option Int :=
  ((g.stack.find? (·.objectId == id)).bind (·.lastKnownPower)).orElse
    (fun _ => (g.lastKnownBefore? id).bind (·.power))

/-- Last-known toughness for `id`: stack entry parameter if `id` is on the stack, or else `before.toughness` from `ZoneEvent.moved` (CR 113.7a / 608.2h). -/
def lastKnownToughnessOf? (g : Game) (id : ObjectId) : Option Int :=
  ((g.stack.find? (·.objectId == id)).bind (·.lastKnownToughness)).orElse
    (fun _ => (g.lastKnownBefore? id).bind (·.toughness))

/-- Player who must declare blockers now. -/
def currentBlockersPlayer (g : Game) : PlayerId :=
  g.defendingPlayer

/-- Legal attack destination: a living opponent of `p` (CR 508.1). Omitted
means the next opponent in turn order. -/
def resolveAttackDestination (g : Game) (p : PlayerId) (defender : Option PlayerId) :
    Except String PlayerId :=
  match defender with
  | none =>
    let d := g.opponent p
    if d == p || !g.stillInGame d || !(g.livingOpponents p).any (fun pl => pl.id == d) then
      throw "no living opponent to attack"
    else .ok d
  | some d =>
    if d == p then throw "cannot attack yourself"
    else if !g.stillInGame d then throw s!"{(g.player d).name} has already lost"
    else if !(g.livingOpponents p).any (fun pl => pl.id == d) then
      throw s!"{(g.player d).name} is not an opponent"
    else .ok d

def nextLiving (g : Game) (p : PlayerId) : PlayerId :=
  let n := g.players.size
  Id.run do
    for k in [1:n+1] do
      let q : PlayerId := ⟨(p.idx + k) % n⟩
      if g.stillInGame q then
        return q
    return p

/-- Player who receives priority in place of `p` when `p` has left (CR 800.4j). -/
def priorityInstead (g : Game) (p : PlayerId) : PlayerId :=
  if !g.stillInGame p then g.nextLiving p else p

/-- Player slated to receive priority once current tasks/pauses finish, derived
from the nearest `.driver (.receivePriority p _)` frame on `g.tasks` (CR 117.3 / 800.4j). -/
def pendingPriority (g : Game) : Option PlayerId :=
  g.tasks.findSomeRev? fun
    | .driver (.receivePriority p _) => some (g.priorityInstead p)
    | _ => none

/-- How many creatures `p` currently controls. -/
def countCreaturesControlledBy (g : Game) (p : PlayerId) : Nat :=
  (g.creaturesControlledBy p).size

/-- How many artifacts `p` currently controls (evaluated after Layer 4). -/
def countArtifactsControlledBy (g : Game) (p : PlayerId) : Nat :=
  (g.permanentsOf p).filter (g.isArtifact ·) |>.size

/-- Artifacts on the battlefield controlled by a living opponent of `controller` (after Layer 2 & Layer 4). -/
def countOpponentArtifacts (g : Game) (controller : PlayerId) : Nat :=
  g.battlefield.filter (fun o =>
    g.isArtifact o && (g.controllerOf o).any (g.isLivingOpponentOf controller ·)) |>.size

/-- Active player-controlling effect controlling `whose` (latest wins, CR 613.7 /
724.5; in Two-Headed Giant, controlling a player also controls their teammate,
CR 810 / MSH 236). -/
def controllingPlayerOf? (g : Game) (whose : PlayerId) : Option PlayerId :=
  g.activeEffects.foldl (fun acc (eid, s) =>
    match s with
    | .playerRule you (.controlsPlayer them onNextTurn) d =>
      let inWindow := !onNextTurn || (g.hasTurnBegunSince eid them && !g.hasTurnAfterBegunSince eid them)
      if g.durationActive d && inWindow &&
          you.idx < g.players.size && g.stillInGame you &&
          (them == whose || g.areTeammates them whose) then
        some you
      else acc
    | _ => acc) none

/-- Whether `you` currently control `them`. In Two-Headed Giant, controlling
a player also controls their teammate (MSH 236). -/
def controlsPlayer (g : Game) (you them : PlayerId) : Bool :=
  g.controllingPlayerOf? them == some you

/-- Resources used to pay `actingAs`'s costs: always that player's, even if
another player is making the choices (MSH 346). -/
def resourcesFor (g : Game) (actingAs : PlayerId) : PlayerId :=
  let _ := g
  actingAs

/-- You still make your own choices while controlling another player
(MSH 334) and you make all of that player's choices (MSH 336). -/
def decidesFor (g : Game) (actor whose : PlayerId) : Bool :=
  match g.controllingPlayerOf? whose with
  | some you => actor == you
  | none => actor == whose

/-- You can see everything the controlled player can see (MSH 335). -/
def canSeeAs (g : Game) (viewer whose : PlayerId) : Bool :=
  viewer == whose || g.controlsPlayer viewer whose

/-- Cards in `whose` hand that `viewer` may look at. -/
def visibleHand (g : Game) (viewer whose : PlayerId) : Array GameObject :=
  if g.canSeeAs viewer whose then
    (g.player whose).hand.filterMap (fun id => g.findObject? id)
  else #[]

/-- Controlling a player does not let you look at their sideboard
(MSH 349). -/
def canLookAtSideboard (_g : Game) (viewer whose : PlayerId) : Bool :=
  viewer == whose

/-- You cannot have a player you're controlling choose a card from
outside the game (CR 724.5b; MSH 349). -/
def canChooseOutsideGame (_g : Game) (actor whose : PlayerId) : Bool :=
  actor == whose

/-- Tournament-rule decisions stay with the actual player (CR 724.5; MSH 350). -/
def canMakeTournamentDecision (_g : Game) (actor whose : PlayerId) : Bool :=
  actor == whose

/-- You cannot make illegal choices for a player you control (MSH 351). -/
def canMakeIllegalDecision (_g : Game) (_actor _whose : PlayerId) : Bool :=
  false

/-- The controlling player cannot concede for the controlled player
(MSH 352). That player may still concede. -/
def canConcedeAs (_g : Game) (actor whose : PlayerId) : Bool :=
  actor == whose

/-- Last-known `CounterBag` of `id` when it left the battlefield, read from
`ZoneEvent.moved` in `g.events` (CR 113.7a / 608.2h). -/
def lastKnownCounters (g : Game) (id : ObjectId) : CounterBag :=
  match g.lastKnownBefore? id with
  | some before => before.counters
  | none => #[]

/-- Player putting counters: the resolving spell or ability's controller,
or `fallback` when none is resolving. -/
def counterPutter (g : Game) (fallback : Option PlayerId) : Option PlayerId :=
  (((g.resolvingSpell.orElse (fun _ => g.resolvingAbility)).bind g.findObject?).bind
    (g.controllerOf ·))
    |>.orElse (fun _ => g.currentResolvingContext?.bind Prod.snd)
    |>.orElse (fun _ => fallback)

/-- Living players in APNAP order (CR 101.4 / 805.6–7), with all living members
of the active team (in seat order starting from the active team's first seat)
preceding nonactive teams in turn order. -/
def apnapPlayers (g : Game) : Array PlayerId :=
  let n := g.players.size
  if n == 0 then #[]
  else Id.run do
    let firstActiveSeat := (g.teamMembers g.activePlayer)[0]?.getD g.activePlayer
    let start := firstActiveSeat.idx % n
    let mut seen : Array PlayerId := #[]
    let mut out : Array PlayerId := #[]
    for offset in [0:n] do
      let pid : PlayerId := ⟨(start + offset) % n⟩
      if !seen.contains pid then
        for m in g.teamMembers pid do
          seen := seen.push m
          if g.stillInGame m then
            out := out.push m
    return out

/-- Wrap `cause` in `EventCause.replaced id orig` when replacement or prevention
effect `id` applies (CR 614.6 / 615.6). Preserves batch/resolving-context cause
upgrade when `cause` is `none`, without minting an `EffectId` until the event is
recorded (or falling back to `defaultCause` outside resolution). -/
def wrapReplacedCause (g : Game) (id : ReplacementId) (cause : Option EventCause)
    (defaultActor : Option PlayerId := none)
    (defaultCause : EventCause := .gameRule .continuousEffect) : Option EventCause :=
  some (.replaced id (g.resolveOptionalCause cause (fallbackCtrl := defaultActor) (defaultCause := defaultCause)))

/-- Whether two replacement/prevention effects in the same CR 616.1a–e tier
produce an identical outcome regardless of application order, so the engine
can apply either first without pausing for `Pending.chooseReplacement` when no
explicit `g.replacementOrder` preference is set. -/
def replacementPairCommutes (a b : ReplacementOrPrevention) : Bool :=
  let isTapOrCounter616e : ReplacementKind → Bool
    | .entersTappedSelf _
    | .entersTappedDeclinePayLife _ | .entersUntappedPayLife ..
    | .entersTappedDeclineBehold _ | .entersUntappedBehold ..
    | .entersTappedDeclineRevealHand _ | .entersUntappedRevealHand ..
    | .entersWithCountersSelf .. | .entersWithExtraCounters .. => true
    | _ => false
  let isChoose616e : ReplacementKind → Bool
    | .asEntersChooseColor .. | .asEntersChooseCreatureType ..
    | .asEntersChooseOdd .. | .asEntersChooseCardName ..
    | .asEntersChooseCardType .. | .asEntersChooseAnchor ..
    | .asEntersChooseNumber .. => true
    | _ => false
  let isTap616e : ReplacementKind → Bool
    | .entersTappedSelf _
    | .entersTappedDeclinePayLife _ | .entersUntappedPayLife ..
    | .entersTappedDeclineBehold _ | .entersUntappedBehold ..
    | .entersTappedDeclineRevealHand _ | .entersUntappedRevealHand .. => true
    | _ => false
  let isCounter616e : ReplacementKind → Bool
    | .entersWithCountersSelf .. | .entersWithExtraCounters .. => true
    | _ => false
  match a, b with
  | .replacement sa, .replacement sb =>
    if (isTapOrCounter616e sa.kind && isChoose616e sb.kind) ||
        (isChoose616e sa.kind && isTapOrCounter616e sb.kind) ||
        (isTap616e sa.kind && isCounter616e sb.kind) ||
        (isCounter616e sa.kind && isTap616e sb.kind) then
      true
    else
      match sa.kind, sb.kind with
      | .entersTappedSelf _, .entersTappedSelf _
      | .entersTappedSelf _, .entersUntappedPayLife ..
      | .entersUntappedPayLife .., .entersTappedSelf _
      | .entersTappedSelf _, .entersTappedDeclinePayLife _
      | .entersTappedDeclinePayLife _, .entersTappedSelf _
      | .entersTappedSelf _, .entersUntappedBehold ..
      | .entersUntappedBehold .., .entersTappedSelf _
      | .entersTappedSelf _, .entersTappedDeclineBehold _
      | .entersTappedDeclineBehold _, .entersTappedSelf _
      | .entersTappedSelf _, .entersUntappedRevealHand ..
      | .entersUntappedRevealHand .., .entersTappedSelf _
      | .entersTappedSelf _, .entersTappedDeclineRevealHand _
      | .entersTappedDeclineRevealHand _, .entersTappedSelf _ => true
      | .entersWithCountersSelf _ ka _, .entersWithCountersSelf _ kb _ => ka != kb
      | .entersWithCountersSelf .., .entersWithExtraCounters ..
      | .entersWithExtraCounters .., .entersWithCountersSelf .. => true
      | .entersWithExtraCounters _ ka na, .entersWithExtraCounters _ kb nb => ka != kb || na == nb
      | .modifyCountersPut _ ka addA multA _ _, .modifyCountersPut _ kb addB multB _ _ =>
        (ka.isSome && kb.isSome && ka != kb) ||
        (multA == 1 && multB == 1) || (addA == 0 && addB == 0)
      | .addNoncombatDamage _ _, .addNoncombatDamage _ _ => true
      | .multiplyDamage _ _, .multiplyDamage _ _ => true
      | .modifyLifeGain _ addA multA, .modifyLifeGain _ addB multB =>
        (multA == 1 && multB == 1) || (addA == 0 && addB == 0)
      | .replaceDraw _ fA exA, .replaceDraw _ fB exB => fA == fB && exA == exB
      | .extraDrawOnConnive _ _, .extraDrawOnConnive _ _ => true
      | .createExtraTokenWithFood _ extraA _ predA, .createExtraTokenWithFood _ extraB _ predB =>
        predA == .hasSubtype (.literal .food) && predB == .hasSubtype (.literal .food) &&
          !extraA.subtypes.contains "Food" && !extraB.subtypes.contains "Food"
      | .multiplyTokenCreation _ _, .multiplyTokenCreation _ _ => true
      | .createExtraTokenWithFood _ _ _ _, .multiplyTokenCreation _ _
      | .multiplyTokenCreation _ _, .createExtraTokenWithFood _ _ _ _ => true
      | .artifactTokensBecome _ _ _, .multiplyTokenCreation _ _
      | .multiplyTokenCreation _ _, .artifactTokensBecome _ _ _ => true
      | _, _ => false
  | .prevention pa, .replacement sb =>
    match pa.kind, sb.kind with
    | .shieldCounterPreventDamage _, _ => false
    | _, .addNoncombatDamage _ _ | _, .multiplyDamage _ _ => true
    | _, _ => false
  | .prevention pa, .prevention pb =>
    match pa.kind, pb.kind with
    | .shieldCounterPreventDamage _, _ | _, .shieldCounterPreventDamage _ => false
    | _, _ => true
  | .replacement sa, .prevention pb =>
    match sa.kind, pb.kind with
    | _, .shieldCounterPreventDamage _ => false
    | .addNoncombatDamage _ _, _ | .multiplyDamage _ _, _ => true
    | _, _ => false

private def poolAllCommute (pool : Array ReplacementCandidate) : Bool :=
  Id.run do
    for i in [0:pool.size] do
      for j in [i+1:pool.size] do
        if !replacementPairCommutes pool[i]!.spec pool[j]!.spec then
          return false
    return true

/-- Selection outcome of one step in the CR 616.1 replacement/prevention loop. -/
inductive ReplacementSelection where
  /-- No unapplied candidate remains. -/
  | none
  /-- `candidate` is selected; `remainingOrder` has consumed `candidate.id` if it was chosen from `replacementOrder`. -/
  | chosen (candidate : ReplacementCandidate) (remainingOrder : Array ReplacementId)
  /-- Multiple non-commuting candidates tie for the affected player `chooser` with no preference in `replacementOrder`; pause for `Pending.chooseReplacement`. -/
  | needChoice (chooser : PlayerId) (choices : Array ReplacementId) (remainingOrder : Array ReplacementId)
deriving Inhabited, BEq

/-- Select the next replacement or prevention step according to CR 616.1:
1. Filter out candidates whose `id` is already in `applied` (CR 614.5).
2. Restrict to the lowest applicable `ReplacementTier` rank (`616.1a`–`e`).
3. If multiple players are affected, the first affected player in APNAP order
   (CR 101.4 / 616.1) chooses among candidates affecting them.
4. Consult `order` (`g.replacementOrder`, set via `Pending.chooseReplacement` /
   `Action.chooseReplacement`) for the affected player's choice, consuming that
   entry when matched; if no preference matches and multiple non-commuting
   candidates tie in `pool` (or an open-ended prompt is present), return
   `.needChoice chooser (pool.map (·.id)) order`. -/
def selectNextReplacementStep (g : Game) (candidates : Array ReplacementCandidate)
    (applied : Array ReplacementId)
    (order : Array ReplacementId := g.replacementOrder) : ReplacementSelection :=
  let isOpenPrompt (c : ReplacementCandidate) : Bool :=
    c.id.kind == .asEntersChooseCreatureTypePrompt ||
      c.id.kind == .asEntersChooseCardNamePrompt
  let unapplied := candidates.filter (fun (c : ReplacementCandidate) => !applied.contains c.id)
  if unapplied.isEmpty then .none
  else
    let minRank := unapplied.foldl (fun m (c : ReplacementCandidate) => min m c.tier.rank) 100
    let inTier := unapplied.filter (fun (c : ReplacementCandidate) => c.tier.rank == minRank)
    let effectivePlayer (c : ReplacementCandidate) : PlayerId :=
      if g.stillInGame c.affectedPlayer then c.affectedPlayer
      else g.nextLiving c.affectedPlayer
    let apnap := g.apnapPlayers
    let chooser? := apnap.find? (fun p => inTier.any (fun (c : ReplacementCandidate) => effectivePlayer c == p))
    let chooser := chooser?.getD (effectivePlayer inTier[0]!)
    let pool :=
      match chooser? with
      | some p => inTier.filter (fun (c : ReplacementCandidate) => effectivePlayer c == p)
      | none => inTier
    let matchesPref (prefId : ReplacementId) (cid : ReplacementId) : Bool :=
      cid == prefId ||
        (prefId.counterKind.isNone && cid.counterKind.isSome && { cid with counterKind := none } == prefId)
    match order.findSome? (fun prefId => pool.find? (fun (c : ReplacementCandidate) => matchesPref prefId c.id)) with
    | some c =>
      let rem :=
        match order.findIdx? (fun prefId => matchesPref prefId c.id) with
        | some idx => order.eraseIdx! idx
        | none => order
      .chosen c rem
    | none =>
      let nonPrompts := pool.filter (!isOpenPrompt ·)
      match nonPrompts.find? (fun d =>
          pool.all (fun e => d.id == e.id || (!isOpenPrompt e && replacementPairCommutes d.spec e.spec))) with
      | some d =>
        if pool.size == 1 || !pool.any isOpenPrompt then
          .chosen d order
        else
          .needChoice chooser (pool.map (·.id)) order
      | none =>
        if !pool.any isOpenPrompt && (pool.size <= 1 || poolAllCommute pool) then
          match pool[0]? with
          | some c => .chosen c order
          | none => .none
        else
          .needChoice chooser (pool.map (·.id)) order

/-- Result of `Game.runReplacementLoop` (CR 616.1): the final loop state,
applied `ReplacementId`s (CR 614.5), optional tie choice for
`Pending.chooseReplacement`, and remaining unconsumed `replacementOrder`. -/
structure ReplacementLoopResult (α : Type) where
  state : α
  applied : Array ReplacementId
  choice? : Option (PlayerId × Array ReplacementId)
  remainingOrder : Array ReplacementId

/-- Generic CR 616.1 replacement / prevention loop parameterized by
`(collectCandidates, applyChosen)`: repeatedly collects `(candidate, payload)`
pairs from the current state, delegates tie-breaking / tier filtering to
`selectNextReplacementStep` (CR 614.5 / 616.1), and threads state through
`applyChosen` until no unapplied candidate remains, a non-commuting tie opens,
`applyChosen` requests early stop, or `maxSteps` is exhausted. -/
def runReplacementLoop {α β : Type} (g : Game) (init : α)
    (collectCandidates : α → Array ReplacementId → Array ReplacementId → α × Array (ReplacementCandidate × β))
    (applyChosen : α → ReplacementCandidate → β → α × Array ReplacementId × Bool)
    (applied : Array ReplacementId := #[])
    (order : Array ReplacementId := g.replacementOrder)
    (maxSteps : Nat := 16) : ReplacementLoopResult α := Id.run do
  let mut st := init
  let mut curApplied := applied
  let mut curOrder := order
  let mut choice? : Option (PlayerId × Array ReplacementId) := none
  let mut fuel := maxSteps
  while fuel > 0 do
    fuel := fuel - 1
    let (st', pairs) := collectCandidates st curApplied curOrder
    st := st'
    let candidates := pairs.map Prod.fst
    match g.selectNextReplacementStep candidates curApplied curOrder with
    | .none => fuel := 0
    | .needChoice chooser choices ord' =>
      curOrder := ord'
      choice? := some (chooser, choices)
      fuel := 0
    | .chosen chosen ord' =>
      curOrder := ord'
      match pairs.find? (fun (c, _) => c.id == chosen.id) with
      | none => fuel := 0
      | some (_, payload) =>
        curApplied := curApplied.push chosen.id
        let (st'', extraApplied, stop) := applyChosen st chosen payload
        st := st''
        for eid in extraApplied do
          if !curApplied.contains eid then
            curApplied := curApplied.push eid
        if stop then fuel := 0
  return { state := st, applied := curApplied, choice? := choice?, remainingOrder := curOrder }

/-- Simplified `runReplacementLoop` when candidate collection does not mutate `α`
and `applyChosen` does not mark extra `ReplacementId`s or stop early. -/
def runReplacementLoopPure {α β : Type} (g : Game) (init : α)
    (collectCandidates : α → Array (ReplacementCandidate × β))
    (applyChosen : α → ReplacementCandidate → β → α)
    (applied : Array ReplacementId := #[])
    (order : Array ReplacementId := g.replacementOrder)
    (maxSteps : Nat := 16) : ReplacementLoopResult α :=
  g.runReplacementLoop init
    (fun st _ _ => (st, collectCandidates st))
    (fun st chosen payload => (applyChosen st chosen payload, #[], false))
    (applied := applied) (order := order) (maxSteps := maxSteps)


/-- Legal players, planeswalkers, and battles that a creature put onto the
battlefield attacking under `controller`'s control may be chosen to attack
(CR 506.2 / 506.3b / 508.4 / 805.10a / 810.7). -/
def legalEnteringAttackTargets (g : Game) (controller : PlayerId) : Array AttackTarget :=
  if g.step.phase != .combat || !g.isOnActiveTeam controller then #[]
  else
    let opps := g.livingOpponents controller
    let playerTargets : Array AttackTarget := opps.map (fun pl => .player pl.id)
    let permanentTargets : Array AttackTarget :=
      g.battlefield.filterMap fun o =>
        if !opps.any (fun pl => g.controlledBy o pl.id) then none
        else if g.isPlaneswalker o then
          if g.cantAttackJace controller o then none
          else some (.planeswalker o.id)
        else if g.hasType o .battle then
          some (.battle o.id)
        else none
    playerTargets ++ permanentTargets

/-- Default defending opponent for a creature entering attacking or made
attacking under `controller`'s control, or `none` when no living opponent
remains (CR 508.1a / 508.4 / 810.7). -/
def defaultAttackOpponent? (g : Game) (controller : PlayerId) : Option PlayerId :=
  let defn := g.defendingPlayer
  if g.isLivingOpponentOf controller defn then some defn
  else g.firstLivingOpponent? controller

/-- Resolve the `AttackTarget` for a creature entering the battlefield attacking
or made attacking under `controller`'s control, returning `none` when no legal
target exists or `controller` isn't an attacking player during combat so the
permanent is not attacking (CR 506.2 / 506.3b / 508.4c / 805.10a / 810.7). -/
def resolveEnteringAttackTarget? (g : Game) (controller : PlayerId)
    (attacking : Bool) (attackingTarget : Option AttackTarget) : Option AttackTarget :=
  if !(attacking || attackingTarget.isSome) then none
  else if g.step.phase != .combat || !g.isOnActiveTeam controller then
    none
  else
    match attackingTarget with
    | some (.player p) =>
      if g.isLivingOpponentOf controller p then some (.player p)
      else (g.defaultAttackOpponent? controller).map .player
    | some (.planeswalker pwId) =>
      if (g.findObject? pwId).any (fun pw =>
          pw.isOnBattlefield && g.isPlaneswalker pw &&
            !(g.cantAttackJace controller pw) &&
            (g.livingOpponents controller).any (fun pl => g.controlledBy pw pl.id)) then
        some (.planeswalker pwId)
      else (g.defaultAttackOpponent? controller).map .player
    | some (.battle bId) =>
      if (g.findObject? bId).any (fun b =>
          b.isOnBattlefield &&
            (g.livingOpponents controller).any (fun pl => g.controlledBy b pl.id)) then
        some (.battle bId)
      else (g.defaultAttackOpponent? controller).map .player
    | none =>
      (g.defaultAttackOpponent? controller).map .player

/-- Mana value of other spells `p` has cast this turn. Copies that were not
cast are not recorded. -/
def otherCastManaValueThisTurn (g : Game) (p : PlayerId) : Nat :=
  (g.loggedCastManaValues p).foldl (· + ·) 0

-- Layer 7a–7d: Power and toughness evaluation (CR 613.4a–d / 613.7 / 613.8)

/-- Lands `p` currently controls after Layer 4 (CR 305.1 / 613.1d). -/
def landsYouControl (g : Game) (p : PlayerId) : Nat :=
  (g.permanentsOf p).filter (g.isLand ·) |>.size

/-- Number of card types among cards in all graveyards (Tarmogoyf). Card
types, not cards, are counted, and supertypes are not card types (rulings
797 / 800). -/
def graveyardCardTypeCount (g : Game) : Nat :=
  let types := g.players.foldl (fun acc pl =>
    pl.graveyard.foldl (fun acc id =>
      match g.findObject? id with
      | some o =>
        if isDiscardableCard o then
          (g.types o).foldl (fun acc t =>
            if acc.contains t then acc else acc.push t) acc
        else acc
      | none => acc) acc) (#[] : Array CardType)
  types.size

/-- Componentwise sum of two power/toughness bonuses. -/
def addStats (a b : Int × Int) : Int × Int :=
  (a.1 + b.1, a.2 + b.2)

def pumpOf (g : Game) (o : GameObject) : Int × Int :=
  if o.isLkiSnapshot || !g.layerSummary.hasPtModify then (0, 0)
  else
    g.activeEffects.foldl (fun (ap, atg) (eid, s) =>
      match s with
      | .layered scope (.ptModify pw tg) d =>
        let isUntilTurn := match d with | .untilNextTurnOf _ => true | _ => false
        if !isUntilTurn && g.scopeMatches scope o (eid? := some eid) (dur? := some d) &&
            g.durationActive d then
          (ap + pw, atg + tg)
        else (ap, atg)
      | _ => (ap, atg)) (0, 0)

def untilTurnOfPump (g : Game) (o : GameObject) : Array (PlayerId × Int × Int) :=
  if o.isLkiSnapshot || !g.layerSummary.hasPtModify then #[]
  else
    g.activeEffects.filterMap fun (eid, s) =>
      match s with
      | .layered scope (.ptModify pw tg) (.untilNextTurnOf p) =>
        if g.scopeMatches scope o (eid? := some eid) (dur? := some (.untilNextTurnOf p)) then
          some (p, pw, tg)
        else none
      | _ => none

/-- Instant and sorcery cards in `p`'s graveyard (Glamdring). -/
def instantSorceryInGraveyard (g : Game) (p : PlayerId) : Nat :=
  (g.player p).graveyard.filter (fun id =>
    match g.findObject? id with
    | some c => isDiscardableCard c && g.isInstantOrSorcery c
    | none => false) |>.size

/-- Layer 7c `+1/+1` for each artifact you control from active
`.ptCda .pumpPerArtifact` effects (Iron Man Armor, CR 613.4c). -/
def artifactCountPump (g : Game) (o : GameObject) : Int × Int :=
  if !o.isOnBattlefield || o.isLkiSnapshot || !g.layerSummary.hasPtModify then (0, 0)
  else
    let mult : Nat :=
      g.activeEffects.foldl (fun cnt (eid, s) =>
        match s with
        | .layered sc (.ptCda .pumpPerArtifact) d =>
          if g.scopeMatches sc o (eid? := some eid) (dur? := some d) && g.durationActive d then
            cnt + 1
          else cnt
        | _ => cnt) 0
    if mult == 0 then (0, 0)
    else
      let arts := (g.permanentsOf (g.you o)).filter (g.isArtifact ·) |>.size
      let bonus : Int := Int.ofNat (mult * arts)
      (bonus, bonus)

private structure Layer7bEntry where
  idx : Nat
  ts : Nat × Nat
  scope : ObjectScope
  setP : Option Int
  setT : Option Int
deriving Inhabited

private structure Layer7cDepEntry where
  idx : Nat
  ts : Nat × Nat
  src : GameObject
  srcCtrl : PlayerId
  cond? : Option Condition
  sc : ObjectFilter
  ptExprs : Array (ValueExpr × ValueExpr)
deriving Inhabited

/-- Layer-6 keyword checks beyond `currentKeywords` for live objects (ward costs
and Equip activated abilities; CR 702.6a / 702.21). -/
def liveObjectHasExtraKeyword (g : Game) (target : GameObject) (kw : KeywordTag) : Bool :=
  match kw with
  | .ward => !(g.wardCostsOn target).isEmpty
  | .param .equip =>
    (g.retainsPrintedAbilities target && (g.baseCard target).allActivatedAbilities.any (·.isEquip)) ||
      (g.activatedAbilitiesOf target).any (·.isEquip)
  | _ => false

mutual

/-- Cycle-guarded Layer 7a power and toughness of `o` (CR 604.3 / 613.4a). -/
private partial def cdaBasePTAux (g : Game) (visited : Array (ObjectId × (Int × Int)))
    (o : GameObject) : Int × Int :=
  if o.status.faceDown && o.isOnBattlefield then (2, 2)
  else
    let bc := g.baseCard o
    let baseBox := (bc.powerValue.getD 0, bc.toughnessValue.getD 0)
    if !bc.staticAbilities.any StaticAbility.isPTDefiningCDA || visited.any (·.1 == o.id) ||
        !g.retainsPrintedAbilities o then
      baseBox
    else
      let youP := g.you o
      let oTcs := g.evalLayer3 o
      let printedStatics :=
        if oTcs.isEmpty then bc.staticAbilities
        else bc.staticAbilities.map (TextChange.applyStaticAbility oTcs)
      let nextVis := visited.push (o.id, baseBox)
      let ptOf := some (fun x => g.snapshotPTAux nextVis x)
      let kwOf := some g.currentKeywords
      let kwExtra := some g.liveObjectHasExtraKeyword
      printedStatics.foldl (fun (pw, tg) ab =>
        match ab with
        | .characteristicDefining (.setPT p? t?) =>
          let pw' := match p? with | some v => g.evalStaticValL5 o youP v (fun _ => true) ptOf kwOf (hasKwExtra? := kwExtra) | none => pw
          let tg' := match t? with | some v => g.evalStaticValL5 o youP v (fun _ => true) ptOf kwOf (hasKwExtra? := kwExtra) | none => tg
          (pw', tg')
        | _ => (pw, tg)) baseBox

/-- Cycle-guarded Layer 7b base P/T-setting evaluation on `o` (CR 613.4b / 613.7 / 613.8). -/
private partial def evalLayer7bAux (g : Game) (visited : Array (ObjectId × (Int × Int)))
    (o : GameObject) (base7a : Int × Int) : Option Int × Option Int :=
  if !o.isOnBattlefield || visited.any (·.1 == o.id) then (none, none)
  else
    let ls := g.layerSummary
    let has7bEff := ls.hasPtSet
    let modSetsBasePT (mod : ContinuousModification) : Bool :=
      mod.flatten.any fun | .setBasePT p? t? => p?.isSome || t?.isSome | _ => false
    let isBasePtStatic : StaticAbility → Bool
      | .continuous _ _ mod => modSetsBasePT mod
      | _ => false
    let hasStaticBasePt :=
      (ls.hasGrantedStaticAbilities && g.activeEffects.any fun (_, s) =>
        match s with
        | .layered _ (.abilities add _) d =>
          g.durationActive d && add.staticAbilities.any isBasePtStatic
        | _ => false) ||
      g.hasPeerOrEmblemStaticLayer6 o isBasePtStatic (some ls.hasCopy)
    let hasCdaGrantEff :=
      (ls.hasGrantedStaticAbilities && g.activeEffects.any fun (_, s) =>
        match s with
        | .layered _ (.abilities add _) d =>
          g.durationActive d && add.staticAbilities.any StaticAbility.isPTDefiningCDA
        | _ => false) ||
      g.hasPeerOrEmblemStaticLayer6 o StaticAbility.isPTDefiningCDA (some ls.hasCopy)
    if !has7bEff && !hasStaticBasePt && !hasCdaGrantEff then (none, none)
    else
      let (bc, baseTs) := g.baseCardWithTs o
      let youP := g.you o
      let handP : Int :=
        Int.ofNat ((g.player youP).hand.filter (fun id => (g.findObject? id).any isDiscardableCard)).size
      let l6 := g.evalLayer6 o
      let hasPrintedPtCda :=
        l6.retainsBase && bc.staticAbilities.any StaticAbility.isPTDefiningCDA
      let nextVis := visited.push (o.id, base7a)
      let ptOf := some (fun x => g.snapshotPTAux nextVis x)
      let kwOf := some g.currentKeywords
      let kwExtra := some g.liveObjectHasExtraKeyword
      let applyStep (cur : Option Int × Option Int) (e : Layer7bEntry) : Option Int × Option Int :=
        (e.setP.orElse (fun _ => cur.1), e.setT.orElse (fun _ => cur.2))
      Id.run do
        let mut raw : Array Layer7bEntry := #[]
        -- 1. Attached Auras/Equipment, peer battlefield permanents, and command-zone emblems
        -- setting base P/T at CR 613.7a / 613.7e timestamp (CR 114.4 / 613.4b).
        if hasStaticBasePt then
          for src in g.battlefieldAndEmblems do
            if src.id != o.id then
              let isEmblem := src.zone == .command
              let srcHasBasePt :=
                if isEmblem then src.printed.staticAbilities.any isBasePtStatic
                else (g.staticAbilities src).any isBasePtStatic
              if srcHasBasePt then
                let srcStaticsWithTs : Array (StaticAbility × (Nat × Nat)) :=
                  if isEmblem then
                    let embTs := g.objectEntryTimestamp src
                    src.printed.staticAbilities.map (·, embTs)
                  else (g.evalLayer6 src).staticsWithTs
                let srcCtrl := g.controllerOf src |>.getD src.owner
                let attAttachTs? :=
                  if src.isOnBattlefield && src.attachedTo == some o.id then
                    some (g.attachmentTimestamp src o.id)
                  else none
                for (ab, abTs) in srcStaticsWithTs do
                  match ab with
                  | .continuous cond? sc mod =>
                    if modSetsBasePT mod &&
                        g.matchesStaticScopeL5 src srcCtrl o sc ptOf kwOf (hasKwExtra? := kwExtra) &&
                        cond?.all (fun c => g.evalStaticCondL5 src srcCtrl c (fun _ => true) ptOf kwOf (hasKwExtra? := kwExtra)) then
                      let entryTs :=
                        match attAttachTs? with
                        | some ats => if StaticAbility.isAttachedHostScope sc then maxTs ats abTs else abTs
                        | none => abTs
                      for m in mod.flatten do
                        match m with
                        | .setBasePT p? t? =>
                          if p?.isSome || t?.isSome then
                            raw := raw.push {
                              idx := raw.size
                              ts := entryTs
                              scope := .objects #[o.id]
                              setP := p?.map (fun v => g.evalStaticValL5 src srcCtrl v (fun _ => true) ptOf kwOf (hasKwExtra? := kwExtra))
                              setT := t?.map (fun v => g.evalStaticValL5 src srcCtrl v (fun _ => true) ptOf kwOf (hasKwExtra? := kwExtra))
                            }
                        | _ => pure ()
                  | _ => pure ()
        -- 2. Non-base Layer 6 granted P/T CDAs and self/global base-P/T continuous abilities on `o` (e.g. CR 722.2 Station).
        let mut skippedPrintedCda : Nat := 0
        let printedCdaCount := if hasPrintedPtCda then (bc.staticAbilities.filter StaticAbility.isPTDefiningCDA).size else 0
        for (ab, abTs) in l6.staticsWithTs do
          match ab with
          | .characteristicDefining (.setPT p? t?) =>
            if hasPrintedPtCda && skippedPrintedCda < printedCdaCount && abTs == baseTs then
              skippedPrintedCda := skippedPrintedCda + 1
            else
              raw := raw.push {
                idx := raw.size
                ts := abTs
                scope := .objects #[o.id]
                setP := p?.map (fun v => g.evalStaticValL5 o youP v (fun _ => true) ptOf kwOf (hasKwExtra? := kwExtra))
                setT := t?.map (fun v => g.evalStaticValL5 o youP v (fun _ => true) ptOf kwOf (hasKwExtra? := kwExtra))
              }
          | .continuous cond? sc mod =>
            if hasStaticBasePt && modSetsBasePT mod &&
                g.matchesStaticScopeL5 o youP o sc ptOf kwOf (hasKwExtra? := kwExtra) &&
                cond?.all (fun c => g.evalStaticCondL5 o youP c (fun _ => true) ptOf kwOf (hasKwExtra? := kwExtra)) then
              for m in mod.flatten do
                match m with
                | .setBasePT p? t? =>
                  if p?.isSome || t?.isSome then
                    raw := raw.push {
                      idx := raw.size
                      ts := abTs
                      scope := .objects #[o.id]
                      setP := p?.map (fun v => g.evalStaticValL5 o youP v (fun _ => true) ptOf kwOf (hasKwExtra? := kwExtra))
                      setT := t?.map (fun v => g.evalStaticValL5 o youP v (fun _ => true) ptOf kwOf (hasKwExtra? := kwExtra))
                    }
                | _ => pure ()
          | _ => pure ()
        -- 3. Active `.ptSet` and `.ptCda .cardsInHandPower` effects.
        if has7bEff then
          for pos in [0:g.activeEffects.size] do
            let (eid, s) := g.activeEffects[pos]!
            match s with
            | .layered sc (.ptSet pw tg) d =>
              if g.durationActive d && g.effectPhasingAllows o eid sc d then
                raw := raw.push {
                  idx := raw.size
                  ts := g.effectTimestamp eid pos
                  scope := sc
                  setP := some pw
                  setT := some tg
                }
            | .layered sc (.ptCda .cardsInHandPower) d =>
              if g.durationActive d && g.effectPhasingAllows o eid sc d then
                raw := raw.push {
                  idx := raw.size
                  ts := g.effectTimestamp eid pos
                  scope := sc
                  setP := some handP
                  setT := none
                }
            | _ => pure ()
        if raw.isEmpty then return (none, none)
        let sorted :=
          if raw.size < 2 then raw
          else raw.qsort fun a b =>
            if a.ts.1 != b.ts.1 then a.ts.1 < b.ts.1
            else if a.ts.2 != b.ts.2 then a.ts.2 < b.ts.2
            else a.idx < b.idx
        let mut rem := sorted
        let mut cur : Option Int × Option Int := (none, none)
        for _ in [0:sorted.size] do
          let applicable := rem.filter (fun e => g.scopeMatches e.scope o)
          if applicable.isEmpty then break
          let chosen := applicable[0]!
          cur := applyStep cur chosen
          rem := rem.filter (fun e => e.idx != chosen.idx)
        return cur

/-- Cycle-guarded characteristic P/T after Layers 7a and 7b (CR 613.4a–b). -/
private partial def characteristicBasePTAux (g : Game) (visited : Array (ObjectId × (Int × Int)))
    (o : GameObject) : Int × Int :=
  if o.isLkiSnapshot then (o.printed.powerValue.getD 0, o.printed.toughnessValue.getD 0)
  else
    let (cdaP, cdaT) := g.cdaBasePTAux visited o
    let (setP, setT) := g.evalLayer7bAux visited o (cdaP, cdaT)
    (setP.getD cdaP, setT.getD cdaT)

/-- Cycle-guarded Layer 7c continuous P/T bonus on `o` (CR 114.4 / 604.2 / 613.4c / 613.7 / 613.8).
Applies non-P/T-dependent static pumps before P/T-dependent static pumps so that any
static ability reading `o`'s power/toughness sees `baseBeforeStatics` (Layers 7a–7b,
P/T counters, active pumps) plus all independent static pumps before
resolving P/T-dependent statics in CR 613.8 dependency and CR 613.7 timestamp order. -/
private partial def staticContinuousPTBonusAux (g : Game)
    (visited : Array (ObjectId × (Int × Int))) (o : GameObject)
    (baseBeforeStatics : Int × Int) : Int × Int :=
  if !o.isOnBattlefield || visited.any (·.1 == o.id) then (0, 0)
  else
    let kwOf := some g.currentKeywords
    let kwExtra := some g.liveObjectHasExtraKeyword
    let untilTurn :=
      if !g.layerSummary.hasPtModify then (0, 0)
      else
        g.activeEffects.foldl (fun acc (eid, s) =>
          match s with
          | .layered scope (.ptModify pw tg) (.untilNextTurnOf p) =>
            if g.scopeMatches scope o (eid? := some eid) (dur? := some (.untilNextTurnOf p)) then
              addStats acc (pw, tg)
            else acc
          | _ => acc) (0, 0)
    Id.run do
      let mut indepBonus := untilTurn
      let mut depEntries : Array Layer7cDepEntry := #[]
      for src in g.battlefieldAndEmblems do
        let isEmblem := src.zone == .command
        if !isEmblem && src.attachedTo == some o.id && src.status.hone > 0 then
          indepBonus := addStats indepBonus ((src.status.hone : Int), 0)
        let sas :=
          if isEmblem then src.printed.staticAbilities
          else g.staticAbilities src
        if !sas.isEmpty then
          let srcCtrl := g.controllerOf src |>.getD src.owner
          let hasReadsPT :=
            !isEmblem && sas.any fun
              | .continuous cond? sc mod =>
                let ptExprs := mod.flatten.filterMap fun
                  | .modifyPT pExpr tExpr => some (pExpr, tExpr)
                  | _ => none
                !ptExprs.isEmpty &&
                  (predReadsPT sc.pred || cond?.any condReadsPT ||
                    ptExprs.any (fun (p, t) => valExprReadsPT p || valExprReadsPT t))
              | _ => false
          let sasWithTs : Array (StaticAbility × (Nat × Nat)) :=
            if isEmblem then
              let embTs := g.objectEntryTimestamp src
              sas.map (·, embTs)
            else if hasReadsPT then
              (g.evalLayer6 src).staticsWithTs
            else
              sas.map (·, (0, 0))
          for (ab, abTs) in sasWithTs do
            match ab with
            | .continuous cond? sc mod =>
              let ptExprs : Array (ValueExpr × ValueExpr) := mod.flatten.filterMap fun
                | .modifyPT pExpr tExpr => some (pExpr, tExpr)
                | _ => none
              if !ptExprs.isEmpty then
                let readsPT :=
                  predReadsPT sc.pred || cond?.any condReadsPT ||
                    ptExprs.any (fun (p, t) => valExprReadsPT p || valExprReadsPT t)
                if !readsPT then
                  if g.matchesStaticScopeL5 src srcCtrl o sc none kwOf (hasKwExtra? := kwExtra) &&
                      cond?.all (fun c => g.evalStaticCondL5 src srcCtrl c (fun _ => true) none kwOf (hasKwExtra? := kwExtra)) then
                    for (pExpr, tExpr) in ptExprs do
                      indepBonus := addStats indepBonus
                        (g.evalStaticValL5 src srcCtrl pExpr (fun _ => true) none kwOf (hasKwExtra? := kwExtra),
                         g.evalStaticValL5 src srcCtrl tExpr (fun _ => true) none kwOf (hasKwExtra? := kwExtra))
                else
                  let ts : Nat × Nat :=
                    if !isEmblem && src.attachedTo == some o.id then
                      maxTs (g.attachmentTimestamp src o.id) abTs
                    else abTs
                  depEntries := depEntries.push {
                    idx := depEntries.size
                    ts := ts
                    src := src
                    srcCtrl := srcCtrl
                    cond? := cond?
                    sc := sc
                    ptExprs := ptExprs
                  }
            | _ => pure ()
      if depEntries.isEmpty then
        return indepBonus
      let evalEntry (pt : Int × Int) (e : Layer7cDepEntry) : Int × Int :=
        let vis := visited.push (o.id, pt)
        let ptOf := some (fun x => g.snapshotPTAux vis x)
        if g.matchesStaticScopeL5 e.src e.srcCtrl o e.sc ptOf kwOf (hasKwExtra? := kwExtra) &&
            e.cond?.all (fun c => g.evalStaticCondL5 e.src e.srcCtrl c (fun _ => true) ptOf kwOf (hasKwExtra? := kwExtra)) then
          e.ptExprs.foldl (fun a (pExpr, tExpr) =>
            addStats a
              (g.evalStaticValL5 e.src e.srcCtrl pExpr (fun _ => true) ptOf kwOf (hasKwExtra? := kwExtra),
               g.evalStaticValL5 e.src e.srcCtrl tExpr (fun _ => true) ptOf kwOf (hasKwExtra? := kwExtra))) (0, 0)
        else (0, 0)
      let mut curBonus := indepBonus
      let mut curPT := addStats baseBeforeStatics indepBonus
      if depEntries.size == 1 then
        let delta := evalEntry curPT depEntries[0]!
        return addStats curBonus delta
      let sorted := depEntries.qsort fun a b =>
        if a.ts.1 != b.ts.1 then a.ts.1 < b.ts.1
        else if a.ts.2 != b.ts.2 then a.ts.2 < b.ts.2
        else a.idx < b.idx
      let mut rem := sorted
      for _ in [0:sorted.size] do
        if rem.isEmpty then break
        let dependsOn (a b : Layer7cDepEntry) : Bool :=
          a.idx != b.idx &&
            evalEntry curPT a != evalEntry (addStats curPT (evalEntry curPT b)) a
        let chosen :=
          (rem.find? (fun a => !rem.any (fun b => dependsOn a b))).getD rem[0]!
        let delta := evalEntry curPT chosen
        curPT := addStats curPT delta
        curBonus := addStats curBonus delta
        rem := rem.filter (fun e => e.idx != chosen.idx)
      return curBonus

/-- Cycle-guarded full Layer 7a–7d P/T snapshot of `o` (CR 613.4).
When `o.id` is already in `visited`, returns `o`'s accumulated P/T from layers and
effects that do not depend on the static ability currently being evaluated. -/
private partial def snapshotPTAux (g : Game) (visited : Array (ObjectId × (Int × Int)))
    (o : GameObject) : Int × Int :=
  if o.isLkiSnapshot then (o.printed.powerValue.getD 0, o.printed.toughnessValue.getD 0)
  else
    match visited.find? (·.1 == o.id) with
    | some (_, curPT) => curPT
    | none =>
      let n : Int := (o.status.plusOnePlusOne : Int) - (o.status.minusOneMinusOne : Int)
      let s0 := addStats (g.characteristicBasePTAux visited o) (g.pumpOf o)
      let s1 := addStats (addStats s0 (n, n)) (g.artifactCountPump o)
      let (pw, tg) := addStats s1 (g.staticContinuousPTBonusAux visited o s1)
      let switchCnt : Nat :=
        if !g.layerSummary.hasPtSwitch then 0
        else
          g.activeEffects.foldl (fun cnt (eid, s) =>
            match s with
            | .layered scope .ptSwitch d =>
              if g.scopeMatches scope o (eid? := some eid) (dur? := some d) && g.durationActive d then
                cnt + 1
              else cnt
            | _ => cnt) 0
      if switchCnt % 2 == 1 then (tg, pw) else (pw, tg)

end

/-- Layer 7a power and toughness of `o` from Layer 1 base characteristics and
printed CR 604.3 / 613.4a characteristic-defining abilities. Layer-6-granted
P/T CDAs apply in Layer 7b at their grant timestamp (`evalLayer7b`). -/
def cdaBasePT (g : Game) (o : GameObject) : Int × Int :=
  if o.isLkiSnapshot then (o.printed.powerValue.getD 0, o.printed.toughnessValue.getD 0)
  else g.cdaBasePTAux #[] o

/-- Layer 7b base P/T-setting evaluation on `o` across `.ptSet` effects,
attached Auras/Equipment setting base P/T (`.setBasePT`, e.g. Puppet Crafting),
and Layer-6-granted P/T CDAs (`.characteristicDefining (.setPT ..)` and
`.ptCda .cardsInHandPower`) in CR 613.7 timestamp and CR 613.8 dependency
order (CR 613.4b). -/
def evalLayer7b (g : Game) (o : GameObject) : Option Int × Option Int :=
  if o.isLkiSnapshot then (none, none)
  else g.evalLayer7bAux #[] o (g.cdaBasePTAux #[] o)

def setBasePT (g : Game) (o : GameObject) : Option (Int × Int) :=
  if o.isLkiSnapshot then none
  else
    let (bp, bt) := g.evalLayer7b o
    if bp.isNone && bt.isNone then none
    else
      let (cdaP, cdaT) := g.cdaBasePT o
      some (bp.getD cdaP, bt.getD cdaT)

def setBasePower (g : Game) (o : GameObject) : Option Int :=
  if o.isLkiSnapshot then none
  else (g.evalLayer7b o).1

/-- Characteristic power and toughness after Layer 7a CDAs and Layer 7b
base-setting effects, before Layer 7c pumps/counters/bonuses and Layer 7d
switches (CR 613.4a–b). -/
def characteristicBasePT (g : Game) (o : GameObject) : Int × Int :=
  g.characteristicBasePTAux #[] o

/-- Characteristic power before pumps, counters, and attached bonuses. -/
def characteristicBasePower (g : Game) (o : GameObject) : Int :=
  (g.characteristicBasePT o).1

/-- Characteristic toughness before pumps, counters, and attached bonuses. -/
def characteristicBaseToughness (g : Game) (o : GameObject) : Int :=
  (g.characteristicBasePT o).2

def snapshotPT (g : Game) (o : GameObject) : Int × Int :=
  g.snapshotPTAux #[] o

/-- Power of `o` as last known information (CR 113.7a / 208.2). -/
def snapshotPower (g : Game) (o : GameObject) : Int :=
  (g.snapshotPT o).1

/-- Toughness of `o` as last known information (CR 113.7a / 208.2). -/
def snapshotToughness (g : Game) (o : GameObject) : Int :=
  (g.snapshotPT o).2

/-! ### Full Post-Layer-7 Static Expression Evaluators (CR 604 / 613 / 614) -/

private def matchStaticPlayerFilterFull (g : Game) (src : GameObject) (srcCtrl : PlayerId)
    (pf : PlayerFilter) (p : PlayerId) (ok : GameObject → Bool := fun _ => true) : Bool :=
  g.matchStaticPlayerFilterL5 src srcCtrl pf p ok (some g.snapshotPT) (some g.currentKeywords)
    none (some g.liveObjectHasExtraKeyword)

def evalStaticPredFull (g : Game) (src : GameObject) (srcCtrl : PlayerId)
    (target : GameObject) (pred : ObjectPred) (ok : GameObject → Bool := fun _ => true) : Bool :=
  g.evalStaticPredL5 src srcCtrl target pred ok (some g.snapshotPT) (some g.currentKeywords)
    none (some g.liveObjectHasExtraKeyword)

def evalStaticObjsFull (g : Game) (src : GameObject) (srcCtrl : PlayerId)
    (expr : ObjectExpr) (ok : GameObject → Bool := fun _ => true) : Array GameObject :=
  g.evalStaticObjsL5 src srcCtrl expr ok (some g.snapshotPT) (some g.currentKeywords)
    none (some g.liveObjectHasExtraKeyword)

def evalStaticValFull (g : Game) (src : GameObject) (srcCtrl : PlayerId)
    (v : ValueExpr) (ok : GameObject → Bool := fun _ => true) : Int :=
  g.evalStaticValL5 src srcCtrl v ok (some g.snapshotPT) (some g.currentKeywords)
    none (some g.liveObjectHasExtraKeyword)

def evalStaticCondFull (g : Game) (src : GameObject) (srcCtrl : PlayerId)
    (c : Condition) (ok : GameObject → Bool := fun _ => true) : Bool :=
  g.evalStaticCondL5 src srcCtrl c ok (some g.snapshotPT) (some g.currentKeywords)
    none (some g.liveObjectHasExtraKeyword)

def matchesStaticScopeFull (g : Game) (src : GameObject) (srcCtrl : PlayerId)
    (target : GameObject) (sc : ObjectFilter) : Bool :=
  g.matchesStaticScopeL5 src srcCtrl target sc (some g.snapshotPT) (some g.currentKeywords)
    (some g.liveObjectHasExtraKeyword)

/-- Evaluate a trigger `PlayerFilter` against player `p` using full Layer 1–7 state. -/
def matchTriggerPlayerFilter (g : Game) (src : GameObject) (srcCtrl : PlayerId)
    (pf : PlayerFilter) (p : PlayerId) (triggerSubject? : Option GameObject := none) : Bool :=
  g.matchStaticPlayerFilterL5 src srcCtrl pf p (fun _ => true)
    (some g.snapshotPT) (some g.currentKeywords) triggerSubject? (some g.liveObjectHasExtraKeyword)

/-- Evaluate a trigger `ObjectPred` against `target` using full Layer 1–7 state. -/
def evalTriggerPred (g : Game) (src : GameObject) (srcCtrl : PlayerId)
    (target : GameObject) (pred : ObjectPred)
    (triggerSubject? : Option GameObject := none) : Bool :=
  g.evalStaticPredL5 src srcCtrl target pred (fun _ => true)
    (some g.snapshotPT) (some g.currentKeywords) triggerSubject? (some g.liveObjectHasExtraKeyword)

/-- Evaluate a trigger `Condition` (CR 603.2 / 603.4), resolving `.this` to `source`
(live on battlefield or LKI when departed) and `.triggerSubject` to `cause`. -/
def evalTriggerCond (g : Game) (controller : PlayerId) (source : Option GameObject)
    (cause : Option GameObject) (cond : Condition) : Bool :=
  let srcObj : GameObject :=
    match source with
    | some o =>
      if o.isLkiSnapshot then o
      else
        match g.findLiveSourceObject? o.id with
        | some cur => cur
        | none =>
          ((g.lastKnownBefore? o.id).map (fun eo =>
            lkiEventObjectAsGameObject eo
              (prepared := if eo.copiable.isSome then none else g.wasPreparedAtDeparture? o.id))).getD o
    | none =>
      { printed := { name := "", types := #[] }, id := noSourceSentinelId, owner := controller,
        controller := some controller, zone := .command }
  g.evalStaticCondL5 srcObj controller cond (fun _ => true)
    (some g.snapshotPT) (some g.currentKeywords) cause (some g.liveObjectHasExtraKeyword)

/-- Collect `sel` from graveyard cards matched by `.copyActivatedFrom` static abilities. -/
def copiedFromGy {α : Type} (g : Game) (o : GameObject) (sel : CardDef → Array α) :
    Array α :=
  if !o.isOnBattlefield then #[]
  else
    match g.controllerOf o with
    | none => #[]
    | some p =>
      (g.staticAbilities o).foldl (fun acc sa =>
        match sa with
        | .continuous cond? sc mod =>
          if g.matchesStaticScopeFull o p o sc && cond?.all (fun c => g.evalStaticCondFull o p c) then
            mod.flatten.foldl (fun acc m =>
              match m with
              | .copyActivatedFrom filter =>
                (g.evalStaticObjsFull o p filter.toExpr).foldl
                  (fun a card => a ++ sel (g.baseCard card)) acc
              | _ => acc) acc
          else acc
        | _ => acc) #[]

/-- Generic mana each creature must pay to attack `defender` (Dáin, CR 508.1d / 508.1h). -/
def attackTaxPerCreature (g : Game) (defender : PlayerId) : Nat :=
  (g.permanentsOf defender).foldl (fun acc src =>
    (g.staticAbilities src).foldl (fun acc ab =>
      match ab with
      | .ruleModifying cond? rule =>
        if cond?.all (fun c => g.evalStaticCondFull src defender c) then
          rule.flatten.foldl (fun a r =>
            match r with
            | .combat (.attackTax _ df cost) =>
              if g.matchStaticPlayerFilterFull src defender df defender then
                a + cost.manaCost.manaValue
              else a
            | _ => a) acc
        else acc
      | _ => acc) acc) 0

/-- CR 616.1 replacement loop for putting `n` counters of `kind` on `target`
(CR 122.6 / 614.1a / 614.12), returning `(count, applied, cause, choice?, remainingOrder)`. -/
def replaceCountersPutChoice (g : Game) (target : GameObject) (kind : CounterKind) (n : Nat)
    (putter : Option PlayerId := none) (entersWith : Bool := false)
    (entering : Option GameObject := none)
    (applied : Array ReplacementId := #[])
    (cause : Option EventCause := none)
    (order : Array ReplacementId := g.replacementOrder)
    (preBattlefield : Option (Array GameObject) := none) :
    Nat × Array ReplacementId × Option EventCause × Option (PlayerId × Array ReplacementId) × Array ReplacementId :=
  if n == 0 then (0, applied, cause, none, order)
  else
    let tCtrl := g.controllerOf target
    let who :=
      if entersWith then tCtrl
      else putter.orElse (fun _ => g.counterPutter tCtrl)
    let affected := tCtrl.orElse (fun _ => who) |>.getD target.owner
    let preBfOk (pObj : GameObject) : Bool :=
      pObj.id != target.id && (entering.all (fun ent => pObj.id != ent.id)) &&
        match preBattlefield with
        | some pb => pb.any (fun pre => pre.id == pObj.id && pre.isOnBattlefield)
        | none =>
          g.currentBatch.isNone ||
            g.openBatch.objects.any (fun pre => pre.id == pObj.id && pre.isOnBattlefield)
    let res :=
      g.runReplacementLoopPure (n, cause)
        (fun (curN, _) =>
          if curN == 0 then #[]
          else Id.run do
            let mut pairs : Array (ReplacementCandidate × (Nat × Nat)) := #[]
            -- Battlefield permanents controlled by `target`'s controller
            match tCtrl with
            | some c =>
              let perms :=
                if entersWith then (g.permanentsOf c).filter preBfOk
                else g.permanentsOf c
              let allPerms :=
                match entering with
                | some ent =>
                  if !ent.status.faceDown && g.controllerOf ent == some c &&
                      !perms.any (·.id == ent.id) then
                    perms.push ent
                  else perms
                | none => perms
              let notSelfEntering (o : GameObject) : Bool :=
                match entering with
                | some ent => o.id != ent.id
                | none => true
              for o in allPerms do
                if notSelfEntering o && !o.status.faceDown then
                  for ab in g.staticAbilities o do
                    match ab with
                    | .replacement cond? spec =>
                      if cond?.all (fun cd => g.evalStaticCondFull o c cd) then
                        for sp in spec.flatten do
                          match sp with
                          | .modifyCountersPut sc k? byPl? addCnt multFactor =>
                            let kindOk := match k? with | none => true | some k => k == kind
                            let putterOk :=
                              match byPl? with
                              | none => true
                              | some pf => who.any (fun p => g.matchStaticPlayerFilterFull o c pf p)
                            let scopeOk := g.matchesStaticScopeFull o c target sc
                            if kindOk && putterOk && scopeOk && (addCnt > 0 || multFactor > 1) then
                              let rid : ReplacementId :=
                                if multFactor > 1 then
                                  { kind := .multiplyCountersPut, object := some o.id, counterKind := some kind }
                                else if k?.isNone then
                                  { kind := .extraCounterOnPermanents, object := some o.id, counterKind := some kind }
                                else
                                  { kind := .extraPlusOneCounter, object := some o.id }
                              let spec : ReplacementSpec :=
                                { id := rid
                                  source := some o.id
                                  controller := some c
                                  affectedPlayer := affected
                                  kind := .modifyCountersPut (some target.id) (some kind) addCnt multFactor }
                              pairs := pairs.push ((ReplacementOrPrevention.replacement spec).toCandidate, (addCnt, multFactor))
                          | _ => pure ()
                    | _ => pure ()
            | none => pure ()
            -- Active `ContinuousEffect.replacement` effects matching `modifyCountersPut`
            for (_, eff) in g.activeEffects do
              match eff with
              | .replacement spec d =>
                if g.durationActive d then
                  match spec.kind with
                  | .modifyCountersPut tid k? add mult scope? byPl? =>
                    let srcCtrl := spec.controller.getD affected
                    let srcObj :=
                      spec.source.bind g.findObject?
                        |>.orElse (fun _ => spec.source.bind g.damageSourceById?)
                        |>.getD { (default : GameObject) with id := noSourceSentinelId, owner := srcCtrl, controller := some srcCtrl }
                    let scopeOk :=
                      match scope? with
                      | none => true
                      | some sc => g.matchesStaticScopeFull srcObj srcCtrl target sc
                    let putterOk :=
                      match byPl? with
                      | none => true
                      | some pf => who.any (fun p => g.matchStaticPlayerFilterFull srcObj srcCtrl pf p)
                    if (tid.isNone || tid == some target.id) && scopeOk && putterOk && (k?.isNone || k? == some kind) then
                      let spec' :=
                        if k?.isNone then
                          { spec with id := { spec.id with counterKind := some kind }, affectedPlayer := affected }
                        else { spec with affectedPlayer := affected }
                      pairs := pairs.push ((ReplacementOrPrevention.replacement spec').toCandidate, (add, mult))
                  | _ => pure ()
              | _ => pure ()
            return pairs)
        (fun (curN, curCause) chosen (add, mult) =>
          (curN * mult + add, g.wrapReplacedCause chosen.id curCause who))
        (applied := applied) (order := order) (maxSteps := 32)
    (res.state.1, res.applied, res.state.2, res.choice?, res.remainingOrder)

/-- CR 616.1 replacement loop for putting `n` counters of `kind` on `target`
(CR 122.6 / 614.1a / 614.12). Supports printed static abilities
(`.extraCounterOnPermanents`, `.extraPlusOneCounter`) on battlefield permanents
(excluding `entering` itself per CR 614.12),
as well as active `ContinuousEffect.replacement` specs with `.modifyCountersPut`.
Returns the modified count, the updated `applied` list (CR 614.5), and the
updated `EventCause` (CR 614.6). -/
def replaceCountersPut (g : Game) (target : GameObject) (kind : CounterKind) (n : Nat)
    (putter : Option PlayerId := none) (entersWith : Bool := false)
    (entering : Option GameObject := none)
    (applied : Array ReplacementId := #[])
    (cause : Option EventCause := none)
    (order : Array ReplacementId := g.replacementOrder)
    (preBattlefield : Option (Array GameObject) := none) :
    Nat × Array ReplacementId × Option EventCause :=
  let (n', app', c', _, _) :=
    g.replaceCountersPutChoice target kind n (putter := putter) (entersWith := entersWith)
      (entering := entering) (applied := applied) (cause := cause)
      (order := order) (preBattlefield := preBattlefield)
  (n', app', c')

/-- Counters of one kind actually put on `o`. An enters-with replacement is
put by the permanent's controller (ruling 517). Otherwise the explicit
`putter`, the resolving spell or ability, or `o`'s controller. -/
def countersYouPut (g : Game) (o : GameObject) (n : Nat)
    (putter : Option PlayerId := none) (entersWith := false)
    (kind : CounterKind := .charge) : Nat :=
  (g.replaceCountersPut o kind n (putter := putter) (entersWith := entersWith)).1

/-- True when an Aura attached to `o` prevents it from attacking or blocking via an
attached `.applyRule` combat restriction (e.g. Fog on the Barrow-Downs). -/
def enchantedCantAttackOrBlock (g : Game) (o : GameObject) : Bool :=
  g.battlefield.any (fun a =>
    a.attachedTo == some o.id &&
      let aCtrl := g.controllerOf a |>.getD a.owner
      (g.staticAbilities a).any fun
        | .continuous cond? sc mod =>
          StaticAbility.isAttachedHostScope sc &&
            g.matchesStaticScopeFull a aCtrl o sc &&
            cond?.all (fun c => g.evalStaticCondFull a aCtrl c) &&
            mod.flatten.any fun
              | .applyRule r =>
                r.flatten.any fun
                  | .combat (.cantAttack .self) | .combat (.cantBlock .self none) => true
                  | _ => false
              | _ => false
        | _ => false)

/-- Whether `o` may attack as though it didn't have defender (CR 702.3b;
Surveillance Phantasm; Ghalta the Immovable). -/
def mayAttackDespiteDefender (g : Game) (o : GameObject) : Bool :=
  let oCtrl := g.controllerOf o |>.getD o.owner
  let selfOk := (g.staticAbilities o).any fun ab =>
    ab.anyRule fun cond? r =>
      cond?.all (fun c => g.evalStaticCondFull o oCtrl c) &&
        match r with
        | .combat (.attackDespiteDefender .self) => true
        | _ => false
  selfOk ||
    g.battlefield.any fun src =>
      let srcCtrl := g.controllerOf src |>.getD src.owner
      (g.staticAbilities src).any fun ab =>
        ab.anyRule fun cond? r =>
          cond?.all (fun c => g.evalStaticCondFull src srcCtrl c) &&
            match r with
            | .combat (.attackDespiteDefender (.matching sc)) =>
              g.matchesStaticScopeFull src srcCtrl o sc
            | _ => false

/-- Whether `p` currently controls a permanent with any of these subtypes. -/
def controlsAnySubtype (g : Game) (p : PlayerId) (subtypes : Array CardSubtype)
    (ok : GameObject → Bool := fun _ => true) : Bool :=
  (g.permanentsOf p).any (fun o => ok o && subtypes.any (g.hasSubtype o))

/-- Whether `p` can pay `n` life (CR 119.4 / 119.8 / 800.4a). Paying 0 life is always legal for a player in the game. -/
def canPayLife (g : Game) (p : PlayerId) (n : Nat) : Bool :=
  g.stillInGame p &&
    (n == 0 || ((g.player p).life ≥ (n : Int) && !g.lifeLocked p && !g.lifeCantChange p))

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
        match perm.requireSubtype with
        | none => true
        | some t =>
          if liveInExile then g.controlsAnySubtype p #[t]
          else
            match savedDeparturePerms? with
            | some sp => sp.any (fun q => q.player == p && q.requireSubtype == some t)
            | none => g.controlsAnySubtype p #[t]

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

private def coreSorceryTimingOk (g : Game) (p : PlayerId) (o : GameObject) (face : CardDef) : Bool :=
  let actualFace : CardDef :=
    match g.actualPrintedManaCost? o face with
    | some mc => { face with manaCost := mc }
    | none => { face with manaCost := { symbols := #[] } }
  let spellObj : GameObject :=
    { o with
      printed := actualFace
      zone := .stack
      controller := some p
      status := { o.status with faceDown := (face.name == "") } }
  let faceStatics := g.staticAbilities spellObj
  let countPrevMatching (srcObj : GameObject) (srcCtrl : PlayerId) (spellPred : ObjectPred) : Nat :=
    match spellPred with
    | .anyObject => g.loggedSpellsCast p
    | .hasType .creature => g.loggedCreatureSpells p
    | _ =>
      let (lo, hi) := g.turnEventRange g.turnNumber
      GameEvent.foldTurnRange g.events g.turnNumber 0 (fun acc e =>
        match e.change with
        | .rules (.cast (.spellCast snap q _)) =>
          if q == p &&
              g.evalStaticPredFull srcObj srcCtrl (lkiEventObjectAsGameObject snap) spellPred then
            acc + 1
          else acc
        | _ => acc) lo hi
  let selfFlash :=
    faceStatics.any fun ab =>
      ab.anyRule fun cond? r =>
        cond?.all (fun c => g.evalStaticCondFull spellObj p c) &&
          match r with
          | .play (.castAsThoughFlash who spellPred true nth?) =>
            g.matchStaticPlayerFilterFull spellObj p who p &&
              nth?.all (fun n => countPrevMatching spellObj p spellPred + 1 == n)
          | _ => false
  let peerFlash :=
    g.battlefieldAndEmblems.any fun perm =>
      let permCtrl := (g.controllerOf perm).getD perm.owner
      (g.staticAbilities perm).any fun ab =>
        ab.anyRule fun cond? r =>
          cond?.all (fun c => g.evalStaticCondFull perm permCtrl c) &&
            match r with
            | .play (.castAsThoughFlash who spellPred false nth?) =>
              let whoOk := g.matchStaticPlayerFilterFull perm permCtrl who p
              let predOk :=
                match spellPred with
                | .anyObject => true
                | pred => g.evalStaticPredFull perm permCtrl spellObj pred
              let nthOk :=
                match nth? with
                | none => true
                | some n => countPrevMatching perm permCtrl spellPred + 1 == n
              whoOk && predOk && nthOk
            | _ => false
  let (faceTypes, _, _) := g.faceCdaCharacteristics spellObj face
  let originFaceObj := { o with printed := face, status := { o.status with faceDown := (face.name == "") } }
  let originHasFlash := KeywordAbility.hasFlash (g.currentKeywords originFaceObj)
  let faceHasSorcerySpeed :=
    !faceTypes.contains .instant && !faceTypes.contains .land &&
      !KeywordAbility.hasFlash (g.currentKeywords spellObj) && !originHasFlash
  if faceHasSorcerySpeed && !selfFlash && !peerFlash then
    !g.over && !(g.stack.any (·.objectId != o.id)) &&
      g.step.isMainPhase && g.activePlayer == p && g.priority == p
  else
    true

private def isAdventureFace (g : Game) (o : GameObject) (face? : Option CardDef) : Bool :=
  let bc :=
    if o.zone == .exile && o.status.faceDown then g.unmaskedCopiableValues o
    else g.baseCard o
  o.isAdventureSpell ||
    face?.any (fun fc =>
      bc.adventure.any (fun adv =>
        adv.toCardDef == fc || (adv.name == fc.name && fc.name != bc.name)))

private def faceManaValue (g : Game) (o : GameObject) (face? : Option CardDef) : Nat :=
  let isExiledFaceDown := o.zone == .exile && o.status.faceDown
  let bc := if isExiledFaceDown then g.unmaskedCopiableValues o else g.baseCard o
  match face? with
  | some fc =>
    if !isExiledFaceDown && !isAdventureFace g o face? && fc == bc then
      g.objectManaValue o
    else
      match g.actualPrintedManaCost? o fc with
      | none => 0
      | some mc =>
        if o.zone != .stack then mc.manaValue
        else if o.isLkiSnapshot then
          match o.chosenX with
          | some x => (mc.substituteX x).manaValue
          | none => mc.manaValue
        else
          let x := (o.chosenX.orElse (fun _ => g.chosenXOf? o.id)).getD 0
          (mc.substituteX x).manaValue
  | none =>
    if isExiledFaceDown then bc.manaCost.manaValue
    else g.objectManaValue o

/-- Best active or pre-departure `.playFromExile` permission granting `p` permission
to play `o` from exile (CR 601.1a / 611.2a). -/
def playPermissionFor? (g : Game) (p : PlayerId) (o : GameObject)
    (face? : Option CardDef := none) : Option PlayPermission :=
  let perms0 :=
    let base := g.playPermissionsFor p o
    if g.stillInGame p && o.zone == .exile && g.mayCastExiledBySource p o then
      base.push { player := p, anyMana := true }
    else base
  let isAdv := isAdventureFace g o face?
  let perms :=
    if isAdv then perms0.filter (!·.fromAdventure) else perms0
  if perms.isEmpty then none
  else
    let isExiledFaceDown := o.zone == .exile && o.status.faceDown
    let bc := if isExiledFaceDown then g.unmaskedCopiableValues o else g.baseCard o
    let oKws :=
      if isExiledFaceDown then
        g.currentKeywords { o with printed := bc, status := { o.status with faceDown := false } }
      else g.currentKeywords o
    let defaultFace := { bc with keywords := oKws }
    let face :=
      match face? with
      | some fc =>
        if !isAdv && fc == bc then defaultFace
        else if !isAdv && !fc.name.isEmpty && fc.name == bc.name then
          { fc with keywords := KeywordAbility.merge fc.keywords oKws }
        else fc
      | none => defaultFace
    let timingOk := coreSorceryTimingOk g p o face
    let timingFiltered :=
      if timingOk then perms
      else
        let ign := perms.filter (·.ignoreTiming)
        if ign.isEmpty then perms else ign
    let mv := faceManaValue g o face?
    let score (perm : PlayPermission) : Nat :=
      let lifeOk := !perm.payLifeEqualManaValue || g.canPayLife p mv
      (if lifeOk then 32 else 0) +
        (if perm.withoutManaCost then 16 else 0) +
        (if perm.payLifeEqualManaValue && lifeOk then 8 else 0) +
        (if perm.anyMana then 4 else 0) +
        (if perm.ignoreTiming then 2 else 0) +
        (if !perm.fromAdventure then 1 else 0)
    timingFiltered.foldl (fun best? perm =>
      match best? with
      | none => some perm
      | some b => if score perm >= score b then some perm else some b) none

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
      match perm.requireSubtype with
      | none => true
      | some t =>
        if liveInExile then g.controlsAnySubtype perm.player #[t]
        else
          match savedDeparturePerms? with
          | some sp => sp.any (fun q => q.player == perm.player && q.requireSubtype == some t)
          | none => g.controlsAnySubtype perm.player #[t]

/-- Best active `.playFromExile` permission across living grantees for unattributed
mana-cost queries (`Costs.playManaCost` when `origPerm == none && card.controller == none`). -/
def bestActivePlayPermission? (g : Game) (o : GameObject)
    (face? : Option CardDef := none) : Option PlayPermission :=
  let perms0 :=
    g.activePlayPermissions o ++
      (if o.zone == .exile then
        g.livingPlayers.filterMap (fun pl =>
          if g.mayCastExiledBySource pl.id o then some { player := pl.id, anyMana := true } else none)
       else #[])
  let perms :=
    if isAdventureFace g o face? then perms0.filter (!·.fromAdventure) else perms0
  if perms.isEmpty then none
  else
    let mv := faceManaValue g o face?
    let score (perm : PlayPermission) : Nat :=
      let lifeOk := !perm.payLifeEqualManaValue || g.canPayLife perm.player mv
      (if lifeOk then 32 else 0) +
        (if perm.withoutManaCost then 16 else 0) +
        (if perm.payLifeEqualManaValue && lifeOk then 8 else 0) +
        (if perm.anyMana then 4 else 0) +
        (if perm.ignoreTiming then 2 else 0) +
        (if !perm.fromAdventure then 1 else 0)
    perms.foldl (fun best? perm =>
      match best? with
      | none => some perm
      | some b => if score perm >= score b then some perm else some b) none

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

/-- Intrinsic enters-tapped replacement check for whether `o` enters the battlefield
tapped under `p`'s control (CR 614.1c / 614.12 / 616.1e; rulings 808 / 809). -/
def selfEntersTapped (g : Game) (p : PlayerId) (o : GameObject)
    (ok : GameObject → Bool := fun _ => true) : Bool :=
  let oBf : GameObject := { o with zone := .battlefield, controller := some p, defaultController := some p }
  let proposed := GameEvent.moved g.turnNumber
    { controller := some p, owner := o.owner, types := g.types oBf
      subtypes := g.subtypes oBf } .stack .battlefield
    (cause := .gameRule .permanentSpellResolved)
  if !proposed.watches .wouldEnterBattlefield then false
  else
    (g.staticAbilities oBf).any fun ab =>
      ab.anyReplacement fun cond? sp =>
        cond?.all (fun c => g.evalStaticCondFull oBf p c ok) &&
          match sp with
          | .entersTapped .self unless? =>
            match unless? with
            | none => true
            | some u => !(g.evalStaticCondFull oBf p u ok)
          | _ => false

/-- Whether `src` matches `ProtectionQuality` `q` as evaluated on `holder`
(CR 702.16b,e,f,j). -/
def matchesProtectionQuality (g : Game) (holder src : GameObject) (q : ProtectionQuality)
    (youOverride? : Option PlayerId := none) : Bool :=
  let youP := youOverride?.getD (g.you holder)
  match q with
  | .color (.literal c) => (g.colors src).contains c
  | .color .chosenOnSource =>
    match holder.status.chosenColor with
    | some c => (g.colors src).contains c
    | none => false
  | .color (.fromStep _) => false
  | .color .commanderIdentity =>
    let pl := g.player youP
    if !pl.hasCommander then false
    else
      let cols := g.colors src
      Color.all.any fun c => pl.commanderColorIdentity.contains c && cols.contains c
  | .cardType ct => g.hasType src ct
  | .chosenCardType =>
    match holder.status.chosenCardType with
    | some t => g.hasType src t
    | none => false
  | .subtype (.literal s) => g.hasSubtype src s
  | .subtype .chosenOnSource =>
    match holder.status.chosenCreatureType with
    | some ty => g.hasSubtype src ty
    | none => false
  | .subtype (.fromStep _) => false
  | .quality pred => g.evalStaticPredFull holder youP src pred
  | .everything => true
  | .allColors => !(g.colors src).isColorless
  | .colorless => (g.colors src).isColorless

/-- Protection from the source's colors, card type, subtype, quality, or everything
(CR 702.16 / 613.1c–f). -/
def protectedFrom (g : Game) (o src : GameObject) : Bool :=
  (g.effectiveKeywords o).any fun
    | .protection q => g.matchesProtectionQuality o src q
    | _ => false

/-- Whether spell/ability source `src` matches `"hexproof from [quality]"` `q`
evaluated with respect to `holder` (CR 702.11d / 613.1c–f). -/
def matchesQualityFilter (g : Game) (holder src : GameObject) (q : QualityFilter)
    (youOverride? : Option PlayerId := none) : Bool :=
  let youP := youOverride?.getD (g.you holder)
  match q with
  | .color c => g.matchesProtectionQuality holder src (.color c) (youOverride? := some youP)
  | .cardType ct => g.hasType src ct
  | .subtype s => g.matchesProtectionQuality holder src (.subtype s) (youOverride? := some youP)
  | .objectPred pred => g.evalStaticPredFull holder youP src pred
  | .multicolored => (g.colors src).isMulticolored

/-- Whether permanent `o` has unconditional hexproof or hexproof from `src?`
(CR 702.11b,d / 613.1c–f). -/
def hasHexproofFrom (g : Game) (o : GameObject) (src? : Option GameObject := none) : Bool :=
  g.hasHexproof o ||
    match src? with
    | none => false
    | some src =>
      (g.effectiveKeywords o).any fun
        | .hexproof (some q) => g.matchesQualityFilter o src q
        | _ => false

/-- Whether battlefield Aura `auraObj` may enchant `host` after Layer 4 and
Layer 6 evaluation, including protection and CR 303.4a `enchantRestriction`
(CR 303.4 / 613.1d / 613.1f / 702.16c / 704.5m). -/
def auraObjCanEnchant (g : Game) (host auraObj : GameObject) : Bool :=
  let statics := g.staticAbilities auraObj
  let auraCtrl := g.you auraObj
  host.isOnBattlefield && !g.protectedFrom host auraObj &&
    match statics.findSome? StaticAbility.enchantRestriction? with
    | none => g.isCreature host
    | some slot =>
      let matchesDom (dom : TargetDomain) : Bool :=
        match dom with
        | .object _ pred => g.evalStaticPredFull auraObj auraCtrl host pred
        | .anyOf ds => ds.any fun
            | .object _ pred => g.evalStaticPredFull auraObj auraCtrl host pred
            | _ => false
        | _ => false
      matchesDom slot.domain

/-- Reconstruct a pre-batch `Game` board for CR 303.4f / 614.12 ETB replacement
and Aura host legality checks so co-entering permanents' static abilities do not
contaminate evaluation during simultaneous entry, while keeping effects scoped
to `enteringId?` or active replacement effects visible. -/
def preBatchAuraBoard (g : Game) (preBf? : Option (Array GameObject) := none)
    (enteringId? : Option ObjectId := none) : Game :=
  let isolatedEffects : Array (EffectId × ContinuousEffectSpec) :=
    if !g.currentBatch.isSome then g.activeEffects
    else
      match enteringId? with
      | none => g.openBatch.effects
      | some eid =>
        let extra := g.activeEffects.filter fun (efId, eff) =>
          !g.openBatch.effects.any (·.1 == efId) &&
            match eff with
            | .layered (.objects #[tid]) .. => tid == eid
            | .replacement .. => true
            | _ => false
        g.openBatch.effects ++ extra
  match preBf? with
  | some preBf =>
    let nonBf := g.objects.filter (fun o => o.zone != .battlefield && !preBf.any (·.id == o.id))
    { g.withObjects (preBf ++ nonBf) with activeEffects := isolatedEffects }
  | none =>
    if g.currentBatch.isSome then
      let objs :=
        match enteringId? with
        | some eid =>
          if g.openBatch.objects.any (·.id == eid) then g.openBatch.objects
          else
            match g.findObject? eid with
            | some eo => g.openBatch.objects.push eo
            | none => g.openBatch.objects
        | none => g.openBatch.objects
      { g.withObjects objs with
        players := g.openBatch.players
        activeEffects := isolatedEffects
        stack := g.openBatch.stack }
    else g


/-- Whether `blocker`'s static abilities currently allow it to be declared as
a blocker (CR 509.1b). Checked only when declaring blockers. -/
def mayDeclareAsBlocker (g : Game) (blocker : GameObject) : Bool :=
  let bCtrl := g.controllerOf blocker |>.getD blocker.owner
  (g.staticAbilities blocker).all fun ab =>
    !ab.anyRule fun cond? r =>
      cond?.all (fun c => g.evalStaticCondFull blocker bCtrl c) &&
        match r with
        | .combat (.cantBlock .self none) => true
        | .combat (.cantBlock .self (some u)) => !(g.evalStaticCondFull blocker bCtrl u)
        | _ => false

def canAttack (g : Game) (o : GameObject) : Bool :=
  let oCtrl := g.controllerOf o |>.getD o.owner
  o.isOnBattlefield && g.isCreature o &&
  g.controlledBy o g.activePlayer &&
  !o.status.tapped && (!g.hasDefender o || g.mayAttackDespiteDefender o) &&
  !g.hasSummoningSickness o &&
  !g.enchantedCantAttackOrBlock o &&
  (g.staticAbilities o).all fun ab =>
    !ab.anyRule fun cond? r =>
      cond?.all (fun c => g.evalStaticCondFull o oCtrl c) &&
        match r with
        | .combat (.cantAttack .self) => true
        | .combat (.cantAttackUnless .self need) => !(g.evalStaticCondFull o oCtrl need)
        | _ => false

/-- Whether `o` can't attack alone (CR 508.1d). -/
def hasCantAttackAlone (g : Game) (o : GameObject) : Bool :=
  let oCtrl := g.controllerOf o |>.getD o.owner
  (g.staticAbilities o).any fun ab =>
    ab.anyRule fun cond? r =>
      cond?.all (fun c => g.evalStaticCondFull o oCtrl c) &&
        match r with
        | .combat (.cantAttackAlone .self) => true
        | _ => false

/-- Whether `attacker` is forbidden from attacking `defender` (or planeswalkers
`defender` controls when `isPlaneswalker == true`) by an active `PlayerRule.cantAttackPlayer`
or static `.player (.cantAttack ...)` (CR 508.1b,d / Chronomantic Escape Ruling 1381). -/
def playerCantAttackTarget (g : Game) (attacker defender : PlayerId)
    (isPlaneswalker : Bool := false) : Bool :=
  g.activeEffects.any (fun (_, s) =>
    match s with
    | .playerRule q (.cantAttackPlayer tgt?) d =>
      q == attacker && g.durationActive d &&
        (tgt?.isNone || (!isPlaneswalker && tgt? == some defender))
    | _ => false) ||
  g.battlefield.any (fun src =>
    let srcCtrl := g.controllerOf src |>.getD src.owner
    (g.staticAbilities src).any fun ab =>
      ab.anyRule fun cond? r =>
        cond?.all (fun c => g.evalStaticCondFull src srcCtrl c) &&
          match r with
          | .player (.cantAttack pf) => g.matchStaticPlayerFilterFull src srcCtrl pf attacker
          | _ => false)

/-- Whether `p` is forbidden from activating planeswalkers' loyalty abilities (CR 606 / 101.2, e.g. The Immortal Sun). -/
def loyaltyAbilitiesForbidden (g : Game) (p : PlayerId) : Bool :=
  g.activeEffects.any (fun (_, s) =>
    match s with
    | .gameRule .cantActivateLoyaltyAbilities d => g.durationActive d
    | _ => false) ||
  g.battlefield.any fun src =>
    let srcCtrl := g.controllerOf src |>.getD src.owner
    (g.staticAbilities src).any fun ab =>
      ab.anyRule fun cond? r =>
        cond?.all (fun c => g.evalStaticCondFull src srcCtrl c) &&
          match r with
          | .player (.forbidAbilityActivation pf .loyalty) =>
            g.matchStaticPlayerFilterFull src srcCtrl pf p
          | _ => false

/-- All players currently goading `o` via designation, active continuous `.gameRule (.goaded ..)`,
or battlefield static `.combat (.goaded ..)` (CR 701.15b, e.g. Kang / Koloth). -/
def effectiveGoadersOf (g : Game) (o : GameObject) : Array PlayerId := Id.run do
  let mut goaders : Array PlayerId := o.status.goadedBy
  for (_, s) in g.activeEffects do
    match s with
    | .gameRule (.goaded oid goader) d =>
      if oid == o.id && g.durationActive d && !goaders.contains goader then
        goaders := goaders.push goader
    | _ => pure ()
  for src in g.battlefield do
    let srcCtrl := g.controllerOf src |>.getD src.owner
    for ab in g.staticAbilities src do
      if ab.anyRule (fun cond? r =>
          cond?.all (fun c => g.evalStaticCondFull src srcCtrl c) &&
            match r with
            | .combat (.goaded .self) => src.id == o.id
            | .combat (.goaded (.matching sc)) => g.matchesStaticScopeFull src srcCtrl o sc
            | _ => false) then
        if !goaders.contains srcCtrl then
          goaders := goaders.push srcCtrl
  return goaders

/-- Whether creature `o` is forbidden from attacking `dest` (or a planeswalker `dest`
controls when `isPlaneswalker == true`) by a per-object `.gameRule (.cantAttackPlayer ..)`
or battlefield static `.combat (.cantAttackPlayer ..)` (CR 508.1c, e.g. Promise of Loyalty). -/
def creatureCantAttackDest (g : Game) (o : GameObject) (dest : PlayerId)
    (isPlaneswalker : Bool := false) : Bool :=
  let oCtrl := g.controllerOf o |>.getD o.owner
  g.activeEffects.any (fun (_, s) =>
    match s with
    | .gameRule (.cantAttackPlayer oid prot protPw) d =>
      oid == o.id && prot == dest && (!isPlaneswalker || protPw) && g.durationActive d
    | _ => false) ||
  (g.staticAbilities o).any (fun ab =>
    ab.anyRule fun cond? r =>
      cond?.all (fun c => g.evalStaticCondFull o oCtrl c) &&
        match r with
        | .combat (.cantAttackPlayer _ defFilter pw?) =>
          (!isPlaneswalker || pw?.isSome) && g.matchStaticPlayerFilterFull o oCtrl defFilter dest
        | _ => false) ||
  g.battlefield.any fun src =>
    let srcCtrl := g.controllerOf src |>.getD src.owner
    (g.staticAbilities src).any fun ab =>
      ab.anyRule fun cond? r =>
        cond?.all (fun c => g.evalStaticCondFull src srcCtrl c) &&
          match r with
          | .combat (.cantAttackPlayer atkPred defFilter pw?) =>
            (!isPlaneswalker || pw?.isSome) &&
              g.matchStaticPlayerFilterFull src srcCtrl defFilter dest &&
              g.evalStaticPredFull src srcCtrl o atkPred
          | _ => false

/-- Whether `o` may be exerted as it attacks right now (CR 701.43d, e.g. Combat Celebrant). -/
def canExertAsItAttacks (g : Game) (o : GameObject) : Bool :=
  let oCtrl := g.controllerOf o |>.getD o.owner
  let notExerted := !GameEvent.exertedThisTurn g.events g.turnNumber o.id
  ((g.staticAbilities o).any fun ab =>
    ab.anyRule fun cond? r =>
      cond?.all (fun c => g.evalStaticCondFull o oCtrl c) &&
        match r with
        | .combat (.mayExertAsItAttacks .self onlyOnce) => !onlyOnce || notExerted
        | _ => false) ||
  g.battlefield.any fun src =>
    let srcCtrl := g.controllerOf src |>.getD src.owner
    (g.staticAbilities src).any fun ab =>
      ab.anyRule fun cond? r =>
        cond?.all (fun c => g.evalStaticCondFull src srcCtrl c) &&
          match r with
          | .combat (.mayExertAsItAttacks (.matching sc) onlyOnce) =>
            (!onlyOnce || notExerted) && g.matchesStaticScopeFull src srcCtrl o sc
          | _ => false

/-- Power multiplier when `o` crews a Vehicle or stations a Spacecraft
(CR 702.122 / 702.184, e.g. Captain Hikaru Sulu's 3× multiplier). -/
def crewStationPowerMultiplier (g : Game) (o : GameObject) : Nat := Id.run do
  let oCtrl := g.controllerOf o |>.getD o.owner
  let mut mult : Nat := 1
  for ab in g.staticAbilities o do
    match ab with
    | .ruleModifying cond? rule =>
      if cond?.all (fun c => g.evalStaticCondFull o oCtrl c) then
        for r in rule.flatten do
          match r with
          | .game (.crewStationPowerMultiplier .self f) =>
            if f > 0 then mult := mult * f
          | _ => pure ()
    | _ => pure ()
  for src in g.battlefield do
    let srcCtrl := g.controllerOf src |>.getD src.owner
    for ab in g.staticAbilities src do
      match ab with
      | .ruleModifying cond? rule =>
        if cond?.all (fun c => g.evalStaticCondFull src srcCtrl c) then
          for r in rule.flatten do
            match r with
            | .game (.crewStationPowerMultiplier (.matching sc) f) =>
              if f > 0 && g.matchesStaticScopeFull src srcCtrl o sc then
                mult := mult * f
            | _ => pure ()
      | _ => pure ()
  return mult

/-- Signed effective power contributed by creature `c` when crewing `vehicleId`
(CR 702.122a; preserves negative power while applying `crewStationPowerMultiplier`
when `vehicleId` is a Vehicle). -/
def effectiveCrewPowerInt (g : Game) (c : GameObject) (vehicleId : ObjectId) : Int :=
  let isVeh : Bool :=
    match g.findObject? vehicleId with
    | some v => g.hasSubtype v .vehicle
    | none => g.proposedSpell.any (fun prop => prop.sourceId == some vehicleId && g.hasSubtype prop.original .vehicle)
  let mult := if isVeh then g.crewStationPowerMultiplier c else 1
  (g.snapshotPower c) * Int.ofNat mult

/-- Non-negative effective power contributed by creature `c` when crewing `vehicleId`
for subset-sum availability checks (negative-power creatures never help reach crew N). -/
def effectiveCrewPower (g : Game) (c : GameObject) (vehicleId : ObjectId) : Nat :=
  (g.effectiveCrewPowerInt c vehicleId).toNat

/-- Whether permanent `o` untaps during `active`'s untap step via a static
`untapDuringOthersUntapStep` effect (CR 502.3, e.g. Unwinding Clock). -/
def untapsDuringOtherUntapStep (g : Game) (o : GameObject) (active : PlayerId) : Bool :=
  !g.controlledBy o active &&
  g.battlefield.any fun src =>
    let srcCtrl := g.controllerOf src |>.getD src.owner
    srcCtrl != active &&
      (g.staticAbilities src).any fun ab =>
        ab.anyRule fun cond? r =>
          cond?.all (fun c => g.evalStaticCondFull src srcCtrl c) &&
            match r with
            | .game (.untapDuringOthersUntapStep sc) =>
              g.matchesStaticScopeFull src srcCtrl o sc
            | _ => false

/-- Whether advancing past `g.step` begins an extra combat phase (CR 500.8:
Combat Celebrant / Hulk Enrage after combat, Own the Day after current main,
World at War after first postcombat main, or regular combat after an extra
precombat-main combat + main pair). -/
def nextStepIsExtraCombat (g : Game) : Bool :=
  (g.step == .endOfCombat && g.additionalCombatPhases > 0) ||
  (g.step == .precombatMain && !g.pendingAfterCurrentMainCombats.isEmpty) ||
  (g.step == .postcombatMain &&
    (!g.pendingAfterCurrentMainCombats.isEmpty || g.regularCombatPending ||
      !g.scheduledPostMainCombats.isEmpty))

/-- Active `PlayerRule.nextSpellHasKeyword` continuous effects for `p` (e.g. Võx). -/
def nextSpellKeywordGrants (g : Game) (p : PlayerId) : Array (EffectId × ObjectPred × KeywordAbility) :=
  g.activeEffects.filterMap fun (eid, s) =>
    match s with
    | .playerRule q (.nextSpellHasKeyword pred kw) d =>
      if q == p && g.durationActive d then some (eid, pred, kw) else none
    | _ => none

/-- Keywords from `nextSpellKeywordGrants` matching `spell` as cast by `p`. -/
def matchingNextSpellKeywords (g : Game) (p : PlayerId) (spell : GameObject) : Array KeywordAbility :=
  (g.nextSpellKeywordGrants p).filterMap fun (_, pred, kw) =>
    if g.evalStaticPredFull spell p spell pred then some kw else none

/-- Keywords granted to `spell` as cast by `p` by battlefield static
`StaticPlayRule.grantKeywordToSpells` abilities (e.g. Hugh, First of Many granting replicate). -/
def staticSpellKeywordGrants (g : Game) (p : PlayerId) (spell : GameObject) : Array KeywordAbility := Id.run do
  let mut out : Array KeywordAbility := #[]
  for src in g.battlefield do
    let srcCtrl := g.controllerOf src |>.getD src.owner
    for ab in g.staticAbilities src do
      match ab with
      | .ruleModifying cond? rule =>
        if cond?.all (fun c => g.evalStaticCondFull src srcCtrl c) then
          for r in rule.flatten do
            match r with
            | .play (.grantKeywordToSpells who spellPred kw false) =>
              if g.matchStaticPlayerFilterFull src srcCtrl who p &&
                  g.evalStaticPredFull src srcCtrl spell spellPred then
                out := out.push kw
            | _ => pure ()
      | _ => pure ()
  return out

/-- Whether permanent `o` can't be beamed up (returned to hand as a beam-me-up cost, CR 702.196a). -/
def cantBeBeamedUp (g : Game) (o : GameObject) : Bool :=
  let oCtrl := g.controllerOf o |>.getD o.owner
  ((g.staticAbilities o).any fun ab =>
    ab.anyRule fun cond? r =>
      cond?.all (fun c => g.evalStaticCondFull o oCtrl c) &&
        match r with
        | .game (.cantBeBeamedUp .self) => true
        | _ => false) ||
  g.battlefield.any fun src =>
    let srcCtrl := g.controllerOf src |>.getD src.owner
    (g.staticAbilities src).any fun ab =>
      ab.anyRule fun cond? r =>
        cond?.all (fun c => g.evalStaticCondFull src srcCtrl c) &&
          match r with
          | .game (.cantBeBeamedUp (.matching sc)) => g.matchesStaticScopeFull src srcCtrl o sc
          | _ => false

/-- Whether permanent `o` can't phase in (CR 702.26). -/
def cantPhaseIn (g : Game) (o : GameObject) : Bool :=
  g.battlefield.any fun src =>
    let srcCtrl := g.controllerOf src |>.getD src.owner
    (g.staticAbilities src).any fun ab =>
      ab.anyRule fun cond? r =>
        cond?.all (fun c => g.evalStaticCondFull src srcCtrl c) &&
          match r with
          | .game (.cantPhaseIn sc) =>
            g.evalStaticPredFull src srcCtrl o sc.pred
          | _ => false

/-- Whether `o`'s controller may choose not to untap `o` during their untap step (CR 502.3). -/
def mayChooseNotToUntap (g : Game) (o : GameObject) : Bool :=
  let oCtrl := g.controllerOf o |>.getD o.owner
  ((g.staticAbilities o).any fun ab =>
    ab.anyRule fun cond? r =>
      cond?.all (fun c => g.evalStaticCondFull o oCtrl c) &&
        match r with
        | .game (.mayChooseNotToUntap .self) => true
        | _ => false) ||
  g.battlefield.any fun src =>
    let srcCtrl := g.controllerOf src |>.getD src.owner
    (g.staticAbilities src).any fun ab =>
      ab.anyRule fun cond? r =>
        cond?.all (fun c => g.evalStaticCondFull src srcCtrl c) &&
          match r with
          | .game (.mayChooseNotToUntap (.matching sc)) => g.matchesStaticScopeFull src srcCtrl o sc
          | _ => false

/-- Whether `p` can't sacrifice permanent `o` (CR 701.21a). -/
def cantSacrificeObject (g : Game) (p : PlayerId) (o : GameObject) : Bool :=
  g.battlefield.any fun src =>
    let srcCtrl := g.controllerOf src |>.getD src.owner
    (g.staticAbilities src).any fun ab =>
      ab.anyRule fun cond? r =>
        cond?.all (fun c => g.evalStaticCondFull src srcCtrl c) &&
          match r with
          | .player (.cantSacrifice pf pred) =>
            g.matchStaticPlayerFilterFull src srcCtrl pf p &&
              g.evalStaticPredFull src srcCtrl o pred
          | _ => false

/-- Whether `p` doesn't lose the game for having 0 or less life (CR 104.3b / 704.5a). -/
def dontLoseForZeroLife (g : Game) (p : PlayerId) : Bool :=
  g.battlefield.any fun src =>
    let srcCtrl := g.controllerOf src |>.getD src.owner
    (g.staticAbilities src).any fun ab =>
      ab.anyRule fun cond? r =>
        cond?.all (fun c => g.evalStaticCondFull src srcCtrl c) &&
          match r with
          | .player (.dontLoseForZeroLife pf) => g.matchStaticPlayerFilterFull src srcCtrl pf p
          | _ => false

/-- Whether `target` can't be targeted by `source` (controlled by `sourceCtrl`, `isAbility` indicating an ability vs spell, CR 115). -/
def cantBeTargetedBySource (g : Game) (target source : GameObject) (sourceCtrl : PlayerId)
    (isAbility : Bool) : Bool :=
  let tCtrl := g.controllerOf target |>.getD target.owner
  let matchesRule (holder : GameObject) (holderCtrl : PlayerId) (srcPred : ObjectPred)
      (ctrl? : Option PlayerFilter) (abOnly : Bool) : Bool :=
    (!abOnly || isAbility) &&
      ctrl?.all (fun pf => g.matchStaticPlayerFilterFull holder holderCtrl pf sourceCtrl) &&
      g.evalStaticPredFull holder holderCtrl source srcPred
  ((g.staticAbilities target).any fun ab =>
    ab.anyRule fun cond? r =>
      cond?.all (fun c => g.evalStaticCondFull target tCtrl c) &&
        match r with
        | .game (.cantBeTargetedBy .self sp cf? abOnly) => matchesRule target tCtrl sp cf? abOnly
        | _ => false) ||
  g.battlefield.any fun src =>
    let srcCtrl := g.controllerOf src |>.getD src.owner
    (g.staticAbilities src).any fun ab =>
      ab.anyRule fun cond? r =>
        cond?.all (fun c => g.evalStaticCondFull src srcCtrl c) &&
          match r with
          | .game (.cantBeTargetedBy (.matching sc) sp cf? abOnly) =>
            g.matchesStaticScopeFull src srcCtrl target sc && matchesRule src srcCtrl sp cf? abOnly
          | _ => false

/-- Counter kind that can be removed from `o` instead of destroying it via a
`.saveFromDestroyRemoveCounters` static replacement (CR 614.1a). -/
def saveFromDestroyCounterKind? (g : Game) (o : GameObject) : Option CounterKind :=
  if !o.isOnBattlefield then none
  else
    g.battlefield.findSome? fun src =>
      let srcCtrl := g.controllerOf src |>.getD src.owner
      (g.staticAbilities src).findSome? fun ab =>
        match ab with
        | .replacement cond? spec =>
          if cond?.all (fun c => g.evalStaticCondFull src srcCtrl c) then
            spec.flatten.findSome? fun
              | .saveFromDestroyRemoveCounters sc k =>
                if o.status.counterCount k > 0 && g.matchesStaticScopeFull src srcCtrl o sc then
                  some k
                else none
              | _ => none
          else none
        | _ => none

/-- Evaluate a `Condition` or `ObjectPred` that may mention evaluated power/toughness
and Layer 6 keywords (for combat blocking rules such as `cantBeBlockedIfPowerAtMost` /
`smallCreaturesYouControlUnblockable`). -/
private def evalCombatStatPred (g : Game) (src : GameObject) (srcCtrl : PlayerId)
    (target : GameObject) (pred : ObjectPred) : Bool :=
  g.evalStaticPredFull src srcCtrl target pred

/-- Whether `o` can't be blocked, printed or granted in Layer 6
(CR 509.1b / 611.2a / 613.1f), or while its power/toughness satisfies a combat rule. -/
def hasCantBeBlocked (g : Game) (o : GameObject) : Bool :=
  let oCtrl := g.controllerOf o |>.getD o.owner
  let selfUnblockable :=
    (g.staticAbilities o).any fun ab =>
      ab.anyRule fun cond? r =>
        match r with
        | .combat (.cantBeBlocked .self) =>
          match cond? with
          | none => true
          | some (.forAll .this pred) => o.isOnBattlefield && g.evalCombatStatPred o oCtrl o pred
          | some c => o.isOnBattlefield && g.evalStaticCondFull o oCtrl c
        | _ => false
  selfUnblockable ||
    (!o.isLkiSnapshot && o.isOnBattlefield &&
      g.battlefield.any fun src =>
        let srcCtrl := g.controllerOf src |>.getD src.owner
        (g.staticAbilities src).any fun ab =>
          ab.anyRule fun cond? r =>
            cond?.all (fun c => g.evalStaticCondFull src srcCtrl c) &&
              match r with
              | .combat (.cantBeBlocked (.matching sc)) =>
                sc.zones.zones.contains o.zone.kind &&
                  g.evalCombatStatPred src srcCtrl o sc.pred
              | _ => false)

/-- Minimum number of creatures required to block `o`, or `0` if unrestricted.
Menace is 2; Troll of Khazad-dûm is 3. -/
def minBlockersRequired (g : Game) (o : GameObject) : Nat :=
  let oCtrl := g.controllerOf o |>.getD o.owner
  let fromStatic :=
    (g.staticAbilities o).foldl (fun acc ab =>
      match ab with
      | .ruleModifying cond? rule =>
        if cond?.all (fun c => g.evalStaticCondFull o oCtrl c) then
          rule.flatten.foldl (fun a r =>
            match r with
            | .combat (.minBlockers .self n) => max a n
            | _ => a) acc
        else acc
      | _ => acc) 0
  max fromStatic (if g.hasMenace o then 2 else 0)

/-- Maximum number of creatures that may block `o`, if a static caps it. -/
def maxBlockersAllowed (g : Game) (o : GameObject) : Option Nat :=
  let oCtrl := g.controllerOf o |>.getD o.owner
  (g.staticAbilities o).foldl (fun acc ab =>
    match ab with
    | .ruleModifying cond? rule =>
      if cond?.all (fun c => g.evalStaticCondFull o oCtrl c) then
        rule.flatten.foldl (fun a r =>
          match r with
          | .combat (.maxBlockers .self n) =>
            some (match a with | some m => min m n | none => n)
          | _ => a) acc
      else acc
    | _ => acc) none

/-- True when `n` blockers is a legal number for `attacker` (CR 702.111b).
Zero is always legal (the attacker is unblocked). -/
def legalBlockerCount (g : Game) (attacker : GameObject) (n : Nat) : Bool :=
  let need := g.minBlockersRequired attacker
  let underMax :=
    match g.maxBlockersAllowed attacker with
    | none => true
    | some m => n ≤ m
  (n == 0 || need <= 1 || n >= need) && underMax

/-- Creatures with flying can't attack this player or block their creatures. -/
def leftoverFlyingRestriction (g : Game) (p : PlayerId) : Bool :=
  (g.permanentsOf p).any (fun o =>
    (g.staticAbilities o).any fun ab =>
      ab.anyRule fun cond? r =>
        cond?.all (fun c => g.evalStaticCondFull o p c) &&
          match r with
          | .combat (.cantAttackPlayer (.all #[.hasType .creature, .hasKeyword .flying]) .you) => true
          | _ => false)

/-- Evaluate a CR 702.14 `[land-predicate]walk` predicate against one land `o`
controlled by the defending player. -/
private partial def landMatchesLandwalkPred (g : Game) (o : GameObject) : ObjectPred → Bool
  | .anyObject => g.isLand o
  | .hasType t => g.hasType o t
  | .hasSubtype (.literal s) => g.hasSubtype o s
  | .hasSupertype st => g.hasSupertype o st
  | .not p => !g.landMatchesLandwalkPred o p
  | .all ps => ps.all (g.landMatchesLandwalkPred o)
  | .any ps => ps.any (g.landMatchesLandwalkPred o)
  | _ => false

/-- True when `attacker` has any `.landwalk pred` keyword (already Layer-3
text-changed in Layer 6) and `defender` controls a matching land (CR 702.14). -/
def isLandwalkUnblockable (g : Game) (attacker : GameObject) (defender : PlayerId) : Bool :=
  (g.currentKeywords attacker).any fun
    | .landwalk pred =>
      (g.permanentsOf defender).any fun land =>
        g.isLand land && g.landMatchesLandwalkPred land pred
    | _ => false

/-- Whether `blocker` may be assigned to `attacker` as one creature in a
declaration (CR 509.1b / 702.14 / 702.16f / 702.147a / 805.10d–e / 810.7). Menace is not a pairwise restriction. -/
def canBlock (g : Game) (blocker attacker : GameObject) : Bool :=
  let defender := g.defendingPlayerOf attacker
  let atkCtrl := g.controllerOf attacker |>.getD attacker.owner
  let landwalkUnblockable := g.isLandwalkUnblockable attacker defender
  let controlledByDefendingTeam :=
    g.controlledBy blocker defender ||
      g.livingPlayers.any (fun m => g.areTeammates defender m.id && g.controlledBy blocker m.id)
  let blockedByStaticRule :=
    (g.staticAbilities attacker).any fun ab =>
      ab.anyRule fun cond? r =>
        cond?.all (fun c => g.evalStaticCondFull attacker atkCtrl c) &&
          match r with
          | .combat (.cantBeBlockedBy .self pred) =>
            g.evalCombatStatPred attacker atkCtrl blocker pred
          | _ => false
  blocker.isOnBattlefield && g.isCreature blocker &&
  controlledByDefendingTeam && !blocker.status.tapped &&
  blocker.status.blocking.isEmpty && !g.cantBlockUntilEot blocker &&
  !g.hasDecayed blocker &&
  g.mayDeclareAsBlocker blocker &&
  !g.enchantedCantAttackOrBlock blocker &&
  (!g.creaturesWithoutFlyingCantBlock || g.hasFlying blocker) &&
  attacker.status.attacking &&
  !g.protectedFrom attacker blocker &&
  !g.hasCantBeBlocked attacker &&
  !landwalkUnblockable &&
  !blockedByStaticRule &&
  (!g.hasFlying attacker ||
    g.hasFlying blocker || g.hasReach blocker) &&
  (!g.hasFear attacker || g.isArtifact blocker || (g.colors blocker).contains .black) &&
  !(g.hasFlying blocker &&
    match g.controllerOf attacker with
    | some p => g.leftoverFlyingRestriction p
    | none => false) &&
  (!(g.hasShadow attacker) || g.hasShadow blocker) &&
  (!(g.hasShadow blocker) || g.hasShadow attacker) &&
  !(match g.cantBeBlockedByPlayer attacker with
    | some pid => g.controlledBy blocker pid
    | none => false) &&
  !(g.cantBeBlockedExceptByHasteUntilEot attacker && !g.hasHaste blocker)

/-- True when `id` is the source of a chapter ability waiting or on the stack
(CR 715.4). -/
def sagaChapterPending (g : Game) (id : ObjectId) : Bool :=
  let waiting :=
    g.waitingTriggers.any (fun wt =>
      wt.source.id == id && wt.ability.isSagaChapter)
  let stacked :=
    g.stack.any (fun e =>
      match g.findObject? e.objectId with
      | some o =>
        o.sourceId == some id &&
          o.triggeredAbility.any (·.isSagaChapter)
      | none => false)
  waiting || stacked

/-- The player has hexproof (unconditional or from `src?`) from opponents via any
battlefield permanent, command-zone emblem static ability, or active `PlayerRule.hexproof`
continuous effect (CR 114.4 / 611.2c / 702.11c–d). -/
def playerHasHexproof (g : Game) (p : PlayerId) (src? : Option GameObject := none) : Bool :=
  (g.battlefieldAndEmblems.any fun src =>
    let srcCtrl := g.you src
    (g.staticAbilities src).any fun ab =>
      ab.anyRule fun cond? r =>
        cond?.all (fun c => g.evalStaticCondFull src srcCtrl c) &&
          match r with
          | .player (.hexproof who none) =>
            g.matchStaticPlayerFilterFull src srcCtrl who p
          | .player (.hexproof who (some q)) =>
            g.matchStaticPlayerFilterFull src srcCtrl who p &&
              match src? with
              | some s => g.matchesQualityFilter src s q
              | none => false
          | _ => false) ||
  (g.activeEffects.any fun (_, e) =>
    match e with
    | .playerRule q (.hexproof from? srcId? _) d =>
      q == p && g.durationActive d &&
        match from? with
        | none => true
        | some qf =>
          match src? with
          | none => false
          | some s =>
            let holder : GameObject :=
              (srcId?.bind g.damageSourceById?).getD
                { (default : GameObject) with id := noSourceSentinelId, owner := p, controller := some p }
            g.matchesQualityFilter holder s qf (youOverride? := some p)
    | _ => false)

/-- Damage already assigned on a “divided as you choose” stack entry (CR 601.2d). -/
def assignedDividedDamage (e : StackEntry) : Nat :=
  e.dividedDamage.foldl (· + ·) 0

/-- Whether this stacked triggered ability still needs targets or a damage
division announced (CR 603.3d / 601.2d). -/
def triggerStillNeedsTargets (e : StackEntry) (ab : TriggeredAbility) : Bool :=
  match ab.dividedDamage? with
  | some (amount, _) => assignedDividedDamage e < amount
  | none =>
    if ab.targetSpec.allowsZero || ab.targetSpec.totalPositions > 1 then
      !e.targetsAnnounced
    else ab.requiresTarget && e.targets.isEmpty

/-- Stack entry for a triggered ability that still needs targets announced
(CR 603.3d). Oldest first so targets are chosen in the order abilities were
put on the stack. -/
def triggerNeedingTargets (g : Game) : Option StackEntry :=
  g.stack.find? (fun e =>
    match g.findObject? e.objectId with
    | some o =>
      match o.triggeredAbility, o.abilityEffect with
      | some _, some eff =>
        -- A modal trigger whose modes were chosen (CR 603.3c).
        match eff.dividedDamage? with
        | some (amount, _) => assignedDividedDamage e < amount
        | none =>
          let spec := eff.targets
          if spec.allowsZero || spec.totalPositions > 1 then
            !e.targetsAnnounced
          else eff.requiresTarget && e.targets.isEmpty
      | some ab, none =>
        if ab.isModal then false
        else triggerStillNeedsTargets e ab
      | none, _ => false
    | none => false)

/-- Resolve the spell or ability source `GameObject` (live or LKI) for CR 702.16b
protection checks during target announcement and resolution. -/
def targetingSourceObject? (g : Game) (sourceId : Option ObjectId := none) : Option GameObject :=
  match sourceId with
  | some sid =>
    match g.findObject? sid with
    | some o =>
      if o.zone == .stack && (o.abilityEffect.isSome || o.triggeredAbility.isSome) then
        o.sourceId.bind g.damageSourceById?
      else if o.zone == .battlefield && o.status.phasedOut then
        g.damageSourceById? sid
      else some o
    | none => g.damageSourceById? sid
  | none =>
    match g.proposedSpell with
    | some prop =>
      if prop.kind == .spell then g.findObject? prop.spellId
      else prop.sourceId.bind g.damageSourceById?
    | none =>
      match g.resolvingSpell with
      | some spId => g.damageSourceById? spId
      | none =>
        match g.resolvingAbility with
        | some abId =>
          match g.findObject? abId with
          | some abObj => abObj.sourceId.bind g.damageSourceById?
          | none => g.currentResolvingContext?.bind (fun (src?, _) => src?.bind g.damageSourceById?)
        | none =>
          match g.currentResolvingContext? with
          | some (some sid, _) => g.damageSourceById? sid
          | _ =>
            match g.pending with
            | .chooseTargets _ =>
              match g.triggerNeedingTargets with
              | some e =>
                match g.findObject? e.objectId with
                | some o => o.sourceId.bind g.damageSourceById?
                | none => none
              | none => none
            | _ => none

/-- Whether battlefield permanent `em` grants `target` player protection from `src?`
via a `.player (.protectionFrom who q)` static ability (CR 702.16b,e,j). When `src?`
is `none`, only `.everything` matches. -/
def permanentGrantsPlayerProtectionFrom (g : Game) (em : GameObject) (target : PlayerId)
    (src? : Option GameObject) : Bool :=
  let emCtrl := g.you em
  (g.staticAbilities em).any fun ab =>
    ab.anyRule fun cond? r =>
      cond?.all (fun c => g.evalStaticCondFull em emCtrl c) &&
        match r with
        | .player (.protectionFrom who q) =>
          g.matchStaticPlayerFilterFull em emCtrl who target &&
            match src? with
            | some src => g.matchesProtectionQuality em src q
            | none => q == .everything
        | _ => false

/-- Whether `target` has protection from `src?` granted by any battlefield permanent
or command-zone emblem's `.player (.protectionFrom ..)` static ability (CR 114.4 / 702.16b,e,j). -/
def playerProtectedFromStatic (g : Game) (target : PlayerId) (src? : Option GameObject) : Bool :=
  g.battlefieldAndEmblems.any fun em =>
    g.permanentGrantsPlayerProtectionFrom em target src?

/-- Whether a `PlayerRule.protectionFrom q srcId? ctrl?` active effect on `target`
protects `target` from `src?` (CR 702.16b,e,j). When `src?` is `none`, only
`.everything` matches. -/
def playerProtectionRuleMatches (g : Game) (target : PlayerId) (q : ProtectionQuality)
    (srcId? : Option ObjectId) (_ctrl? : Option PlayerId) (src? : Option GameObject) : Bool :=
  match src? with
  | some src =>
    let holder : GameObject :=
      (srcId?.bind g.damageSourceById?).getD
        { (default : GameObject) with id := noSourceSentinelId, owner := target, controller := some target }
    g.matchesProtectionQuality holder src q (youOverride? := some target)
  | none => q == .everything

/-- Whether `target` has protection from `src?` granted by an active
`PlayerRule.protectionFrom` continuous effect (CR 702.16b,e,j). -/
def playerProtectedFromRule (g : Game) (target : PlayerId) (src? : Option GameObject) : Bool :=
  g.activeEffects.any fun (_, e) =>
    match e with
    | .playerRule p (.protectionFrom q srcId? ctrl?) d =>
      p == target && g.durationActive d &&
        g.playerProtectionRuleMatches target q srcId? ctrl? src?
    | _ => false

/-- Whether `target` has protection from `src?` via either `.protectionFromEverything`,
an active `PlayerRule.protectionFrom` effect, or a static permanent/emblem ability
(CR 114.4 / 702.16b,e,j). -/
def playerProtectedFrom (g : Game) (target : PlayerId) (src? : Option GameObject) : Bool :=
  g.protectionFromEverything target ||
    g.playerProtectedFromStatic target src? ||
    g.playerProtectedFromRule target src?

/-- Hexproof and player protection stop targeting a player (CR 702.11c / 702.16j). -/
def playerCanBeTargetedBy (g : Game) (caster target : PlayerId)
    (sourceId : Option ObjectId := none) : Bool :=
  let src? := g.targetingSourceObject? sourceId
  let protBlock := g.playerProtectedFrom target src?
  g.stillInGame target &&
    (caster == target || g.areTeammates caster target || !g.playerHasHexproof target src?) &&
    !protBlock

/-- Characteristic power before pumps, counters, and attached bonuses. -/
def basePower (g : Game) (o : GameObject) : Int :=
  g.characteristicBasePower o

/-- Characteristic toughness before pumps, counters, and attached bonuses. -/
def baseToughness (g : Game) (o : GameObject) : Int :=
  g.characteristicBaseToughness o

/-- Current power, including until-end-of-turn pumps, counters, land-count and
until-EOT base setting effects, attached bonuses, and lord bonuses (CR 208.2). -/
def power (g : Game) (o : GameObject) : Int :=
  g.snapshotPower o

/-- Current toughness, including until-end-of-turn pumps, counters, land-count and
until-EOT base setting effects, attached bonuses, and lord bonuses (CR 208.2). -/
def toughness (g : Game) (o : GameObject) : Int :=
  g.snapshotToughness o

/-- Greatest power among creatures `p` controls; `0` if they control none. -/
def greatestPowerAmongCreatures (g : Game) (p : PlayerId) : Int :=
  let creatures := g.creaturesControlledBy p
  if creatures.isEmpty then 0
  else creatures.foldl (fun acc o => max acc (g.power o)) (g.power creatures[0]!)

/-- Creatures currently blocking `attackerId` (CR 506.4 / 509.1g). -/
def blockersOf (g : Game) (attackerId : ObjectId) : Array GameObject :=
  if !(g.findObject? attackerId).any (fun a => a.isOnBattlefield && a.status.attacking) then #[]
  else g.battlefield.filter (fun b => b.status.blocking.contains attackerId)

/-- Attacking creatures `blocker` is still blocking (CR 510.1d). -/
def creaturesBlockedBy (g : Game) (blocker : GameObject) : Array GameObject :=
  blocker.status.blocking.filterMap (fun id =>
    match g.findObject? id with
    | some a =>
      if a.isOnBattlefield && a.status.attacking then some a else none
    | none => none)

/-- Snapshot `o` as an `EventObject` with Layer 1–7 characteristics (CR 113.7a / 613.1). -/
def snapshot (g : Game) (o : GameObject) : EventObject :=
  let bc := g.baseCard o
  let ctrl? := g.controllerOf o
  let l4 := g.evalLayer4Full o
  let isCrea := l4.types.contains .creature
  let l6 := g.evalLayer6Fast o
  let curKw := l6.kw
  let (pw, tg) : Option Int × Option Int :=
    if o.isLkiSnapshot then
      (o.printed.powerValue, o.printed.toughnessValue)
    else if o.zone == .battlefield then
      let wantP := isCrea || bc.power.isSome
      let wantT := isCrea || bc.toughness.isSome
      if wantP || wantT then
        let (p, t) := g.snapshotPT o
        (if wantP then some p else none, if wantT then some t else none)
      else (none, none)
    else
      let lkp := g.lastKnownPowerOf? o.id
      let lkt := g.lastKnownToughnessOf? o.id
      let needP := lkp.isNone && (isCrea || bc.power.isSome)
      let needT := lkt.isNone && (isCrea || bc.toughness.isSome)
      if needP || needT then
        let (p, t) := g.snapshotPT o
        (lkp.orElse (fun _ => if needP then some p else none),
         lkt.orElse (fun _ => if needT then some t else none))
      else (lkp, lkt)
  let mv : Nat :=
    if o.status.faceDown && (o.zone == .battlefield || o.zone == .stack) then 0
    else if o.zone != .stack then bc.manaCost.manaValue
    else if o.isLkiSnapshot then
      match o.chosenX with
      | some x => (bc.manaCost.substituteX x).manaValue
      | none => bc.manaCost.manaValue
    else
      let x := (o.chosenX.orElse (fun _ => g.chosenXOf? o.id)).getD 0
      (bc.manaCost.substituteX x).manaValue
  let isAtk := o.status.attacking || o.lkiLayer6.any (·.attacking)
  { id := some o.id
    controller := ctrl?
    defaultController := o.defaultController
    owner := o.owner
    name := bc.name
    colors := g.colors o
    manaValue := mv
    supertypes := l4.supertypes
    types := l4.types
    subtypes := l4.subtypes
    power := pw
    toughness := tg
    loyalty := bc.loyalty.map Int.toNat
    keywords := curKw
    toxic := KeywordAbility.toxicTotal curKw
    staticAbilities := l6.staticsWithTs.map Prod.fst
    triggeredAbilities := l6.triggers
    zone := o.zone
    tapped := o.status.tapped
    attacking := isAtk
    blocked := isAtk && o.status.blocked
    attackingAlone :=
      if o.isLkiSnapshot then (o.lkiLayer6.map (·.attackingAlone)).getD false
      else
        o.status.attacking &&
          (g.battlefield.filter (fun x =>
            x.status.attacking && g.controllerOf x == ctrl?)).size == 1
    blocking := !o.status.blocking.isEmpty
    blockingIds := o.status.blocking
    phasedOut := o.status.phasedOut
    faceDown := o.status.faceDown
    manifested := o.status.manifested
    transformed := o.status.transformed
    prepared := o.status.prepared
    harnessed := o.status.harnessed
    goaded := o.status.goaded || o.lkiLayer6.any (·.goaded)
    goadedBy := o.status.goadedBy
    goadedUntilNextTurnOf := o.status.goadedUntilNextTurnOf
    ringBearer :=
      if o.isLkiSnapshot then (o.lkiLayer6.map (·.ringBearer)).getD false
      else o.isOnBattlefield &&
        g.players.any (fun pl => pl.ringBearerId == some o.id && ctrl? == some pl.id)
    attachedTo := o.attachedTo
    counters := o.status.toCounterBag
    token := o.printed.isToken
    isCopy := o.isCopy || (g.layerSummary.hasCopy && g.hasActiveCopy o)
    isCommander := o.isCommander
    changeling := KeywordAbility.hasSimple curKw .changeling
    chosenOdd := o.status.chosenOdd
    chosenCreatureType := o.status.chosenCreatureType
    chosenColor := o.status.chosenColor
    chosenName := o.status.chosenName
    chosenCardType := o.status.chosenCardType
    chosenAnchor := o.status.chosenAnchor
    chosenNumber := o.status.chosenNumber
    summoningSick := o.status.summoningSick
    attackingTarget := o.status.attackingTarget
    printed := some o.printed
    copiable := some bc
    adventurerCard := o.adventurerCard
    chosenX := o.chosenX
    retainsPrintedAbilities := some l6.retainsBase
    prowessCount := if o.isOnBattlefield || o.isLkiSnapshot then l6.prowessCount else 0
    ironFistTapGrants := l6.ironFistCount
    wardCosts := l6.wards
    activatedAbilities := some (g.finishActivatedAbilities o l6.activated) }

end Game
end Mtg.Engine
