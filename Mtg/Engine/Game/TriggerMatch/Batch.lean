import Mtg.Engine.Game.TriggerMatch.Match
import Mtg.Engine.Game.Layers.Snapshot

/-!
# Atomic Batch Lifecycle & Combat/Mana Recording (`Game.TriggerMatch.Batch`)

`closeBatch`, `applySingleRulesEventInBatch`, `flushPendingPfeCheck`, `applyEvent`,
`record`, `withBatchCoreReturn` / `withBatchCore`, `withProposalAction*`,
`commitBatch*`, resolving context/cause helpers, mana recording, and combat-state
batch helpers.
-/

namespace Mtg.Engine
namespace Game

/-- Record a `TriggerQueueEvent.triggered` rules event stamped with `origin` as
both its payload `origin` and envelope `batch` without re-entering `closeBatch`,
advancing `nextBatchId` past `origin` so `BatchId`s are never reused (CR 603.2). -/
def recordTriggeredWithOrigin (g : Game) (source : EventObject) (controller : PlayerId)
    (ability : TriggeredAbility) (origin : BatchId)
    (grantorId? : Option ObjectId := none) : Game :=
  let ev := (GameEvent.triggered g.turnNumber source controller ability origin (grantorId? := grantorId?)).withBatch origin
  let evIdx := g.events.size
  let g := g.pushEvent ev
  let g := { g with nextBatchId := max g.nextBatchId (origin.raw + 1) }
  g.applyChange ev.change (some evIdx)

def pushInBatch (batchId : BatchId) (g : Game) (ev : GameEvent) : Game :=
  let (ev, nextBatch) :=
    match ev with
    | .rules .. => (ev.withBatch batchId, max g.nextBatchId (batchId.raw + 1))
    | .engine .. => (ev, g.nextBatchId)
  let evIdx := g.events.size
  let g := g.pushEvent ev
  ({ g with nextBatchId := nextBatch }).applyChange ev.change (some evIdx)

def closeBatchPlayerDesignations (batchId : BatchId) (g : Game) (pl : Player) : Game :=
  let p := pl.id
  let g :=
    if !g.hasEnduringStory p && g.controlsStoried p && g.storiedPermanentCount p ≥ 3 then
      let g := pushInBatch batchId g (GameEvent.gainedDesignation g.turnNumber p .enduringStory
        (cause := some (.gameRule .staticAbility)))
      pushInBatch batchId g (GameEvent.engine g.turnNumber
        (.logMsg s!"{g.playerName p} has an enduring story"))
    else g
  if !g.hasCitysBlessing p && g.controlsAscend p && g.permanentCount p ≥ 10 then
    let g := pushInBatch batchId g (GameEvent.gainedDesignation g.turnNumber p .citysBlessing
      (cause := some (.gameRule .staticAbility)))
    pushInBatch batchId g (GameEvent.engine g.turnNumber
      (.logMsg s!"{g.playerName p} has the city's blessing"))
  else g

def closeBatchRingBearer (batchId : BatchId) (g : Game) (pl : Player) : Game :=
  match pl.ringBearerId with
  | none => g
  | some rid =>
    match g.findObject? rid with
    | none =>
      let snap := { (g.lastKnownBefore? rid).getD { id := some rid } with
        controller := some pl.id, ringBearer := true }
      pushInBatch batchId g (GameEvent.designation g.turnNumber snap .ringBearer false
        (cause := .gameRule .staticAbility))
    | some o =>
      if o.isBattlefieldObject && g.controlledBy o pl.id then g
      else
        pushInBatch batchId g (GameEvent.designation g.turnNumber
          { g.snapshot o with controller := some pl.id, ringBearer := true }
          .ringBearer false (cause := .gameRule .staticAbility))

def closeBatchNonCreatureCombat (pre : GameSnapshot) (batchId : BatchId)
    (acc : Game) (o : GameObject) : Game :=
  let acc :=
    if (o.status.attacking || !o.status.blocking.isEmpty) && !acc.isCreature o &&
        (pre.findObject? o.id).any (fun prev => prev.isOnBattlefield && pre.isCreature prev) then
      pushInBatch batchId acc (GameEvent.removedFromCombat acc.turnNumber (acc.snapshot o)
        (cause := .gameRule .staticAbility))
    else acc
  -- CR 506.4: An attacked planeswalker that stops being a planeswalker (e.g. *Spark Rupture*,
  -- MAT ruling 45) or an attacked battle that stops being a battle is removed from combat.
  match o.status.attackingTarget with
  | some (.planeswalker pwId) =>
    match acc.findObject? pwId with
    | some pw =>
      if pw.isOnBattlefield && !acc.isPlaneswalker pw &&
          !acc.removedFromCombatThisCombat pwId &&
          (pre.findObject? pwId).any (fun prev => prev.isOnBattlefield && pre.isPlaneswalker prev) then
        pushInBatch batchId acc (GameEvent.removedFromCombat acc.turnNumber (acc.snapshot pw)
          (cause := .gameRule .staticAbility))
      else acc
    | none => acc
  | some (.battle bId) =>
    match acc.findObject? bId with
    | some b =>
      if b.isOnBattlefield && !acc.isBattle b &&
          !acc.removedFromCombatThisCombat bId &&
          (pre.findObject? bId).any (fun prev => prev.isOnBattlefield && pre.isBattle prev) then
        pushInBatch batchId acc (GameEvent.removedFromCombat acc.turnNumber (acc.snapshot b)
          (cause := .gameRule .staticAbility))
      else acc
    | none => acc
  | _ => acc

/-- Update `Status.worldSupertypeSince` for a phased-in battlefield permanent `o`
at the end of simultaneous batch `batchId` (CR 205.4f / 704.5k / 702.26d). -/
def closeBatchWorldSupertype (pre : GameSnapshot) (batchId : BatchId)
    (acc : Game) (o : GameObject) : Game :=
  match o.status.worldSupertypeSince, acc.hasSupertype o .world with
  | none, false => acc
  | some _, true => acc
  | some _, false =>
    pushInBatch batchId acc (GameEvent.engine acc.turnNumber (.object o.id (.worldSupertypeSince none)))
  | none, true =>
    let ts : Nat × Nat :=
      match pre.findObject? o.id with
      | some prev =>
        if prev.isOnBattlefield && pre.hasSupertype prev .world then
          pre.worldSupertypeFallbackTs prev
        else (1, batchId.raw)
      | none => (1, batchId.raw)
    pushInBatch batchId acc (GameEvent.engine acc.turnNumber (.object o.id (.worldSupertypeSince (some ts))))

/-- Preserve the fallback timestamp of a direct-fixture World permanent that phased out
during `batchId` before any earlier batch stamped `Status.worldSupertypeSince`
(CR 702.26d / 704.5k). -/
def closeBatchWorldSupertypePhasedOut (pre : GameSnapshot) (batchId : BatchId)
    (acc : Game) (prev : GameObject) : Game :=
  if prev.status.worldSupertypeSince.isSome then acc
  else
    match acc.findObject? prev.id with
    | some cur =>
      if cur.isBattlefieldObject && !cur.isOnBattlefield && cur.status.worldSupertypeSince.isNone &&
          pre.hasSupertype prev .world then
        pushInBatch batchId acc (GameEvent.engine acc.turnNumber
          (.object prev.id (.worldSupertypeSince (some (pre.worldSupertypeFallbackTs prev)))))
      else acc
    | none => acc

/-- Synchronize `Status.worldSupertypeSince` across phased-in permanents (and any
just-phased-out direct-fixture World permanents) at batch close (CR 205.4f / 704.5k). -/
def closeBatchWorldSupertypes (pre : GameSnapshot) (batchId : BatchId)
    (batchEvents : Array GameEvent) (g : Game) : Game :=
  let g := g.battlefield.foldl (closeBatchWorldSupertype pre batchId) g
  if batchEvents.any (fun ev => match ev.change with | .rules (.permanent (.phasedOut ..)) => true | _ => false) then
    pre.battlefield.foldl (closeBatchWorldSupertypePhasedOut pre batchId) g
  else g

def closeBatchConsumeDelayed (batchId : BatchId) (acc : Game)
    (item : PlayerId × DelayedTriggerKind × EventCause) : Game :=
  let (ctrl, k, c) := item
  match acc.delayedTriggers.find? (fun dt =>
      dt.controller == ctrl && dt.kind == k && dt.cause == c) with
  | some dt => pushInBatch batchId acc (GameEvent.delayedTriggerConsumed acc.turnNumber dt)
  | none => acc

def closeBatchEnqueueStep (batchId : BatchId) (preWaiting : Array WaitingTrigger)
    (state : Game × Array WaitingTrigger × Array (ObjectId × TriggeredAbility))
    (wt : WaitingTrigger) : Game × Array WaitingTrigger × Array (ObjectId × TriggeredAbility) :=
  let (acc, q, coalesced) := state
  let key := (wt.source.id, wt.ability)
  let isSelfDealtDamage (t : WaitingTrigger) : Bool :=
    (t.pattern == .thisDealtDamage || t.pattern == .thisDealtNoncombatDamage) &&
      t.ability.grouping == .oncePerBatch
  let alreadyInPre :=
    isSelfDealtDamage wt &&
      preWaiting.any (fun t =>
        t.source.id == wt.source.id && t.ability == wt.ability &&
          isSelfDealtDamage t)
  if alreadyInPre then
    if coalesced.contains key then
      (acc, q, coalesced)
    else
      let amt := wt.lastKnownPower.getD 0
      let wt' := acc.waitingTriggers.map (fun t =>
        if t.source.id == wt.source.id && t.ability == wt.ability &&
            isSelfDealtDamage t then
          { t with lastKnownPower := some (t.lastKnownPower.getD 0 + amt) }
        else t)
      let acc := pushInBatch batchId acc (GameEvent.engine acc.turnNumber (.waitingTriggers wt'))
      (acc, q, coalesced.push key)
  else
    let srcSnap : EventObject :=
      if wt.source.id == noSourceSentinelId then
        { (acc.snapshot wt.source) with
          id := none
          controller := wt.source.controller.orElse (fun _ => some wt.controller) }
      else
        match acc.findLiveSourceObject? wt.source.id with
        | some cur => acc.snapshot cur
        | none => (acc.lastKnownBefore? wt.source.id).getD (acc.snapshot wt.source)
    let acc :=
      acc.recordTriggeredWithOrigin srcSnap wt.controller wt.ability batchId (grantorId? := wt.grantorId?)
    (acc, q.push wt, coalesced)

/-- Close an outermost rules-event batch: evaluate `matchTriggers pre g batchEvents`,
record `TriggerQueueEvent.triggered` for each triggered ability, and enqueue the
resulting `WaitingTrigger`s (CR 603.2 / 603.2c / 603.3 / 603.10). -/
def closeBatch (g : Game) (pre : GameSnapshot) (batchId : BatchId)
    (batchEvents : Array GameEvent) : Game :=
  if batchEvents.isEmpty then g
  else
    let g := g.players.foldl (closeBatchPlayerDesignations batchId) g
    let g := g.players.foldl (closeBatchRingBearer batchId) g
    -- CR 506.4: An attacking or blocking creature that stops being a creature is removed from combat.
    let g := g.battlefield.foldl (closeBatchNonCreatureCombat pre batchId) g
    let wts :=
      (matchTriggers pre g batchEvents).filter (fun wt =>
        g.stillInGame wt.controller)
    let g :=
      if wts.isEmpty then g
      else
        let firedDelayed := wts.filterMap (fun wt =>
          match wt.delayedTrigger with
          | some (k, c) => if k.isOneShot then some (wt.controller, k, c) else none
          | none => none)
        let g := firedDelayed.foldl (closeBatchConsumeDelayed batchId) g
        let preWaiting := g.waitingTriggers
        let res := wts.foldl (closeBatchEnqueueStep batchId preWaiting)
          (g, #[], (#[] : Array (ObjectId × TriggeredAbility)))
        if res.2.1.isEmpty then res.1 else res.1.enqueueWaitingTriggers res.2.1
    -- CR 205.4f / 704.5k: Track when each battlefield permanent continuously gained the world supertype.
    closeBatchWorldSupertypes pre batchId batchEvents g

/-- Record a reflexive triggered ability when its embedded action occurs during
resolution (CR 603.12 / 603.3c–d): allocates a fresh `origin : BatchId`, records
`TriggerQueueEvent.triggered`, and enqueues `wt` onto `g.waitingTriggers`.
Skipped if `wt.controller` has already lost or left the game (CR 800.4d). -/
def recordReflexiveTrigger (g : Game) (wt : WaitingTrigger) : Game :=
  if !g.stillInGame wt.controller then g
  else
    let origin : BatchId :=
      match g.currentBatch with
      | some (bid, _) => bid
      | none => ⟨g.nextBatchId⟩
    let srcSnap : EventObject :=
      if wt.source.id == noSourceSentinelId then
        { (g.snapshot wt.source) with
          id := none
          controller := wt.source.controller.orElse (fun _ => some wt.controller) }
      else
        match g.findLiveSourceObject? wt.source.id with
        | some cur => g.snapshot cur
        | none => (g.lastKnownBefore? wt.source.id).getD (g.snapshot wt.source)
    let wt := if wt.queueId?.isSome then wt else { wt with queueId? := some (g.events.size, 0) }
    let g := g.recordTriggeredWithOrigin srcSnap wt.controller wt.ability origin
    g.enqueueWaitingTriggers #[wt]

/-- Apply a single `.rules` `GameEvent` under `batchId`, updating `g.currentBatch`
if a fresh one-shot cause is minted. -/
def applySingleRulesEventInBatch (g : Game) (batchId : BatchId) (e : GameEvent) :
    Game × GameEvent :=
  let batchCause? := (g.currentBatch.map Prod.snd).join
  match e with
  | .engine .. =>
    let evIdx := g.events.size
    let g := g.pushEvent e
    (g.applyChange e.change (some evIdx), e)
  | .rules t r rawCause _ =>
    let (cause', bumpId?, nextBatchCause?) := g.resolveCauseInBatch batchCause? rawCause
    let r' : RulesEvent :=
      match r with
      | .zone (.moved before after fromZone toZone verb actor entersWith libPos meldSec) =>
        if after.id.isNone then
          let newId : ObjectId := ⟨g.nextObjectId⟩
          .zone (.moved before { after with id := some newId } fromZone toZone verb actor entersWith libPos meldSec)
        else r
      | .zone (.created object controller) =>
        if object.id.isNone then
          let newId : ObjectId := ⟨g.nextObjectId⟩
          .zone (.created { object with id := some newId } controller)
        else r
      | .stackObject (.copied original copy controller) =>
        if copy.id.isNone then
          let newId : ObjectId := ⟨g.nextObjectId⟩
          .stackObject (.copied original { copy with id := some newId } controller)
        else r
      | _ => r
    let e' : GameEvent := .rules t r' cause' (some batchId)
    let evIdx := g.events.size
    let g := g.pushEvent e'
    let g : Game :=
      { g with
        nextBatchId := max g.nextBatchId (batchId.raw + 1)
        currentBatch := g.currentBatch.map (fun (bid, _) => (bid, nextBatchCause?)) }
    let g := g.applyChange e'.change (some evIdx)
    let g :=
      match bumpId? with
      | some actualId => { g with nextEffectId := max g.nextEffectId (actualId.raw + 1) }
      | none => g
    (g, e')

def recordEngineInline (acc : Game) (c : EngineChange) : Game :=
  let ev := GameEvent.engine acc.turnNumber c
  let evIdx := acc.events.size
  (acc.pushEvent ev).applyChange ev.change (some evIdx)

def flushPfeStep (keepStillPlayable : Bool) (state : Game × Array ObjectId)
    (oid : ObjectId) : Game × Array ObjectId :=
  let (acc, clearAcc) := state
  match acc.findObject? oid with
  | some o =>
    if o.zone == .exile then
      if (acc.activePlayPermissions o).isEmpty &&
          !acc.livingPlayers.any (fun pl => acc.mayCastExiledBySource pl.id o) then
        (recordEngineInline acc (.logPlayFromExileExpired oid (acc.name o)), clearAcc)
      else if keepStillPlayable then
        (acc, clearAcc)
      else
        (acc, clearAcc.push oid)
    else
      (acc, clearAcc.push oid)
  | none =>
    (acc, clearAcc.push oid)

/-- Flush `g.pendingPfeCheck` once outside any open batch and not paused on a
CR 616.1 / legend-rule choice: for each tracked exiled card `oid` that is still
live in `.exile` with neither an active play permission nor a living
`mayCastExiledBySource`, emit `EngineChange.logPlayFromExileExpired oid name`;
otherwise keep `oid` if `keepStillPlayable` and still live in `.exile`, or clear
it via `EngineChange.clearPfeCheck` (CR 611.2 / 701.18). -/
def flushPendingPfeCheck (g : Game) (keepStillPlayable : Bool := false) : Game :=
  if g.pendingPfeCheck.isEmpty || g.currentBatch.isSome || g.sbaPaused ||
      g.suppressInteractiveReplay then
    g
  else
    let res := g.pendingPfeCheck.foldl (flushPfeStep keepStillPlayable) (g, #[])
    if res.2.isEmpty then res.1 else recordEngineInline res.1 (.clearPfeCheck res.2)

/-- Process one `GameEvent`, appending it to `g.events` and applying its
`GameChange`. When called outside an active batch, a `.rules` event forms its
own one-event batch and evaluates triggers immediately (CR 603.2c / 610). -/
def applyEvent (g : Game) (e : GameEvent) : Game :=
  match e with
  | .engine .. => g.applyEngineEvent e
  | .rules .. =>
    match g.currentBatch with
    | some (batchId, _) =>
      (g.applySingleRulesEventInBatch batchId e).1
    | none =>
      let batchId : BatchId := ⟨g.nextBatchId⟩
      let pre : GameSnapshot := g
      let g0 := { g with currentBatch := some (batchId, none) }
      let res := g0.applySingleRulesEventInBatch batchId e
      let g2 := { res.1 with currentBatch := none }
      let g3 := g2.closeBatch pre batchId #[res.2]
      if g3.suppressInteractiveReplay then g3
      else g3.flushPendingPfeCheck (keepStillPlayable := g3.hasPendingPfeWork)

/-- Record a change that happened. Replacements consult an event before
this, and do not record a change they replace (CR 614.6). -/
def record (g : Game) (e : GameEvent) : Game :=
  g.applyEvent e

/-- Install the rest-of-turn `"you can't get additional <kind> counters this turn"`
rule-modifying effect when a `capPlayerCountersOncePerTurn` replacement effect
(Melira, the Living Cure; ruling 15384) has applied. -/
def applyPlayerCounterCapEffect (g : Game) (targetPlayer : PlayerId) (kind : CounterKind)
    (cause : EventCause) : Game :=
  if g.hasCapPlayerCountersOncePerTurn targetPlayer kind &&
      !g.playerCantGetCounters targetPlayer kind then
    let eid : EffectId := ⟨g.nextEffectId⟩
    g.record (GameEvent.effectCreated g.turnNumber eid
      (.playerRule targetPlayer (.cantGetCounters (some kind)) .untilEndOfTurn)
      (cause := cause))
  else g

/-- Give players counters from `entries` (`(targetPlayer, kind, count, byPlayer?)`) with
CR 614.1a / 616.1 player-counter replacement ordering. Previews all entries on the current
state while threading consumed replacement preferences across recipients; if an interactive
non-commuting choice opens, pauses with `Pending.chooseReplacement` and chains
`WorkStep.finishGivePlayerCounters` (preserving any already-completed prior effects such as
removed counters or battlefield entry). When interactive prompts are suppressed, resolves
ties deterministically via `resolvePlayerCounterReplacementsSuppressed`. -/
def givePlayerCountersEntries (g : Game)
    (entries : Array (PlayerId × CounterKind × Nat × Option PlayerId))
    (cause : EventCause) : Game :=
  let live := entries.filter fun (p, _, n, _) => n > 0 && g.stillInGame p
  if live.isEmpty then g
  else if g.pending != .none then
    g.chainWork (.finishGivePlayerCounters live cause)
  else
    let suppress := g.openBatchSuppressInteractive || g.over || g.suppressInteractiveReplay
    let (needChoice?, _, resolved) :=
      live.foldl (fun (acc : Option (PlayerId × Array ReplacementId) × Array ReplacementId ×
          Array (PlayerId × CounterKind × Nat × Option PlayerId × Array ReplacementId × Bool))
          (p, k, n, byP?) =>
        let (ch?, remOrder, out) := acc
        if ch?.isSome then acc
        else
          let (effN, applied, c?, capApplied) :=
            g.resolvePlayerCounterReplacements p k n byP? cause (order := remOrder)
          match c? with
          | some ch =>
            if !suppress then (some ch, remOrder, out)
            else
              let (sEffN, sApplied, sCapApplied) :=
                g.resolvePlayerCounterReplacementsSuppressed p k n byP? cause (order := remOrder)
              (none, filterConsumedReplacementOrder remOrder sApplied,
                out.push (p, k, sEffN, byP?, sApplied, sCapApplied))
          | none =>
            (none, filterConsumedReplacementOrder remOrder applied,
              out.push (p, k, effN, byP?, applied, capApplied)))
        (none, g.replacementOrder, #[])
    match needChoice? with
    | some (chooser, choices) =>
      g.promptChooseReplacement chooser choices (.finishGivePlayerCounters live cause)
    | none =>
      resolved.foldl (fun g (p, k, effN, byP?, applied, capApplied) =>
        let g := g.consumeReplacementOrder applied
        let g := if capApplied then g.applyPlayerCounterCapEffect p k cause else g
        if effN == 0 then g
        else
          (g.record (GameEvent.playerCounters g.turnNumber p k (.put effN)
            (byPlayer := byP?) (cause := cause)))
            |>.logMsg s!"{g.playerName p} gets {k.countersPhrase effN}") g

/-- Close a synchronous (non-paused) outermost rules-event batch `batchId` that
started at `startIdx`, reconstructing its pre-batch `GameSnapshot` from
`g.openBatch` without emitting extra engine events. -/
def finishOpenBatchSync (g : Game) (batchId : BatchId) (startIdx : Nat)
    (suppressInteractive : Bool := false) : Game :=
  let g2 :=
    { g with
      currentBatch := none
      openBatch := {}
      openBatchSuppressInteractive := false }
  let slice := g2.events.extract (min startIdx g2.events.size) g2.events.size
  let batchEvents := slice.filter (fun ev =>
    match ev.change with
    | .rules _ => ev.batch == some batchId
    | .engine _ => false)
  let g3 :=
    if suppressInteractive || g2.over || g2.suppressInteractiveReplay || batchEvents.isEmpty then g2
    else
      let pre : GameSnapshot := g.withOpenBatchSnapshot g.openBatch (eventsEnd? := some startIdx)
      g2.closeBatch pre batchId batchEvents
  if suppressInteractive || g3.suppressInteractiveReplay then g3
  else g3.flushPendingPfeCheck (keepStillPlayable := g3.hasPendingPfeWork)

/-- Close a paused outermost rules-event batch `batchId` that started at `startIdx`,
clearing the journaled `pauseBatch` state via `EngineChange.clearPausedBatch` and
evaluating batch-level triggers once (CR 603.2c). -/
def finishOpenBatch (g : Game) (batchId : BatchId) (startIdx : Nat) : Game :=
  let openSnap := g.openBatch
  let g2 := g.change .clearPausedBatch
  let slice := g2.events.extract (min startIdx g2.events.size) g2.events.size
  let batchEvents := slice.filter (fun ev =>
    match ev.change with
    | .rules _ => ev.batch == some batchId
    | .engine _ => false)
  let g3 :=
    if g2.over || g2.suppressInteractiveReplay || batchEvents.isEmpty then g2
    else
      let pre : GameSnapshot := g.withOpenBatchSnapshot openSnap (eventsEnd? := some startIdx)
      g2.closeBatch pre batchId batchEvents
  if g3.suppressInteractiveReplay then g3
  else g3.flushPendingPfeCheck (keepStillPlayable := g3.hasPendingPfeWork)

/-- Core batch runner (without `Movement`'s deferred `linkedExile` flush): run `f`
inside a simultaneous rules-event batch (CR 603.2c / 608.2c / 704.3).
If a batch is already active on `g`, `f` joins the enclosing batch; otherwise a
new `BatchId` is opened (advancing `nextBatchId` only if an event uses `batchId`
or the batch pauses) and triggers are evaluated once when `f` completes (or
after `Pending.chooseReplacement` finishes if `f` pauses for a replacement choice). -/
def withBatchCoreReturn {α : Type} (g : Game) (cause : Option EventCause := none)
    (f : Game → Game × α) (suppressInteractive : Bool := false) : Game × α :=
  let isPausePending : Pending → Bool
    | .chooseReplacement .. | .chooseLegend .. => true
    | _ => false
  let isPauseTask : TaskFrame → Bool
    | .work _ | .sbaFixpoint _ => true
    | _ => false
  let quiet0 := suppressInteractive || g.openBatchSuppressInteractive || g.over || g.suppressInteractiveReplay
  match g.currentBatch with
  | some (batchId, prevCause?) =>
    let mergedCause? := prevCause?.orElse (fun _ => cause)
    let wasPaused := isPausePending g.pending
    let (g1, res) := f
      { g with
        currentBatch := some (batchId, mergedCause?)
        openBatchSuppressInteractive := quiet0 }
    let g2 :=
      match g1.currentBatch with
      | none =>
        { g1 with openBatchSuppressInteractive := false }
      | some _ =>
        let nowPaused := isPausePending g1.pending
        let innerOpenedPause :=
          (!wasPaused && nowPaused) ||
            (g1.pending != .none &&
              g1.tasks.filter isPauseTask != g.tasks.filter isPauseTask)
        let innerEndCause? := (g1.currentBatch.map Prod.snd).join
        let targetCause? : Option EventCause :=
          if innerOpenedPause then innerEndCause?
          else if prevCause?.isNone && cause.isSome then none
          else innerEndCause?
        let replayedPausedBatch? : Option (BatchId × Option EventCause) :=
          if g1.stateIndex.indexedEventsSize == g1.events.size && !g1.stateIndex.hasPausedBatchEvent then
            none
          else Id.run do
            let mut pauseIdx? : Option (Nat × BatchId × Option EventCause) := none
            let mut i := g1.events.size
            while i > 0 do
              i := i - 1
              if hi : i < g1.events.size then
                match g1.events[i].change with
                | .engine .clearPausedBatch => return none
                | .engine (.pauseBatch bid c ..) =>
                  pauseIdx? := some (i, bid, c)
                  break
                | _ => pure ()
            match pauseIdx? with
            | none => return none
            | some (pIdx, bid0, c0) =>
              let mut cur : BatchId × Option EventCause := (bid0, c0)
              for h : j in [pIdx + 1 : g1.events.size] do
                match g1.events[j]'h.upper with
                | .engine _ (.setPausedBatchCause c') _ =>
                  cur := (cur.1, c')
                | .rules _ _ evCause evBatch =>
                  if evBatch == some cur.1 then
                    let (_, _, nextC?) := g1.resolveCauseInBatch cur.2 evCause
                    cur := (cur.1, nextC?)
                | _ => pure ()
              return some cur
        let g2Core :=
          match replayedPausedBatch? with
          | some (pBid, pCause?) =>
            if pBid == batchId && pCause? != targetCause? then
              g1.change (.setPausedBatchCause targetCause?)
            else
              { g1 with currentBatch := some (batchId, targetCause?) }
          | none =>
            { g1 with currentBatch := some (batchId, targetCause?) }
        { g2Core with openBatchSuppressInteractive := g.openBatchSuppressInteractive }
    (g2, res)
  | none =>
    let batchId : BatchId := ⟨g.nextBatchId⟩
    let startIdx := g.events.size
    let preSnap := g.captureOpenBatchSnapshot
    let g0 :=
      { g with
        currentBatch := some (batchId, cause)
        openBatch := preSnap
        openBatchSuppressInteractive := quiet0 }
    let (g1, res) := f g0
    let noInteractive := quiet0 || g1.over || g1.suppressInteractiveReplay
    let keepOpen :=
      !noInteractive &&
        match g1.pending with
        | .chooseReplacement .. | .chooseLegend .. => true
        | .none => false
        | _ => g1.tasks.filter isPauseTask != g.tasks.filter isPauseTask
    if keepOpen then
      let batchCause? := (g1.currentBatch.map Prod.snd).join
      let g2 := g1.pauseBatchWithSnapshot batchId batchCause? preSnap
      (g2.chainWork (.closeBatch batchId startIdx), res)
    else
      (g1.finishOpenBatchSync batchId startIdx
        (suppressInteractive := suppressInteractive || g.openBatchSuppressInteractive || g1.suppressInteractiveReplay), res)

/-- Core batch runner (without `Movement`'s deferred `linkedExile` flush). -/
def withBatchCore (g : Game) (cause : Option EventCause := none) (f : Game → Game)
    (suppressInteractive : Bool := false) : Game :=
  (g.withBatchCoreReturn cause (fun g => (f g, ())) (suppressInteractive := suppressInteractive)).1

/-- Bracket a single mana ability or cost action executed during a spell/ability
proposal with `EngineChange.beginProposalAction` / `endProposalAction` so
`reverseToProposalCheckpoint?` reverses or retains the entire action as a unit (CR 734.1). -/
def withProposalAction (g : Game) (kind : ProposalActionKind) (f : Game → Game) : Game :=
  if !g.hasProposalScope then f g
  else
    let g0 := g.change (.beginProposalAction kind)
    let g1 := f g0
    if !g1.hasProposalScope || (g.proposedSpell.isSome && g1.proposedSpell.isNone) then
      g1
    else if g1.sbaPaused then
      g1.chainWork (.endProposalAction false)
    else
      g1.change .endProposalAction

/-- Monadic `Except` variant of `withProposalAction`: emits `beginProposalAction` /
`endProposalAction` around `f` when `g.hasProposalScope`, propagating `.error` untouched. -/
def withProposalActionM {ε : Type} (g : Game) (kind : ProposalActionKind)
    (f : Game → Except ε Game) : Except ε Game := do
  if !g.hasProposalScope then f g
  else
    let g0 := g.change (.beginProposalAction kind)
    let g1 ← f g0
    if !g1.hasProposalScope || (g.proposedSpell.isSome && g1.proposedSpell.isNone) then
      return g1
    else if g1.sbaPaused then
      return g1.chainWork (.endProposalAction false)
    else
      return g1.change .endProposalAction

/-- Pure callback type for `Trampoline.runUntilIdleOrPrompt`, threaded from
`Trampoline.lean` into lower modules to eliminate cross-module `@[extern]`
forward declarations. -/
abbrev TrampolineDrain := Game → Nat → Game

/-- Ensure a bottom-most priority owner for `p`; if `g.tasks` was empty before
ensuring the owner and no prompt is open, drain the newly inserted priority
driver immediately without popping pre-existing frames from an enclosing stack. -/
def ensureControlOwnerAndDrainIfIdleWith (g : Game) (drain : TrampolineDrain) (p : PlayerId) : Game :=
  if g.over then g
  else
    let wasEmpty := g.tasks.isEmpty
    let g := g.ensureControlOwner p
    if wasEmpty && g.pending == .none && g.afterRandom == .none && !g.sbaPaused then
      drain g 0
    else g


/-- Commit a batch of simultaneous rules events with explicit per-event causes
under a single `BatchId`, then evaluate batch-level triggers once (CR 603.2c / 704.3). -/
def commitBatchWithCauses (g : Game) (events : Array (EventCause × RulesEvent)) : Game :=
  if events.isEmpty then g
  else
    g.withBatchCore none (fun g =>
      events.foldl (fun acc (cause, r) =>
        acc.record (GameEvent.rules acc.turnNumber r cause)) g)

/-- Commit a batch of simultaneous rules events sharing `cause` and a single
`BatchId` (CR 608.2c / 610). Resolves `g.resolveOneShotCause cause` once so every
event of a one-shot instruction shares one `EffectId` and one `BatchId`. -/
def commitBatch (g : Game) (cause : EventCause) (events : Array RulesEvent) : Game :=
  if events.isEmpty then g
  else
    let (cause', _) := g.resolveOneShotCause cause
    g.commitBatchWithCauses (events.map (fun r => (cause', r)))

private def hasQueuedContinuationWork (tasks : Array TaskFrame) (prevSize : Nat) : Bool :=
  tasks.size > prevSize &&
    (tasks.extract prevSize tasks.size).any fun
      | .interp _ | .work (.runDrawReplacement ..) | .work (.draw ..)
      | .work (.drawOne ..) | .work (.drawSubDraws ..) => true
      | _ => false

/-- Run `f` under an active resolving context `(src, ctrl)` (CR 608 / 610.1),
pushing a `ContinuationFrame` for the resolution and popping it if no pending
choice, random continuation, or deferred interpreter/draw task remains open. -/
def withResolvingContext (g : Game) (src : Option ObjectId) (ctrl : PlayerId)
    (f : Game → Game) : Game :=
  let prevDepth := g.continuations.size
  let prevTasks := g.tasks.size
  let g := f (g.change (.pushContinuationFrame { resolvingContext := some (src, ctrl) }))
  if g.pending != .none || g.afterRandom != .none || hasQueuedContinuationWork g.tasks prevTasks then g
  else if g.continuations.size > prevDepth then g.change .popContinuationFrame
  else g

/-- Ensure a `ContinuationFrame` exists for continuation-scoped scratch fields
without fabricating a `resolvingContext`, popping it if no pending choice,
`afterRandom` continuation, or deferred interpreter/draw task remains open. -/
def withContinuationFrame (g : Game) (f : Game → Game) : Game :=
  if !g.continuations.isEmpty then f g
  else
    let prevDepth := g.continuations.size
    let prevTasks := g.tasks.size
    let g := f (g.change (.pushContinuationFrame {}))
    if g.pending != .none || g.afterRandom != .none || hasQueuedContinuationWork g.tasks prevTasks then g
    else if g.continuations.size > prevDepth then g.change .popContinuationFrame
    else g

/-- Resolving one-shot cause for a player action when an active batch or
resolving spell/ability is present (`none` on a quiet board so non-resolving
helpers do not allocate an `EffectId`; CR 610.1). -/
def resolvingOneShotCause (g : Game) (p : PlayerId)
    (source : Option ObjectId := none) : Option EventCause :=
  match g.currentBatch with
  | some (_, some (.oneShotEffect bid bsrc bctrl)) =>
    some (.oneShotEffect bid (bsrc.orElse (fun _ => source)) (bctrl.orElse (fun _ => some p)))
  | some (_, some bc) => some bc
  | _ =>
    match g.currentResolvingContext? with
    | some (s, c) =>
      some (.oneShotEffect none (source.orElse (fun _ => s)) (c.orElse (fun _ => some p)))
    | none => none

/-- Resolving one-shot cause when a spell or ability is actively resolving,
or `defaultCause` on a quiet board so non-resolving helpers never consume an
`EffectId` (CR 610.1). -/
def resolvingOrRuleCause (g : Game) (p : PlayerId)
    (source : Option ObjectId := none)
    (defaultCause : EventCause := .gameRule .spellCast) : EventCause :=
  (g.resolvingOneShotCause p source).getD defaultCause

/-- Record `PlayerEvent.manaAdded` for `units` on `p` (skipping empty arrays; CR 106.4). -/
def addManaUnits (g : Game) (p : PlayerId) (units : Array ManaUnit)
    (cause : Option EventCause := none) : Game :=
  if !g.stillInGame p || units.isEmpty then g
  else
    let units :=
      units.map fun u =>
        let isTreasureSrc : Bool :=
          u.fromTreasure ||
            match u.source with
            | some srcId =>
              match g.findObject? srcId with
              | some src =>
                if src.isOnBattlefield then g.hasSubtype src .treasure
                else GameEvent.isTreasureSourceInLog g.events srcId
              | none => GameEvent.isTreasureSourceInLog g.events srcId
            | none => false
        let isArtifactSrc : Bool :=
          u.fromArtifact ||
            match u.source with
            | some srcId =>
              match g.findObject? srcId with
              | some src =>
                if src.isOnBattlefield then g.hasType src .artifact
                else GameEvent.isArtifactSourceInLog g.events srcId
              | none => GameEvent.isArtifactSourceInLog g.events srcId
            | none => false
        let isCreatureSrc : Bool :=
          u.fromCreature ||
            match u.source with
            | some srcId =>
              match g.findObject? srcId with
              | some src =>
                if src.isOnBattlefield then g.isCreature src
                else
                  match g.lastKnownBefore? srcId with
                  | some eo => eo.types.contains .creature
                  | none => src.printed.types.contains .creature
              | none =>
                match g.lastKnownBefore? srcId with
                | some eo => eo.types.contains .creature
                | none => false
            | none => false
        let isSnowSrc : Bool :=
          u.fromSnow ||
            match u.source.bind g.findObject? with
            | some src => g.hasSupertype src .snow
            | none => false
        let isLegendarySrc : Bool :=
          u.fromLegendary ||
            match u.source.bind g.findObject? with
            | some src => g.hasSupertype src .legendary
            | none => false
        let srcSubs : Array CardSubtype :=
          if !u.sourceSubtypes.isEmpty then u.sourceSubtypes
          else
            match u.source with
            | some srcId =>
              match g.findObject? srcId with
              | some src =>
                if src.isOnBattlefield then g.subtypes src
                else
                  match g.lastKnownBefore? srcId with
                  | some eo => eo.subtypes
                  | none => src.printed.subtypes
              | none =>
                match g.lastKnownBefore? srcId with
                | some eo => eo.subtypes
                | none => #[]
            | none => #[]
        { u with fromTreasure := isTreasureSrc, fromArtifact := isArtifactSrc,
                 fromCreature := isCreatureSrc,
                 fromSnow := isSnowSrc, fromLegendary := isLegendarySrc,
                 sourceSubtypes := srcSubs }
    let c := cause.orElse (fun _ => g.resolvingOneShotCause p (units[0]?.bind (·.source)))
    g.record (GameEvent.manaAdded g.turnNumber p units (cause := c))

/-- Record `PlayerEvent.manaAdded` for `n` mana of type `t` on `p` (CR 106.4 / 106.6). -/
def addMana (g : Game) (p : PlayerId) (t : ManaType) (n : Nat := 1)
    (source : Option ObjectId := none)
    (restriction : Option ManaSpendRestriction := none)
    (riders : Array SpellRiderSpec := #[])
    (cause : Option EventCause := none)
    (fromTreasure : Bool := false)
    (fromArtifact : Bool := false) : Game :=
  if n == 0 then g
  else
    let units := Array.replicate n { mana := t, source, restriction, riders, fromTreasure, fromArtifact }
    g.addManaUnits p units (cause := cause.orElse (fun _ => g.resolvingOneShotCause p source))

/-- Resolving one-shot cause for a batch when a spell or ability is actively
resolving, or `none` when called outside a resolving context (CR 608.2c / 610.1). -/
def resolvingBatchCause (g : Game) (p : PlayerId)
    (source : Option ObjectId := none) : Option EventCause :=
  g.currentResolvingContext?.map fun (src, ctrl) =>
    .oneShotEffect none (source.orElse (fun _ => src)) (ctrl.orElse (fun _ => some p))

/-- Allocate a one-shot `EventCause` for a delayed triggered ability (CR 603.7)
or linked-exile return (CR 610.3), bumping `g.nextEffectId` so the stored cause
carries the `EffectId` allocated when the delay or link was set up. -/
def allocDelayedCause (g : Game) (fallbackCtrl : Option PlayerId := none)
    (source : Option ObjectId := none) : Game × EventCause :=
  let (src, ctrl) :=
    match g.currentResolvingContext? with
    | some (s, c) => (source.orElse (fun _ => s), c.orElse (fun _ => fallbackCtrl))
    | none => (source, fallbackCtrl)
  let id : EffectId := ⟨g.nextEffectId⟩
  let g := g.change (.nextEffectId (g.nextEffectId + 1))
  (g, .oneShotEffect (some id) src ctrl)

/-- Record and apply the creation of a delayed triggered ability (CR 603.7),
synchronizing `dt.source.transformCount` with the live source permanent at
creation time for CR 701.27g without mutating `dt` when it already matches. -/
def registerDelayedTrigger (g : Game) (dt : DelayedTrigger) : Game :=
  if !g.stillInGame dt.controller then g
  else
    let dt' : DelayedTrigger :=
      match dt.source with
      | some s =>
        match g.findObject? s.id with
        | some cur =>
          if cur.transformCount != s.transformCount then
            { dt with source := some { s with transformCount := cur.transformCount } }
          else dt
        | none => dt
      | none => dt
    g.record (GameEvent.delayedTriggerCreated g.turnNumber dt')

/-- Remove `o` from combat (CR 506.4). -/
def removeFromCombat (g : Game) (o : GameObject) (cause : Option EventCause := none) : Game :=
  if o.status.attacking || !o.status.blocking.isEmpty || o.status.blocked ||
      g.isBeingAttacked o.id then
    g.record (GameEvent.removedFromCombat g.turnNumber (g.snapshot o)
      (cause := g.resolveOptionalCause cause (fallbackCtrl := g.controllerOf o)))
  else g

/-- Remove any battlefield permanent from combat whose controller changed
relative to `preCtrls` (CR 506.4). -/
def removeFromCombatOnControlChangeWithSnapshot (preCtrls : Array PreControlEntry)
    (post : Game) (cause : Option EventCause := none) : Game :=
  post.battlefield.foldl (fun acc o =>
    let preCtrl? :=
      match preCtrls.find? (·.id == o.id) with
      | some entry => entry.controller?
      | none => post.controllerOf o
    if preCtrl? != post.controllerOf o then
      match acc.findObject? o.id with
      | some cur => acc.removeFromCombat cur (cause := cause)
      | none => acc
    else acc) post

/-- Remove any battlefield permanent from combat whose controller changed
between `pre` and `post` (CR 506.4). -/
def removeFromCombatOnControlChange (pre post : Game)
    (cause : Option EventCause := none) : Game :=
  removeFromCombatOnControlChangeWithSnapshot pre.capturePreControlSnapshot post (cause := cause)

/-- Record `CombatEvent.becameAttacking` for `id` targeting `target` (defaulting
to `id`'s opponent) when a legal attack target exists (CR 508.4 / 810.7). -/
def markAttacking (g : Game) (id : ObjectId) (target : Option AttackTarget := none)
    (cause : Option EventCause := some (.turnBased .declareAttackers)) : Game :=
  match g.findObject? id with
  | some o =>
    let ctrl := (g.controllerOf o).getD g.activePlayer
    let tgt? : Option AttackTarget :=
      match target with
      | some (.player p) =>
        if g.stillInGame p then some (.player p)
        else (g.defaultAttackOpponent? ctrl).map .player
      | some (.planeswalker pwId) =>
        if (g.findObject? pwId).any (fun pw => pw.isOnBattlefield && g.isPlaneswalker pw) then
          some (.planeswalker pwId)
        else (g.defaultAttackOpponent? ctrl).map .player
      | some (.battle bId) =>
        if (g.findObject? bId).any (·.isOnBattlefield) then some (.battle bId)
        else (g.defaultAttackOpponent? ctrl).map .player
      | none =>
        (g.defaultAttackOpponent? ctrl).map .player
    match tgt? with
    | none => g
    | some tgt =>
      let effCause :=
        g.resolveOptionalCause cause (fallbackSrc := some id)
          (defaultCause := .turnBased .declareAttackers)
      let othersAttacking :=
        g.battlefield.any fun x => x.id != o.id && x.status.attacking
      let snap :=
        { g.snapshot o with
          attacking := true
          attackingTarget := some tgt
          attackingAlone := !othersAttacking }
      g.record (GameEvent.becameAttacking g.turnNumber snap tgt (cause := effCause))
  | none => g

/-- CR 508.4 / 508.8: Record `CombatEvent.becameAttacking` for an entering
permanent `newId` when `attackTarget? = some tgt` and `newId` is currently on
the battlefield. -/
def recordEnteredAttackingIfNeeded (g : Game) (attackTarget? : Option AttackTarget)
    (newId : ObjectId) (cause : EventCause) : Game :=
  match attackTarget?, g.findObject? newId with
  | some tgt, some curObj =>
    if curObj.isOnBattlefield then
      let alone := !g.battlefield.any (fun x => x.id != curObj.id && x.status.attacking)
      let atkSnap :=
        { (g.snapshot curObj) with
          attacking := true
          attackingTarget := some tgt
          attackingAlone := alone }
      g.record (GameEvent.becameAttacking g.turnNumber atkSnap tgt (cause := cause))
    else g
  | _, _ => g

/-- Record `CombatEvent.blockersDeclared` for `id` blocking `attackers` (CR 509.1g). -/
def markBlocking (g : Game) (id : ObjectId) (attackers : Array ObjectId)
    (cause : Option EventCause := some (.turnBased .declareBlockers)) : Game :=
  match g.findObject? id with
  | some o =>
    let p := (g.controllerOf o).getD o.owner
    let snap := g.snapshot o
    g.record (GameEvent.blockersDeclared g.turnNumber p (attackers.map (fun a => (snap, a)))
      (cause := cause))
  | none => g

/-- Record `CombatEvent.becameBlocked` for `id` (CR 509.1h). -/
def markBlocked (g : Game) (id : ObjectId) (blockers : Array ObjectId := #[])
    (cause : Option EventCause := some (.turnBased .declareBlockers)) : Game :=
  match g.findObject? id with
  | some o =>
    let snap := { g.snapshot o with blocked := true }
    let blkSnaps := blockers.filterMap fun bid => (g.findObject? bid).map g.snapshot
    g.record (GameEvent.becameBlocked g.turnNumber snap blockers (cause := cause)
      (blockerSnapshots := blkSnaps))
  | none => g

/-- Record that combat damage was dealt to `p`. -/
def noteCombatDamageTo (g : Game) (p : PlayerId) (source : EventObject)
    (cause : Option EventCause := none) : Game :=
  let effCause :=
    g.resolveOptionalCause cause (fallbackSrc := source.id)
      (defaultCause := .turnBased (.assignCombatDamage false))
  g.record (GameEvent.damagedPlayer g.turnNumber source p 1 true (cause := effCause))

/-! ### Composable Tier-A `HasObject` Lemmas for Batch & Recording -/

private theorem enqueueWaitingTriggers_hasObject_iff (g : Game) (wts : Array WaitingTrigger)
    (id : ObjectId) :
    (g.enqueueWaitingTriggers wts).HasObject id ↔ g.HasObject id := by
  unfold enqueueWaitingTriggers
  dsimp only
  split
  · exact Iff.rfl
  · rw [applyEngineChange_enqueueWaitingTriggers_hasObject_iff, pushEvent_hasObject_iff]

private theorem recordTriggeredWithOrigin_hasObject_iff (g : Game) (src : EventObject)
    (ctrl : PlayerId) (ab : TriggeredAbility) (orig : BatchId)
    (grantorId? : Option ObjectId) (id : ObjectId) :
    (g.recordTriggeredWithOrigin src ctrl ab orig grantorId?).HasObject id ↔ g.HasObject id := by
  unfold recordTriggeredWithOrigin
  dsimp only [GameEvent.triggered, GameEvent.withBatch, GameEvent.change]
  rw [applyChange_triggered_hasObject_iff (resolved := false) (grantorId? := grantorId?)]
  refine (hasObject_iff_of_sameObjIds rfl (fun _ _ => rfl) rfl rfl rfl id).trans ?_
  exact g.pushEvent_hasObject_iff _ id

private theorem array_foldl_hasObject_iff {α : Type} {id : ObjectId} (xs : Array α) (f : Game → α → Game)
    (hf : ∀ g x, (f g x).HasObject id ↔ g.HasObject id) (init : Game) :
    (xs.foldl f init).HasObject id ↔ init.HasObject id := by
  rw [← Array.foldl_toList]
  induction xs.toList generalizing init with
  | nil => exact Iff.rfl
  | cons x rest ih =>
    simp only [List.foldl_cons]
    exact (ih (f init x)).trans (hf init x)

private theorem array_foldl_fst_hasObject_iff {α β : Type} {id : ObjectId} (xs : Array α)
    (f : Game × β → α → Game × β)
    (hf : ∀ st x, (f st x).1.HasObject id ↔ st.1.HasObject id) (init : Game × β) :
    (xs.foldl f init).1.HasObject id ↔ init.1.HasObject id := by
  rw [← Array.foldl_toList]
  induction xs.toList generalizing init with
  | nil => exact Iff.rfl
  | cons x rest ih =>
    simp only [List.foldl_cons]
    exact (ih (f init x)).trans (hf init x)

private theorem pushInBatch_gainedDesignation_hasObject_iff (batchId : BatchId) (st : Game)
    (p : PlayerId) (d : PlayerDesignation) (c : Option EventCause) (id : ObjectId) :
    (pushInBatch batchId st (GameEvent.gainedDesignation st.turnNumber p d (cause := c))).HasObject id ↔ st.HasObject id := by
  dsimp only [pushInBatch, GameEvent.gainedDesignation, GameEvent.withBatch, GameEvent.change]
  rw [applyChange_gainedDesignation_hasObject_iff]
  exact (hasObject_iff_of_sameObjIds rfl (fun _ _ => rfl) rfl rfl rfl id).trans (st.pushEvent_hasObject_iff _ id)

private theorem pushInBatch_logMsg_hasObject_iff (batchId : BatchId) (st : Game)
    (msg : String) (id : ObjectId) :
    (pushInBatch batchId st (GameEvent.engine st.turnNumber (.logMsg msg))).HasObject id ↔ st.HasObject id := by
  dsimp only [pushInBatch, GameEvent.change]
  rw [applyChange_logMsg_hasObject_iff]
  exact (hasObject_iff_of_sameObjIds rfl (fun _ _ => rfl) rfl rfl rfl id).trans (st.pushEvent_hasObject_iff _ id)

private theorem pushInBatch_ringBearer_hasObject_iff (batchId : BatchId) (st : Game)
    (snap : EventObject) (c : EventCause) (id : ObjectId) :
    (pushInBatch batchId st (GameEvent.designation st.turnNumber snap .ringBearer false (cause := c))).HasObject id ↔ st.HasObject id := by
  dsimp only [pushInBatch, GameEvent.designation, GameEvent.withBatch, GameEvent.change]
  rw [applyChange_permDesignation_ringBearer_hasObject_iff]
  exact (hasObject_iff_of_sameObjIds rfl (fun _ _ => rfl) rfl rfl rfl id).trans (st.pushEvent_hasObject_iff _ id)

private theorem pushInBatch_removedFromCombat_hasObject_iff (batchId : BatchId) (st : Game)
    (snap : EventObject) (c : EventCause) (id : ObjectId) :
    (pushInBatch batchId st (GameEvent.removedFromCombat st.turnNumber snap (cause := c))).HasObject id ↔ st.HasObject id := by
  dsimp only [pushInBatch, GameEvent.removedFromCombat, GameEvent.withBatch, GameEvent.change]
  rw [applyChange_removedFromCombat_hasObject_iff]
  exact (hasObject_iff_of_sameObjIds rfl (fun _ _ => rfl) rfl rfl rfl id).trans (st.pushEvent_hasObject_iff _ id)

private theorem pushInBatch_delayedTriggerConsumed_hasObject_iff (batchId : BatchId) (st : Game)
    (dt : DelayedTrigger) (id : ObjectId) :
    (pushInBatch batchId st (GameEvent.delayedTriggerConsumed st.turnNumber dt)).HasObject id ↔ st.HasObject id := by
  dsimp only [pushInBatch, GameEvent.delayedTriggerConsumed, GameEvent.withBatch, GameEvent.change]
  rw [applyChange_delayedTriggerConsumed_hasObject_iff]
  exact (hasObject_iff_of_sameObjIds rfl (fun _ _ => rfl) rfl rfl rfl id).trans (st.pushEvent_hasObject_iff _ id)

private theorem pushInBatch_waitingTriggers_hasObject_iff (batchId : BatchId) (st : Game)
    (wts : Array WaitingTrigger) (id : ObjectId) :
    (pushInBatch batchId st (GameEvent.engine st.turnNumber (.waitingTriggers wts))).HasObject id ↔ st.HasObject id := by
  dsimp only [pushInBatch, GameEvent.change]
  rw [applyChange_waitingTriggers_hasObject_iff]
  exact (hasObject_iff_of_sameObjIds rfl (fun _ _ => rfl) rfl rfl rfl id).trans (st.pushEvent_hasObject_iff _ id)

private theorem closeBatchPlayerDesignations_hasObject_iff (batchId : BatchId) (g : Game) (pl : Player) (id : ObjectId) :
    (closeBatchPlayerDesignations batchId g pl).HasObject id ↔ g.HasObject id := by
  unfold closeBatchPlayerDesignations
  dsimp only
  have h1 : ∀ (st : Game),
      (if !st.hasCitysBlessing pl.id && st.controlsAscend pl.id && st.permanentCount pl.id ≥ 10 then
        let g1 := pushInBatch batchId st (GameEvent.gainedDesignation st.turnNumber pl.id .citysBlessing
          (cause := some (.gameRule .staticAbility)))
        pushInBatch batchId g1 (GameEvent.engine g1.turnNumber
          (.logMsg s!"{g1.playerName pl.id} has the city's blessing"))
      else st).HasObject id ↔ st.HasObject id := fun st => by
    split
    · rw [pushInBatch_logMsg_hasObject_iff, pushInBatch_gainedDesignation_hasObject_iff]
    · exact Iff.rfl
  rw [h1]
  split
  · rw [pushInBatch_logMsg_hasObject_iff, pushInBatch_gainedDesignation_hasObject_iff]
  · exact Iff.rfl

private theorem closeBatchRingBearer_hasObject_iff (batchId : BatchId) (g : Game) (pl : Player) (id : ObjectId) :
    (closeBatchRingBearer batchId g pl).HasObject id ↔ g.HasObject id := by
  unfold closeBatchRingBearer
  cases pl.ringBearerId with
  | none => exact Iff.rfl
  | some rid =>
    dsimp only; split
    · exact pushInBatch_ringBearer_hasObject_iff ..
    · split
      · exact Iff.rfl
      · exact pushInBatch_ringBearer_hasObject_iff ..

theorem closeBatchNonCreatureCombat_rel {R : Game → Game → Prop}
    (hrefl : ∀ g, R g g) (htrans : ∀ a b c, R a b → R b c → R a c)
    (pre : GameSnapshot) (batchId : BatchId) (acc : Game) (o : GameObject)
    (hstep : ∀ st snap, R st (pushInBatch batchId st
      (GameEvent.removedFromCombat st.turnNumber snap (cause := .gameRule .staticAbility)))) :
    R acc (closeBatchNonCreatureCombat pre batchId acc o) := by
  unfold closeBatchNonCreatureCombat
  dsimp only
  have htail : ∀ (st : Game),
      R st (match o.status.attackingTarget with
        | some (.planeswalker pwId) =>
          match st.findObject? pwId with
          | some pw =>
            if pw.isOnBattlefield && !st.isPlaneswalker pw &&
                !st.removedFromCombatThisCombat pwId &&
                (pre.findObject? pwId).any (fun (prev : GameObject) => prev.isOnBattlefield && pre.isPlaneswalker prev) then
              pushInBatch batchId st (GameEvent.removedFromCombat st.turnNumber (st.snapshot pw)
                (cause := .gameRule .staticAbility))
            else st
          | none => st
        | some (.battle bId) =>
          match st.findObject? bId with
          | some b =>
            if b.isOnBattlefield && !st.isBattle b &&
                !st.removedFromCombatThisCombat bId &&
                (pre.findObject? bId).any (fun (prev : GameObject) => prev.isOnBattlefield && pre.isBattle prev) then
              pushInBatch batchId st (GameEvent.removedFromCombat st.turnNumber (st.snapshot b)
                (cause := .gameRule .staticAbility))
            else st
          | none => st
        | _ => st) := fun st => by
    cases o.status.attackingTarget with
    | none => exact hrefl st
    | some atk =>
      cases atk with
      | player _ => exact hrefl st
      | planeswalker pwId =>
        dsimp only; split
        · split
          · exact hstep st _
          · exact hrefl st
        · exact hrefl st
      | battle bId =>
        dsimp only; split
        · split
          · exact hstep st _
          · exact hrefl st
        · exact hrefl st
  refine htrans acc _ _ ?_ (htail _)
  split
  · exact hstep acc _
  · exact hrefl acc

theorem closeBatchNonCreatureCombat_preserves {P : Game → Prop}
    (pre : GameSnapshot) (batchId : BatchId) (acc : Game) (o : GameObject)
    (hstep : ∀ st snap, P st → P (pushInBatch batchId st
      (GameEvent.removedFromCombat st.turnNumber snap (cause := .gameRule .staticAbility))))
    (hinit : P acc) :
    P (closeBatchNonCreatureCombat pre batchId acc o) :=
  closeBatchNonCreatureCombat_rel (R := fun a b => P a → P b)
    (fun _ h => h) (fun _ _ _ h1 h2 h => h2 (h1 h)) pre batchId acc o hstep hinit

theorem closeBatchNonCreatureCombat_proj {α : Type} (f : Game → α)
    (pre : GameSnapshot) (batchId : BatchId) (acc : Game) (o : GameObject)
    (hstep : ∀ st snap, f (pushInBatch batchId st
      (GameEvent.removedFromCombat st.turnNumber snap (cause := .gameRule .staticAbility))) = f st) :
    f (closeBatchNonCreatureCombat pre batchId acc o) = f acc :=
  closeBatchNonCreatureCombat_preserves (P := fun st => f st = f acc) pre batchId acc o
    (fun st snap h => (hstep st snap).trans h) rfl

private theorem closeBatchNonCreatureCombat_hasObject_iff (pre : GameSnapshot) (batchId : BatchId)
    (acc : Game) (o : GameObject) (id : ObjectId) :
    (closeBatchNonCreatureCombat pre batchId acc o).HasObject id ↔ acc.HasObject id :=
  closeBatchNonCreatureCombat_preserves (P := fun st => st.HasObject id ↔ acc.HasObject id) pre batchId acc o
    (fun st snap h => (pushInBatch_removedFromCombat_hasObject_iff batchId st snap _ id).trans h) Iff.rfl

private theorem pushInBatch_object_hasObject_iff (batchId : BatchId) (st : Game)
    (oid : ObjectId) (oc : ObjectChange) (id : ObjectId) :
    (pushInBatch batchId st (GameEvent.engine st.turnNumber (.object oid oc))).HasObject id ↔ st.HasObject id := by
  dsimp only [pushInBatch, GameEvent.change]
  rw [applyChange_object_hasObject_iff]
  exact (hasObject_iff_of_sameObjIds rfl (fun _ _ => rfl) rfl rfl rfl id).trans (st.pushEvent_hasObject_iff _ id)

private theorem closeBatchWorldSupertype_hasObject_iff (pre : GameSnapshot) (batchId : BatchId)
    (acc : Game) (o : GameObject) (id : ObjectId) :
    (closeBatchWorldSupertype pre batchId acc o).HasObject id ↔ acc.HasObject id := by
  unfold closeBatchWorldSupertype
  split
  · exact Iff.rfl
  · exact Iff.rfl
  · exact pushInBatch_object_hasObject_iff ..
  · exact pushInBatch_object_hasObject_iff ..

private theorem closeBatchWorldSupertypePhasedOut_hasObject_iff (pre : GameSnapshot) (batchId : BatchId)
    (acc : Game) (prev : GameObject) (id : ObjectId) :
    (closeBatchWorldSupertypePhasedOut pre batchId acc prev).HasObject id ↔ acc.HasObject id := by
  unfold closeBatchWorldSupertypePhasedOut
  split
  · exact Iff.rfl
  · split
    · split
      · exact pushInBatch_object_hasObject_iff ..
      · exact Iff.rfl
    · exact Iff.rfl

private theorem closeBatchWorldSupertypes_hasObject_iff (pre : GameSnapshot) (batchId : BatchId)
    (batchEvents : Array GameEvent) (g : Game) (id : ObjectId) :
    (closeBatchWorldSupertypes pre batchId batchEvents g).HasObject id ↔ g.HasObject id := by
  unfold closeBatchWorldSupertypes
  dsimp only
  have hpo : ∀ st : Game,
      (if batchEvents.any (fun ev => match ev.change with | .rules (.permanent (.phasedOut ..)) => true | _ => false) then
        pre.battlefield.foldl (closeBatchWorldSupertypePhasedOut pre batchId) st
      else st).HasObject id ↔ st.HasObject id := fun st => by
    split
    · exact array_foldl_hasObject_iff _ _ (fun acc o => closeBatchWorldSupertypePhasedOut_hasObject_iff pre batchId acc o id) st
    · exact Iff.rfl
  rw [hpo]
  exact array_foldl_hasObject_iff _ _ (fun acc o => closeBatchWorldSupertype_hasObject_iff pre batchId acc o id) g

private theorem closeBatchConsumeDelayed_hasObject_iff (batchId : BatchId) (acc : Game)
    (item : PlayerId × DelayedTriggerKind × EventCause) (id : ObjectId) :
    (closeBatchConsumeDelayed batchId acc item).HasObject id ↔ acc.HasObject id := by
  unfold closeBatchConsumeDelayed
  dsimp only; split
  · exact pushInBatch_delayedTriggerConsumed_hasObject_iff ..
  · exact Iff.rfl

private theorem closeBatchEnqueueStep_hasObject_iff (batchId : BatchId) (preWaiting : Array WaitingTrigger)
    (state : Game × Array WaitingTrigger × Array (ObjectId × TriggeredAbility))
    (wt : WaitingTrigger) (id : ObjectId) :
    (closeBatchEnqueueStep batchId preWaiting state wt).1.HasObject id ↔ state.1.HasObject id := by
  rcases state with ⟨acc, q, coalesced⟩
  unfold closeBatchEnqueueStep
  dsimp only
  split
  · split
    · exact Iff.rfl
    · exact pushInBatch_waitingTriggers_hasObject_iff batchId acc _ id
  · exact recordTriggeredWithOrigin_hasObject_iff _ _ _ _ _ _ id

theorem closeBatch_hasObject_iff (g : Game) (pre : GameSnapshot) (batchId : BatchId)
    (batchEvents : Array GameEvent) (id : ObjectId) :
    (g.closeBatch pre batchId batchEvents).HasObject id ↔ g.HasObject id := by
  unfold closeBatch
  split
  · exact Iff.rfl
  · dsimp only
    have htail : ∀ (st : Game),
        (if ((matchTriggers pre st batchEvents).filter (fun wt => st.stillInGame wt.controller)).isEmpty then st
         else
           let wts := (matchTriggers pre st batchEvents).filter (fun wt => st.stillInGame wt.controller)
           let firedDelayed := wts.filterMap (fun wt =>
             match wt.delayedTrigger with
             | some (k, c) => if k.isOneShot then some (wt.controller, k, c) else none
             | none => none)
           let g1 := firedDelayed.foldl (closeBatchConsumeDelayed batchId) st
           let res := wts.foldl (closeBatchEnqueueStep batchId g1.waitingTriggers) (g1, #[], #[])
           if res.2.1.isEmpty then res.1 else res.1.enqueueWaitingTriggers res.2.1).HasObject id ↔ st.HasObject id := by
      intro st
      split
      · exact Iff.rfl
      · dsimp only
        have henq : ∀ (r : Game × Array WaitingTrigger × Array (ObjectId × TriggeredAbility)),
            (if r.2.1.isEmpty then r.1 else r.1.enqueueWaitingTriggers r.2.1).HasObject id ↔ r.1.HasObject id := fun r => by
          split
          · exact Iff.rfl
          · exact enqueueWaitingTriggers_hasObject_iff r.1 r.2.1 id
        rw [henq]
        rw [array_foldl_fst_hasObject_iff _ _ (fun s wt => closeBatchEnqueueStep_hasObject_iff batchId _ s wt id)]
        exact array_foldl_hasObject_iff _ _ (fun acc item => closeBatchConsumeDelayed_hasObject_iff batchId acc item id) st
    rw [closeBatchWorldSupertypes_hasObject_iff]
    rw [htail]
    rw [array_foldl_hasObject_iff _ _ (fun acc o => closeBatchNonCreatureCombat_hasObject_iff pre batchId acc o id)]
    rw [array_foldl_hasObject_iff _ _ (fun acc pl => closeBatchRingBearer_hasObject_iff batchId acc pl id)]
    exact array_foldl_hasObject_iff _ _ (fun acc pl => closeBatchPlayerDesignations_hasObject_iff batchId acc pl id) g

private theorem flushPfeStep_hasObject_iff (keepStillPlayable : Bool)
    (state : Game × Array ObjectId) (oid : ObjectId) (id : ObjectId) :
    (flushPfeStep keepStillPlayable state oid).1.HasObject id ↔ state.1.HasObject id := by
  rcases state with ⟨acc, clearAcc⟩
  unfold flushPfeStep
  dsimp only
  split
  · split
    · split
      · dsimp only [recordEngineInline, GameEvent.change]
        rw [applyChange_logPlayFromExileExpired_hasObject_iff, pushEvent_hasObject_iff]
      · split <;> exact Iff.rfl
    · exact Iff.rfl
  · exact Iff.rfl

theorem flushPendingPfeCheck_hasObject_iff (g : Game) (keepStillPlayable : Bool) (id : ObjectId) :
    (g.flushPendingPfeCheck keepStillPlayable).HasObject id ↔ g.HasObject id := by
  unfold flushPendingPfeCheck
  split
  · exact Iff.rfl
  · dsimp only
    have hclr : ∀ (r : Game × Array ObjectId),
        (if r.2.isEmpty then r.1 else recordEngineInline r.1 (.clearPfeCheck r.2)).HasObject id ↔ r.1.HasObject id := fun r => by
      split
      · exact Iff.rfl
      · dsimp only [recordEngineInline, GameEvent.change]
        rw [applyChange_clearPfeCheck_hasObject_iff, pushEvent_hasObject_iff]
    rw [hclr]
    exact array_foldl_fst_hasObject_iff _ _ (fun s oid => flushPfeStep_hasObject_iff keepStillPlayable s oid id) (g, #[])

private theorem hasObject_withCurrentBatch_iff (g : Game)
    (cb : Option (BatchId × Option EventCause)) (id : ObjectId) :
    ({ g with currentBatch := cb }).HasObject id ↔ g.HasObject id :=
  hasObject_iff_of_sameObjIds rfl (fun _ _ => rfl) rfl rfl rfl id

private theorem hasObject_withBatchMeta_iff (g : Game) (nb : Nat)
    (cb : Option (BatchId × Option EventCause)) (id : ObjectId) :
    ({ g with nextBatchId := nb, currentBatch := cb }).HasObject id ↔ g.HasObject id :=
  hasObject_iff_of_sameObjIds rfl (fun _ _ => rfl) rfl rfl rfl id

private theorem hasObject_withNextEffectId_iff (g : Game) (ne : Nat) (id : ObjectId) :
    ({ g with nextEffectId := ne }).HasObject id ↔ g.HasObject id :=
  hasObject_iff_of_sameObjIds rfl (fun _ _ => rfl) rfl rfl rfl id

private theorem applyRulesEvent_preserves_hasObject (g : Game) (turn : Nat) (r : RulesEvent)
    (cause : EventCause) (batch : Option BatchId) (id : ObjectId)
    (hstep : ∀ (st : Game) (bid : BatchId), st.HasObject id →
      (st.applySingleRulesEventInBatch bid (GameEvent.rules turn r cause batch)).1.HasObject id)
    (h : g.HasObject id) :
    (g.applyEvent (GameEvent.rules turn r cause batch)).HasObject id := by
  unfold applyEvent
  dsimp only
  cases g.currentBatch with
  | some bc =>
    exact hstep g bc.1 h
  | none =>
    dsimp only
    have hfl : ∀ (st : Game), (if st.suppressInteractiveReplay = true then st else st.flushPendingPfeCheck st.hasPendingPfeWork).HasObject id ↔ st.HasObject id := fun st => by
      split
      · exact Iff.rfl
      · exact flushPendingPfeCheck_hasObject_iff st _ id
    rw [hfl, closeBatch_hasObject_iff, hasObject_withCurrentBatch_iff]
    exact hstep { g with currentBatch := some (⟨g.nextBatchId⟩, none) } ⟨g.nextBatchId⟩
      ((hasObject_withCurrentBatch_iff g _ id).mpr h)

private theorem applyRulesEvent_hasObject_iff (g : Game) (turn : Nat) (r : RulesEvent)
    (cause : EventCause) (batch : Option BatchId) (id : ObjectId)
    (hstep : ∀ (st : Game) (bid : BatchId),
      (st.applySingleRulesEventInBatch bid (GameEvent.rules turn r cause batch)).1.HasObject id ↔ st.HasObject id) :
    (g.applyEvent (GameEvent.rules turn r cause batch)).HasObject id ↔ g.HasObject id := by
  unfold applyEvent
  dsimp only
  cases g.currentBatch with
  | some bc =>
    exact hstep g bc.1
  | none =>
    dsimp only
    have hfl : ∀ (st : Game), (if st.suppressInteractiveReplay = true then st else st.flushPendingPfeCheck st.hasPendingPfeWork).HasObject id ↔ st.HasObject id := fun st => by
      split
      · exact Iff.rfl
      · exact flushPendingPfeCheck_hasObject_iff st _ id
    rw [hfl, closeBatch_hasObject_iff, hasObject_withCurrentBatch_iff, hstep, hasObject_withCurrentBatch_iff]

theorem record_created_preserves_hasObject (g : Game) (turn : Nat) (p : PlayerId)
    (eo : EventObject) (cause : EventCause) (id : ObjectId) (h : g.HasObject id) :
    (g.record (GameEvent.created turn p eo (cause := cause))).HasObject id := by
  unfold record GameEvent.created
  refine applyRulesEvent_preserves_hasObject g turn (.zone (.created eo p)) cause none id ?_ h
  intro st bid hst
  unfold applySingleRulesEventInBatch
  dsimp only [GameEvent.change]
  have hbump : ∀ (st' : Game) (b? : Option EffectId),
      (match b? with | some actualId => { st' with nextEffectId := max st'.nextEffectId (actualId.raw + 1) } | none => st').HasObject id ↔ st'.HasObject id := by
    intro st' b?
    cases b? with
    | none => exact Iff.rfl
    | some _ => exact hasObject_withNextEffectId_iff st' _ id
  rw [hbump]
  have hpush : ∀ (ev : GameEvent) (nb : Nat) (cb : Option (BatchId × Option EventCause)),
      ({ st.pushEvent ev with nextBatchId := nb, currentBatch := cb }).HasObject id := fun ev nb cb =>
    (hasObject_withBatchMeta_iff _ nb cb id).mpr ((st.pushEvent_hasObject_iff ev id).mpr hst)
  split
  · exact applyChange_zoneCreated_preserves_hasObject _ _ p (some st.events.size) id (hpush _ _ _)
  · exact applyChange_zoneCreated_preserves_hasObject _ _ p (some st.events.size) id (hpush _ _ _)

theorem record_effectCreated_hasObject_iff (g : Game) (turn : Nat) (eid : EffectId)
    (eff : ContinuousEffect) (cause : EventCause) (id : ObjectId) :
    (g.record (GameEvent.effectCreated turn eid eff (cause := cause))).HasObject id ↔ g.HasObject id := by
  unfold record GameEvent.effectCreated
  refine applyRulesEvent_hasObject_iff g turn (.continuousEffect (.created eid eff)) cause none id ?_
  intro st bid
  unfold applySingleRulesEventInBatch
  dsimp only [GameEvent.change]
  have hbump : ∀ (st' : Game) (b? : Option EffectId),
      (match b? with | some actualId => { st' with nextEffectId := max st'.nextEffectId (actualId.raw + 1) } | none => st').HasObject id ↔ st'.HasObject id := by
    intro st' b?
    cases b? with
    | none => exact Iff.rfl
    | some _ => exact hasObject_withNextEffectId_iff st' _ id
  rw [hbump, applyChange_effectCreated_hasObject_iff, hasObject_withBatchMeta_iff, pushEvent_hasObject_iff]

end Game
end Mtg.Engine
