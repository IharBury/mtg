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
    (ability : TriggeredAbility) (origin : BatchId) : Game :=
  let ev := (GameEvent.triggered g.turnNumber source controller ability origin).withBatch origin
  let evIdx := g.events.size
  let g := g.pushEvent ev
  let g := { g with nextBatchId := max g.nextBatchId (origin.raw + 1) }
  g.applyChange ev.change (some evIdx)

/-- Close an outermost rules-event batch: evaluate `matchTriggers pre g batchEvents`,
record `TriggerQueueEvent.triggered` for each triggered ability, and enqueue the
resulting `WaitingTrigger`s (CR 603.2 / 603.2c / 603.3 / 603.10). -/
def closeBatch (g : Game) (pre : GameSnapshot) (batchId : BatchId)
    (batchEvents : Array GameEvent) : Game :=
  if batchEvents.isEmpty then g
  else
    let pushInBatch (g : Game) (ev : GameEvent) : Game :=
      let (ev, nextBatch) :=
        match ev with
        | .rules .. => (ev.withBatch batchId, max g.nextBatchId (batchId.raw + 1))
        | .engine .. => (ev, g.nextBatchId)
      let evIdx := g.events.size
      let g := g.pushEvent ev
      ({ g with nextBatchId := nextBatch }).applyChange ev.change (some evIdx)
    let g :=
      g.players.foldl (fun g pl =>
        let p := pl.id
        let g :=
          if !g.hasEnduringStory p && g.controlsStoried p && g.storiedPermanentCount p ≥ 3 then
            let g := pushInBatch g (GameEvent.gainedDesignation g.turnNumber p .enduringStory
              (cause := some (.gameRule .staticAbility)))
            pushInBatch g (GameEvent.engine g.turnNumber
              (.logMsg s!"{(g.player p).name} has an enduring story"))
          else g
        if !g.hasCitysBlessing p && g.controlsAscend p && g.permanentCount p ≥ 10 then
          let g := pushInBatch g (GameEvent.gainedDesignation g.turnNumber p .citysBlessing
            (cause := some (.gameRule .staticAbility)))
          pushInBatch g (GameEvent.engine g.turnNumber
            (.logMsg s!"{(g.player p).name} has the city's blessing"))
        else g) g
    let g :=
      g.players.foldl (fun g pl =>
        match pl.ringBearerId with
        | none => g
        | some rid =>
          match g.findObject? rid with
          | none =>
            let snap := { (g.lastKnownBefore? rid).getD { id := some rid } with
              controller := some pl.id, ringBearer := true }
            pushInBatch g (GameEvent.designation g.turnNumber snap .ringBearer false
              (cause := .gameRule .staticAbility))
          | some o =>
            if o.isBattlefieldObject && g.controlledBy o pl.id then g
            else
              pushInBatch g (GameEvent.designation g.turnNumber
                { g.snapshot o with controller := some pl.id, ringBearer := true }
                .ringBearer false (cause := .gameRule .staticAbility))) g
    -- CR 506.4: An attacking or blocking creature that stops being a creature is removed from combat.
    let g :=
      g.battlefield.foldl (fun acc o =>
        if (o.status.attacking || !o.status.blocking.isEmpty) && !acc.isCreature o &&
            (pre.findObject? o.id).any (fun prev => prev.isOnBattlefield && pre.isCreature prev) then
          pushInBatch acc (GameEvent.removedFromCombat acc.turnNumber (acc.snapshot o)
            (cause := .gameRule .staticAbility))
        else acc) g
    let wts :=
      (matchTriggers pre g batchEvents).filter (fun wt =>
        g.stillInGame wt.controller)
    if wts.isEmpty then g
    else
      let firedDelayed := wts.filterMap (fun wt =>
        match wt.delayedTrigger with
        | some (k, c) => if k.isOneShot then some (wt.controller, k, c) else none
        | none => none)
      let g :=
        firedDelayed.foldl (fun acc (ctrl, k, c) =>
          match acc.delayedTriggers.find? (fun dt =>
              dt.controller == ctrl && dt.kind == k && dt.cause == c) with
          | some dt => pushInBatch acc (GameEvent.delayedTriggerConsumed acc.turnNumber dt)
          | none => acc) g
      let preWaiting := g.waitingTriggers
      let (g, toEnqueue, _) := wts.foldl
        (fun (acc, q, coalesced) wt =>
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
              let acc := pushInBatch acc (GameEvent.engine acc.turnNumber (.waitingTriggers wt'))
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
              acc.recordTriggeredWithOrigin srcSnap wt.controller wt.ability batchId
            (acc, q.push wt, coalesced))
        (g, #[], (#[] : Array (ObjectId × TriggeredAbility)))
      if toEnqueue.isEmpty then g else g.enqueueWaitingTriggers toEnqueue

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
      | .zone (.moved before after fromZone toZone verb actor entersWith libPos) =>
        if after.id.isNone then
          let newId : ObjectId := ⟨g.nextObjectId⟩
          .zone (.moved before { after with id := some newId } fromZone toZone verb actor entersWith libPos)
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
    let recordEng (acc : Game) (c : EngineChange) : Game :=
      let ev := GameEvent.engine acc.turnNumber c
      let evIdx := acc.events.size
      (acc.pushEvent ev).applyChange ev.change (some evIdx)
    let ids := g.pendingPfeCheck
    let (g1, toClear) :=
      ids.foldl (fun (acc, clearAcc) oid =>
        match acc.findObject? oid with
        | some o =>
          if o.zone == .exile then
            if (acc.activePlayPermissions o).isEmpty &&
                !acc.livingPlayers.any (fun pl => acc.mayCastExiledBySource pl.id o) then
              (recordEng acc (.logPlayFromExileExpired oid (acc.name o)), clearAcc)
            else if keepStillPlayable then
              (acc, clearAcc)
            else
              (acc, clearAcc.push oid)
          else
            (acc, clearAcc.push oid)
        | none =>
          (acc, clearAcc.push oid)) (g, #[])
    if toClear.isEmpty then g1 else recordEng g1 (.clearPfeCheck toClear)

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
      let (g1, e') := g0.applySingleRulesEventInBatch batchId e
      let g2 := { g1 with currentBatch := none }
      let g3 := g2.closeBatch pre batchId #[e']
      if g3.suppressInteractiveReplay then g3
      else g3.flushPendingPfeCheck (keepStillPlayable := g3.hasPendingPfeWork)

/-- Record a change that happened. Replacements consult an event before
this, and do not record a change they replace (CR 614.6). -/
def record (g : Game) (e : GameEvent) : Game :=
  g.applyEvent e

/-- Close a synchronous (non-paused) outermost rules-event batch `batchId` that
started at `startIdx`, reconstructing its pre-batch `GameSnapshot` from
`g.openBatch` without emitting extra engine events. -/
private def finishOpenBatchSync (g : Game) (batchId : BatchId) (startIdx : Nat)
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
        let replayedPausedBatch? : Option (BatchId × Option EventCause) := Id.run do
          let mut pauseIdx? : Option (Nat × BatchId × Option EventCause) := none
          let mut i := g1.events.size
          while i > 0 do
            i := i - 1
            match g1.events[i]!.change with
            | .engine .clearPausedBatch => return none
            | .engine (.pauseBatch bid c ..) =>
              pauseIdx? := some (i, bid, c)
              break
            | _ => pure ()
          match pauseIdx? with
          | none => return none
          | some (pIdx, bid0, c0) =>
            let mut cur : BatchId × Option EventCause := (bid0, c0)
            for j in [pIdx + 1 : g1.events.size] do
              match g1.events[j]! with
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

/-- Run `f` under an active resolving context `(src, ctrl)` (CR 608 / 610.1),
pushing a `ContinuationFrame` for the resolution and popping it if no pending
choice or random continuation remains open. -/
def withResolvingContext (g : Game) (src : Option ObjectId) (ctrl : PlayerId)
    (f : Game → Game) : Game :=
  let prevDepth := g.continuations.size
  let g := f (g.change (.pushContinuationFrame { resolvingContext := some (src, ctrl) }))
  if g.pending != .none || g.afterRandom != .none then g
  else if g.continuations.size > prevDepth then g.change .popContinuationFrame
  else g

/-- Ensure a `ContinuationFrame` exists for continuation-scoped scratch fields
without fabricating a `resolvingContext`, popping it if no pending choice or
`afterRandom` continuation remains open. -/
def withContinuationFrame (g : Game) (f : Game → Game) : Game :=
  if !g.continuations.isEmpty then f g
  else
    let prevDepth := g.continuations.size
    let g := f (g.change (.pushContinuationFrame {}))
    if g.pending != .none || g.afterRandom != .none then g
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
        { u with fromTreasure := isTreasureSrc }
    let c := cause.orElse (fun _ => g.resolvingOneShotCause p (units[0]?.bind (·.source)))
    g.record (GameEvent.manaAdded g.turnNumber p units (cause := c))

/-- Record `PlayerEvent.manaAdded` for `n` mana of type `t` on `p` (CR 106.4 / 106.6). -/
def addMana (g : Game) (p : PlayerId) (t : ManaType) (n : Nat := 1)
    (source : Option ObjectId := none)
    (restriction : Option ManaSpendRestriction := none)
    (riders : Array SpellRiderSpec := #[])
    (cause : Option EventCause := none)
    (fromTreasure : Bool := false) : Game :=
  if n == 0 then g
  else
    let units := Array.replicate n { mana := t, source, restriction, riders, fromTreasure }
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

/-- Record and apply the creation of a delayed triggered ability (CR 603.7). -/
def registerDelayedTrigger (g : Game) (dt : DelayedTrigger) : Game :=
  if !g.stillInGame dt.controller then g
  else g.record (GameEvent.delayedTriggerCreated g.turnNumber dt)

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
    g.record (GameEvent.becameBlocked g.turnNumber snap blockers (cause := cause))
  | none => g

/-- Record that combat damage was dealt to `p`. -/
def noteCombatDamageTo (g : Game) (p : PlayerId) (source : EventObject)
    (cause : Option EventCause := none) : Game :=
  let effCause :=
    g.resolveOptionalCause cause (fallbackSrc := source.id)
      (defaultCause := .turnBased (.assignCombatDamage false))
  g.record (GameEvent.damagedPlayer g.turnNumber source p 1 true (cause := effCause))

end Game
end Mtg.Engine
