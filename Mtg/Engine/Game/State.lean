import Std.Data.HashMap
import Std.Data.HashSet
import Mtg.Engine.Game.Event
import Mtg.Engine.Game.Player

/-!
# Game state core

The `Game` structure itself and basic accessors: players, opponents, and
turn order, object lookup, battlefield queries, restoring expired copy
effects, and who controls, sees, or decides for whom
(CR 800.4 / MSH player control).
-/

namespace Mtg.Engine

/-- Maximum `ObjectId`/`EffectId` raw value stored in flat direct-indexed arrays
before spilling into overflow `HashMap`s (keeps arrays compact even if tests
use large synthetic IDs such as `noSourceSentinelId`). -/
private def stateIndexSlotCap : Nat := 16384

/-- Derived $O(1)$ lookup indices over `CoreGameState.objects`, zone memberships,
continuous-effect creation timestamps, and per-turn event offsets.
Maintained incrementally by `Game` mutation helpers. `BEq` always returns `true`
so structural `Game` equality (`Game.replayEvents g.events == g`) compares only
authoritative rules state. -/
structure StateIndex where
  /-- Direct lookup table for `id.raw < stateIndexSlotCap`: `0` = absent, `idx + 1` = index in `objects`. -/
  objSlots : Array Nat := #[]
  /-- Overflow map for `id.raw >= stateIndexSlotCap`. -/
  objOverflow : Std.HashMap ObjectId Nat := {}
  /-- Expected `objects.size` when object/zone indices were last synced. -/
  objCount : Nat := 0
  /-- Object IDs currently in `.battlefield` (preserving `objects` order). -/
  battlefieldIds : Array ObjectId := #[]
  /-- Object IDs currently in `.stack` (preserving `objects` order). -/
  stackIds : Array ObjectId := #[]
  /-- Object IDs currently in `.exile` (preserving `objects` order). -/
  exileIds : Array ObjectId := #[]
  /-- Object IDs currently in `.command` (preserving `objects` order). -/
  commandIds : Array ObjectId := #[]
  /-- Object IDs currently in `.ante` (preserving `objects` order). -/
  anteIds : Array ObjectId := #[]
  /-- Object IDs currently in `.outside _` (preserving `objects` order). -/
  outsideIds : Array ObjectId := #[]
  /-- Direct lookup table for `eid.raw < stateIndexSlotCap`: `0` = absent, `evIdx + 1` = created event index. -/
  effectCreatedSlots : Array Nat := #[]
  /-- Overflow map for `eid.raw >= stateIndexSlotCap`. -/
  effectCreatedOverflow : Std.HashMap EffectId Nat := {}
  /-- Half-open `(startIdx, endIdx)` slices in `Game.events` indexed by `turn`. -/
  turnRanges : Array (Nat × Nat) := #[]
  /-- True while every recorded event had `e.turn >= maxRecordedTurn`. -/
  turnsMonotonic : Bool := true
  /-- Highest `e.turn` observed in `Game.events` while monotonic. -/
  maxRecordedTurn : Nat := 0
  /-- Expected `events.size` when event indices were last synced. -/
  indexedEventsSize : Nat := 0
deriving Inhabited

instance : BEq StateIndex where
  beq _ _ := true

namespace StateIndex

private def setSlot (slots : Array Nat) (raw val : Nat) : Array Nat :=
  if raw < slots.size then
    slots.set! raw val
  else if val == 0 then
    slots
  else
    let grown := slots ++ Array.replicate (raw + 1 - slots.size) 0
    grown.set! raw val

@[inline] def findObjIdx? (ix : StateIndex) (id : ObjectId) : Option Nat :=
  let raw := id.raw
  if raw < stateIndexSlotCap then
    if h : raw < ix.objSlots.size then
      let v := ix.objSlots[raw]
      if v == 0 then none else some (v - 1)
    else none
  else
    ix.objOverflow.get? id

@[inline] def effectCreatedIdx? (ix : StateIndex) (eid : EffectId) : Option Nat :=
  let raw := eid.raw
  if raw < stateIndexSlotCap then
    if h : raw < ix.effectCreatedSlots.size then
      let v := ix.effectCreatedSlots[raw]
      if v == 0 then none else some (v - 1)
    else none
  else
    ix.effectCreatedOverflow.get? eid

private def setObjIdx (ix : StateIndex) (id : ObjectId) (idx? : Option Nat) : StateIndex :=
  let raw := id.raw
  if raw < stateIndexSlotCap then
    let v := match idx? with | some i => i + 1 | none => 0
    { ix with objSlots := setSlot ix.objSlots raw v }
  else
    match idx? with
    | some i => { ix with objOverflow := ix.objOverflow.insert id i }
    | none => { ix with objOverflow := ix.objOverflow.erase id }

private def addZoneId (ix : StateIndex) (id : ObjectId) : Zone → StateIndex
  | .battlefield => { ix with battlefieldIds := ix.battlefieldIds.push id }
  | .stack => { ix with stackIds := ix.stackIds.push id }
  | .exile => { ix with exileIds := ix.exileIds.push id }
  | .command => { ix with commandIds := ix.commandIds.push id }
  | .ante => { ix with anteIds := ix.anteIds.push id }
  | .outside _ => { ix with outsideIds := ix.outsideIds.push id }
  | .library _ | .hand _ | .graveyard _ => ix

private def eraseZoneId (arr : Array ObjectId) (id : ObjectId) : Array ObjectId :=
  match arr.findIdx? (· == id) with
  | some i => arr.eraseIdx! i
  | none => arr

private def removeZoneId (ix : StateIndex) (id : ObjectId) : Zone → StateIndex
  | .battlefield => { ix with battlefieldIds := eraseZoneId ix.battlefieldIds id }
  | .stack => { ix with stackIds := eraseZoneId ix.stackIds id }
  | .exile => { ix with exileIds := eraseZoneId ix.exileIds id }
  | .command => { ix with commandIds := eraseZoneId ix.commandIds id }
  | .ante => { ix with anteIds := eraseZoneId ix.anteIds id }
  | .outside _ => { ix with outsideIds := eraseZoneId ix.outsideIds id }
  | .library _ | .hand _ | .graveyard _ => ix

/-- Update `ix` after pushing a new object `o` at `idx = prevObjsSize`. -/
def recordInsert (ix : StateIndex) (o : GameObject) (idx : Nat) : StateIndex :=
  let ix := ix.setObjIdx o.id (some idx)
  let ix := ix.addZoneId o.id o.zone
  { ix with objCount := idx + 1 }

/-- Update `ix` after replacing `oldObj` at `idx` with `newObj` (preserving `objects.size`). -/
def recordReplace (ix : StateIndex) (oldObj newObj : GameObject) (idx : Nat) : StateIndex :=
  let ix :=
    if oldObj.id == newObj.id then ix
    else (ix.setObjIdx oldObj.id none).setObjIdx newObj.id (some idx)
  if oldObj.id == newObj.id && oldObj.zone == newObj.zone then ix
  else (ix.removeZoneId oldObj.id oldObj.zone).addZoneId newObj.id newObj.zone

/-- Update `ix` after erasing `oldObj` at `k` from `objects`, given the post-erase `objs'`. -/
def recordRemove (ix : StateIndex) (oldObj : GameObject) (k : Nat) (objs' : Array GameObject) :
    StateIndex := Id.run do
  let mut cur := (ix.setObjIdx oldObj.id none).removeZoneId oldObj.id oldObj.zone
  for j in [k:objs'.size] do
    cur := cur.setObjIdx objs'[j]!.id (some j)
  return { cur with objCount := objs'.size }

/-- Rebuild only the object and zone lookup tables from `objs`, preserving event caches. -/
def rebuildObjects (ix : StateIndex) (objs : Array GameObject) : StateIndex := Id.run do
  let mut maxRaw := 0
  for o in objs do
    if o.id.raw < stateIndexSlotCap && o.id.raw + 1 > maxRaw then
      maxRaw := o.id.raw + 1
  let mut slots := Array.replicate maxRaw 0
  let mut overflow : Std.HashMap ObjectId Nat := {}
  let mut bf : Array ObjectId := #[]
  let mut stk : Array ObjectId := #[]
  let mut ex : Array ObjectId := #[]
  let mut cmd : Array ObjectId := #[]
  let mut ant : Array ObjectId := #[]
  let mut out : Array ObjectId := #[]
  for i in [0:objs.size] do
    let o := objs[i]!
    if o.id.raw < stateIndexSlotCap then
      slots := slots.set! o.id.raw (i + 1)
    else
      overflow := overflow.insert o.id i
    match o.zone with
    | .battlefield => bf := bf.push o.id
    | .stack => stk := stk.push o.id
    | .exile => ex := ex.push o.id
    | .command => cmd := cmd.push o.id
    | .ante => ant := ant.push o.id
    | .outside _ => out := out.push o.id
    | _ => pure ()
  return { ix with
    objSlots := slots
    objOverflow := overflow
    objCount := objs.size
    battlefieldIds := bf
    stackIds := stk
    exileIds := ex
    commandIds := cmd
    anteIds := ant
    outsideIds := out }

/-- Record one newly appended `GameEvent` at index `evIdx`. -/
def recordEvent (ix : StateIndex) (e : GameEvent) (evIdx : Nat) : StateIndex :=
  let ix :=
    match e.change with
    | .rules (.continuousEffect (.created eid _)) =>
      let raw := eid.raw
      if raw < stateIndexSlotCap then
        { ix with effectCreatedSlots := setSlot ix.effectCreatedSlots raw (evIdx + 1) }
      else
        { ix with effectCreatedOverflow := ix.effectCreatedOverflow.insert eid evIdx }
    | _ => ix
  let t := e.turn
  if evIdx == 0 then
    let tr := (Array.replicate (t + 1) (0, 0)).set! t (0, 1)
    { ix with
      turnRanges := tr
      turnsMonotonic := true
      maxRecordedTurn := t
      indexedEventsSize := 1 }
  else if ix.turnsMonotonic && t >= ix.maxRecordedTurn then
    if t == ix.maxRecordedTurn then
      let tr :=
        if h : t < ix.turnRanges.size then
          let (lo, _) := ix.turnRanges[t]
          ix.turnRanges.set! t (lo, evIdx + 1)
        else
          (ix.turnRanges ++ Array.replicate (t + 1 - ix.turnRanges.size) (evIdx, evIdx)).set! t (evIdx, evIdx + 1)
      { ix with turnRanges := tr, indexedEventsSize := evIdx + 1 }
    else
      let tr :=
        if t < ix.turnRanges.size then
          ix.turnRanges.set! t (evIdx, evIdx + 1)
        else
          (ix.turnRanges ++ Array.replicate (t + 1 - ix.turnRanges.size) (evIdx, evIdx)).set! t (evIdx, evIdx + 1)
      { ix with
        turnRanges := tr
        maxRecordedTurn := t
        indexedEventsSize := evIdx + 1 }
  else
    { ix with
      turnsMonotonic := false
      indexedEventsSize := evIdx + 1 }

/-- Reset event-derived caches (used when `events` is cleared, e.g. `quiet`). -/
def clearEventCaches (ix : StateIndex) : StateIndex :=
  { ix with
    effectCreatedSlots := #[]
    effectCreatedOverflow := {}
    turnRanges := #[]
    turnsMonotonic := true
    maxRecordedTurn := 0
    indexedEventsSize := 0 }

/-- Adjust event-derived caches in $O(1)$ amortized time when `events` is truncated
to `newSize ≤ ix.indexedEventsSize`. Stale `effectCreated*` entries with `idx ≥ newSize`
are harmless because readers check `idx < g.events.size`. -/
def truncateEvents (ix : StateIndex) (newSize : Nat) : StateIndex :=
  if newSize == ix.indexedEventsSize then ix
  else if newSize == 0 then ix.clearEventCaches
  else if !ix.turnsMonotonic || newSize > ix.indexedEventsSize then
    { ix with indexedEventsSize := 0 }
  else Id.run do
    let mut tr := ix.turnRanges
    let mut i := tr.size
    let mut newMax := 0
    while i > 0 do
      i := i - 1
      let (lo, hi) := tr[i]!
      if hi > newSize then
        if lo >= newSize then
          tr := tr.set! i (0, 0)
        else
          tr := tr.set! i (lo, newSize)
          newMax := i
          break
      else if hi > lo then
        newMax := i
        break
    return { ix with
      turnRanges := tr
      maxRecordedTurn := newMax
      indexedEventsSize := newSize }

/-- Rebuild event-derived caches from `evs`, preserving object/zone indices. -/
def rebuildEvents (ix : StateIndex) (evs : Array GameEvent) : StateIndex := Id.run do
  let mut cur := ix.clearEventCaches
  for i in [0:evs.size] do
    cur := cur.recordEvent evs[i]! i
  return cur

end StateIndex

/-- Core game state shared between `Game` and `ProposalCheckpoint` so
CR 734.1 checkpoints capture and restore authoritative state without field
duplication or manual marshaling. -/
structure CoreGameState where
  players : Array Player := #[]
  objects : Array GameObject := #[]
  /-- Derived $O(1)$ object, zone, effect-timestamp, and per-turn event indices. -/
  stateIndex : StateIndex := {}
  stack : Array StackEntry := #[]
  activePlayer : PlayerId := ⟨0⟩
  priority : PlayerId := ⟨0⟩
  step : Step := .untap
  turnNumber : Nat := 1
  startingPlayer : PlayerId := ⟨0⟩
  isFirstTurn : Bool := true
  pending : Pending := .none
  nextObjectId : Nat := 0
  /-- Next unique effect identifier (CR 610 / 611), independent of `nextObjectId`. -/
  nextEffectId : Nat := 0
  /-- Next unique batch identifier for simultaneous rules events (CR 603.2c / 608.2c / 704.3). -/
  nextBatchId : Nat := 0
  /-- Active batch `(batchId, sharedCause?)` while recording simultaneous rules events. -/
  currentBatch : Option (BatchId × Option EventCause) := none
  /-- Pre-batch state captured when an outermost rules-event batch opens so it can
  close and evaluate CR 603.10 look-back triggers after `Pending.chooseReplacement` finishes. -/
  openBatch : OpenBatchSnapshot := {}
  /-- Active continuous effects paired with their unique `EffectId` (CR 611). -/
  activeEffects : Array (EffectId × ContinuousEffectSpec) := #[]
  timestamp : Nat := 0
  /-- Pre-game `--norandom` continuation state (CR 103.1–103.5). -/
  pregameRandom : PregameRandom := .none
  result : Option GameResult := none
  log : Array String := #[]
  format : Format := .constructed
  /-- CR 903.12 Brawl option (free first mulligan, CR 103.5c / 903.12g). -/
  brawl : Bool := false
  consecutivePasses : Nat := 0
  /-- Set when CR 514.3a grants priority during the current cleanup step. -/
  cleanupGivesPriority : Bool := false
  /-- Spell or ability proposed and waiting for mana abilities / payment
  (CR 601.2f–h / 602.2b). -/
  proposedSpell : Option ProposedSpell := none
  /-- Opening hands are kept and a “may begin on the battlefield” choice is
  still unfinished. The first turn starts when that choice ends. -/
  awaitingOpeningBegin : Bool := false
  /-- Players still to declare keep-or-mulligan in the current CR 103.5 round. -/
  mulliganToDeclare : Array PlayerId := #[]
  /-- Players who declared they will mulligan this round; taken together after
  every remaining player has declared (CR 103.5). -/
  willMulligan : Array PlayerId := #[]
  /-- Players who still must put cards on the bottom after simultaneous mulligans. -/
  mulliganToBottom : Array PlayerId := #[]
  /-- Combat damage assigned this step and not yet dealt (CR 510.1 / 510.2). -/
  assignedCombatDamage : Array CreatureCombatAssignment := #[]
  /-- Partial blocker combat damage assignments accumulated across defending players in APNAP order (CR 510.1d / 802.5). -/
  pendingBlockerAssignments : Array CreatureCombatAssignment := #[]
  /-- Defending players who still must declare blockers, in APNAP order
  (CR 509.1 / 802). -/
  blockersQueue : Array PlayerId := #[]
  /-- Triggered abilities waiting to be put onto the stack the next time a
  player would receive priority (CR 603.3 / 603.3b). Distinguished by
  `WaitingTrigger.pattern`. -/
  waitingTriggers : Array WaitingTrigger := #[]
  /-- Exiled `ObjectId`s linked via CR 610.3 “until ~ leaves” waiting to return
  once the enclosing departure batch closes. -/
  queuedLinkedExile : Array ObjectId := #[]
  /-- Exiled `ObjectId`s whose `.playFromExile` continuous effect expired and are
  pending a post-transition playability check before logging expiration (CR 611.2). -/
  pendingPfeCheck : Array ObjectId := #[]
  /-- It is night (CR 732 / 702.145). Used by Nick Fury / daybound (MSH 191). -/
  isNight : Bool := false
  /-- Stack of mid-resolution continuation frames (CR 608.2). Top of stack
  is `continuations.back?.getD {}`. -/
  continuations : Array ContinuationFrame := #[]
  /-- Unified LIFO stack of pending work, suspended interpreter states,
  delimited CR 734.1 proposal scopes, SBA/leave fixpoints, and explicit
  control-flow drivers stepped by `Trampoline.runUntilIdleOrPrompt`. -/
  tasks : Array TaskFrame := #[]
  /-- Ordered `ReplacementId` preferences supplied by players via `chooseReplacement`
  (CR 616.1); consulted by the replacement/prevention loop when multiple
  candidates tie in the lowest applicable priority tier (CR 616.1a–e). -/
  replacementOrder : Array ReplacementId := #[]
  /-- True while a spell is being cast from the top of a library
  (Elven Chorus cannot show the new top until that finishes). -/
  castingFromTop : Bool := false
  /-- Delayed triggered abilities waiting for their trigger condition (CR 603.7). -/
  delayedTriggers : Array DelayedTrigger := #[]
  /-- Extra turns to take before the next player in turn order (Kang), each paired
  with the `EventCause` that created it (CR 500.7 / 800.4a). -/
  extraTurns : Array (PlayerId × EventCause) := #[]
  /-- Extra combat phases still to begin after the current combat (Hulk enrage). -/
  additionalCombatPhases : Nat := 0
  /-- Extra `[combat, main]` pairs scheduled after the first postcombat main phase
  (CR 500.8, e.g. World at War); each `Bool` records `untapAttackedAtStart`. -/
  scheduledPostMainCombats : Array Bool := #[]
  /-- Extra `[combat, main]` pairs scheduled after the current main phase
  (CR 500.8, e.g. Own the Day); each `Bool` records `untapAttackedAtStart`. -/
  pendingAfterCurrentMainCombats : Array Bool := #[]
  /-- Extra main phases owed immediately after the current/upcoming combat phase. -/
  pendingExtraMainAfterCombat : Nat := 0
  /-- Set once the turn's first postcombat main phase ends (World at War ruling). -/
  firstPostcombatMainEnded : Bool := false
  /-- True until the turn's regular combat phase has begun (CR 505 / 500.8). -/
  regularCombatPending : Bool := true
  /-- True when the entering extra combat phase must untap all creatures that attacked this turn. -/
  extraCombatUntapAttacked : Bool := false
deriving Inhabited, BEq

/-- Pre-proposal game checkpoint for CR 734.1 reversal, paired with the length
of `Game.events` immediately before the proposal began so speculative proposal
and mana-ability events can be truncated cleanly. -/
structure ProposalCheckpoint where
  eventsSize : Nat := 0
  state : CoreGameState := {}
deriving Inhabited, BEq

structure Game extends CoreGameState where
  openBatchSuppressInteractive : Bool := false
  /-- Transient insertion base on `g.tasks` active only during a synchronous
  trampoline step or player action (`withFreshTaskScope`); always `none` at rest. -/
  taskInsertBase : Option Nat := none
  /-- Transient stack of active trampoline protected-prefix depths (`stopDepth`),
  maintained live across every task-stack mutation and checkpoint restoration;
  always `#[]` at rest. -/
  taskStopDepths : Array Nat := #[]
  /-- Pre-proposal checkpoints paired by `eventsSize` with active
  `TaskFrame.proposalScope` frames on `g.tasks` (CR 734.1). -/
  proposalCheckpoints : Array ProposalCheckpoint := #[]
  /-- State changes that happened this game, oldest first (CR 603.2 / 614.1).
  Conditions ask this log whether an action happened. Triggers and
  replacement effects match the same events. A replaced change is not
  recorded (CR 614.6). -/
  events : Array GameEvent := #[]
deriving Inhabited, BEq

/-- Pre-batch game state snapshot for CR 603.10 look-back trigger evaluation. -/
abbrev GameSnapshot := Game

namespace Game

/-- True while a suppressed CR 734.1 checkpoint replay frame is active on `g.tasks`. -/
@[inline] def suppressInteractiveReplay (g : Game) : Bool :=
  g.tasks.any TaskFrame.hasSuppressedCheckpointReplay

/-- True while any explicit control-flow owner (priority, turn, ward, or concede)
is active on `g.tasks`. -/
@[inline] def hasControlOwner (g : Game) : Bool :=
  g.tasks.any TaskFrame.isControlOwner

/-- True while any `.driver` frame (including `.finishResolution`) is on `g.tasks`. -/
@[inline] def hasDriver (g : Game) : Bool :=
  g.tasks.any TaskFrame.isDriver

/-- True while any delimited CR 734.1 `.proposalScope` frame is on `g.tasks`. -/
@[inline] def hasProposalScope (g : Game) : Bool :=
  g.tasks.any TaskFrame.isProposalScope

/-- Topmost (innermost) delimited `.proposalScope` frame on `g.tasks`. -/
def currentProposalScope? (g : Game) : Option (Nat × PlayerId × ProposalCompleteStep) :=
  g.tasks.findSomeRev? fun
    | .proposalScope evSz caster onComplete => some (evSz, caster, onComplete)
    | _ => none

/-- Look up the `ProposalCheckpoint` paired with `.proposalScope evSz ..`. -/
def proposalCheckpointFor? (g : Game) (evSz : Nat) : Option ProposalCheckpoint :=
  g.proposalCheckpoints.findSomeRev? fun c =>
    if c.eventsSize == evSz then some c else none

/-- Active innermost CR 734.1 `ProposalCheckpoint`, if any `.proposalScope` is open. -/
def currentProposalCheckpoint? (g : Game) : Option ProposalCheckpoint :=
  g.currentProposalScope?.bind fun (evSz, _, _) => g.proposalCheckpointFor? evSz

/-- Number of open `.proposalScope` frames on `g.tasks`. -/
def proposalScopeCount (g : Game) : Nat :=
  g.tasks.foldl (fun n f => if f.isProposalScope then n + 1 else n) 0

/-- True when the innermost open `.proposalScope` is a mana ability (CR 605.3). -/
def isTopProposalScopeMana (g : Game) : Bool :=
  match g.currentProposalScope? with
  | some (_, _, .manaAbility _) => true
  | _ => false

/-- True when the innermost open `.proposalScope` is a mana ability nested inside
an enclosing proposal scope (CR 601.2 / 602.2 / 605.3 / 734.1). -/
def isNestedManaProposalScope (g : Game) : Bool :=
  g.isTopProposalScopeMana && g.proposalScopeCount ≥ 2

/-- True when the innermost open `.proposalScope` is a standalone mana ability
with no enclosing proposal scope. -/
def isStandaloneManaProposalScope (g : Game) : Bool :=
  g.isTopProposalScopeMana && g.proposalScopeCount == 1

/-- True when a mana-ability `.proposalScope` is currently active (nested or standalone). -/
@[inline] def hasActiveManaProposalScope (g : Game) : Bool :=
  g.isTopProposalScopeMana

/-- The active spell/ability `.proposalScope` targeted by an aborted proposal
rewind: skips one nested mana-ability scope when `g.isNestedManaProposalScope`
holds, otherwise returns `g.currentProposalScope?`. -/
def targetProposalScope? (g : Game) : Option (Nat × PlayerId × ProposalCompleteStep) :=
  if g.isNestedManaProposalScope then Id.run do
    let mut seenTop := false
    let mut i := g.tasks.size
    while i > 0 do
      i := i - 1
      match g.tasks[i]! with
      | .proposalScope evSz caster onComplete =>
        if seenTop then return some (evSz, caster, onComplete)
        else seenTop := true
      | _ => pure ()
    return g.currentProposalScope?
  else
    g.currentProposalScope?

/-- The `ProposalCheckpoint` paired with `g.targetProposalScope?`. -/
def targetProposalCheckpoint? (g : Game) : Option ProposalCheckpoint :=
  g.targetProposalScope?.bind fun (evSz, _, _) => g.proposalCheckpointFor? evSz

/-- Whether `g.currentBatch` is the pre-existing open batch recorded on
`g.targetProposalCheckpoint?`. -/
def isPreProposalCheckpointBatch (g : Game) : Bool :=
  match g.currentBatch, g.targetProposalCheckpoint? with
  | some (curBid, _), some ckpt => ckpt.state.currentBatch.map Prod.fst == some curBid
  | _, _ => false

/-- True while a suspended unified `Instruction` interpreter frame is on `g.tasks`. -/
@[inline] def hasPendingInterp (g : Game) : Bool :=
  g.tasks.any fun | .interp _ => true | _ => false

/-- Topmost suspended `InterpState` on `g.tasks`, if any. -/
def topInterp? (g : Game) : Option InterpState :=
  g.tasks.findSomeRev? fun | .interp st => some st | _ => none

/-- Capture the current pre-batch board snapshot together with its event-log index. -/
@[inline] def captureOpenBatchSnapshot (g : Game) : OpenBatchSnapshot :=
  { objects := g.objects
    players := g.players
    effects := g.activeEffects
    pending := g.pending
    stack := g.stack
    startIdx? := some g.events.size }

/-- Project `snap` onto `g` to form a pre-batch `GameSnapshot`. -/
@[inline] def withOpenBatchSnapshot (g : Game) (snap : OpenBatchSnapshot := g.openBatch)
    (eventsEnd? : Option Nat := none) : Game :=
  let evs :=
    match eventsEnd? with
    | some n => g.events.extract 0 (min n g.events.size)
    | none => g.events
  let ix0 := g.stateIndex.rebuildObjects snap.objects
  let ix :=
    if evs.size == g.events.size then ix0
    else ix0.truncateEvents evs.size
  { g with
    objects := snap.objects
    stateIndex := ix
    players := snap.players
    activeEffects := snap.effects
    pending := snap.pending
    stack := snap.stack
    openBatchSuppressInteractive := false
    taskInsertBase := none
    taskStopDepths := #[]
    events := evs }

/-- Top continuation frame, or `{}` when no frame has been pushed yet. -/
@[inline] def topFrame (g : Game) : ContinuationFrame :=
  g.continuations.back?.getD {}

/-- Update the top continuation frame when an active frame is on `g.continuations`. -/
@[inline] def modifyTopFrame (g : Game) (f : ContinuationFrame → ContinuationFrame) : Game :=
  match g.continuations.back? with
  | none => g
  | some top => { g with continuations := g.continuations.pop.push (f top) }

@[inline] def pendingDrawAfterScry (g : Game) := g.topFrame.pendingDrawAfterScry
@[inline] def recentTokenIds (g : Game) := g.topFrame.recentTokenIds
@[inline] def pendingFreeCopies (g : Game) := g.topFrame.pendingFreeCopies
@[inline] def pendingMayCastFromExile (g : Game) := g.topFrame.pendingMayCastFromExile
@[inline] def pendingMayCastSpec (g : Game) := g.topFrame.pendingMayCastSpec
@[inline] def postCastCleanup (g : Game) := g.topFrame.postCastCleanup
@[inline] def surveilReturnMvAtMost (g : Game) := g.topFrame.surveilReturnMvAtMost
@[inline] def conniveSource (g : Game) := g.topFrame.conniveSource
@[inline] def thirstDiscardsLeft (g : Game) := g.topFrame.thirstDiscardsLeft
@[inline] def thirstDiscardType (g : Game) := g.topFrame.thirstDiscardType
@[inline] def pendingDiscardsLeft (g : Game) := g.topFrame.pendingDiscardsLeft
@[inline] def discardCountPerPlayer (g : Game) := g.topFrame.discardCountPerPlayer
@[inline] def discardBatch (g : Game) := g.topFrame.discardBatch
@[inline] def stagedAttackTokenBatches (g : Game) := g.topFrame.stagedAttackTokenBatches
@[inline] def resolvingContext (g : Game) := g.topFrame.resolvingContext
@[inline] def stashedCause (g : Game) := g.topFrame.stashedCause
@[inline] def resolvingSpell (g : Game) : Option ObjectId :=
  g.continuations.reverse.findSome? (·.resolvingSpell)
@[inline] def resolvingAbility (g : Game) : Option ObjectId :=
  g.continuations.reverse.findSome? (·.resolvingAbility)
@[inline] def resolvingModes (g : Game) : Option (Array Nat) :=
  g.topFrame.resolvingModes
@[inline] def resolvingDivision (g : Game) := g.topFrame.resolvingDivision
@[inline] def resolvingSkippedSlots (g : Game) := g.topFrame.resolvingSkippedSlots
@[inline] def afterRandom (g : Game) := g.topFrame.afterRandom
@[inline] def resolutionFinish (g : Game) := g.topFrame.resolutionFinish
@[inline] def pendingResolvedEvent (g : Game) := g.topFrame.pendingResolvedEvent
@[inline] def currentStepEnv (g : Game) : Array (VarId × StepOutcome) := g.topFrame.stepEnv
@[inline] def extraTurnPlayers (g : Game) : Array PlayerId := g.extraTurns.map Prod.fst

end Game

namespace Status

/-- Apply one `CounterDelta` of `kind` directly to `s` (CR 122.1). -/
def applyCounterDelta (s : Status) (kind : CounterKind) (delta : CounterDelta) : Status :=
  match delta with
  | .put n =>
    { s with counters := s.counters.add kind n }
  | .removed n =>
    { s with counters := s.counters.sub kind n }

end Status

namespace GameObject

/-- Apply one `ObjectChange` in isolation (CR 109 / 607). -/
def applyChange (o : GameObject) (c : ObjectChange) : GameObject :=
  match c with
  | .abilityEffect v => { o with abilityEffect := v }
  | .linkedExile v => { o with linkedExile := v }
  | .pushLinkedExile id => { o with linkedExile := o.linkedExile.push id }
  | .returnToZone v => { o with returnToZone := v }
  | .leaveTriggerExile v => { o with leaveTriggerExile := v }
  | .pushLeaveTriggerExile id => { o with leaveTriggerExile := o.leaveTriggerExile.push id }
  | .linkedObjects v => { o with linkedObjects := v }
  | .pushLinkedObject id =>
    if o.linkedObjects.contains id then o
    else { o with linkedObjects := o.linkedObjects.push id }
  | .exiledBy v => { o with exiledBy := v }

end GameObject

namespace Player

/-- Apply one `PlayerChange` in isolation (CR 102 / 103). -/
def applyChange (pl : Player) (c : PlayerChange) : Player :=
  match c with
  | .mulligansTaken v => { pl with mulligansTaken := v }
  | .keptOpeningHand v => { pl with keptOpeningHand := v }
  | .sideboard v => { pl with sideboard := v }

end Player

namespace ProposedSpell

/-- Apply one `ProposalChange` in isolation (CR 601.2f–h). -/
def applyChange (p : ProposedSpell) (c : ProposalChange) : ProposedSpell :=
  match c with
  | .cost v => { p with cost := v }
  | .reduceCostBy mc => { p with cost := p.cost.reduceByCost mc }
  | .tapped v => { p with tapped := v }
  | .pushTapped id => { p with tapped := p.tapped.push id }
  | .needsSacrificeOther v => { p with needsSacrificeOther := v }
  | .needsDiscardCard v => { p with needsDiscardCard := v }
  | .chosenAltCast v => { p with chosenAltCast := v }
  | .morphAnnounced v => { p with morphAnnounced := v }
  | .impendingAnnounced v => { p with impendingAnnounced := v }
  | .kicked v => { p with kicked := v }
  | .kickerAnnounced v => { p with kickerAnnounced := v }
  | .timesKicked n => { p with timesKicked := n, kicked := n > 0 }
  | .timesSquad n => { p with timesSquad := n }
  | .squadAnnounced v => { p with squadAnnounced := v }
  | .timesReplicate n => { p with timesReplicate := n }
  | .replicateAnnounced v => { p with replicateAnnounced := v }
  | .giftTo v => { p with giftTo := v }
  | .giftAnnounced v => { p with giftAnnounced := v }
  | .teamworkPaid v => { p with teamworkPaid := v }
  | .teamworkAnnounced v => { p with teamworkAnnounced := v }
  | .teamworkCreatures v => { p with teamworkCreatures := v }
  | .teamworkNeed v => { p with teamworkNeed := v }
  | .additionalGeneric v => { p with additionalGeneric := v }
  | .needsBehold v => { p with needsBehold := v }
  | .payLife v => { p with payLife := v }
  | .alternativeCost v => { p with alternativeCost := v }
  | .origPerm v => { p with origPerm := v }
  | .loyaltyPaid v => { p with loyaltyPaid := v }
  | .choiceCostPaid v => { p with choiceCostPaid := v }

end ProposedSpell

namespace Game

/-- Update `p` in place if `p` is in `g.players`. -/
def modifyPlayer (g : Game) (p : PlayerId) (f : Player → Player) : Game :=
  if h : p.idx < g.players.size then
    let pl := g.players[p.idx]
    { g with players := g.players.set! p.idx (f pl) }
  else g

/-- Index of object `id` in `g.objects` in $O(1)$ via `g.stateIndex` (falling back
to a linear scan only if `g.objects` was replaced externally without updating `stateIndex`). -/
@[inline] def findObjectIdx? (g : Game) (id : ObjectId) : Option Nat :=
  let ix := g.stateIndex
  if ix.objCount == g.objects.size then
    match ix.findObjIdx? id with
    | some idx =>
      if h : idx < g.objects.size then
        if g.objects[idx].id == id then some idx
        else g.objects.findIdx? (·.id == id)
      else g.objects.findIdx? (·.id == id)
    | none => none
  else
    g.objects.findIdx? (·.id == id)

/-- Look up object `id` in $O(1)$ via `g.stateIndex`. -/
@[inline] def findObject? (g : Game) (id : ObjectId) : Option GameObject :=
  match g.findObjectIdx? id with
  | some idx => g.objects[idx]?
  | none => none

/-- Update the object at array slot `i` when its `id` and `zone` are unchanged ($O(1)$,
leaving `g.stateIndex` untouched). -/
@[inline] def setObjectAt (g : Game) (i : Nat) (o : GameObject) : Game :=
  { g with objects := g.objects.set! i o }

/-- Replace `g.objects` with `objs` and rebuild the object/zone portion of `g.stateIndex`. -/
def withObjects (g : Game) (objs : Array GameObject) : Game :=
  { g with
    objects := objs
    stateIndex := g.stateIndex.rebuildObjects objs }

/-- Insert `o` (or replace an existing object with the same `id`), keeping `g.stateIndex` synced. -/
def putObject (g : Game) (o : GameObject) : Game :=
  let g :=
    if g.stateIndex.objCount == g.objects.size then g
    else { g with stateIndex := g.stateIndex.rebuildObjects g.objects }
  match g.findObjectIdx? o.id with
  | some i =>
    let oldObj := g.objects[i]!
    { g with
      objects := g.objects.set! i o
      stateIndex := g.stateIndex.recordReplace oldObj o i }
  | none =>
    let idx := g.objects.size
    { g with
      objects := g.objects.push o
      stateIndex := g.stateIndex.recordInsert o idx }

/-- Remove object `id` from `g.objects` if present, preserving order and syncing `g.stateIndex`. -/
def removeObjectById (g : Game) (id : ObjectId) : Game :=
  let g :=
    if g.stateIndex.objCount == g.objects.size then g
    else { g with stateIndex := g.stateIndex.rebuildObjects g.objects }
  match g.findObjectIdx? id with
  | some k =>
    let oldObj := g.objects[k]!
    let objs' := g.objects.eraseIdx! k
    { g with
      objects := objs'
      stateIndex := g.stateIndex.recordRemove oldObj k objs' }
  | none => g

/-- Remove `oldId` (if present) and append `fresh` at the end of `g.objects` (matching
`(g.objects.filter (·.id != oldId)).push fresh` element-for-element while syncing `g.stateIndex`). -/
def replaceObjectMoved (g : Game) (oldId : ObjectId) (fresh : GameObject) : Game :=
  (g.removeObjectById oldId).putObject fresh

/-- Replace existing object `oldId` in place with `fresh`, syncing `g.stateIndex` in place
without scanning or copying `g.objects` (used for transient projections such as `afterSnap`). -/
def swapObjectById (g : Game) (oldId : ObjectId) (fresh : GameObject) : Game :=
  let g :=
    if g.stateIndex.objCount == g.objects.size then g
    else { g with stateIndex := g.stateIndex.rebuildObjects g.objects }
  match g.findObjectIdx? oldId with
  | some i =>
    let oldObj := g.objects[i]!
    { g with
      objects := g.objects.set! i fresh
      stateIndex := g.stateIndex.recordReplace oldObj fresh i }
  | none => g.putObject fresh

/-- Append `e` to `g.events` while keeping `g.stateIndex` effect-timestamp and
per-turn event caches synchronized in $O(1)$. -/
@[inline] def pushEvent (g : Game) (e : GameEvent) : Game :=
  let idx := g.events.size
  let evs := g.events.push e
  let ix :=
    if g.stateIndex.indexedEventsSize == idx then
      g.stateIndex.recordEvent e idx
    else
      g.stateIndex.rebuildEvents evs
  { g with events := evs, stateIndex := ix }

/-- Half-open `[lo, hi)` event-index slice covering all events on `targetTurn` in $O(1)$
when turns are monotonic, falling back to `(0, g.events.size)` otherwise. -/
@[inline] def turnEventRange (g : Game) (targetTurn : Nat) : Nat × Nat :=
  let ix := g.stateIndex
  if ix.indexedEventsSize == g.events.size && ix.turnsMonotonic then
    if h : targetTurn < ix.turnRanges.size then ix.turnRanges[targetTurn]
    else (0, 0)
  else
    (0, g.events.size)

/-- Objects currently in a non-player-owned zone (`battlefield`, `stack`, `exile`,
`command`, `ante`, `outside`), iterated via `g.stateIndex` instead of scanning all
`g.objects`. For `.battlefield`, includes phased-out permanents (callers check
`isOnBattlefield` or `!o.status.phasedOut`). -/
def zoneObjects (g : Game) (zk : ZoneKind) : Array GameObject :=
  let ix := g.stateIndex
  if ix.objCount == g.objects.size then
    let ids? : Option (Array ObjectId) :=
      match zk with
      | .battlefield => some ix.battlefieldIds
      | .stack => some ix.stackIds
      | .exile => some ix.exileIds
      | .command => some ix.commandIds
      | .ante => some ix.anteIds
      | .outside => some ix.outsideIds
      | _ => none
    match ids? with
    | some ids =>
      ids.filterMap fun id =>
        match g.findObject? id with
        | some o => if o.zone.kind == zk then some o else none
        | none => none
    | none =>
      g.objects.filter (·.zone.kind == zk)
  else
    g.objects.filter (·.zone.kind == zk)

/-- Non-control-dependent core of `durationActive` (CR 611.2). -/
private def durationActiveCore (g : Game) (d : EffectDuration) : Bool :=
  match d with
  | .whileSourceOnBattlefield src =>
    (g.findObject? src).any (·.isOnBattlefield)
  | .whileTapped src =>
    (g.findObject? src).any (fun o => o.isOnBattlefield && o.status.tapped)
  | .untilSourceLeaves src =>
    (g.findObject? src).any (fun o => o.zone == .battlefield)
  | .whileSourceHasCounter src k =>
    (g.findObject? src).any (fun o => o.isOnBattlefield && o.status.counterCount k > 0)
  | .whileInZone oid z =>
    (g.findObject? oid).any (fun o => o.zone == z)
  | _ => true

/-- Whether `d` is currently active in `g` (e.g. `.whileSourceOnBattlefield src`
requires `src` to be phased in on the battlefield per CR 611.2b / 702.26f,
whereas `.untilSourceLeaves src` stays active through phasing as long as `src`
has not left the battlefield per CR 611.2a / 702.26d). -/
def durationActive (g : Game) (d : EffectDuration) : Bool :=
  match d with
  | .whileControlledBy src ctrl =>
    match g.findObject? src with
    | none => false
    | some o =>
      if o.zone == .stack then
        o.controller == some ctrl
      else if !o.isOnBattlefield then false
      else
        let effCtrl := g.activeEffects.foldl (fun cur (_, eff) =>
          match eff with
          | .layered (.objects ids) (.control q) d' =>
            if ids.contains src && g.durationActiveCore d' then some q else cur
          | _ => cur) o.controller
        effCtrl == some ctrl
  | _ => g.durationActiveCore d

/-- Whether an active continuous effect has exactly the payload `eff` (CR 611.2b / 702.26f). -/
def hasActiveEffect (g : Game) (eff : ContinuousEffectSpec) : Bool :=
  g.activeEffects.any (fun (_, e) => e == eff && g.durationActive e.duration)

/-- Apply one `ContinuousEffectEvent` in isolation (CR 611). -/
def applyContinuousEffectEvent (g : Game) (e : ContinuousEffectEvent) : Game :=
  match e with
  | .created effectId spec =>
    { g with
      nextEffectId := max g.nextEffectId (effectId.raw + 1)
      activeEffects := g.activeEffects.push (effectId, spec) }
  | .expired effectId _ =>
    match g.activeEffects.findIdx? (·.1 == effectId) with
    | none => g
    | some idx =>
      { g with
        nextEffectId := max g.nextEffectId (effectId.raw + 1)
        activeEffects := g.activeEffects.eraseIdx! idx }

/-- All seats on `p`'s team in seat order, including `p` (CR 102.3 / 810.2 / 810.11). -/
def teamMembers (g : Game) (p : PlayerId) : Array PlayerId := Id.run do
  let n := g.players.size
  if p.idx ≥ n then return #[p]
  if !g.players.any (·.teammate.isSome) then return #[p]
  let linked (a b : PlayerId) : Bool :=
    a.idx < n && b.idx < n && a != b &&
      (g.players[a.idx]!.teammate == some b || g.players[b.idx]!.teammate == some a)
  let mut comp : Array PlayerId := #[p]
  let mut idx := 0
  while idx < comp.size do
    let u := comp[idx]!
    for pl in g.players do
      if !comp.contains pl.id && linked u pl.id then
        comp := comp.push pl.id
    idx := idx + 1
  return g.players.filterMap (fun pl => if comp.contains pl.id then some pl.id else none)

/-- True when `a` and `b` are distinct Two-Headed Giant teammates (CR 102.3 / 810.2 / 810.11). -/
def areTeammates (g : Game) (a b : PlayerId) : Bool :=
  if a == b || !g.players.any (·.teammate.isSome) then false
  else (g.teamMembers a).contains b

/-- Total poison counters shared by `p`'s team (CR 810.10 / 810.10a,d). -/
def teamPoison (g : Game) (p : PlayerId) : Nat :=
  (g.teamMembers p).foldl (fun acc q =>
    if h : q.idx < g.players.size then acc + g.players[q.idx].poison else acc) 0

/-- Apply one `PermanentEvent` in isolation (CR 110.5, 122, 701.3, 701.26). -/
def applyPermanentEvent (g : Game) (e : PermanentEvent) (evIdx? : Option Nat := none) : Game :=
  let findEventIdx? (object : EventObject) : Option Nat :=
    object.id.bind g.findObjectIdx?
  match e with
  | .tapped object _ =>
    match findEventIdx? object with
    | some i =>
      let o := g.objects[i]!
      let s := { o.status with tapped := true }
      g.setObjectAt i { o with status := s }
    | none => g
  | .untapped object =>
    match findEventIdx? object with
    | some i =>
      let o := g.objects[i]!
      let s := { o.status with tapped := false }
      g.setObjectAt i { o with status := s }
    | none => g
  | .phasedOut object indirectly =>
    match findEventIdx? object with
    | some i =>
      let o := g.objects[i]!
      let pw := if indirectly then o.attachedTo else none
      g.setObjectAt i { o with status := { o.status with phasedOut := true, phasedWith := pw } }
    | none => g
  | .phasedIn object _ =>
    match findEventIdx? object with
    | some i =>
      let o := g.objects[i]!
      g.setObjectAt i { o with status := { o.status with
          phasedOut := false
          phasedWith := none
          phasedOutController := none
          phasedOutEventIdx := none } }
    | none => g
  | .transformed object nowBackFace =>
    match findEventIdx? object with
    | some i =>
      let o := g.objects[i]!
      let printed :=
        if o.status.transformed != nowBackFace then
          match o.printed.otherFace with
          | some face =>
            let keepToken := o.printed.isToken
            { face with
              isToken := keepToken
              otherFace := some { o.printed with isToken := keepToken, otherFace := none } }
          | none => o.printed
        else o.printed
      g.setObjectAt i { o with printed, status := { o.status with transformed := nowBackFace } }
    | none => g
  | .turnedFaceUp object =>
    match findEventIdx? object with
    | some i =>
      let o := g.objects[i]!
      g.setObjectAt i { o with status := { o.status with faceDown := false, manifested := false } }
    | none => g
  | .turnedFaceDown object =>
    match findEventIdx? object with
    | some i =>
      let o := g.objects[i]!
      g.setObjectAt i { o with status := { o.status with faceDown := true } }
    | none => g
  | .counters (.player p) .poison (.removed n) _ =>
    if h : p.idx < g.players.size then
      let pl := g.players[p.idx]
      -- CR 810.10b: remove from `p` first, spilling any remainder across teammates.
      let takeSelf := Nat.min pl.poison n
      let players0 := g.players.set! p.idx (pl.setCounter .poison (pl.poison - takeSelf))
      let rem0 := n - takeSelf
      if rem0 == 0 then { g with players := players0 }
      else
        let (playersFinal, _) :=
          (g.teamMembers p).foldl (fun (pls, rem) q =>
            if rem == 0 || q == p then (pls, rem)
            else if hq : q.idx < pls.size then
              let mq := pls[q.idx]
              let takeMate := Nat.min mq.poison rem
              (pls.set! q.idx (mq.setCounter .poison (mq.poison - takeMate)), rem - takeMate)
            else (pls, rem)) (players0, rem0)
        { g with players := playersFinal }
    else g
  | .counters (.player p) kind delta _ =>
    if h : p.idx < g.players.size then
      let pl := g.players[p.idx]
      let cur := pl.counterCount kind
      let next :=
        match delta with
        | .put n => cur + n
        | .removed n => cur - n
      { g with players := g.players.set! p.idx (pl.setCounter kind next) }
    else g
  | .counters (.object object) kind delta _ =>
    match findEventIdx? object with
    | some i =>
      let o := g.objects[i]!
      let st' := o.status.applyCounterDelta kind delta
      let o' := { o with status := st' }
      let o'' :=
        match delta, evIdx? with
        | .put n, some idx =>
          if n > 0 then o'.setCounterEventIdx kind idx else o'
        | .removed _, _ =>
          if st'.counterCount kind == 0 then o'.eraseCounterEventIdx kind else o'
        | _, _ => o'
      g.setObjectAt i o''
    | none => g
  | .attached attachment host _ =>
    match findEventIdx? attachment with
    | some i =>
      let o := g.objects[i]!
      let ts := g.timestamp + 1
      { g.setObjectAt i { o with
          attachedTo := some host
          timestamp := ts
          attachedEventIdx := evIdx?.map (host, ·) } with
        timestamp := ts }
    | none => g
  | .unattached attachment _ =>
    match findEventIdx? attachment with
    | some i =>
      let o := g.objects[i]!
      g.setObjectAt i { o with attachedTo := none, attachedEventIdx := none }
    | none => g
  | .designation object d gained =>
    match findEventIdx? object with
    | some i =>
      let o := g.objects[i]!
      let (g, o') : Game × GameObject :=
        match d with
        | .ringBearer =>
          let clearAll (g : Game) : Game :=
            { g with players := g.players.map fun (pl : Player) =>
                if pl.ringBearerId == some o.id then { pl with ringBearerId := none } else pl }
          let g :=
            match object.controller.orElse (fun _ => o.controller) with
            | some c =>
              if gained then
                g.modifyPlayer c (fun pl => { pl with ringBearerId := some o.id })
              else clearAll g
            | none =>
              if gained then g else clearAll g
          (g, o)
        | .goaded byPlayer untilNextTurn =>
          let (goadedBy, goadedUntilNextTurnOf) :=
            if gained then
              let byNow :=
                if o.status.goadedBy.contains byPlayer then o.status.goadedBy
                else o.status.goadedBy.push byPlayer
              let untilNow :=
                if !untilNextTurn then
                  o.status.goadedUntilNextTurnOf.filter (· != byPlayer)
                else if !o.status.goadedBy.contains byPlayer ||
                    o.status.goadedUntilNextTurnOf.contains byPlayer then
                  if o.status.goadedUntilNextTurnOf.contains byPlayer then
                    o.status.goadedUntilNextTurnOf
                  else
                    o.status.goadedUntilNextTurnOf.push byPlayer
                else
                  o.status.goadedUntilNextTurnOf
              (byNow, untilNow)
            else
              let untilNow := o.status.goadedUntilNextTurnOf.filter (· != byPlayer)
              let byNow :=
                if !untilNextTurn || o.status.goadedUntilNextTurnOf.contains byPlayer then
                  o.status.goadedBy.filter (· != byPlayer)
                else
                  o.status.goadedBy
              (byNow, untilNow)
          (g, { o with status := { o.status with goadedBy, goadedUntilNextTurnOf } })
        | .prepared => (g, { o with status := { o.status with prepared := gained } })
        | .harnessed => (g, { o with status := { o.status with harnessed := gained } })
      g.setObjectAt i o'
    | none =>
      match d, gained, object.id with
      | .ringBearer, false, some oid =>
        { g with players := g.players.map fun (pl : Player) =>
            if pl.ringBearerId == some oid then { pl with ringBearerId := none } else pl }
      | _, _, _ => g
  | .exerted object actor =>
    match findEventIdx? object with
    | some i =>
      let o := g.objects[i]!
      let ex :=
        if o.status.exertedUntilNextUntapOf.contains actor then o.status.exertedUntilNextUntapOf
        else o.status.exertedUntilNextUntapOf.push actor
      g.setObjectAt i { o with status := { o.status with exertedUntilNextUntapOf := ex } }
    | none => g
  | .exertCleared object player =>
    match findEventIdx? object with
    | some i =>
      let o := g.objects[i]!
      let ex := o.status.exertedUntilNextUntapOf.filter (· != player)
      g.setObjectAt i { o with status := { o.status with exertedUntilNextUntapOf := ex } }
    | none => g

/-- Apply one `DamageEvent` in isolation (CR 120.3 / 120.4b). -/
def applyDamageEvent (g : Game) (e : DamageEvent) : Game :=
  match e with
  | .dealt _ | .prevented _ _ _ => g
  | .marked objectId amount =>
    match g.findObjectIdx? objectId with
    | some i =>
      let o := g.objects[i]!
      let s := { o.status with damage := o.status.damage + (amount : Int) }
      g.setObjectAt i { o with status := s }
    | none => g
  | .markedCleared objectIds =>
    objectIds.foldl (fun acc id =>
      match acc.findObjectIdx? id with
      | some i =>
        let o := acc.objects[i]!
        acc.setObjectAt i { o with status := { o.status with damage := 0 } }
      | none => acc) g

/-- Apply one `LifeEvent` in isolation (CR 119.2 / 119.3 / 810.9). -/
def applyLifeEvent (g : Game) (e : LifeEvent) : Game :=
  let locked (p : PlayerId) : Bool :=
    g.activeEffects.any fun (_, s) =>
      match s with
      | .playerRule q .lifeLocked d | .playerRule q .lifeCantChange d =>
        (q == p || g.areTeammates q p) && g.durationActive d
      | _ => false
  let setTeamLife (p : PlayerId) (newLife : Int) : Game :=
    let team := g.teamMembers p
    { g with
      players :=
        team.foldl (fun pls q =>
          if hq : q.idx < pls.size then
            pls.set! q.idx { pls[q.idx] with life := newLife }
          else pls) g.players }
  match e with
  | .gained p amount =>
    if h : p.idx < g.players.size then
      let pl := g.players[p.idx]
      if locked p then g
      else setTeamLife p (pl.life + (amount : Int))
    else g
  | .lost p amount _ _ =>
    if h : p.idx < g.players.size then
      let pl := g.players[p.idx]
      if locked p then g
      else setTeamLife p (pl.life - (amount : Int))
    else g

/-- Remove `id` from `zone`'s id list without recording an extra event. -/
def stripFromZoneList (g : Game) (id : ObjectId) (zone : Zone) : Game :=
  match zone with
  | .library p => g.modifyPlayer p (fun pl => { pl with library := pl.library.filter (· != id) })
  | .hand p => g.modifyPlayer p (fun pl => { pl with hand := pl.hand.filter (· != id) })
  | .graveyard p => g.modifyPlayer p (fun pl => { pl with graveyard := pl.graveyard.filter (· != id) })
  | .stack => { g with stack := g.stack.filter (·.objectId != id) }
  | .battlefield | .exile | .command | .ante | .outside _ => g

/-- Insert `id` into `dest`'s id list without recording an extra event. -/
def insertIntoZoneList (g : Game) (id : ObjectId) (dest : Zone)
    (libPos : Option LibraryPosition := none) : Game :=
  match dest with
  | .library p =>
    g.modifyPlayer p (fun pl =>
      let lib := pl.library.filter (· != id)
      let lib' :=
        match libPos with
        | some .bottom => #[id] ++ lib
        | some (.fromTop offset) =>
          let split := lib.size - Nat.min offset lib.size
          lib.extract 0 split ++ #[id] ++ lib.extract split lib.size
        | some .top | some .shuffledIn | none => lib.push id
      { pl with library := lib' })
  | .hand p =>
    g.modifyPlayer p (fun pl =>
      let h := pl.hand.filter (· != id)
      { pl with hand := h.push id })
  | .graveyard p =>
    g.modifyPlayer p (fun pl =>
      let gy := pl.graveyard.filter (· != id)
      { pl with graveyard := gy.push id })
  | .stack | .battlefield | .exile | .command | .ante | .outside _ => g

def adjustTokenCardDef (isTok : Bool) (p : CardDef) : CardDef :=
  if isTok && !p.isToken then
    { p with isToken := true, otherFace := p.otherFace.map ({ · with isToken := true }) }
  else p

/-- Apply one `ZoneEvent` in isolation (CR 400.6, 400.7, 111.10, 704.5d–e). -/
def applyZoneEvent (g : Game) (e : ZoneEvent) (evIdx? : Option Nat := none) : Game :=
  match e with
  | .moved before after fromZone toZone _ _ entersWith libPos =>
    let newId : ObjectId := after.id.getD ⟨g.nextObjectId⟩
    let ts : Nat := g.timestamp + 1
    let mergedCounters : CounterBag :=
      if after.counters == entersWith ||
          after.counters == (Status.withCounterBag {} entersWith).toCounterBag then
        after.counters
      else
        after.counters.merge entersWith
    let existing? : Option GameObject :=
      before.id.bind (fun bid => (g.findObject? bid).filter (·.zone == fromZone))
    let materialize (printed : CardDef) (existing? : Option GameObject) : GameObject :=
      let faceDown := (toZone == .battlefield || toZone == .stack || toZone == .exile) && after.faceDown
      let prepared :=
        toZone == .battlefield && !faceDown &&
          if after.copiable.isSome then after.prepared
          else after.prepared || printed.entersPrepared
      let sick :=
        if after.printed.isSome then after.summoningSick
        else true
      let baseStatus : Status :=
        if toZone == .battlefield then
          { faceDown := faceDown
            manifested := faceDown && after.manifested
            tapped := after.tapped
            summoningSick := sick
            attackingTarget := after.attackingTarget
            phasedOut := after.phasedOut
            chosenOdd := if !faceDown then after.chosenOdd else none
            chosenCreatureType := if !faceDown then after.chosenCreatureType else none
            chosenColor := if !faceDown then after.chosenColor else none
            chosenName := if !faceDown then after.chosenName else none
            chosenCardType := if !faceDown then after.chosenCardType else none
            chosenAnchor := if !faceDown then after.chosenAnchor else none
            chosenNumber := if !faceDown then after.chosenNumber else none
            prepared := prepared
            transformed := after.transformed }
        else if toZone == .stack || toZone == .exile then
          { faceDown := faceDown }
        else {}
      let status :=
        if mergedCounters.isEmpty then baseStatus
        else baseStatus.withCounterBag mergedCounters
      let chosenX : Option Nat :=
        if toZone == .stack then after.chosenX.orElse (fun _ => existing?.bind (·.chosenX))
        else none
      let attachedTo := if toZone == .battlefield then after.attachedTo else none
      { id := newId
        printed := printed
        owner := after.owner
        controller :=
          if toZone == .battlefield || toZone == .stack || after.printed.isSome then after.controller
          else none
        defaultController :=
          if toZone == .battlefield then
            after.defaultController.orElse (fun _ => after.controller)
          else none
        zone := toZone
        status := status
        timestamp := ts
        entryEventIdx := evIdx?
        attachedEventIdx :=
          if toZone == .battlefield then
            evIdx?.bind (fun idx => attachedTo.map (·, idx))
          else none
        counterEventIdx :=
          match evIdx? with
          | some idx => GameObject.initCounterEventIdx status.counters idx
          | none => #[]
        attachedTo := attachedTo
        adventurerCard := if toZone == .stack then after.adventurerCard else none
        chosenX := chosenX
        isCopy := after.isCopy
        isCommander := after.isCommander || before.isCommander || existing?.any (·.isCommander) }
    match existing? with
    | some existing =>
      let g := g.stripFromZoneList existing.id fromZone
      let leavingPlay :=
        (fromZone == .battlefield || fromZone == .stack) &&
          toZone != .battlefield && toZone != .stack
      let printed0 : CardDef :=
        match after.printed with
        | some p => p
        | none =>
          if leavingPlay && existing.status.transformed then
            match existing.printed.otherFace with
            | some front =>
              let keepToken := existing.printed.isToken
              { front with
                isToken := keepToken
                otherFace := some { existing.printed with isToken := keepToken, otherFace := none } }
            | none => existing.printed
          else if toZone == .battlefield && after.transformed && !existing.status.transformed then
            match existing.printed.otherFace with
            | some back =>
              let keepToken := existing.printed.isToken
              { back with
                isToken := keepToken
                otherFace := some { existing.printed with isToken := keepToken, otherFace := none } }
            | none => existing.printed
          else existing.printed
      let printed : CardDef := adjustTokenCardDef after.token printed0
      let fresh := materialize printed (some existing)
      let g := g.replaceObjectMoved existing.id fresh
      let g :=
        { g with
          nextObjectId := max g.nextObjectId (newId.raw + 1)
          timestamp := max g.timestamp ts }
      g.insertIntoZoneList newId toZone libPos
    | none =>
      if before.id != after.id || !after.name.isEmpty || !after.types.isEmpty then
        let g :=
          match before.id with
          | some bid => g.stripFromZoneList bid fromZone
          | none => g
        let printed0 :=
          match after.printed.orElse (fun _ => before.printed) with
          | some p => p
          | none =>
            if !after.name.isEmpty || !after.types.isEmpty then after.toCardDef
            else before.toCardDef
        let printed := adjustTokenCardDef after.token printed0
        let fresh := materialize printed none
        let g := g.putObject fresh
        let g :=
          { g with
            nextObjectId := max g.nextObjectId (newId.raw + 1)
            timestamp := max g.timestamp ts }
        g.insertIntoZoneList newId toZone libPos
      else g
  | .created object controller =>
    let newId : ObjectId := object.id.getD ⟨g.nextObjectId⟩
    let ts : Nat := g.timestamp + 1
    let printed := adjustTokenCardDef object.token object.toCardDef
    let baseStatus : Status :=
      if object.zone == Zone.battlefield then
        let faceDown := object.faceDown
        let prepared :=
          !faceDown &&
            if object.copiable.isSome then object.prepared
            else object.prepared || printed.entersPrepared
        { tapped := object.tapped
          summoningSick := true
          attackingTarget := object.attackingTarget
          phasedOut := object.phasedOut
          faceDown := faceDown
          chosenOdd := if !faceDown then object.chosenOdd else none
          chosenCreatureType := if !faceDown then object.chosenCreatureType else none
          chosenColor := if !faceDown then object.chosenColor else none
          chosenName := if !faceDown then object.chosenName else none
          chosenCardType := if !faceDown then object.chosenCardType else none
          chosenAnchor := if !faceDown then object.chosenAnchor else none
          chosenNumber := if !faceDown then object.chosenNumber else none
          prepared := prepared
          transformed := object.transformed }
      else if object.zone == Zone.stack || object.zone == Zone.exile then
        { faceDown := object.faceDown }
      else {}
    let status :=
      if object.counters.isEmpty then baseStatus
      else baseStatus.withCounterBag object.counters
    let ctrl :=
      if object.zone == Zone.battlefield || object.zone == Zone.stack then
        object.controller.orElse (fun _ => some controller)
      else object.controller
    let attachedTo := if object.zone == Zone.battlefield then object.attachedTo else none
    let fresh : GameObject :=
      { id := newId
        printed := printed
        owner := object.owner
        controller := ctrl
        defaultController :=
          if object.zone == Zone.battlefield then
            object.defaultController.orElse (fun _ => ctrl)
          else none
        zone := object.zone
        status := status
        timestamp := ts
        entryEventIdx := evIdx?
        attachedEventIdx :=
          if object.zone == Zone.battlefield then
            evIdx?.bind (fun idx => attachedTo.map (·, idx))
          else none
        counterEventIdx :=
          match evIdx? with
          | some idx => GameObject.initCounterEventIdx status.counters idx
          | none => #[]
        attachedTo := attachedTo
        adventurerCard := object.adventurerCard
        isCopy := object.isCopy
        isCommander := object.isCommander
        chosenX := if object.zone == Zone.stack then object.chosenX else none }
    let g := g.putObject fresh
    let g :=
      { g with
        nextObjectId := max g.nextObjectId (newId.raw + 1)
        timestamp := max g.timestamp ts }
    g.insertIntoZoneList newId fresh.zone
  | .ceasedToExist object =>
    match object.id with
    | none => g
    | some id =>
      let g :=
        match g.findObject? id with
        | some cur => g.stripFromZoneList id cur.zone
        | none => g
      let g := g.stripFromZoneList id object.zone
      g.removeObjectById id

/-- Apply a `PlayerEvent` to `g` (CR 104, 106.4, 500.5, 701.4, 701.20–25, 701.34, 701.54, 702.131, 726, 800.4a). -/
def applyPlayerEvent (g : Game) (e : PlayerEvent) : Game :=
  match e with
  | .manaAdded p units =>
    if h : p.idx < g.players.size then
      let pl := g.players[p.idx]
      { g with players := g.players.set! p.idx { pl with manaPool := pl.manaPool.addUnits units } }
    else g
  | .manaSpent p units _ =>
    if h : p.idx < g.players.size then
      let pl := g.players[p.idx]
      { g with players := g.players.set! p.idx { pl with manaPool := pl.manaPool.removeUnits units } }
    else g
  | .manaEmptied p _ keptColorless =>
    if h : p.idx < g.players.size then
      let pl := g.players[p.idx]
      let pool' : ManaPool :=
        if keptColorless then
          { units := pl.manaPool.units.map (fun u =>
              if u.keepUntilEndOfTurn && g.step != .cleanup then u
              else { u with mana := .colorless }) }
        else if g.step != .cleanup && pl.manaPool.units.any (·.keepUntilEndOfTurn) then
          { units := pl.manaPool.units.filter (·.keepUntilEndOfTurn) }
        else
          {}
      { g with players := g.players.set! p.idx { pl with manaPool := pool' } }
    else g
  | .scried p top bottom _ _ =>
    if h : p.idx < g.players.size then
      if top.isEmpty && bottom.isEmpty then g
      else
        let pl := g.players[p.idx]
        let lower := pl.library.filter (fun id => !top.contains id && !bottom.contains id)
        { g with players := g.players.set! p.idx { pl with library := bottom ++ lower ++ top } }
    else g
  | .surveilled p top graveyard _ _ =>
    if h : p.idx < g.players.size then
      if top.isEmpty && graveyard.isEmpty then g
      else
        let pl := g.players[p.idx]
        let lower := pl.library.filter (fun id => !top.contains id && !graveyard.contains id)
        let keptGy := graveyard.filter (fun id => pl.library.contains id)
        { g with players := g.players.set! p.idx { pl with library := keptGy ++ lower ++ top } }
    else g
  | .shuffled p newOrder =>
    if h : p.idx < g.players.size then
      let pl := g.players[p.idx]
      { g with players := g.players.set! p.idx { pl with library := newOrder } }
    else g
  | .ringTempted p bearer stage =>
    if h : p.idx < g.players.size then
      let pl := g.players[p.idx]
      let ringBearerId := bearer.orElse (fun _ => pl.ringBearerId)
      { g with players := g.players.set! p.idx { pl with theRingAbilities := stage, ringBearerId } }
    else g
  | .becameMonarch p _ =>
    { g with players := g.players.map (fun pl => { pl with isMonarch := pl.id == p }) }
  | .gainedDesignation p d =>
    if h : p.idx < g.players.size then
      let pl := g.players[p.idx]
      let pl' :=
        match d with
        | .citysBlessing => { pl with citysBlessing := true }
        | .enduringStory => { pl with enduringStory := true }
      { g with players := g.players.set! p.idx pl' }
    else g
  | .lost p _ =>
    if h : p.idx < g.players.size then
      let pl := g.players[p.idx]
      { g with players := g.players.set! p.idx { pl with lost := true } }
    else g
  | .leftGame p =>
    let g :=
      if h : p.idx < g.players.size then
        let pl := g.players[p.idx]
        { g with players := g.players.set! p.idx { pl with lost := true, leftTheGame := true, isMonarch := false } }
      else g
    { g with
      waitingTriggers := g.waitingTriggers.filter (·.controller != p)
      delayedTriggers := g.delayedTriggers.filter (·.controller != p) }
  | .gameEnded res =>
    { g with result := some res }
  | .proliferated .. | .sheHulkDealtDamage .. | .beheld ..
  | .optionalOnceActed .. | .drawFromEmptyAttempted .. | .facedDilemma ..
  | .lookedAt .. | .revealed .. | .searched .. => g

/-- Apply a `TriggerQueueEvent` to `g` (CR 603.2 / 603.3). -/
def applyTriggerQueueEvent (g : Game) (e : TriggerQueueEvent) (evIdx? : Option Nat := none) : Game :=
  match e with
  | .putOnStack stackObj source controller spec =>
    if (g.findObjectIdx? stackObj).isSome then g
    else
      let ts : Nat := g.timestamp + 1
      let abilityName := spec.abilityName.getD s!"{source.name}'s ability"
      let fresh : GameObject :=
        { id := stackObj
          printed := { name := abilityName, types := #[] }
          owner := source.owner
          controller := some controller
          zone := .stack
          timestamp := ts
          entryEventIdx := evIdx?
          abilityEffect := spec.abilityEffect
          triggeredAbility := spec.triggeredAbility
          isReflexive := spec.isReflexive
          sourceId := spec.sourceId.orElse (fun _ => source.id)
          triggerCauseId := spec.triggerCauseId
          triggerCauseIds := spec.triggerCauseIds
          triggerCauseController := spec.triggerCauseController
          triggerCausePower := spec.triggerCausePower
          triggerCauseStatus := spec.triggerCauseStatus }
      let se : StackEntry :=
        { objectId := stackObj
          controller := controller
          targets := #[]
          delayedTrigger := spec.delayedTrigger
          delayedStepEnv := spec.delayedStepEnv
          lastKnownPower := spec.lastKnownPower
          lastKnownToughness := spec.lastKnownToughness }
      let g := g.putObject fresh
      { g with
        stack := g.stack.push se
        nextObjectId := max g.nextObjectId (stackObj.raw + 1)
        timestamp := max g.timestamp ts
        consecutivePasses := 0 }
  | .triggered .. | .modeChosen .. => g

/-- The object a moved object became, following `ZoneEvent.moved` records in
`g.events` (CR 400.7). -/
partial def followMoved (g : Game) (id : ObjectId) : ObjectId :=
  let next? := g.events.reverse.findSome? (fun e =>
    match e.change with
    | .rules (.zone (.moved before after _ _ _ _ _ _)) =>
      if before.id == some id then
        match after.id with
        | some next => if next != id then some next else none
        | none => none
      else none
    | _ => none)
  match next? with
  | some next => g.followMoved next
  | none => id

/-- Single-hop CR 400.7e new-object lookup into `expectedZone`: returns `o` if
`id` itself is live in `expectedZone`, or if `id`'s immediate `ZoneEvent.moved`
placed it into `toZone` (`expectedZone toZone`) as `afterId` and `afterId` is
still live in `toZone` (has not flickered or moved again). -/
def followMovedToZone? (g : Game) (id : ObjectId) (expectedZone : Zone → Bool) :
    Option GameObject :=
  match g.findObject? id with
  | some o => if expectedZone o.zone then some o else none
  | none =>
    match g.events.reverse.findSome? (fun e =>
      match e.change with
      | .rules (.zone (.moved before after _ toZone _ _ _ _)) =>
        if before.id == some id then
          after.id.filter (· != id) |>.map (·, toZone)
        else none
      | _ => none) with
    | some (afterId, toZone) =>
      if !expectedZone toZone then none
      else (g.findObject? afterId).filter (·.zone == toZone)
    | none => none

/-- Like `followMovedToZone?`, also returning the `fromZone` recorded on `id`'s
immediate `ZoneEvent.moved` (or `o.zone` when `id` itself is in `expectedZone`). -/
def followMovedWithOrigin? (g : Game) (id : ObjectId) (expectedZone : Zone → Bool) :
    Option (GameObject × Zone) :=
  match g.findObject? id with
  | some o => if expectedZone o.zone then some (o, o.zone) else none
  | none =>
    match g.events.reverse.findSome? (fun e =>
      match e.change with
      | .rules (.zone (.moved before after fromZone toZone _ _ _ _)) =>
        if before.id == some id then
          after.id.filter (· != id) |>.map (·, fromZone, toZone)
        else none
      | _ => none) with
    | some (afterId, fromZone, toZone) =>
      if !expectedZone toZone then none
      else ((g.findObject? afterId).filter (·.zone == toZone)).map (·, fromZone)
    | none => none

/-- Whether `z` is a public zone (CR 400.2). -/
@[inline] def isPublicZone (z : Zone) : Bool :=
  z.isPublic

/-- CR 701.17c: find the object resulting from milling `preId` (`ZoneVerb.mill`)
if it moved from a library into a public zone and is still live in that zone. -/
def followMilledPublic? (g : Game) (preId : ObjectId) : Option GameObject :=
  match g.events.reverse.findSome? (fun e =>
    match e.change with
    | .rules (.zone (.moved before after (.library _) toZone .mill _ _ _)) =>
      if before.id == some preId && isPublicZone toZone then
        after.id.map (·, toZone)
      else none
    | _ => none) with
  | some (afterId, toZone) =>
    (g.findObject? afterId).filter (·.zone == toZone)
  | none => none

/-- Apply a `StackObjectEvent` to `g` (CR 608 / 707.10). -/
def applyStackObjectEvent (g : Game) (e : StackObjectEvent) (evIdx? : Option Nat := none) : Game :=
  match e with
  | .copied original copy controller =>
    let newId : ObjectId := copy.id.getD ⟨g.nextObjectId⟩
    let ts : Nat := g.timestamp + 1
    let origObj? := (g.findObject? original).filter (·.zone == .stack)
    let origEntry? := g.stack.find? (·.objectId == original)
    let isFaceDown := copy.faceDown || origObj?.any (·.status.faceDown)
    let faceDownCard : CardDef :=
      { name := "", types := #[.creature], power := some (.fixed 2), toughness := some (.fixed 2) }
    let printed :=
      if isFaceDown then
        copy.copiable.getD faceDownCard
      else
        match copy.copiable.orElse (fun _ => copy.printed) with
        | some p => p
        | none =>
          match origObj? with
          | some o => o.printed
          | none => copy.toCardDef
    let timeCounters :=
      let c := copy.counters.count .time
      if c > 0 then c else origObj?.map (·.status.time) |>.getD 0
    let baseStatus : Status := { faceDown := isFaceDown }
    let copyStatus : Status :=
      if timeCounters > 0 then { baseStatus with counters := baseStatus.counters.set .time timeCounters }
      else baseStatus
    let counterEvIdx :=
      match evIdx? with
      | some idx => GameObject.initCounterEventIdx copy.counters idx
      | none => #[]
    let fresh : GameObject :=
      match origObj? with
      | some orig =>
        -- CR 707.10: A copy of a spell or ability on the stack is not cast and
        -- only copies choices made for it (modes, targets, X, whether it was
        -- kicked/gifted/etc.), not cast-origin flags or linked cards.
        { id := newId
          printed := printed
          owner := controller
          controller := some controller
          zone := .stack
          status := copyStatus
          timestamp := ts
          entryEventIdx := evIdx?
          counterEventIdx := counterEvIdx
          isCopy := true
          chosenX := copy.chosenX.orElse (fun _ => orig.chosenX)
          adventurerCard := if isFaceDown then none else orig.adventurerCard
          abilityEffect := orig.abilityEffect
          triggeredAbility := orig.triggeredAbility
          isReflexive := orig.isReflexive
          sourceId := orig.sourceId
          triggerCauseId := orig.triggerCauseId
          triggerCauseIds := orig.triggerCauseIds
          triggerCauseController := orig.triggerCauseController
          triggerCausePower := orig.triggerCausePower
          triggerCauseStatus := orig.triggerCauseStatus }
      | none =>
        { id := newId
          printed := printed
          owner := controller
          controller := some controller
          zone := .stack
          status := copyStatus
          timestamp := ts
          entryEventIdx := evIdx?
          counterEventIdx := counterEvIdx
          isCopy := true
          chosenX := copy.chosenX
          adventurerCard := if isFaceDown then none else copy.adventurerCard }
    let entry : StackEntry :=
      match origEntry? with
      | some origE =>
        { origE with
          objectId := newId
          controller := controller }
      | none =>
        let modes :=
          g.events.foldl (fun acc ev =>
            match ev.change with
            | .rules (.cast (.announced oid ms _ _)) =>
              if oid == original && !ms.isEmpty then ms else acc
            | _ => acc) #[]
        let (tgts, div, skipped) :=
          g.events.foldl (fun acc ev =>
            match ev.change with
            | .rules (.cast (.targeted oid ts dv sk)) =>
              if oid == original then
                let ( _, prevDiv, prevSk ) := acc
                (ts, if dv.isEmpty then prevDiv else dv, if sk.isEmpty then prevSk else sk)
              else acc
            | _ => acc) (#[], #[], #[])
        { objectId := newId
          controller := controller
          targets := tgts
          dividedDamage := div
          skippedOptionalSlots := skipped
          chosenMode := modes[0]?
          extraModes := if modes.size > 1 then modes.extract 1 modes.size else #[]
          targetsAnnounced := true }
    let g := g.putObject fresh
    let stk :=
      match g.stack.findIdx? (·.objectId == newId) with
      | some i => g.stack.set! i entry
      | none => g.stack.push entry
    { g with
      stack := stk
      nextObjectId := max g.nextObjectId (newId.raw + 1)
      timestamp := max g.timestamp ts }
  | .resolved .. | .removedOnResolution .. => g

/-- Apply a `CombatEvent` to `g` (CR 506–511). -/
def applyCombatEvent (g : Game) (e : CombatEvent) : Game :=
  match e with
  | .attackersDeclared _ decls =>
    decls.foldl (fun acc (attacker, target) =>
      match attacker.id.bind acc.findObjectIdx? with
      | some i =>
        let o := acc.objects[i]!
        acc.setObjectAt i { o with status :=
          { o.status with attackingTarget := some target } }
      | none => acc) g
  | .becameAttacking creature target =>
    match creature.id.bind g.findObjectIdx? with
    | some i =>
      let o := g.objects[i]!
      g.setObjectAt i { o with status :=
        { o.status with attackingTarget := some target } }
    | none => g
  | .blockersDeclared _ decls =>
    decls.foldl (fun acc (blocker, attackerId) =>
      match blocker.id.bind acc.findObjectIdx? with
      | some i =>
        let o := acc.objects[i]!
        let st :=
          { o.status with
            blocking :=
              if o.status.blocking.contains attackerId then o.status.blocking
              else o.status.blocking.push attackerId }
        acc.setObjectAt i { o with status := st }
      | none => acc) g
  | .becameBlocked attacker _ =>
    match attacker.id.bind g.findObjectIdx? with
    | some i =>
      let o := g.objects[i]!
      g.setObjectAt i { o with status :=
        { o.status with blocked := true } }
    | none => g
  | .remainedUnblocked _ => g
  | .damageAssigned _ forAttackers batch =>
    if forAttackers then
      { g with assignedCombatDamage := batch }
    else
      { g with assignedCombatDamage := g.assignedCombatDamage ++ batch }
  | .removedFromCombat object =>
    match object.id.bind g.findObjectIdx? with
    | some i =>
      let o := g.objects[i]!
      let st0 :=
        { o.status with
          attackingTarget := none
          blocking := #[]
          blocked := false }
      g.setObjectAt i { o with status := st0 }
    | none => g

/-- Active resolving source object id and controller, if a spell or ability is
currently resolving (CR 608 / 610.1 / 113.8). -/
def currentResolvingContext? (g : Game) : Option (Option ObjectId × Option PlayerId) :=
  match g.resolvingSpell with
  | some sid =>
    match g.findObject? sid with
    | some o => some (o.sourceId.orElse (fun _ => some o.id), o.controller)
    | none => some (some sid, g.resolvingContext.map Prod.snd)
  | none =>
    match g.resolvingAbility.bind g.findObject? with
    | some o => some (o.sourceId, o.controller)
    | none =>
      match g.resolvingContext with
      | some (src, ctrl) => some (src, some ctrl)
      | none =>
        g.topInterp?.bind fun st =>
          if st.ctx.oneShotEffectId.raw != 0 then some (st.ctx.sourceId, some st.ctx.controller)
          else none

/-- Populate a fresh `EffectId` (and fallback `source` / `controller` from the
current resolving context) on `.oneShotEffect` inside `cause` (CR 610). -/
def resolveOneShotCause (g : Game) : EventCause → EventCause × Option EffectId
  | .oneShotEffect (some actualId) src ctrl =>
    (.oneShotEffect (some actualId) src ctrl, some actualId)
  | .oneShotEffect none src ctrl =>
    let actualId : EffectId := ⟨g.nextEffectId⟩
    let (defSrc, defCtrl) :=
      match g.currentResolvingContext? with
      | some (s, c) => (s, c)
      | none => (none, none)
    let src' := src.orElse (fun _ => defSrc)
    let ctrl' := ctrl.orElse (fun _ => defCtrl)
    (.oneShotEffect (some actualId) src' ctrl', some actualId)
  | .replaced rep orig =>
    let (orig', bumpId?) := g.resolveOneShotCause orig
    (.replaced rep orig', bumpId?)
  | c => (c, none)

/-- Resolve an optional `EventCause` for a `Game` action helper:
1. An explicit `some c` wins.
2. Otherwise an active batch's cause (`g.currentBatch`) is reused so every
   sub-event in the batch shares one cause / `EffectId` (CR 608.2c / 610).
3. Otherwise if a spell or ability is actively resolving (`g.currentResolvingContext?`),
   return `.oneShotEffect none ...` (whose `EffectId` is minted when recorded).
4. Otherwise fall back to `defaultCause` without allocating an `EffectId`. -/
def resolveOptionalCause (g : Game) (cause : Option EventCause := none)
    (fallbackSrc : Option ObjectId := none)
    (fallbackCtrl : Option PlayerId := none)
    (defaultCause : EventCause := .gameRule .spellCast) : EventCause :=
  match cause with
  | some c => c
  | none =>
    match g.currentBatch with
    | some (_, some bc) => bc
    | _ =>
      match g.currentResolvingContext? with
      | some (s, c) =>
        .oneShotEffect none (fallbackSrc.orElse (fun _ => s)) (c.orElse (fun _ => fallbackCtrl))
      | none =>
        defaultCause

def object! (g : Game) (id : ObjectId) : GameObject :=
  match g.findObject? id with
  | some o => o
  | none => panic! s!"missing object {id}"

def over (g : Game) : Bool := g.result.isSome

def player (g : Game) (p : PlayerId) : Player :=
  g.players[p.idx]!

def livingPlayers (g : Game) : Array Player :=
  g.players.filter (fun pl => !pl.lost && !pl.leftTheGame)

/-- True while `p` has neither lost nor left the game (CR 104 / 800.4). -/
def stillInGame (g : Game) (p : PlayerId) : Bool :=
  !(g.player p).lost && !(g.player p).leftTheGame

/-- True when living player `p` is the active player or a teammate of the active
player, i.e., it is `p`'s team's turn (CR 805.4a / 810.2). -/
def isOnActiveTeam (g : Game) (p : PlayerId) : Bool :=
  p.idx < g.players.size && g.stillInGame p &&
    (g.activePlayer == p || g.areTeammates g.activePlayer p)

/-- Legal only during the declare blockers step of the caster's (or shared team's) turn (CR 805.4a / 810.2). -/
def canCastForSneak (g : Game) (p : PlayerId) : Bool :=
  g.isOnActiveTeam p && g.step == .declareBlockers

/-- Format a list of player seats' names with English conjunctions
(`"A"`, `"A and B"`, `"A, B, and C"`). -/
def formatPlayerNames (g : Game) (pids : Array PlayerId) : String :=
  let names := pids.map (fun p => (g.player p).name)
  match names.size with
  | 0 => ""
  | 1 => names[0]!
  | 2 => s!"{names[0]!} and {names[1]!}"
  | n =>
    let prefixNames := (names.extract 0 (n - 1)).toList
    s!"{String.intercalate ", " prefixNames}, and {names[n - 1]!}"

/-- Format the win-the-game log message for one or more winning teammates
(CR 104.1 / 810.8a / 810.11). -/
def formatWinMessage (g : Game) (winners : Array PlayerId) : String :=
  if winners.size ≤ 1 then
    s!"{g.formatPlayerNames winners} wins the game"
  else
    s!"{g.formatPlayerNames winners} win the game"

/-- Living opponents of `p` (CR 102.2 / 810). -/
def livingOpponents (g : Game) (p : PlayerId) : Array Player :=
  g.livingPlayers.filter (fun pl => pl.id != p && !g.areTeammates p pl.id)

def battlefield (g : Game) : Array GameObject :=
  (g.zoneObjects .battlefield).filter (!·.status.phasedOut)

/-- True when a `.gameRule .powerUpsForbidden _` continuous effect was already
active at index `0` before `g.events` (created solely on extra turns, CR 500.7). -/
def hasPreLogPowerUpsForbidden (g : Game) : Bool :=
  let isPowerUpsForbidden (s : ContinuousEffectSpec) : Bool :=
    match s with
    | .gameRule .powerUpsForbidden _ => true
    | _ => false
  let createdEids : Array EffectId :=
    g.events.foldl (fun acc ev =>
      match ev.change with
      | .rules (.continuousEffect (.created eid _)) => acc.push eid
      | _ => acc) #[]
  g.activeEffects.any (fun (eid, s) =>
    isPowerUpsForbidden s && !createdEids.contains eid) ||
    g.events.any (fun ev =>
      match ev.change with
      | .rules (.continuousEffect (.expired eid (some s))) =>
        isPowerUpsForbidden s && !createdEids.contains eid
      | _ => false)

/-- Infer whether a pre-`turnBegan` slice on turn `t0` with active player `ap`
began inside an extra turn (CR 500.7 / 805.8). -/
def inferPreLogTurnIsExtra (g : Game) (ap : PlayerId) (t0 : Nat) : Bool :=
  let sameTeam (a b : PlayerId) : Bool := a == b || g.areTeammates a b
  match g.events.findSome? (fun ev =>
    match ev.change with
    | .rules (.turn (.turnBegan p extra)) =>
      if ev.turn == t0 && sameTeam ap p then some extra else none
    | _ => none) with
  | some extra => extra
  | none =>
    if g.hasPreLogPowerUpsForbidden then true
    else Id.run do
      let n := g.players.size
      if n == 0 then return false
      let hasStartingPlayer :=
        g.events.any fun ev =>
          match ev.change with
          | .engine (.startingPlayer _) => true
          | _ => false
      let addedMidLog (p : PlayerId) : Bool :=
        g.events.any fun ev =>
          match ev.change with
          | .engine (.addPlayer pl) => pl.id == p
          | _ => false
      let hasLeaveEvent (p : PlayerId) : Bool :=
        g.events.any fun ev =>
          match ev.change with
          | .rules (.player (.lost q ..))
          | .rules (.player (.leftGame q)) => q == p
          | _ => false
      let alive0 : Array Bool := Array.ofFn (n := n) fun ⟨k, _⟩ =>
        let pk : PlayerId := ⟨k⟩
        !addedMidLog pk && (g.stillInGame pk || hasLeaveEvent pk)
      let isAliveAt (al : Array Bool) (q : PlayerId) : Bool :=
        q.idx < n && al[q.idx]!
      if !hasStartingPlayer && t0 >= 2 && g.startingPlayer.idx < n then
        let startSeat := g.startingPlayer
        let startEnd := (g.teamMembers startSeat).back? |>.getD startSeat
        if sameTeam ap startSeat then
          let mut otherTeams : Array PlayerId := #[]
          for k in [1 : n + 1] do
            let s : PlayerId := ⟨(startEnd.idx + k) % n⟩
            if !sameTeam s startSeat &&
                (g.teamMembers s).any (isAliveAt alive0) &&
                !otherTeams.any (sameTeam · s) then
              otherTeams := otherTeams.push s
          if !otherTeams.isEmpty && t0 <= otherTeams.size + 1 then
            return true
        else
          let mut betweenTeams : Array PlayerId := #[]
          for k in [1 : n + 1] do
            let s : PlayerId := ⟨(startEnd.idx + k) % n⟩
            if sameTeam s ap then
              break
            if !sameTeam s startSeat &&
                (g.teamMembers s).any (isAliveAt alive0) &&
                !betweenTeams.any (sameTeam · s) then
              betweenTeams := betweenTeams.push s
          if t0 <= betweenTeams.size + 1 then
            return true
      let team := g.teamMembers ap
      let apTeamEnd := team.back? |>.getD ap
      let mut scanAlive := alive0
      for ev in g.events do
        match ev.change with
        | .engine (.startingPlayer _) => break
        | .engine (.addPlayer pl) =>
          if pl.id.idx < n then
            scanAlive := scanAlive.set! pl.id.idx (!pl.lost && !pl.leftTheGame)
        | .rules (.player (.lost q ..))
        | .rules (.player (.leftGame q)) =>
          if q.idx < n then
            scanAlive := scanAlive.set! q.idx false
        | .rules (.turn (.turnBegan q false)) =>
          let mut exp? : Option PlayerId := none
          for k in [1 : n + 1] do
            if exp?.isNone then
              let cand : PlayerId := ⟨(apTeamEnd.idx + k) % n⟩
              if isAliveAt scanAlive cand then
                exp? := some cand
          if let some exp := exp? then
            if !sameTeam exp ap && q != exp then
              return true
          break
        | _ => pure ()
      let apIdx := (team.findIdx? (· == ap)).getD 0
      let remTeammates := team.extract (apIdx + 1) team.size
      if remTeammates.isEmpty then return false
      let countInProg (stSeats : Array PlayerId) (stExtra : Bool)
          (q : Array PlayerId) : Nat :=
        if !stExtra || stSeats.isEmpty then 0
        else Id.run do
          let curTeam := g.teamMembers stSeats[0]!
          let lastSeat := stSeats.back!
          let mut remIdx : Nat :=
            match curTeam.findIdx? (· == lastSeat) with
            | some k => k + 1
            | none => curTeam.size
          let mut cnt : Nat := 0
          for x in q do
            match (curTeam.extract remIdx curTeam.size).findIdx? (· == x) with
            | some rel =>
              remIdx := remIdx + rel + 1
              cnt := cnt + 1
            | none =>
              return cnt
          return cnt
      let seats0 := team.extract 0 (apIdx + 1)
      let mut simSeats := if seats0.isEmpty then #[ap] else seats0
      let mut simExtra := false
      let mut simAlive := alive0
      let mut simQ : Array PlayerId := #[]
      for ev in g.events do
        match ev.change with
        | .engine (.startingPlayer _) => return false
        | .engine (.addPlayer pl) =>
          if pl.id.idx < n then
            simAlive := simAlive.set! pl.id.idx (!pl.lost && !pl.leftTheGame)
        | .rules (.player (.lost q ..))
        | .rules (.player (.leftGame q)) =>
          if q.idx < n then
            simAlive := simAlive.set! q.idx false
        | .rules (.turn (.extraTurnAdded player _)) =>
          let inProg := countInProg simSeats simExtra simQ
          let pTeam := g.teamMembers player
          simQ := simQ.extract 0 inProg ++ pTeam ++ simQ.extract inProg simQ.size
        | .rules (.turn (.turnBegan p extra)) =>
          let sameShared :=
            extra == simExtra && !simSeats.isEmpty &&
              g.areTeammates simSeats[0]! p && !simSeats.contains p
          let trimmed := (simQ.toList.dropWhile (fun q => !isAliveAt simAlive q)).toArray
          if extra then
            if trimmed[0]? == some p then
              simQ := trimmed.extract 1 trimmed.size
            else
              if remTeammates.contains p && isAliveAt simAlive ap then
                return true
              let pTeam := g.teamMembers p
              let pPos := (pTeam.findIdx? (· == p)).getD 0
              simQ := pTeam.extract (pPos + 1) pTeam.size
          else if !sameShared then
            simQ := trimmed
          if sameShared then
            simSeats := simSeats.push p
          else
            simSeats := #[p]
            simExtra := extra
        | _ => pure ()
      let extraPlayers := g.extraTurnPlayers
      let survivingPre :=
        if simQ.size < extraPlayers.size then
          extraPlayers.extract simQ.size extraPlayers.size
        else #[]
      let survCount (q : PlayerId) : Nat := (survivingPre.filter (· == q)).size
      let apSurv := survCount ap
      return remTeammates.any (fun tm => survCount tm > apSurv)

/-- `(seats, isExtra)` for the current shared turn in `g.events` (up to `limit?`,
defaulting to all of `g.events`), tracking whether the shared turn is an extra
turn (CR 805.4 / 805.8 / 810.2). -/
def currentSharedTurnState (g : Game) (limit? : Option Nat := none) :
    Array PlayerId × Bool :=
  let endIdx := min (limit?.getD g.events.size) g.events.size
  Id.run do
    let mut seats : Array PlayerId := #[⟨0⟩]
    let mut seatsExtra : Bool := false
    let mut seenStartOrTurnBegan : Bool := false
    let mut seenPreLogStep : Bool := false
    for i in [0:endIdx] do
      let ev := g.events[i]!
      match ev.change with
      | .engine (.startingPlayer v) =>
        seats := #[v]
        seatsExtra := false
        seenStartOrTurnBegan := true
      | .rules (.turn (.turnBegan q extra)) =>
        seenStartOrTurnBegan := true
        if extra == seatsExtra && !seats.isEmpty &&
            g.areTeammates seats[0]! q && !seats.contains q then
          seats := seats.push q
        else
          seats := #[q]
          seatsExtra := extra
      | .rules (.turn (.stepBegan _ ap))
      | .rules (.turn (.turnEnded ap)) =>
        if !seenStartOrTurnBegan then
          if !seenPreLogStep then
            seenPreLogStep := true
            let team := g.teamMembers ap
            let apPos := (team.findIdx? (· == ap)).getD 0
            let s0 := team.extract 0 (apPos + 1)
            seats := if s0.isEmpty then #[ap] else s0
            seatsExtra := g.inferPreLogTurnIsExtra ap ev.turn
          else if !seats.isEmpty && g.areTeammates seats[0]! ap && !seats.contains ap then
            seats := seats.push ap
      | _ => pure ()
    if !seenStartOrTurnBegan && !seenPreLogStep then
      let ap := g.activePlayer
      let team := g.teamMembers ap
      let apPos := (team.findIdx? (· == ap)).getD 0
      let s0 := team.extract 0 (apPos + 1)
      seats := if s0.isEmpty then #[ap] else s0
      seatsExtra := g.inferPreLogTurnIsExtra ap g.turnNumber
    return (seats, seatsExtra)

/-- Seats that have begun as part of the current shared turn in `g.events`
(CR 805.4 / 805.8 / 810.2). In non-team games this has size 1 (`#[g.activePlayer]`). -/
def currentSharedTurnSeats (g : Game) : Array PlayerId :=
  (g.currentSharedTurnState).1

/-- True when the current shared turn is an extra turn (CR 500.7 / 805.8). -/
def currentSharedTurnIsExtra (g : Game) : Bool :=
  (g.currentSharedTurnState).2

/-- Seat of the most recent regular (non-extra) turn in `g.events`, defaulting
to `g.startingPlayer` before any turn events (CR 500.7 / 805.4 / 805.8). -/
def lastRegularTurnSeat (g : Game) : PlayerId := Id.run do
  let mut seat : PlayerId := g.startingPlayer
  let mut seenStart : Bool := false
  let mut seenTurnBegan : Bool := false
  let mut seenPreLogStep : Bool := false
  for ev in g.events do
    match ev.change with
    | .engine (.startingPlayer v) =>
      seat := v
      seenStart := true
      seenTurnBegan := false
    | .rules (.turn (.turnBegan q extra)) =>
      seenTurnBegan := true
      if !extra then
        seat := q
    | .rules (.turn (.stepBegan _ ap))
    | .rules (.turn (.turnEnded ap)) =>
      if !seenTurnBegan then
        seenPreLogStep := true
        if !g.inferPreLogTurnIsExtra ap ev.turn then
          seat := ap
    | _ => pure ()
  if !seenStart && !seenTurnBegan && !seenPreLogStep &&
      !g.inferPreLogTurnIsExtra g.activePlayer g.turnNumber then
    seat := g.activePlayer
  return seat

/-- True when `g.activePlayer` is the first living seat of the current shared turn
(CR 805.4 / 810.2). Always true in non-team games. -/
def isSharedTurnFirstSeat (g : Game) : Bool :=
  g.currentSharedTurnSeats.size ≤ 1

/-- True when no further living teammate seat remains in the current shared turn
(CR 805.4 / 805.8 / 810.2). Always true in non-team games. -/
def isSharedTurnFinalSeat (g : Game) : Bool :=
  let n := g.players.size
  if n == 0 then true
  else
    let seats := g.currentSharedTurnSeats
    Id.run do
      for k in [1:n+1] do
        let q : PlayerId := ⟨(g.activePlayer.idx + k) % n⟩
        if g.stillInGame q then
          return !(g.areTeammates g.activePlayer q && !seats.contains q)
      return true

/-- Whether a new shared turn of `p` (or `p`'s Two-Headed Giant teammate, CR 805.4 /
805.8 / 810.2) has begun (`TurnEvent.turnBegan`) in `g.events` after the creation of
continuous effect `eid` (CR 611.2a). -/
def hasTurnBegunSince (g : Game) (eid : EffectId) (p : PlayerId) : Bool :=
  g.events.foldl (fun (seats, seatsExtra, seenCreate, seenTurn) ev =>
    match ev.change with
    | .engine (.startingPlayer v) => (#[v], false, seenCreate, seenTurn)
    | .rules (.continuousEffect (.created id _)) =>
      if id == eid then (seats, seatsExtra, true, false)
      else (seats, seatsExtra, seenCreate, seenTurn)
    | .rules (.turn (.turnBegan q extra)) =>
      let sameSharedTurn :=
        extra == seatsExtra && !seats.isEmpty &&
          g.areTeammates seats[0]! q && !seats.contains q
      let seats' := if sameSharedTurn then seats.push q else #[q]
      if !sameSharedTurn && seenCreate && (q == p || g.areTeammates q p) then
        (seats', extra, seenCreate, true)
      else
        (seats', extra, seenCreate, seenTurn)
    | _ => (seats, seatsExtra, seenCreate, seenTurn)) (#[⟨0⟩], false, false, false) |>.2.2.2

/-- Whether another shared turn has begun (`TurnEvent.turnBegan _ _`) in `g.events`
after the first new shared turn of `p` (and `p`'s Two-Headed Giant teammate, CR 805.4 /
805.8 / 810.2) that began since continuous effect `eid` was created (CR 724.1: "during
their next turn" lasts until the beginning of the next turn). -/
def hasTurnAfterBegunSince (g : Game) (eid : EffectId) (p : PlayerId) : Bool :=
  g.events.foldl (fun (seats, seatsExtra, seenCreate, seenTeamTurn, seenAfter) ev =>
    match ev.change with
    | .engine (.startingPlayer v) => (#[v], false, seenCreate, seenTeamTurn, seenAfter)
    | .rules (.continuousEffect (.created id _)) =>
      if id == eid then (seats, seatsExtra, true, false, false)
      else (seats, seatsExtra, seenCreate, seenTeamTurn, seenAfter)
    | .rules (.turn (.turnBegan q extra)) =>
      let sameSharedTurn :=
        extra == seatsExtra && !seats.isEmpty &&
          g.areTeammates seats[0]! q && !seats.contains q
      let seats' := if sameSharedTurn then seats.push q else #[q]
      if sameSharedTurn || !seenCreate || seenAfter then
        (seats', extra, seenCreate, seenTeamTurn, seenAfter)
      else if seenTeamTurn then
        (seats', extra, seenCreate, seenTeamTurn, true)
      else if q == p || g.areTeammates q p then
        (seats', extra, seenCreate, true, false)
      else
        (seats', extra, seenCreate, seenTeamTurn, seenAfter)
    | _ => (seats, seatsExtra, seenCreate, seenTeamTurn, seenAfter))
    (#[⟨0⟩], false, false, false, false) |>.2.2.2.2

/-- Timestamp `(tier, sub)` of `k` counters on `oid` (CR 613.7c): putting a new
counter of kind `k` on `oid` gives all `k` counters on `oid` that new timestamp. -/
def counterTimestamp (g : Game) (oid : ObjectId) (k : CounterKind) : Nat × Nat :=
  match g.findObject? oid with
  | some o =>
    match o.counterEventIdx.find? (·.1 == k) with
    | some (_, idx) => if idx < g.events.size then (1, idx) else (0, 1)
    | none => (0, 1)
  | none => (0, 1)

/-- Timestamp `(tier, sub)` when `aura` most recently became attached to `hostId` (CR 613.7e). -/
def attachmentTimestamp (g : Game) (aura : GameObject) (hostId : ObjectId) : Nat × Nat :=
  let cur := if aura.isLkiSnapshot then aura else (g.findObject? aura.id).getD aura
  match cur.attachedEventIdx with
  | some (hid, idx) =>
    if hid == hostId && idx < g.events.size then (1, idx)
    else (0, 2 + aura.timestamp)
  | none => (0, 2 + aura.timestamp)

/-- Timestamp `(tier, sub)` when `obj` entered its current zone (CR 613.7d). -/
def objectEntryTimestamp (g : Game) (obj : GameObject) : Nat × Nat :=
  if obj.isLkiSnapshot then
    Id.run do
      let oid := obj.id
      let mut alive := false
      let mut ts? : Option Nat := none
      for i in [0:g.events.size] do
        match g.events[i]!.change with
        | .rules (.zone (.moved before after ..)) =>
          if before.id == some oid && after.id != some oid then alive := false
          if after.id == some oid then alive := true; ts? := some i
        | .rules (.zone (.created eo _)) =>
          if eo.id == some oid then alive := true; ts? := some i
        | .rules (.zone (.ceasedToExist eo)) =>
          if eo.id == some oid then alive := false
        | .rules (.stackObject (.copied _ copy _)) =>
          if copy.id == some oid then alive := true; ts? := some i
        | .rules (.triggerQueue (.putOnStack stackObj _ _ _)) =>
          if stackObj == oid && !alive then alive := true; ts? := some i
        | .rules (.cast (.abilityActivated ability source _ (.nonMana ..))) =>
          if ability == oid && !alive && source.id != some oid then alive := true; ts? := some i
        | .engine (.materializeObject o _ _) =>
          if o.id == oid then alive := true; ts? := some i
        | _ => pure ()
      return match ts? with
        | some idx => (1, idx)
        | none => (0, 2 + obj.timestamp)
  else
    let cur := (g.findObject? obj.id).getD obj
    match cur.entryEventIdx with
    | some idx => if idx < g.events.size then (1, idx) else (0, 2 + obj.timestamp)
    | none => (0, 2 + obj.timestamp)

/-- Timestamp `(tier, sub)` when continuous effect `eid` was created (CR 613.7b). -/
def effectTimestamp (g : Game) (eid : EffectId) (pos : Nat) : Nat × Nat :=
  let ix := g.stateIndex
  match ix.effectCreatedIdx? eid with
  | some i =>
    if h : i < g.events.size then
      match g.events[i].change with
      | .rules (.continuousEffect (.created id _)) =>
        if id == eid then (1, i) else (0, 1000000 + pos)
      | _ => (0, 1000000 + pos)
    else (0, 1000000 + pos)
  | none =>
    if ix.indexedEventsSize == g.events.size then
      (0, 1000000 + pos)
    else Id.run do
      for rev in [0:g.events.size] do
        let i := g.events.size - 1 - rev
        match g.events[i]!.change with
        | .rules (.continuousEffect (.created id _)) =>
          if id == eid then return (1, i)
        | _ => pure ()
      return (0, 1000000 + pos)

/-- Later of two CR 613.7 `(tier, sub)` timestamps (CR 613.7a). -/
def maxTs (a b : Nat × Nat) : Nat × Nat :=
  if a.1 != b.1 then
    if a.1 > b.1 then a else b
  else
    if a.2 >= b.2 then a else b

end Game
end Mtg.Engine
