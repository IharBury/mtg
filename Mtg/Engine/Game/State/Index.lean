import Std.Data.HashMap
import Mtg.Engine.Game.Event.Tasks

/-!
# Derived `Game` Lookup Indices (`Game.State.Index`)

$O(1)$ object-id, zone-membership, continuous-effect creation timestamp, and
per-turn event-slice lookup tables (`StateIndex`), depending solely on
`Game.Event.Tasks` so `State.Index`, `State.Changes`, `Event.Constructors`, and
`Event.Queries` compile in parallel.
-/

namespace Mtg.Engine

/-- Maximum `ObjectId`/`EffectId` raw value stored in flat direct-indexed arrays
before spilling into overflow `HashMap`s (keeps arrays compact even if tests
use large synthetic IDs such as `noSourceSentinelId`). -/
def stateIndexSlotCap : Nat := 16384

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
  /-- Unique object IDs currently in `.battlefield` (`rebuildObjects`, `recordInsert`,
  and `recordRemove` preserve `objects` order; `recordReplace` appends on id/zone change). -/
  battlefieldIds : Array ObjectId := #[]
  /-- Unique object IDs currently in `.stack` (`rebuildObjects`, `recordInsert`,
  and `recordRemove` preserve `objects` order; `recordReplace` appends on id/zone change). -/
  stackIds : Array ObjectId := #[]
  /-- Unique object IDs currently in `.exile` (`rebuildObjects`, `recordInsert`,
  and `recordRemove` preserve `objects` order; `recordReplace` appends on id/zone change). -/
  exileIds : Array ObjectId := #[]
  /-- Unique object IDs currently in `.command` (`rebuildObjects`, `recordInsert`,
  and `recordRemove` preserve `objects` order; `recordReplace` appends on id/zone change). -/
  commandIds : Array ObjectId := #[]
  /-- Unique object IDs currently in `.ante` (`rebuildObjects`, `recordInsert`,
  and `recordRemove` preserve `objects` order; `recordReplace` appends on id/zone change). -/
  anteIds : Array ObjectId := #[]
  /-- Unique object IDs currently in `.outside _` (`rebuildObjects`, `recordInsert`,
  and `recordRemove` preserve `objects` order; `recordReplace` appends on id/zone change). -/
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
  /-- Monotonic over-approximation flags (`false` guarantees no matching event in `events`). -/
  hasEvokeCast : Bool := false
  hasBlitzCast : Bool := false
  hasDashCast : Bool := false
  hasDrawFromEmpty : Bool := false
  hasPlayFromExilePerm : Bool := false
  hasFlashbackPerm : Bool := false
  hasHarmonizePerm : Bool := false
  hasChosenXEvent : Bool := false
  hasMonstrosityLkiEvent : Bool := false
  hasPausedBatchEvent : Bool := false
deriving Inhabited

instance : BEq StateIndex where
  beq _ _ := true

namespace StateIndex

/-- Write `val` at direct-indexed slot `raw`, growing `slots` with `0`s if `val ≠ 0`. -/
def setSlot (slots : Array Nat) (raw val : Nat) : Array Nat :=
  if h : raw < slots.size then
    slots.set raw val h
  else if val == 0 then
    slots
  else
    let grown := slots ++ Array.replicate (raw + 1 - slots.size) 0
    grown.set raw val (by simp [grown]; omega)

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

/-- Non-owned zone ID array tracked by `ix` for `zk`, or `none` for player-owned zones. -/
@[inline] def zoneIds? (ix : StateIndex) : ZoneKind → Option (Array ObjectId)
  | .battlefield => some ix.battlefieldIds
  | .stack => some ix.stackIds
  | .exile => some ix.exileIds
  | .command => some ix.commandIds
  | .ante => some ix.anteIds
  | .outside => some ix.outsideIds
  | .library | .hand | .graveyard => none

/-- Half-open `(lo, hi)` turn-range slice stored in `ix` for `turn`, defaulting to `(0, 0)`. -/
@[inline] def turnRangeFor (ix : StateIndex) (turn : Nat) : Nat × Nat :=
  if h : turn < ix.turnRanges.size then ix.turnRanges[turn] else (0, 0)

/-- Whether `e` records the creation of continuous effect `eid`. -/
def isEffectCreatedEvent (eid : EffectId) (e : GameEvent) : Prop :=
  ∃ spec, e.change = .rules (.continuousEffect (.created eid spec))

/-- Event predicates for `StateIndex` monotonic over-approximation flags. -/
def isEvokeCastEvent (e : GameEvent) : Bool :=
  match e.change with
  | .rules (.cast (.proposed _ _ _ (.alternative "evoke"))) => true
  | .rules (.cast (.announced _ _ _ costs)) => costs.contains .evoke
  | _ => false

def isBlitzCastEvent (e : GameEvent) : Bool :=
  match e.change with
  | .rules (.cast (.proposed _ _ _ (.alternative "blitz"))) => true
  | .rules (.cast (.announced _ _ _ costs)) => costs.contains .blitz
  | _ => false

def isDashCastEvent (e : GameEvent) : Bool :=
  match e.change with
  | .rules (.cast (.proposed _ _ _ (.alternative "dash"))) => true
  | .rules (.cast (.announced _ _ _ costs)) => costs.contains .dash
  | _ => false

def isDrawFromEmptyEvent (e : GameEvent) : Bool :=
  match e.change with
  | .rules (.player (.drawFromEmptyAttempted _)) => true
  | _ => false

def isPlayFromExilePermEvent (e : GameEvent) : Bool :=
  match e.change with
  | .rules (.continuousEffect (.created _ (.permission _ (.playFromExile ..) _))) => true
  | _ => false

def isFlashbackPermEvent (e : GameEvent) : Bool :=
  match e.change with
  | .rules (.continuousEffect (.created _ (.permission _ (.flashback _ _) _))) => true
  | _ => false

def isHarmonizePermEvent (e : GameEvent) : Bool :=
  match e.change with
  | .rules (.continuousEffect (.created _ (.permission _ (.harmonize _) _))) => true
  | _ => false

def isChosenXEvent (e : GameEvent) : Bool :=
  match e.change with
  | .engine (.object _ (.chosenX (some _))) => true
  | .rules (.cast (.announced _ _ (some _) _)) => true
  | .rules (.zone (.moved before after .stack _ _ _ _ _ _)) =>
    before.chosenX.isSome || after.chosenX.isSome
  | .rules (.stackObject (.copied _ copy _)) => copy.chosenX.isSome
  | _ => false

def isMonstrosityLkiEvent (e : GameEvent) : Bool :=
  match e.change with
  | .rules (.zone (.moved before ..)) => before.monstrosityX.isSome
  | .rules (.zone (.ceasedToExist before)) => before.monstrosityX.isSome
  | .rules (.permanent (.phasedOut before _)) => before.monstrosityX.isSome
  | _ => false

def isPausedBatchEvent (e : GameEvent) : Bool :=
  match e.change with
  | .engine (.pauseBatch ..) => true
  | _ => false

/-- Monotonic over-approximation invariant for `StateIndex` event-presence flags:
whenever a matching event occurs in `evs`, the corresponding flag is `true`. -/
def EventFlagsValid (ix : StateIndex) (evs : Array GameEvent) : Prop :=
  ∀ (i : Nat) (hi : i < evs.size),
    (isEvokeCastEvent evs[i] = true → ix.hasEvokeCast = true) ∧
    (isBlitzCastEvent evs[i] = true → ix.hasBlitzCast = true) ∧
    (isDashCastEvent evs[i] = true → ix.hasDashCast = true) ∧
    (isDrawFromEmptyEvent evs[i] = true → ix.hasDrawFromEmpty = true) ∧
    (isPlayFromExilePermEvent evs[i] = true → ix.hasPlayFromExilePerm = true) ∧
    (isFlashbackPermEvent evs[i] = true → ix.hasFlashbackPerm = true) ∧
    (isHarmonizePermEvent evs[i] = true → ix.hasHarmonizePerm = true) ∧
    (isChosenXEvent evs[i] = true → ix.hasChosenXEvent = true) ∧
    (isMonstrosityLkiEvent evs[i] = true → ix.hasMonstrosityLkiEvent = true) ∧
    (isPausedBatchEvent evs[i] = true → ix.hasPausedBatchEvent = true)

/-- No continuous effect ID is recorded as created at two distinct indices in `evs`. -/
def DistinctCreatedEffectIds (evs : Array GameEvent) : Prop :=
  ∀ (i j : Nat) (hi : i < evs.size) (hj : j < evs.size) (eid : EffectId),
    isEffectCreatedEvent eid evs[i] → isEffectCreatedEvent eid evs[j] → i = j

/-- Object-ID and non-owned zone-membership synchronization invariant connecting
`ix` to `objs`. -/
def ObjectsValid (ix : StateIndex) (objs : Array GameObject) : Prop :=
  ix.objCount = objs.size ∧
  (∀ id : ObjectId, ix.findObjIdx? id = objs.findIdx? (·.id == id)) ∧
  (∀ (zk : ZoneKind) (ids : Array ObjectId), ix.zoneIds? zk = some ids →
    ids.toList.Nodup ∧
    ∀ id : ObjectId, id ∈ ids ↔ ∃ o ∈ objs, o.id = id ∧ o.zone.kind = zk)

/-- Event-cache synchronization invariant connecting `ix` to `evs`:
- `ix.indexedEventsSize = evs.size`
- Effect-creation completeness: every `eid` whose latest `.continuousEffect (.created eid _)`
  event in `evs` occurs at `i < evs.size` maps to `some i` (harmless stale entries for
  rolled-back `eid`s are filtered by readers checking `i < g.events.size` and payload equality).
- Monotonic turn ranges: when `ix.turnsMonotonic = true`, `evs` turns are non-decreasing
  with maximum `≤ ix.maxRecordedTurn` (attained at the last event when non-empty), and for
  every turn `t`, `ix.turnRangeFor t = (lo, hi)` satisfies `lo ≤ hi ≤ evs.size` and
  `lo ≤ j ∧ j < hi ↔ ∃ hj, evs[j].turn = t`. -/
def EventsValid (ix : StateIndex) (evs : Array GameEvent) : Prop :=
  ix.indexedEventsSize = evs.size ∧
  (∀ (eid : EffectId) (i : Nat) (hi : i < evs.size),
    isEffectCreatedEvent eid evs[i] →
    (∀ (j : Nat) (hj : j < evs.size), i < j → ¬ isEffectCreatedEvent eid evs[j]) →
    ix.effectCreatedIdx? eid = some i) ∧
  (ix.turnsMonotonic = true →
    (∀ (i j : Nat) (hi : i < evs.size) (hj : j < evs.size), i ≤ j → evs[i].turn ≤ evs[j].turn) ∧
    (∀ (i : Nat) (hi : i < evs.size), evs[i].turn ≤ ix.maxRecordedTurn) ∧
    (∀ (hne : 0 < evs.size), evs[evs.size - 1].turn = ix.maxRecordedTurn) ∧
    (∀ (t : Nat),
      let (lo, hi) := ix.turnRangeFor t
      lo ≤ hi ∧ hi ≤ evs.size ∧ (lo = hi → hi = 0) ∧
      ∀ (j : Nat), (lo ≤ j ∧ j < hi) ↔ ∃ hj : j < evs.size, evs[j].turn = t)) ∧
  ix.EventFlagsValid evs

/-- Full `StateIndex` synchronization invariant against `objs` and `evs`. -/
def Valid (ix : StateIndex) (objs : Array GameObject) (evs : Array GameEvent) : Prop :=
  ix.ObjectsValid objs ∧ ix.EventsValid evs

/-- Update the direct-indexed slot or overflow map entry for object `id`. -/
def setObjIdx (ix : StateIndex) (id : ObjectId) (idx? : Option Nat) : StateIndex :=
  let raw := id.raw
  if raw < stateIndexSlotCap then
    let v := match idx? with | some i => i + 1 | none => 0
    { ix with objSlots := setSlot ix.objSlots raw v }
  else
    match idx? with
    | some i => { ix with objOverflow := ix.objOverflow.insert id i }
    | none => { ix with objOverflow := ix.objOverflow.erase id }

/-- Push `id` onto the tracked non-owned zone array for `z` (no-op for owned zones). -/
def addZoneId (ix : StateIndex) (id : ObjectId) : Zone → StateIndex
  | .battlefield => { ix with battlefieldIds := ix.battlefieldIds.push id }
  | .stack => { ix with stackIds := ix.stackIds.push id }
  | .exile => { ix with exileIds := ix.exileIds.push id }
  | .command => { ix with commandIds := ix.commandIds.push id }
  | .ante => { ix with anteIds := ix.anteIds.push id }
  | .outside _ => { ix with outsideIds := ix.outsideIds.push id }
  | .library _ | .hand _ | .graveyard _ => ix

/-- Erase the first occurrence of `id` from `arr`, if present. -/
def eraseZoneId (arr : Array ObjectId) (id : ObjectId) : Array ObjectId :=
  match h : arr.findIdx? (· == id) with
  | some i => arr.eraseIdx i (Array.findIdx?_eq_some_iff_getElem.mp h).1
  | none => arr

/-- Remove `id` from the tracked non-owned zone array for `z` (no-op for owned zones). -/
def removeZoneId (ix : StateIndex) (id : ObjectId) : Zone → StateIndex
  | .battlefield => { ix with battlefieldIds := eraseZoneId ix.battlefieldIds id }
  | .stack => { ix with stackIds := eraseZoneId ix.stackIds id }
  | .exile => { ix with exileIds := eraseZoneId ix.exileIds id }
  | .command => { ix with commandIds := eraseZoneId ix.commandIds id }
  | .ante => { ix with anteIds := eraseZoneId ix.anteIds id }
  | .outside _ => { ix with outsideIds := eraseZoneId ix.outsideIds id }
  | .library _ | .hand _ | .graveyard _ => ix

/-- Update `ix` after pushing a new object `o` at `idx = ix.objCount`. -/
def recordInsert (ix : StateIndex) (o : GameObject) (idx : Nat)
    (_hidx : idx = ix.objCount) : StateIndex :=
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

/-- Re-index shifted objects at indices `[j, objs'.size)` after erasing an earlier slot. -/
def recordRemoveLoop (cur : StateIndex) (objs' : Array GameObject) (j : Nat) : StateIndex :=
  if hj : j < objs'.size then
    recordRemoveLoop (cur.setObjIdx objs'[j].id (some j)) objs' (j + 1)
  else
    { cur with objCount := objs'.size }
termination_by objs'.size - j

/-- Update `ix` after erasing `oldObj` at `k` from `objects`, given the post-erase `objs'`. -/
def recordRemove (ix : StateIndex) (oldObj : GameObject) (k : Nat) (objs' : Array GameObject) :
    StateIndex :=
  let cur := (ix.setObjIdx oldObj.id none).removeZoneId oldObj.id oldObj.zone
  recordRemoveLoop cur objs' k

/-- Required direct-indexed slot array length for all in-cap `ObjectId`s in `objs`. -/
def maxSlotCap (objs : Array GameObject) : Nat :=
  objs.foldl (fun m o =>
    if o.id.raw < stateIndexSlotCap && o.id.raw + 1 > m then o.id.raw + 1 else m) 0

private theorem maxSlotCap_list_ge (xs : List GameObject) (init : Nat) :
    init ≤ xs.foldl (fun m o =>
      if o.id.raw < stateIndexSlotCap && o.id.raw + 1 > m then o.id.raw + 1 else m) init ∧
    ∀ o ∈ xs, o.id.raw < stateIndexSlotCap →
      o.id.raw < xs.foldl (fun m o =>
        if o.id.raw < stateIndexSlotCap && o.id.raw + 1 > m then o.id.raw + 1 else m) init := by
  induction xs generalizing init with
  | nil =>
    exact ⟨Nat.le_refl _, fun _ h => by cases h⟩
  | cons x rest ih =>
    simp only [List.foldl_cons]
    let next := if x.id.raw < stateIndexSlotCap && x.id.raw + 1 > init then x.id.raw + 1 else init
    have hstep : init ≤ next := by
      dsimp only [next]
      split
      · rename_i h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        omega
      · exact Nat.le_refl _
    have hx : x.id.raw < stateIndexSlotCap → x.id.raw < next := by
      intro hcap
      dsimp only [next]
      split
      · omega
      · rename_i h
        simp only [Bool.and_eq_true, decide_eq_true_eq, not_and, Nat.not_lt] at h
        have := h hcap
        omega
    obtain ⟨hle, hmem⟩ := ih next
    refine ⟨Nat.le_trans hstep hle, ?_⟩
    intro o ho hcap
    rcases List.mem_cons.mp ho with rfl | hrest
    · exact Nat.lt_of_lt_of_le (hx hcap) hle
    · exact hmem o hrest hcap

theorem maxSlotCap_ge (objs : Array GameObject) (k : Nat) (hk : k < objs.size)
    (hcap : objs[k].id.raw < stateIndexSlotCap) :
    objs[k].id.raw < maxSlotCap objs := by
  unfold maxSlotCap
  rw [← Array.foldl_toList]
  exact (maxSlotCap_list_ge objs.toList 0).2 objs[k]
    (Array.mem_toList_iff.mpr (Array.getElem_mem hk)) hcap

/-- Tail-recursive pass populating direct/overflow ID maps and non-owned zone lists for `rebuildObjects`. -/
def rebuildObjectsLoop (ix : StateIndex) (objs : Array GameObject)
    (i : Nat) (slots : Array Nat) (overflow : Std.HashMap ObjectId Nat)
    (bf stk ex cmd ant out : Array ObjectId)
    (hmax : ∀ k (hk : k < objs.size), objs[k].id.raw < stateIndexSlotCap → objs[k].id.raw < slots.size) :
    StateIndex :=
  if hi : i < objs.size then
    let o := objs[i]
    let slots' :=
      if hcap : o.id.raw < stateIndexSlotCap then
        slots.set o.id.raw (i + 1) (hmax i hi hcap)
      else slots
    let overflow' :=
      if o.id.raw < stateIndexSlotCap then overflow
      else overflow.insert o.id i
    have hsz : slots'.size = slots.size := by
      dsimp only [slots']
      split <;> simp
    let hmax' : ∀ k (hk : k < objs.size), objs[k].id.raw < stateIndexSlotCap → objs[k].id.raw < slots'.size :=
      fun k hk hck => hsz ▸ hmax k hk hck
    match o.zone with
    | .battlefield => rebuildObjectsLoop ix objs (i + 1) slots' overflow' (bf.push o.id) stk ex cmd ant out hmax'
    | .stack => rebuildObjectsLoop ix objs (i + 1) slots' overflow' bf (stk.push o.id) ex cmd ant out hmax'
    | .exile => rebuildObjectsLoop ix objs (i + 1) slots' overflow' bf stk (ex.push o.id) cmd ant out hmax'
    | .command => rebuildObjectsLoop ix objs (i + 1) slots' overflow' bf stk ex (cmd.push o.id) ant out hmax'
    | .ante => rebuildObjectsLoop ix objs (i + 1) slots' overflow' bf stk ex cmd (ant.push o.id) out hmax'
    | .outside _ => rebuildObjectsLoop ix objs (i + 1) slots' overflow' bf stk ex cmd ant (out.push o.id) hmax'
    | .library _ | .hand _ | .graveyard _ =>
      rebuildObjectsLoop ix objs (i + 1) slots' overflow' bf stk ex cmd ant out hmax'
  else
    { ix with
      objSlots := slots
      objOverflow := overflow
      objCount := objs.size
      battlefieldIds := bf
      stackIds := stk
      exileIds := ex
      commandIds := cmd
      anteIds := ant
      outsideIds := out }
termination_by objs.size - i

/-- Rebuild only the object and zone lookup tables from `objs`, preserving event caches. -/
def rebuildObjects (ix : StateIndex) (objs : Array GameObject) : StateIndex :=
  let maxRaw := maxSlotCap objs
  let slots := Array.replicate maxRaw 0
  rebuildObjectsLoop ix objs 0 slots {} #[] #[] #[] #[] #[] #[] (fun k hk hcap => by
    simp only [slots, Array.size_replicate]
    exact maxSlotCap_ge objs k hk hcap)

private theorem rebuildObjectsLoop_objCount (ix : StateIndex) (objs : Array GameObject)
    (i : Nat) (slots : Array Nat) (overflow : Std.HashMap ObjectId Nat)
    (bf stk ex cmd ant out : Array ObjectId)
    (hmax : ∀ k (hk : k < objs.size), objs[k].id.raw < stateIndexSlotCap → objs[k].id.raw < slots.size) :
    (rebuildObjectsLoop ix objs i slots overflow bf stk ex cmd ant out hmax).objCount = objs.size := by
  unfold rebuildObjectsLoop
  split
  · dsimp only
    cases objs[i].zone <;> exact rebuildObjectsLoop_objCount ..
  · rfl
termination_by objs.size - i

theorem rebuildObjects_objCount (ix : StateIndex) (objs : Array GameObject) :
    (ix.rebuildObjects objs).objCount = objs.size :=
  rebuildObjectsLoop_objCount ..

/-- Update monotonic event-presence flags on `ix` for one newly appended `GameEvent`. -/
@[inline] def recordEventFlags (ix : StateIndex) (e : GameEvent) : StateIndex :=
  let ix1 :=
    match e.change with
    | .rules (.cast (.proposed _ _ _ (.alternative way))) =>
      if way == "evoke" then { ix with hasEvokeCast := true }
      else if way == "blitz" then { ix with hasBlitzCast := true }
      else if way == "dash" then { ix with hasDashCast := true }
      else ix
    | .rules (.cast (.announced _ _ _ costs)) =>
      { ix with
        hasEvokeCast := ix.hasEvokeCast || costs.contains .evoke
        hasBlitzCast := ix.hasBlitzCast || costs.contains .blitz
        hasDashCast := ix.hasDashCast || costs.contains .dash }
    | .rules (.player (.drawFromEmptyAttempted _)) =>
      { ix with hasDrawFromEmpty := true }
    | .rules (.continuousEffect (.created _ (.permission _ perm _))) =>
      match perm with
      | .playFromExile .. => { ix with hasPlayFromExilePerm := true }
      | .flashback _ _ => { ix with hasFlashbackPerm := true }
      | .harmonize _ => { ix with hasHarmonizePerm := true }
      | _ => ix
    | _ => ix
  { ix1 with
    hasChosenXEvent := ix1.hasChosenXEvent || isChosenXEvent e
    hasMonstrosityLkiEvent := ix1.hasMonstrosityLkiEvent || isMonstrosityLkiEvent e
    hasPausedBatchEvent := ix1.hasPausedBatchEvent || isPausedBatchEvent e }

/-- Record one newly appended `GameEvent` at index `evIdx`. -/
def recordEvent (ix : StateIndex) (e : GameEvent) (evIdx : Nat) : StateIndex :=
  let ix := ix.recordEventFlags e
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
    let tr := (Array.replicate (t + 1) (0, 0)).set t (0, 1) (by simp)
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
          ix.turnRanges.set t (lo, evIdx + 1) h
        else
          let grown := ix.turnRanges ++ Array.replicate (t + 1 - ix.turnRanges.size) (0, 0)
          grown.set t (evIdx, evIdx + 1) (by simp [grown]; omega)
      { ix with turnRanges := tr, indexedEventsSize := evIdx + 1 }
    else
      let tr :=
        if h : t < ix.turnRanges.size then
          ix.turnRanges.set t (evIdx, evIdx + 1) h
        else
          let grown := ix.turnRanges ++ Array.replicate (t + 1 - ix.turnRanges.size) (0, 0)
          grown.set t (evIdx, evIdx + 1) (by simp [grown]; omega)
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
    indexedEventsSize := 0
    hasEvokeCast := false
    hasBlitzCast := false
    hasDashCast := false
    hasDrawFromEmpty := false
    hasPlayFromExilePerm := false
    hasFlashbackPerm := false
    hasHarmonizePerm := false
    hasChosenXEvent := false
    hasMonstrosityLkiEvent := false
    hasPausedBatchEvent := false }

/-- Tail-recursive suffix trim of `turnRanges` down to `newSize` for `truncateEvents`. -/
def truncateTurnRanges (tr : Array (Nat × Nat)) (i newSize : Nat)
    (hi : i ≤ tr.size) : Array (Nat × Nat) × Nat :=
  match i with
  | 0 => (tr, 0)
  | i' + 1 =>
    let (lo, endIdx) := tr[i']'(by omega)
    if endIdx > newSize then
      if lo >= newSize then
        truncateTurnRanges (tr.set i' (0, 0) (by omega)) i' newSize (by simp; omega)
      else
        (tr.set i' (lo, newSize) (by omega), i')
    else if endIdx > lo then
      (tr, i')
    else
      truncateTurnRanges tr i' newSize (by omega)

/-- Adjust event-derived caches in $O(1)$ amortized time when `events` is truncated
to `newSize ≤ ix.indexedEventsSize`. Stale `effectCreated*` entries with `idx ≥ newSize`
(or later overwritten event slots) are harmless because readers check `idx < g.events.size`
and event payload equality. When `ix.turnsMonotonic = false` and
`0 < newSize < ix.indexedEventsSize`, invalidates the event cache (`indexedEventsSize := 0`)
so callers either fall back to full scan or call `rebuildEvents`. -/
def truncateEvents (ix : StateIndex) (newSize : Nat)
    (_hle : newSize ≤ ix.indexedEventsSize) : StateIndex :=
  if newSize == ix.indexedEventsSize then ix
  else if newSize == 0 then ix.clearEventCaches
  else if !ix.turnsMonotonic then
    { ix with indexedEventsSize := 0 }
  else
    let (tr, newMax) := truncateTurnRanges ix.turnRanges ix.turnRanges.size newSize (Nat.le_refl _)
    { ix with
      turnRanges := tr
      maxRecordedTurn := newMax
      indexedEventsSize := newSize }

/-- Tail-recursive pass replaying event indices `[i, evs.size)` for `rebuildEvents`. -/
def rebuildEventsLoop (cur : StateIndex) (evs : Array GameEvent) (i : Nat) : StateIndex :=
  if hi : i < evs.size then
    rebuildEventsLoop (cur.recordEvent evs[i] i) evs (i + 1)
  else cur
termination_by evs.size - i

/-- Rebuild event-derived caches from `evs`, preserving object/zone indices. -/
def rebuildEvents (ix : StateIndex) (evs : Array GameEvent) : StateIndex :=
  rebuildEventsLoop ix.clearEventCaches evs 0

/-! ### Composable Tier-A Object-Lookup & Preservation Lemmas -/

private local instance instLawfulBEqObjectIdTI : LawfulBEq ObjectId where
  eq_of_beq {a b} h := by
    cases a; cases b
    rename_i r1 r2
    change (r1 == r2) = true at h
    exact congrArg ObjectId.mk (beq_iff_eq.mp h)
  rfl {a} := by
    cases a with
    | mk r => exact beq_self_eq_true r

private local instance instLawfulHashableObjectIdTI : LawfulHashable ObjectId where
  hash_eq {a b} h := by rw [eq_of_beq h]

private theorem setSlot_get_aux (slots : Array Nat) (raw val k : Nat) :
    (if h : k < (setSlot slots raw val).size then (setSlot slots raw val)[k] else 0) =
      if k = raw then val else (if h : k < slots.size then slots[k] else 0) := by
  unfold setSlot
  split
  · rename_i hlt
    by_cases hk : k < slots.size
    · simp only [Array.size_set, hk, ↓reduceDIte, Array.getElem_set]
      by_cases hkr : k = raw
      · subst hkr; simp
      · have hrk : raw ≠ k := fun h => hkr h.symm
        simp [hkr, hrk]
    · have hkr : k ≠ raw := fun h => hk (h ▸ hlt)
      simp [hk, hkr]
  · rename_i hge
    split
    · rename_i hv0
      have hv : val = 0 := beq_iff_eq.mp hv0
      by_cases hkr : k = raw
      · subst hkr; simp [hge, hv]
      · simp [hkr]
    · dsimp only
      have hsz : (slots ++ Array.replicate (raw + 1 - slots.size) 0).size = raw + 1 := by
        simp; omega
      by_cases hkr : k = raw
      · subst hkr
        have hklt : k < (slots ++ Array.replicate (k + 1 - slots.size) 0).size := by omega
        simp only [Array.size_set, hklt, ↓reduceDIte, Array.getElem_set_self, ↓reduceIte]
      · by_cases hk : k < raw + 1
        · have hklt : k < (slots ++ Array.replicate (raw + 1 - slots.size) 0).size := by omega
          have hrk : raw ≠ k := fun h => hkr h.symm
          simp only [Array.size_set, hklt, ↓reduceDIte, Array.getElem_set, hrk, ↓reduceIte, hkr,
            Array.getElem_append]
          by_cases hks : k < slots.size
          · simp [hks]
          · simp [hks]
        · have hklt : ¬(k < (slots ++ Array.replicate (raw + 1 - slots.size) 0).size) := by omega
          have hks : ¬(k < slots.size) := by omega
          simp only [Array.size_set, hklt, ↓reduceDIte, hkr, ↓reduceIte, hks]

private theorem findObjIdx?_of_lt_cap_ti (ix : StateIndex) (id : ObjectId)
    (hcap : id.raw < stateIndexSlotCap) :
    ix.findObjIdx? id =
      let v := if h : id.raw < ix.objSlots.size then ix.objSlots[id.raw] else 0
      if v == 0 then none else some (v - 1) := by
  unfold findObjIdx?
  simp only [hcap, ↓reduceIte]
  split <;> rfl

theorem setObjIdx_findObjIdx?_self (ix : StateIndex) (id : ObjectId) (idx? : Option Nat) :
    (ix.setObjIdx id idx?).findObjIdx? id = idx? := by
  by_cases hcap : id.raw < stateIndexSlotCap
  · rw [findObjIdx?_of_lt_cap_ti _ _ hcap]
    unfold setObjIdx
    simp only [hcap, ↓reduceIte]
    have hget := setSlot_get_aux ix.objSlots id.raw (match idx? with | some i => i + 1 | none => 0) id.raw
    simp only [↓reduceIte] at hget
    rw [hget]
    cases idx? <;> simp
  · unfold setObjIdx findObjIdx?
    simp only [hcap, ↓reduceIte]
    cases idx? <;> simp

theorem setObjIdx_findObjIdx?_ne (ix : StateIndex) (id q : ObjectId) (idx? : Option Nat)
    (hne : q ≠ id) :
    (ix.setObjIdx id idx?).findObjIdx? q = ix.findObjIdx? q := by
  have hrawNe : q.raw ≠ id.raw := by
    intro h
    apply hne
    cases q; cases id
    exact congrArg ObjectId.mk h
  by_cases hcapId : id.raw < stateIndexSlotCap
  · by_cases hcapQ : q.raw < stateIndexSlotCap
    · rw [findObjIdx?_of_lt_cap_ti _ _ hcapQ, findObjIdx?_of_lt_cap_ti _ _ hcapQ]
      unfold setObjIdx
      simp only [hcapId, ↓reduceIte]
      have hget := setSlot_get_aux ix.objSlots id.raw (match idx? with | some i => i + 1 | none => 0) q.raw
      simp only [hrawNe, ↓reduceIte] at hget
      rw [hget]
    · unfold setObjIdx findObjIdx?
      simp only [hcapId, hcapQ, ↓reduceIte]
  · by_cases hcapQ : q.raw < stateIndexSlotCap
    · unfold setObjIdx findObjIdx?
      cases idx? <;> simp [hcapId, hcapQ]
    · unfold setObjIdx findObjIdx?
      cases idx? with
      | none =>
        simp only [hcapId, hcapQ, ↓reduceIte, Std.HashMap.get?_erase]
        have hbeq : (id == q) = false := by
          cases h : (id == q) with
          | false => rfl
          | true => exact absurd (eq_of_beq h).symm hne
        simp [hbeq]
      | some i =>
        simp only [hcapId, hcapQ, ↓reduceIte, Std.HashMap.get?_insert]
        have hbeq : (id == q) = false := by
          cases h : (id == q) with
          | false => rfl
          | true => exact absurd (eq_of_beq h).symm hne
        simp [hbeq]

theorem addZoneId_objFields (ix : StateIndex) (id : ObjectId) (z : Zone) :
    (ix.addZoneId id z).objCount = ix.objCount ∧
    (ix.addZoneId id z).objSlots = ix.objSlots ∧
    (ix.addZoneId id z).objOverflow = ix.objOverflow := by
  cases z <;> exact ⟨rfl, rfl, rfl⟩

theorem removeZoneId_objFields (ix : StateIndex) (id : ObjectId) (z : Zone) :
    (ix.removeZoneId id z).objCount = ix.objCount ∧
    (ix.removeZoneId id z).objSlots = ix.objSlots ∧
    (ix.removeZoneId id z).objOverflow = ix.objOverflow := by
  cases z <;> exact ⟨rfl, rfl, rfl⟩

private theorem recordEventFlags_preserves_core (ix : StateIndex) (e : GameEvent) :
    (ix.recordEventFlags e).objCount = ix.objCount ∧
    (ix.recordEventFlags e).objSlots = ix.objSlots ∧
    (ix.recordEventFlags e).objOverflow = ix.objOverflow := by
  unfold recordEventFlags
  split
  · split
    · exact ⟨rfl, rfl, rfl⟩
    · split
      · exact ⟨rfl, rfl, rfl⟩
      · split <;> exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · split <;> exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩

theorem recordEvent_objFields (ix : StateIndex) (e : GameEvent) (evIdx : Nat) :
    (ix.recordEvent e evIdx).objCount = ix.objCount ∧
    (ix.recordEvent e evIdx).objSlots = ix.objSlots ∧
    (ix.recordEvent e evIdx).objOverflow = ix.objOverflow := by
  unfold recordEvent
  dsimp only
  have hf := recordEventFlags_preserves_core ix e
  have h1 : ∀ (ix1 : StateIndex),
      ix1.objCount = ix.objCount → ix1.objSlots = ix.objSlots → ix1.objOverflow = ix.objOverflow →
      (if evIdx == 0 then
        { ix1 with
          turnRanges := (Array.replicate (e.turn + 1) (0, 0)).set e.turn (0, 1) (by simp)
          turnsMonotonic := true, maxRecordedTurn := e.turn, indexedEventsSize := 1 }
      else if ix1.turnsMonotonic && e.turn >= ix1.maxRecordedTurn then
        if e.turn == ix1.maxRecordedTurn then
          { ix1 with
            turnRanges :=
              if h : e.turn < ix1.turnRanges.size then
                let (lo, _) := ix1.turnRanges[e.turn]
                ix1.turnRanges.set e.turn (lo, evIdx + 1) h
              else
                let grown := ix1.turnRanges ++ Array.replicate (e.turn + 1 - ix1.turnRanges.size) (0, 0)
                grown.set e.turn (evIdx, evIdx + 1) (by simp [grown]; omega)
            indexedEventsSize := evIdx + 1 }
        else
          { ix1 with
            turnRanges :=
              if h : e.turn < ix1.turnRanges.size then
                ix1.turnRanges.set e.turn (evIdx, evIdx + 1) h
              else
                let grown := ix1.turnRanges ++ Array.replicate (e.turn + 1 - ix1.turnRanges.size) (0, 0)
                grown.set e.turn (evIdx, evIdx + 1) (by simp [grown]; omega)
            maxRecordedTurn := e.turn, indexedEventsSize := evIdx + 1 }
      else
        { ix1 with turnsMonotonic := false, indexedEventsSize := evIdx + 1 }).objCount = ix.objCount ∧
      (if evIdx == 0 then
        { ix1 with
          turnRanges := (Array.replicate (e.turn + 1) (0, 0)).set e.turn (0, 1) (by simp)
          turnsMonotonic := true, maxRecordedTurn := e.turn, indexedEventsSize := 1 }
      else if ix1.turnsMonotonic && e.turn >= ix1.maxRecordedTurn then
        if e.turn == ix1.maxRecordedTurn then
          { ix1 with
            turnRanges :=
              if h : e.turn < ix1.turnRanges.size then
                let (lo, _) := ix1.turnRanges[e.turn]
                ix1.turnRanges.set e.turn (lo, evIdx + 1) h
              else
                let grown := ix1.turnRanges ++ Array.replicate (e.turn + 1 - ix1.turnRanges.size) (0, 0)
                grown.set e.turn (evIdx, evIdx + 1) (by simp [grown]; omega)
            indexedEventsSize := evIdx + 1 }
        else
          { ix1 with
            turnRanges :=
              if h : e.turn < ix1.turnRanges.size then
                ix1.turnRanges.set e.turn (evIdx, evIdx + 1) h
              else
                let grown := ix1.turnRanges ++ Array.replicate (e.turn + 1 - ix1.turnRanges.size) (0, 0)
                grown.set e.turn (evIdx, evIdx + 1) (by simp [grown]; omega)
            maxRecordedTurn := e.turn, indexedEventsSize := evIdx + 1 }
      else
        { ix1 with turnsMonotonic := false, indexedEventsSize := evIdx + 1 }).objSlots = ix.objSlots ∧
      (if evIdx == 0 then
        { ix1 with
          turnRanges := (Array.replicate (e.turn + 1) (0, 0)).set e.turn (0, 1) (by simp)
          turnsMonotonic := true, maxRecordedTurn := e.turn, indexedEventsSize := 1 }
      else if ix1.turnsMonotonic && e.turn >= ix1.maxRecordedTurn then
        if e.turn == ix1.maxRecordedTurn then
          { ix1 with
            turnRanges :=
              if h : e.turn < ix1.turnRanges.size then
                let (lo, _) := ix1.turnRanges[e.turn]
                ix1.turnRanges.set e.turn (lo, evIdx + 1) h
              else
                let grown := ix1.turnRanges ++ Array.replicate (e.turn + 1 - ix1.turnRanges.size) (0, 0)
                grown.set e.turn (evIdx, evIdx + 1) (by simp [grown]; omega)
            indexedEventsSize := evIdx + 1 }
        else
          { ix1 with
            turnRanges :=
              if h : e.turn < ix1.turnRanges.size then
                ix1.turnRanges.set e.turn (evIdx, evIdx + 1) h
              else
                let grown := ix1.turnRanges ++ Array.replicate (e.turn + 1 - ix1.turnRanges.size) (0, 0)
                grown.set e.turn (evIdx, evIdx + 1) (by simp [grown]; omega)
            maxRecordedTurn := e.turn, indexedEventsSize := evIdx + 1 }
      else
        { ix1 with turnsMonotonic := false, indexedEventsSize := evIdx + 1 }).objOverflow = ix.objOverflow := by
    intro ix1 h1 h2 h3
    split <;> try (exact ⟨h1, h2, h3⟩)
    split <;> try (exact ⟨h1, h2, h3⟩)
    split <;> exact ⟨h1, h2, h3⟩
  apply h1
  · split <;> try exact hf.1
    split <;> exact hf.1
  · split <;> try exact hf.2.1
    split <;> exact hf.2.1
  · split <;> try exact hf.2.2
    split <;> exact hf.2.2

private theorem rebuildEventsLoop_objFields (cur : StateIndex) (evs : Array GameEvent) (i : Nat) :
    (rebuildEventsLoop cur evs i).objCount = cur.objCount ∧
    (rebuildEventsLoop cur evs i).objSlots = cur.objSlots ∧
    (rebuildEventsLoop cur evs i).objOverflow = cur.objOverflow := by
  unfold rebuildEventsLoop
  split
  · have hstep := recordEvent_objFields cur evs[i] i
    have ih := rebuildEventsLoop_objFields (cur.recordEvent evs[i] i) evs (i + 1)
    exact ⟨ih.1.trans hstep.1, ih.2.1.trans hstep.2.1, ih.2.2.trans hstep.2.2⟩
  · exact ⟨rfl, rfl, rfl⟩
termination_by evs.size - i

theorem rebuildEvents_objFields (ix : StateIndex) (evs : Array GameEvent) :
    (ix.rebuildEvents evs).objCount = ix.objCount ∧
    (ix.rebuildEvents evs).objSlots = ix.objSlots ∧
    (ix.rebuildEvents evs).objOverflow = ix.objOverflow :=
  rebuildEventsLoop_objFields ix.clearEventCaches evs 0

private theorem rebuildObjectsLoop_findObjIdx?_isSome (ix : StateIndex) (objs : Array GameObject)
    (i : Nat) (slots : Array Nat) (overflow : Std.HashMap ObjectId Nat)
    (bf stk ex cmd ant out : Array ObjectId)
    (hmax : ∀ k (hk : k < objs.size), objs[k].id.raw < stateIndexSlotCap → objs[k].id.raw < slots.size)
    (id : ObjectId)
    (hpre : (if id.raw < stateIndexSlotCap then
              if h : id.raw < slots.size then slots[id.raw] ≠ 0 else False
            else (overflow.get? id).isSome = true) ∨
            ∃ (k : Nat) (hk : k < objs.size), i ≤ k ∧ objs[k].id = id) :
    ((rebuildObjectsLoop ix objs i slots overflow bf stk ex cmd ant out hmax).findObjIdx? id).isSome = true := by
  unfold rebuildObjectsLoop
  split
  · rename_i hi
    dsimp only
    let o := objs[i]
    let slots' :=
      if hcap : o.id.raw < stateIndexSlotCap then
        slots.set o.id.raw (i + 1) (hmax i hi hcap)
      else slots
    let overflow' :=
      if o.id.raw < stateIndexSlotCap then overflow
      else overflow.insert o.id i
    have hpre' : (if id.raw < stateIndexSlotCap then
                    if h : id.raw < slots'.size then slots'[id.raw] ≠ 0 else False
                  else (overflow'.get? id).isSome = true) ∨
                  ∃ (k : Nat) (hk : k < objs.size), i + 1 ≤ k ∧ objs[k].id = id := by
      by_cases heq : o.id = id
      · left
        subst heq
        by_cases hcap : o.id.raw < stateIndexSlotCap
        · have hlt : o.id.raw < slots.size := hmax i hi hcap
          simp only [hcap, ↓reduceIte, slots', ↓reduceDIte, Array.size_set, hlt,
            Array.getElem_set_self]
          omega
        · simp [hcap, overflow']
      · rcases hpre with hcur | ⟨k, hk, hik, hkid⟩
        · left
          have hrawNe : o.id.raw ≠ id.raw := fun hr => heq (by
            cases h1 : o.id with | mk r1 =>
            cases h2 : id with | mk r2 =>
            rw [h1, h2] at hr
            exact congrArg ObjectId.mk hr)
          by_cases hcap : id.raw < stateIndexSlotCap
          · simp only [hcap, ↓reduceIte] at hcur ⊢
            by_cases hcapO : o.id.raw < stateIndexSlotCap
            · simp only [slots', hcapO, ↓reduceDIte, Array.size_set]
              split at hcur
              · rename_i hlt
                simp only [hlt, ↓reduceDIte, Array.getElem_set, hrawNe, ↓reduceIte]
                exact hcur
              · exact False.elim hcur
            · simp only [slots', hcapO, ↓reduceDIte]
              exact hcur
          · simp only [hcap, ↓reduceIte] at hcur ⊢
            by_cases hcapO : o.id.raw < stateIndexSlotCap
            · simp only [overflow', hcapO, ↓reduceIte]
              exact hcur
            · have hbeq : (o.id == id) = false := by
                cases hb : (o.id == id) with
                | false => rfl
                | true => exact absurd (eq_of_beq hb) heq
              simp only [overflow', hcapO, ↓reduceIte, Std.HashMap.get?_insert, hbeq, ↓reduceIte]
              exact hcur
        · by_cases hki : k = i
          · subst hki; exact absurd hkid heq
          · right; exact ⟨k, hk, by omega, hkid⟩
    cases o.zone <;> exact rebuildObjectsLoop_findObjIdx?_isSome ix objs (i + 1) slots' overflow' _ _ _ _ _ _ _ id hpre'
  · rename_i hge
    unfold findObjIdx?
    dsimp only
    rcases hpre with hcur | ⟨k, hk, hik, _⟩
    · by_cases hcap : id.raw < stateIndexSlotCap
      · simp only [hcap, ↓reduceIte] at hcur ⊢
        split at hcur
        · rename_i hlt
          simp only [hlt, ↓reduceDIte]
          have hbeq : (slots[id.raw] == 0) = false := by
            cases hb : (slots[id.raw] == 0) with
            | false => rfl
            | true => exact absurd (beq_iff_eq.mp hb) hcur
          simp [hbeq]
        · exact False.elim hcur
      · simp only [hcap, ↓reduceIte] at hcur ⊢
        exact hcur
    · omega
termination_by objs.size - i

theorem rebuildObjects_findObjIdx?_isSome_of_mem (ix : StateIndex) (objs : Array GameObject)
    (id : ObjectId) (hex : ∃ (k : Nat) (hk : k < objs.size), objs[k].id = id) :
    ((ix.rebuildObjects objs).findObjIdx? id).isSome = true := by
  unfold rebuildObjects
  obtain ⟨k, hk, hkid⟩ := hex
  exact rebuildObjectsLoop_findObjIdx?_isSome ix objs 0 _ _ _ _ _ _ _ _ _ id
    (Or.inr ⟨k, hk, Nat.zero_le k, hkid⟩)

end StateIndex
end Mtg.Engine
