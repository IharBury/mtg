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
      ∀ (j : Nat), (lo ≤ j ∧ j < hi) ↔ ∃ hj : j < evs.size, evs[j].turn = t))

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
    indexedEventsSize := 0 }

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

end StateIndex
end Mtg.Engine
