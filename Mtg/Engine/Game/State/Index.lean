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
end Mtg.Engine
