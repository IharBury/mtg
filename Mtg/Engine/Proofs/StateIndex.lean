import Mtg.Engine.Game.State.Core

/-!
# `StateIndex` & Core Game-State Invariant Proofs (`Mtg.Engine.Proofs.StateIndex`)

Non-precompiled Tier-B kernel-checked post-condition and invariant-preservation
theorem suite for `Mtg.Engine.Game.State.Index` and `Mtg.Engine.Game.State.Core`:
- `StateIndex` slot/overflow lookup semantics (`setSlot_get`, `setObjIdx_findObjIdx?`)
- `StateIndex.ObjectsValid` preservation across `recordInsert`, `recordReplace`,
  `recordRemove`, `rebuildObjects`, `setObjectAt`, and `map` preserving `id`/`zone`
- `StateIndex.EventsValid` preservation across `clearEventCaches`, `recordEvent`,
  `truncateEvents` (monotonic preservation + non-monotonic cache invalidation), and
  `rebuildEvents`
- Lifted `Game` lookup and mutator contracts (`findObjectIdx?_eq_linear`,
  `putObject_hasObject`, `putObject_preserves_hasObject`, `removeObjectById_not_hasObject`,
  `zoneObjects_mem_iff`, `turnEventRange_covers`, `setObjectAt_preserves_indexValid`,
  `withObjects_indexValid`, `putObject_preserves_indexValid`,
  `removeObjectById_preserves_indexValid`, `replaceObjectMoved_preserves_indexValid`,
  `swapObjectById_preserves_indexValid`, `pushEvent_preserves_indexValid`,
  `Game.empty_coreInv`).
-/

namespace Mtg.Engine

/-! ### Local Lawful `BEq` / `Hashable` Instances -/

private local instance instLawfulBEqObjectId : LawfulBEq ObjectId where
  eq_of_beq {a b} h := by
    cases a; cases b
    rename_i r1 r2
    change (r1 == r2) = true at h
    exact congrArg ObjectId.mk (beq_iff_eq.mp h)
  rfl {a} := by
    cases a with
    | mk r => exact beq_self_eq_true r

private local instance instLawfulHashableObjectId : LawfulHashable ObjectId where
  hash_eq {a b} h := by
    rw [eq_of_beq h]

private local instance instLawfulBEqEffectId : LawfulBEq EffectId where
  eq_of_beq {a b} h := by
    cases a; cases b
    rename_i r1 r2
    change (r1 == r2) = true at h
    exact congrArg EffectId.mk (beq_iff_eq.mp h)
  rfl {a} := by
    cases a with
    | mk r => exact beq_self_eq_true r

private local instance instLawfulHashableEffectId : LawfulHashable EffectId where
  hash_eq {a b} h := by
    rw [eq_of_beq h]

private local instance instLawfulBEqPlayerId : LawfulBEq PlayerId where
  eq_of_beq {a b} h := by
    cases a; cases b
    rename_i r1 r2
    change (r1 == r2) = true at h
    exact congrArg PlayerId.mk (beq_iff_eq.mp h)
  rfl {a} := by
    cases a with
    | mk r => exact beq_self_eq_true r

private local instance instLawfulBEqZone : LawfulBEq Zone where
  eq_of_beq {a b} h := by
    cases a <;> cases b <;> try cases h
    case library.library p1 p2 =>
      change (p1 == p2) = true at h; exact congrArg Zone.library (eq_of_beq h)
    case hand.hand p1 p2 =>
      change (p1 == p2) = true at h; exact congrArg Zone.hand (eq_of_beq h)
    case battlefield.battlefield => rfl
    case graveyard.graveyard p1 p2 =>
      change (p1 == p2) = true at h; exact congrArg Zone.graveyard (eq_of_beq h)
    case stack.stack => rfl
    case exile.exile => rfl
    case command.command => rfl
    case ante.ante => rfl
    case outside.outside p1 p2 =>
      change (p1 == p2) = true at h; exact congrArg Zone.outside (eq_of_beq h)
  rfl {a} := by
    cases a with
    | library p | hand p | graveyard p | outside p => exact beq_self_eq_true p
    | battlefield | stack | exile | command | ante => rfl

private local instance instLawfulBEqZoneKind : LawfulBEq ZoneKind where
  eq_of_beq {a b} h := by
    cases a <;> cases b <;> first | rfl | cases h
  rfl {a} := by
    cases a <;> rfl

/-! ### `DistinctObjectIds` & `Array.findIdx?` Helpers -/

private theorem objectId_eq_of_raw {a b : ObjectId} (h : a.raw = b.raw) : a = b := by
  cases a; cases b; exact congrArg ObjectId.mk h

namespace Game

theorem DistinctObjectIds.findIdx?_eq_some_iff {objs : Array GameObject}
    (hdist : DistinctObjectIds objs) (id : ObjectId) (i : Nat) :
    objs.findIdx? (·.id == id) = some i ↔ ∃ hi : i < objs.size, objs[i].id = id := by
  constructor
  · intro h
    rcases Array.findIdx?_eq_some_iff_getElem.mp h with ⟨hi, hbeq, _⟩
    exact ⟨hi, eq_of_beq hbeq⟩
  · rintro ⟨hi, hid⟩
    rw [Array.findIdx?_eq_some_iff_getElem]
    refine ⟨hi, by simp [hid], ?_⟩
    intro j hj hbeq
    have heq : objs[j].id = id := eq_of_beq hbeq
    have hji : j = i := hdist j i (Nat.lt_trans hj hi) hi (heq.trans hid.symm)
    omega

theorem DistinctObjectIds.findIdx?_eq_none_iff {objs : Array GameObject}
    (hdist : DistinctObjectIds objs) (id : ObjectId) :
    objs.findIdx? (·.id == id) = none ↔ ∀ o ∈ objs, o.id ≠ id := by
  constructor
  · intro h o ho hid
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp ho
    have hsome : objs.findIdx? (·.id == id) = some i :=
      (hdist.findIdx?_eq_some_iff id i).mpr ⟨hi, hid⟩
    rw [h] at hsome
    cases hsome
  · intro h
    cases hf : objs.findIdx? (·.id == id) with
    | none => rfl
    | some i =>
      obtain ⟨hi, hid⟩ := (hdist.findIdx?_eq_some_iff id i).mp hf
      exact absurd hid (h objs[i] (Array.getElem_mem hi))

theorem DistinctObjectIds.push {objs : Array GameObject} (hdist : DistinctObjectIds objs)
    {o : GameObject} (hfresh : ∀ x ∈ objs, x.id ≠ o.id) :
    DistinctObjectIds (objs.push o) := by
  intro i j hi hj heq
  simp only [Array.size_push] at hi hj
  by_cases hi' : i < objs.size <;> by_cases hj' : j < objs.size
  · simp only [Array.getElem_push_lt hi', Array.getElem_push_lt hj'] at heq
    exact hdist i j hi' hj' heq
  · have hjeq : j = objs.size := by omega
    subst hjeq
    simp only [Array.getElem_push_lt hi', Array.getElem_push_eq] at heq
    exact absurd heq (hfresh objs[i] (Array.getElem_mem hi'))
  · have hieq : i = objs.size := by omega
    subst hieq
    simp only [Array.getElem_push_eq, Array.getElem_push_lt hj'] at heq
    exact absurd heq.symm (hfresh objs[j] (Array.getElem_mem hj'))
  · omega

theorem DistinctObjectIds.set {objs : Array GameObject} (hdist : DistinctObjectIds objs)
    {idx : Nat} {o : GameObject} (hidx : idx < objs.size)
    (hfresh : ∀ (j : Nat) (hj : j < objs.size), j ≠ idx → objs[j].id ≠ o.id) :
    DistinctObjectIds (objs.set idx o hidx) := by
  intro i j hi hj heq
  simp only [Array.size_set] at hi hj
  by_cases h1 : idx = i <;> by_cases h2 : idx = j
  · omega
  · subst h1
    simp only [Array.getElem_set, h2, ↓reduceIte] at heq
    exact absurd heq.symm (hfresh j hj (Ne.symm h2))
  · subst h2
    simp only [Array.getElem_set, h1, ↓reduceIte] at heq
    exact absurd heq (hfresh i hi (Ne.symm h1))
  · simp only [Array.getElem_set, h1, h2, ↓reduceIte] at heq
    exact hdist i j hi hj heq

theorem DistinctObjectIds.eraseIdx {objs : Array GameObject} (hdist : DistinctObjectIds objs)
    {k : Nat} (hk : k < objs.size) :
    DistinctObjectIds (objs.eraseIdx k hk) := by
  intro i j hi hj heq
  simp only [Array.size_eraseIdx] at hi hj
  rw [Array.getElem_eraseIdx, Array.getElem_eraseIdx] at heq
  split at heq <;> split at heq
  · exact hdist i j (by omega) (by omega) heq
  · have := hdist i (j + 1) (by omega) (by omega) heq; omega
  · have := hdist (i + 1) j (by omega) (by omega) heq; omega
  · have := hdist (i + 1) (j + 1) (by omega) (by omega) heq; omega

theorem DistinctObjectIds.map {objs : Array GameObject} (hdist : DistinctObjectIds objs)
    {f : GameObject → GameObject} (hf : ∀ o ∈ objs, (f o).id = o.id) :
    DistinctObjectIds (objs.map f) := by
  intro i j hi hj heq
  simp only [Array.size_map] at hi hj
  simp only [Array.getElem_map] at heq
  rw [hf objs[i] (Array.getElem_mem hi), hf objs[j] (Array.getElem_mem hj)] at heq
  exact hdist i j hi hj heq

end Game

/-! ### `StateIndex` Slot, Zone & Object-Mutator Preservation -/

namespace StateIndex

theorem setSlot_get (slots : Array Nat) (raw val r : Nat) :
    (setSlot slots raw val)[r]?.getD 0 = if r = raw then val else slots[r]?.getD 0 := by
  unfold setSlot
  split
  · rename_i hlt
    by_cases hr : r = raw
    · subst hr
      simp [Array.getElem?_set_self hlt]
    · simp [Array.getElem?_set_ne hlt (Ne.symm hr), hr]
  · rename_i hge
    split
    · rename_i hval
      have hv : val = 0 := beq_iff_eq.mp hval
      subst hv
      by_cases hr : r = raw
      · subst hr
        have hnone : slots[r]? = none := Array.getElem?_eq_none (Nat.le_of_not_lt hge)
        simp [hnone]
      · simp [hr]
    · rename_i hval
      let grown := slots ++ Array.replicate (raw + 1 - slots.size) 0
      have hglt : raw < grown.size := by simp [grown]; omega
      by_cases hr : r = raw
      · subst hr
        simp [grown, Array.getElem?_set_self hglt]
      · simp only [hr, ↓reduceIte]; rw [Array.getElem?_set_ne hglt (Ne.symm hr)]
        by_cases hrs : r < slots.size
        · rw [Array.getElem?_append_left hrs]
        · have hnone : slots[r]? = none := Array.getElem?_eq_none (Nat.le_of_not_lt hrs)
          rw [hnone, Option.getD_none]
          by_cases hrg : r < grown.size
          · rw [Array.getElem?_append_right (Nat.le_of_not_lt hrs)]
            have hrep : r - slots.size < (Array.replicate (raw + 1 - slots.size) 0).size := by
              simp only [grown, Array.size_append, Array.size_replicate] at hrg
              simp only [Array.size_replicate]
              omega
            simp [Array.getElem?_eq_getElem hrep]
          · rw [Array.getElem?_eq_none (Nat.le_of_not_lt hrg), Option.getD_none]

private theorem findObjIdx?_of_lt_cap (ix : StateIndex) (id : ObjectId)
    (hcap : id.raw < stateIndexSlotCap) :
    ix.findObjIdx? id =
      let v := ix.objSlots[id.raw]?.getD 0
      if v == 0 then none else some (v - 1) := by
  unfold findObjIdx?
  simp only [hcap, ↓reduceIte]
  split
  · rename_i hlt
    simp [Array.getElem?_eq_getElem hlt]
  · rename_i hge
    simp [Array.getElem?_eq_none (Nat.le_of_not_lt hge)]

private theorem effectCreatedIdx?_of_lt_cap (ix : StateIndex) (eid : EffectId)
    (hcap : eid.raw < stateIndexSlotCap) :
    ix.effectCreatedIdx? eid =
      let v := ix.effectCreatedSlots[eid.raw]?.getD 0
      if v == 0 then none else some (v - 1) := by
  unfold effectCreatedIdx?
  simp only [hcap, ↓reduceIte]
  split
  · rename_i hlt
    simp [Array.getElem?_eq_getElem hlt]
  · rename_i hge
    simp [Array.getElem?_eq_none (Nat.le_of_not_lt hge)]

theorem setObjIdx_findObjIdx? (ix : StateIndex) (id q : ObjectId) (idx? : Option Nat) :
    (ix.setObjIdx id idx?).findObjIdx? q = if q = id then idx? else ix.findObjIdx? q := by
  unfold setObjIdx
  by_cases hcap : id.raw < stateIndexSlotCap
  · simp only [hcap, ↓reduceIte]
    by_cases hqcap : q.raw < stateIndexSlotCap
    · rw [findObjIdx?_of_lt_cap _ q hqcap, findObjIdx?_of_lt_cap ix q hqcap]
      simp only [setSlot_get]
      by_cases hq : q = id
      · subst hq
        simp only [↓reduceIte]
        cases idx? with
        | none => rfl
        | some i => simp
      · have hraw : q.raw ≠ id.raw := fun h => hq (by cases q; cases id; exact congrArg ObjectId.mk h)
        simp [hq, hraw]
    · have hq : q ≠ id := fun h => hqcap (h ▸ hcap)
      simp only [hq, ↓reduceIte]
      unfold findObjIdx?
      simp [hqcap]
  · simp only [hcap, ↓reduceIte]
    by_cases hqcap : q.raw < stateIndexSlotCap
    · have hq : q ≠ id := fun h => hcap (h ▸ hqcap)
      simp only [hq, ↓reduceIte]
      cases idx? <;> unfold findObjIdx? <;> simp [hqcap]
    · cases idx? with
      | none =>
        unfold findObjIdx?
        simp only [hqcap, ↓reduceIte]
        change (ix.objOverflow.erase id)[q]? = if q = id then none else ix.objOverflow[q]?
        rw [Std.HashMap.getElem?_erase]
        by_cases hq : q = id
        · subst hq; simp
        · have hne : (id == q) = false := beq_eq_false_iff_ne.mpr (Ne.symm hq)
          simp [hq, hne]
      | some i =>
        unfold findObjIdx?
        simp only [hqcap, ↓reduceIte]
        change (ix.objOverflow.insert id i)[q]? = if q = id then some i else ix.objOverflow[q]?
        rw [Std.HashMap.getElem?_insert]
        by_cases hq : q = id
        · subst hq; simp
        · have hne : (id == q) = false := beq_eq_false_iff_ne.mpr (Ne.symm hq)
          simp [hq, hne]

private theorem setObjIdx_zoneIds? (ix : StateIndex) (id : ObjectId) (idx? : Option Nat)
    (zk : ZoneKind) :
    (ix.setObjIdx id idx?).zoneIds? zk = ix.zoneIds? zk := by
  unfold setObjIdx
  dsimp only
  split
  · cases zk <;> rfl
  · cases idx? <;> cases zk <;> rfl

private theorem setObjIdx_objCount (ix : StateIndex) (id : ObjectId) (idx? : Option Nat) :
    (ix.setObjIdx id idx?).objCount = ix.objCount := by
  unfold setObjIdx
  dsimp only
  split
  · rfl
  · cases idx? <;> rfl

private theorem setObjIdx_eventsValid (ix : StateIndex) (id : ObjectId) (idx? : Option Nat)
    (evs : Array GameEvent) :
    (ix.setObjIdx id idx?).EventsValid evs ↔ ix.EventsValid evs := by
  unfold setObjIdx
  dsimp only
  split
  · exact Iff.rfl
  · cases idx? <;> exact Iff.rfl

private theorem addZoneId_findObjIdx? (ix : StateIndex) (id q : ObjectId) (z : Zone) :
    (ix.addZoneId id z).findObjIdx? q = ix.findObjIdx? q := by
  cases z <;> rfl

private theorem addZoneId_zoneIds? (ix : StateIndex) (id : ObjectId) (z : Zone) (zk : ZoneKind) :
    (ix.addZoneId id z).zoneIds? zk =
      if z.kind = zk then (ix.zoneIds? zk).map (·.push id) else ix.zoneIds? zk := by
  cases z <;> cases zk <;> rfl

private theorem addZoneId_eventsValid (ix : StateIndex) (id : ObjectId) (z : Zone)
    (evs : Array GameEvent) :
    (ix.addZoneId id z).EventsValid evs ↔ ix.EventsValid evs := by
  cases z <;> exact Iff.rfl

private theorem removeZoneId_findObjIdx? (ix : StateIndex) (id q : ObjectId) (z : Zone) :
    (ix.removeZoneId id z).findObjIdx? q = ix.findObjIdx? q := by
  cases z <;> rfl

private theorem removeZoneId_zoneIds? (ix : StateIndex) (id : ObjectId) (z : Zone) (zk : ZoneKind) :
    (ix.removeZoneId id z).zoneIds? zk =
      if z.kind = zk then (ix.zoneIds? zk).map (eraseZoneId · id) else ix.zoneIds? zk := by
  cases z <;> cases zk <;> rfl

private theorem removeZoneId_eventsValid (ix : StateIndex) (id : ObjectId) (z : Zone)
    (evs : Array GameEvent) :
    (ix.removeZoneId id z).EventsValid evs ↔ ix.EventsValid evs := by
  cases z <;> exact Iff.rfl

private theorem list_nodup_getElem_inj {α : Type} :
    ∀ {l : List α}, l.Nodup → ∀ {i j : Nat} (hi : i < l.length) (hj : j < l.length),
      l[i] = l[j] → i = j
  | [], _, _, _, hi, _, _ => by cases hi
  | a :: t, hnd, 0, 0, _, _, _ => rfl
  | a :: t, hnd, 0, j + 1, _, hj, heq => by
    obtain ⟨hnot, _⟩ := List.nodup_cons.mp hnd
    have hmem : a ∈ t := by
      change a = t[j]'(Nat.lt_of_succ_lt_succ hj) at heq
      rw [heq]
      exact List.getElem_mem _
    exact absurd hmem hnot
  | a :: t, hnd, i + 1, 0, hi, _, heq => by
    obtain ⟨hnot, _⟩ := List.nodup_cons.mp hnd
    have hmem : a ∈ t := by
      change t[i]'(Nat.lt_of_succ_lt_succ hi) = a at heq
      rw [← heq]
      exact List.getElem_mem _
    exact absurd hmem hnot
  | a :: t, hnd, i + 1, j + 1, hi, hj, heq => by
    obtain ⟨_, hnd'⟩ := List.nodup_cons.mp hnd
    exact congrArg Nat.succ (list_nodup_getElem_inj hnd' (Nat.lt_of_succ_lt_succ hi)
      (Nat.lt_of_succ_lt_succ hj) heq)

private theorem eraseZoneId_spec (arr : Array ObjectId) (id : ObjectId)
    (hnodup : arr.toList.Nodup) :
    (eraseZoneId arr id).toList.Nodup ∧
    ∀ x : ObjectId, x ∈ eraseZoneId arr id ↔ x ∈ arr ∧ x ≠ id := by
  unfold eraseZoneId
  split
  · rename_i i hfind
    rcases Array.findIdx?_eq_some_iff_getElem.mp hfind with ⟨hi, hbeq, _⟩
    have hid : arr[i] = id := eq_of_beq hbeq
    have hiList : i < arr.toList.length := by simpa using hi
    refine ⟨?_, ?_⟩
    · rw [Array.toList_eraseIdx]
      exact hnodup.eraseIdx i
    · intro x
      constructor
      · intro hx
        obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hx
        simp only [Array.size_eraseIdx] at hj
        rw [Array.getElem_eraseIdx]
        split
        · rename_i hlt
          refine ⟨Array.getElem_mem (by omega), fun heq => ?_⟩
          have h1 : arr.toList[j]'(by simpa using (by omega : j < arr.size)) =
              arr.toList[i]'hiList := by
            simpa [hid] using heq
          have := list_nodup_getElem_inj hnodup _ _ h1
          omega
        · rename_i hge
          refine ⟨Array.getElem_mem (by omega), fun heq => ?_⟩
          have h1 : arr.toList[j + 1]'(by simpa using (by omega : j + 1 < arr.size)) =
              arr.toList[i]'hiList := by
            simpa [hid] using heq
          have := list_nodup_getElem_inj hnodup _ _ h1
          omega
      · rintro ⟨hx, hne⟩
        obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hx
        have hji : j ≠ i := fun h => hne (by subst h; exact hid)
        rw [Array.mem_iff_getElem]
        by_cases hlt : j < i
        · refine ⟨j, by simp only [Array.size_eraseIdx]; omega, ?_⟩
          rw [Array.getElem_eraseIdx]
          simp [hlt]
        · refine ⟨j - 1, by simp only [Array.size_eraseIdx]; omega, ?_⟩
          rw [Array.getElem_eraseIdx]
          have hnot : ¬ (j - 1 < i) := by omega
          have hadd : j - 1 + 1 = j := by omega
          simp [hnot, hadd]
  · rename_i hnone
    refine ⟨hnodup, fun x => ⟨fun hx => ⟨hx, fun heq => ?_⟩, fun h => h.1⟩⟩
    subst heq
    obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hx
    have hfalse := Array.findIdx?_eq_none_iff.mp hnone arr[j] (Array.getElem_mem hj)
    simp at hfalse

private theorem array_push_nodup {α : Type} {arr : Array α} {a : α}
    (hnodup : arr.toList.Nodup) (hnot : a ∉ arr) :
    (arr.push a).toList.Nodup := by
  rw [Array.toList_push]
  exact List.nodup_append.mpr ⟨hnodup, List.pairwise_singleton _ a, fun x hx y hy => by
    simp only [List.mem_singleton] at hy
    subst hy
    intro hEq
    subst hEq
    exact hnot (Array.mem_toList_iff.mp hx)⟩

theorem empty_objectsValid : ({} : StateIndex).ObjectsValid #[] := by
  refine ⟨rfl, fun id => ?_, fun zk ids hzk => ?_⟩
  · unfold findObjIdx?
    dsimp only
    split
    · simp
    · change (Std.HashMap.emptyWithCapacity : Std.HashMap ObjectId Nat)[id]? = (#[] : Array GameObject).findIdx? _
      simp
  · cases zk <;> simp [zoneIds?] at hzk
    all_goals subst hzk; exact ⟨List.nodup_nil, fun id => by simp⟩

theorem empty_eventsValid : ({} : StateIndex).EventsValid #[] := by
  refine ⟨rfl, (fun _ _ hi _ _ => by cases hi), fun _ => ?_⟩
  refine ⟨(fun _ _ hi _ _ => by cases hi), (fun _ hi => by cases hi), (fun hne => by cases hne), fun t => ?_⟩
  simp [turnRangeFor]

theorem empty_valid : ({} : StateIndex).Valid #[] #[] :=
  ⟨empty_objectsValid, empty_eventsValid⟩

theorem recordInsert_valid {ix : StateIndex} {objs : Array GameObject} {o : GameObject} {idx : Nat}
    (hval : ix.ObjectsValid objs) (hdist : Game.DistinctObjectIds objs)
    (hfresh : ∀ x ∈ objs, x.id ≠ o.id) (hidx : idx = ix.objCount) :
    (ix.recordInsert o idx hidx).ObjectsValid (objs.push o) := by
  obtain ⟨hcnt, hfind, hzones⟩ := hval
  have hidxEq : idx = objs.size := hidx.trans hcnt
  have hdist' : Game.DistinctObjectIds (objs.push o) := hdist.push hfresh
  refine ⟨by simp [recordInsert, hidxEq], ?_, ?_⟩
  · intro q
    have hrf : (ix.recordInsert o idx hidx).findObjIdx? q =
        if q = o.id then some idx else ix.findObjIdx? q := by
      change ((ix.setObjIdx o.id (some idx)).addZoneId o.id o.zone).findObjIdx? q = _
      rw [addZoneId_findObjIdx?, setObjIdx_findObjIdx?]
    rw [hrf]
    by_cases hq : q = o.id
    · subst hq
      simp only [↓reduceIte]
      symm
      rw [hdist'.findIdx?_eq_some_iff]
      exact ⟨by simp [hidxEq], by simp [hidxEq]⟩
    · simp only [hq, ↓reduceIte, hfind q]
      cases hf : objs.findIdx? (·.id == q) with
      | none =>
        symm
        rw [hdist'.findIdx?_eq_none_iff]
        intro x hx
        rcases Array.mem_push.mp hx with hmem | rfl
        · exact (hdist.findIdx?_eq_none_iff q).mp hf x hmem
        · exact Ne.symm hq
      | some i =>
        obtain ⟨hi, hid⟩ := (hdist.findIdx?_eq_some_iff q i).mp hf
        symm
        rw [hdist'.findIdx?_eq_some_iff]
        exact ⟨by simp; omega, by simp [Array.getElem_push_lt hi, hid]⟩
  · intro zk ids hzk
    simp only [recordInsert] at hzk
    have hzk' : ((ix.setObjIdx o.id (some idx)).addZoneId o.id o.zone).zoneIds? zk = some ids := hzk
    rw [addZoneId_zoneIds?, setObjIdx_zoneIds?] at hzk'
    by_cases hkind : o.zone.kind = zk
    · simp only [hkind, ↓reduceIte] at hzk'
      cases hprev : ix.zoneIds? zk with
      | none => simp [hprev] at hzk'
      | some prevIds =>
        simp only [hprev, Option.map_some, Option.some.injEq] at hzk'
        subst hzk'
        obtain ⟨hnodup, hmem⟩ := hzones zk prevIds hprev
        have hnot : o.id ∉ prevIds := by
          intro hin
          obtain ⟨x, hx, hxid, _⟩ := (hmem o.id).mp hin
          exact hfresh x hx hxid
        refine ⟨array_push_nodup hnodup hnot, fun id => ?_⟩
        rw [Array.mem_push, hmem]
        constructor
        · rintro (⟨x, hx, rfl, hzkx⟩ | rfl)
          · exact ⟨x, Array.mem_push_of_mem o hx, rfl, hzkx⟩
          · exact ⟨o, Array.mem_push_self, rfl, hkind⟩
        · rintro ⟨x, hx, rfl, hzkx⟩
          rcases Array.mem_push.mp hx with hxm | rfl
          · exact Or.inl ⟨x, hxm, rfl, hzkx⟩
          · exact Or.inr rfl
    · simp only [hkind, ↓reduceIte] at hzk'
      obtain ⟨hnodup, hmem⟩ := hzones zk ids hzk'
      refine ⟨hnodup, fun id => ?_⟩
      rw [hmem]
      constructor
      · rintro ⟨x, hx, rfl, hzkx⟩
        exact ⟨x, Array.mem_push_of_mem o hx, rfl, hzkx⟩
      · rintro ⟨x, hx, rfl, hzkx⟩
        rcases Array.mem_push.mp hx with hxm | rfl
        · exact ⟨x, hxm, rfl, hzkx⟩
        · exact absurd hzkx hkind

theorem recordInsert_preserves_eventsValid (ix : StateIndex) (o : GameObject) (idx : Nat)
    (hidx : idx = ix.objCount) (evs : Array GameEvent) :
    (ix.recordInsert o idx hidx).EventsValid evs ↔ ix.EventsValid evs := by
  unfold recordInsert
  change ((ix.setObjIdx o.id (some idx)).addZoneId o.id o.zone).EventsValid evs ↔ ix.EventsValid evs
  rw [addZoneId_eventsValid, setObjIdx_eventsValid]

theorem recordReplace_valid {ix : StateIndex} {objs : Array GameObject} {oldObj newObj : GameObject}
    {idx : Nat} (hval : ix.ObjectsValid objs) (hdist : Game.DistinctObjectIds objs)
    (hi : idx < objs.size) (hold : objs[idx] = oldObj)
    (hfresh : ∀ (j : Nat) (hj : j < objs.size), j ≠ idx → objs[j].id ≠ newObj.id) :
    (ix.recordReplace oldObj newObj idx).ObjectsValid (objs.set idx newObj hi) := by
  obtain ⟨hcnt, hfind, hzones⟩ := hval
  have hdist' : Game.DistinctObjectIds (objs.set idx newObj hi) := hdist.set hi hfresh
  let ix1 :=
    if oldObj.id == newObj.id then ix
    else (ix.setObjIdx oldObj.id none).setObjIdx newObj.id (some idx)
  have hix1_cnt : ix1.objCount = objs.size := by
    dsimp only [ix1]; split
    · exact hcnt
    · simp only [setObjIdx_objCount, hcnt]
  have hix1_find : ∀ q, ix1.findObjIdx? q = (objs.set idx newObj hi).findIdx? (·.id == q) := by
    intro q
    dsimp only [ix1]
    split
    · rename_i hsame
      have hsame' : oldObj.id = newObj.id := eq_of_beq hsame
      rw [hfind q]
      cases hf : objs.findIdx? (·.id == q) with
      | none =>
        symm
        rw [hdist'.findIdx?_eq_none_iff]
        intro x hx
        obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hx
        simp only [Array.size_set] at hj
        by_cases hji : idx = j
        · subst hji
          simp only [Array.getElem_set_self, ← hsame', ← hold]
          exact (hdist.findIdx?_eq_none_iff q).mp hf objs[idx] (Array.getElem_mem hi)
        · simp only [Array.getElem_set, hji, ↓reduceIte]
          exact (hdist.findIdx?_eq_none_iff q).mp hf objs[j] (Array.getElem_mem hj)
      | some j =>
        obtain ⟨hj, hqid⟩ := (hdist.findIdx?_eq_some_iff q j).mp hf
        symm
        rw [hdist'.findIdx?_eq_some_iff]
        refine ⟨by simp [hj], ?_⟩
        by_cases hji : idx = j
        · subst hji
          simp only [Array.getElem_set_self, ← hsame', ← hold, hqid]
        · simp only [Array.getElem_set, hji, ↓reduceIte, hqid]
    · rename_i hne
      have hne' : oldObj.id ≠ newObj.id := by simpa using hne
      rw [setObjIdx_findObjIdx?, setObjIdx_findObjIdx?]
      by_cases hqNew : q = newObj.id
      · subst hqNew
        simp only [↓reduceIte]
        symm
        rw [hdist'.findIdx?_eq_some_iff]
        exact ⟨by simp [hi], by simp⟩
      · simp only [hqNew, ↓reduceIte]
        by_cases hqOld : q = oldObj.id
        · subst hqOld
          simp only [↓reduceIte]
          symm
          rw [hdist'.findIdx?_eq_none_iff]
          intro x hx
          obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hx
          simp only [Array.size_set] at hj
          by_cases hji : idx = j
          · subst hji
            simp only [Array.getElem_set_self]
            exact Ne.symm hne'
          · simp only [Array.getElem_set, hji, ↓reduceIte]
            intro heq
            have : j = idx := hdist j idx hj hi (heq.trans (congrArg GameObject.id hold).symm)
            exact hji this.symm
        · simp only [hqOld, ↓reduceIte]; rw [hfind q]
          cases hf : objs.findIdx? (·.id == q) with
          | none =>
            symm
            rw [hdist'.findIdx?_eq_none_iff]
            intro x hx
            obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hx
            simp only [Array.size_set] at hj
            by_cases hji : idx = j
            · subst hji; simp only [Array.getElem_set_self]; exact Ne.symm hqNew
            · simp only [Array.getElem_set, hji, ↓reduceIte]
              exact (hdist.findIdx?_eq_none_iff q).mp hf objs[j] (Array.getElem_mem hj)
          | some j =>
            obtain ⟨hj, hqid⟩ := (hdist.findIdx?_eq_some_iff q j).mp hf
            have hji : idx ≠ j := fun h => hqOld (by subst h; rw [← hold]; exact hqid.symm)
            symm
            rw [hdist'.findIdx?_eq_some_iff]
            exact ⟨by simp [hj], by simp [Array.getElem_set, hji, ↓reduceIte, hqid]⟩
  have hix1_zones : ∀ zk, ix1.zoneIds? zk = ix.zoneIds? zk := by
    intro zk
    dsimp only [ix1]
    split
    · rfl
    · simp only [setObjIdx_zoneIds?]
  unfold recordReplace
  change (if oldObj.id == newObj.id && oldObj.zone == newObj.zone then ix1
    else (ix1.removeZoneId oldObj.id oldObj.zone).addZoneId newObj.id newObj.zone).ObjectsValid
      (objs.set idx newObj hi)
  split
  · rename_i hsame
    simp only [Bool.and_eq_true] at hsame
    have hidEq : oldObj.id = newObj.id := eq_of_beq hsame.1
    have hzoneEq : oldObj.zone = newObj.zone := eq_of_beq hsame.2
    refine ⟨by simp [hix1_cnt], hix1_find, fun zk ids hzk => ?_⟩
    rw [hix1_zones] at hzk
    obtain ⟨hnodup, hmem⟩ := hzones zk ids hzk
    refine ⟨hnodup, fun id => ?_⟩
    rw [hmem]
    constructor
    · rintro ⟨x, hx, rfl, hzkx⟩
      obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hx
      by_cases hji : idx = j
      · subst hji
        refine ⟨newObj, ?_, by rw [hold]; exact hidEq.symm, by rw [← hzoneEq, ← hold]; exact hzkx⟩
        rw [Array.mem_iff_getElem]
        exact ⟨idx, by simp [hi], by simp⟩
      · refine ⟨objs[j], ?_, rfl, hzkx⟩
        rw [Array.mem_iff_getElem]
        exact ⟨j, by simp [hj], by simp [Array.getElem_set, hji, ↓reduceIte]⟩
    · rintro ⟨x, hx, rfl, hzkx⟩
      obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hx
      simp only [Array.size_set] at hj
      by_cases hji : idx = j
      · subst hji
        simp only [Array.getElem_set_self] at hzkx ⊢
        exact ⟨oldObj, hold ▸ Array.getElem_mem hi, hidEq, hzoneEq.symm ▸ hzkx⟩
      · simp only [Array.getElem_set, hji, ↓reduceIte] at hzkx ⊢
        exact ⟨objs[j], Array.getElem_mem hj, rfl, hzkx⟩
  · refine ⟨?_, ?_, ?_⟩
    · have hrc : ((ix1.removeZoneId oldObj.id oldObj.zone).addZoneId newObj.id newObj.zone).objCount = ix1.objCount := by
        cases oldObj.zone <;> cases newObj.zone <;> rfl
      simp [hrc, hix1_cnt]
    · intro q
      rw [addZoneId_findObjIdx?, removeZoneId_findObjIdx?, hix1_find q]
    · intro zk ids hzk
      -- Step 1: characterize `ix2 := ix1.removeZoneId oldObj.id oldObj.zone`
      let ix2 := ix1.removeZoneId oldObj.id oldObj.zone
      have hix2_spec : ∀ zk' ids', ix2.zoneIds? zk' = some ids' →
          ids'.toList.Nodup ∧
          ∀ id, id ∈ ids' ↔ ∃ (j : Nat) (hj : j < objs.size), j ≠ idx ∧ objs[j].id = id ∧ objs[j].zone.kind = zk' := by
        intro zk' ids' hzk'
        dsimp only [ix2] at hzk'
        rw [removeZoneId_zoneIds?, hix1_zones] at hzk'
        by_cases hok : oldObj.zone.kind = zk'
        · simp only [hok, ↓reduceIte] at hzk'
          cases hprev : ix.zoneIds? zk' with
          | none => simp [hprev] at hzk'
          | some prevIds =>
            simp only [hprev, Option.map_some, Option.some.injEq] at hzk'
            subst hzk'
            obtain ⟨hnodup, hmem⟩ := hzones zk' prevIds hprev
            obtain ⟨hnodup', hmem'⟩ := eraseZoneId_spec prevIds oldObj.id hnodup
            refine ⟨hnodup', fun id => ?_⟩
            rw [hmem', hmem]
            constructor
            · rintro ⟨⟨x, hx, rfl, hzkx⟩, hne⟩
              obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hx
              exact ⟨j, hj, fun h => hne (by subst h; rw [hold]), rfl, hzkx⟩
            · rintro ⟨j, hj, hne, rfl, hzkx⟩
              refine ⟨⟨objs[j], Array.getElem_mem hj, rfl, hzkx⟩, fun heq => ?_⟩
              exact hne (hdist j idx hj hi (heq.trans (congrArg GameObject.id hold).symm))
        · simp only [hok, ↓reduceIte] at hzk'
          obtain ⟨hnodup, hmem⟩ := hzones zk' ids' hzk'
          refine ⟨hnodup, fun id => ?_⟩
          rw [hmem]
          constructor
          · rintro ⟨x, hx, rfl, hzkx⟩
            obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hx
            exact ⟨j, hj, fun h => hok (by subst h; rw [← hold]; exact hzkx), rfl, hzkx⟩
          · rintro ⟨j, hj, _, rfl, hzkx⟩
            exact ⟨objs[j], Array.getElem_mem hj, rfl, hzkx⟩
      -- Step 2: push `newObj.id` if `newObj.zone.kind = zk`
      change (ix2.addZoneId newObj.id newObj.zone).zoneIds? zk = some ids at hzk
      rw [addZoneId_zoneIds?] at hzk
      by_cases hnk : newObj.zone.kind = zk
      · simp only [hnk, ↓reduceIte] at hzk
        cases hprev : ix2.zoneIds? zk with
        | none => simp [hprev] at hzk
        | some prevIds =>
          simp only [hprev, Option.map_some, Option.some.injEq] at hzk
          subst hzk
          obtain ⟨hnodup, hmem⟩ := hix2_spec zk prevIds hprev
          have hnot : newObj.id ∉ prevIds := by
            intro hin
            obtain ⟨j, hj, hne, hqid, _⟩ := (hmem newObj.id).mp hin
            exact hfresh j hj hne hqid
          refine ⟨array_push_nodup hnodup hnot, fun id => ?_⟩
          rw [Array.mem_push, hmem]
          constructor
          · rintro (⟨j, hj, hne, rfl, hzkj⟩ | rfl)
            · refine ⟨objs[j], ?_, rfl, hzkj⟩
              rw [Array.mem_iff_getElem]
              exact ⟨j, by simp [hj], by simp [Array.getElem_set, (Ne.symm hne), ↓reduceIte]⟩
            · refine ⟨newObj, ?_, rfl, hnk⟩
              rw [Array.mem_iff_getElem]
              exact ⟨idx, by simp [hi], by simp⟩
          · rintro ⟨x, hx, rfl, hzkx⟩
            obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hx
            simp only [Array.size_set] at hj
            by_cases hji : idx = j
            · subst hji
              simp only [Array.getElem_set_self] at hzkx ⊢
              exact Or.inr trivial
            · simp only [Array.getElem_set, hji, ↓reduceIte] at hzkx ⊢
              exact Or.inl ⟨j, hj, Ne.symm hji, rfl, hzkx⟩
      · simp only [hnk, ↓reduceIte] at hzk
        obtain ⟨hnodup, hmem⟩ := hix2_spec zk ids hzk
        refine ⟨hnodup, fun id => ?_⟩
        rw [hmem]
        constructor
        · rintro ⟨j, hj, hne, rfl, hzkj⟩
          refine ⟨objs[j], ?_, rfl, hzkj⟩
          rw [Array.mem_iff_getElem]
          exact ⟨j, by simp [hj], by simp [Array.getElem_set, (Ne.symm hne), ↓reduceIte]⟩
        · rintro ⟨x, hx, rfl, hzkx⟩
          obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hx
          simp only [Array.size_set] at hj
          by_cases hji : idx = j
          · subst hji
            simp only [Array.getElem_set_self] at hzkx
            exact absurd hzkx hnk
          · simp only [Array.getElem_set, hji, ↓reduceIte] at hzkx ⊢
            exact ⟨j, hj, Ne.symm hji, rfl, hzkx⟩

theorem recordReplace_preserves_eventsValid (ix : StateIndex) (oldObj newObj : GameObject)
    (idx : Nat) (evs : Array GameEvent) :
    (ix.recordReplace oldObj newObj idx).EventsValid evs ↔ ix.EventsValid evs := by
  unfold recordReplace
  dsimp only
  split <;> split
  · exact Iff.rfl
  · rw [setObjIdx_eventsValid, setObjIdx_eventsValid]
  · rw [addZoneId_eventsValid, removeZoneId_eventsValid]
  · rw [addZoneId_eventsValid, removeZoneId_eventsValid, setObjIdx_eventsValid, setObjIdx_eventsValid]

private theorem recordRemoveLoop_props (cur : StateIndex) (objs' : Array GameObject) (j : Nat)
    (hdist : Game.DistinctObjectIds objs') :
    (recordRemoveLoop cur objs' j).objCount = objs'.size ∧
    (∀ zk, (recordRemoveLoop cur objs' j).zoneIds? zk = cur.zoneIds? zk) ∧
    (∀ evs, (recordRemoveLoop cur objs' j).EventsValid evs ↔ cur.EventsValid evs) ∧
    (∀ q : ObjectId,
      (recordRemoveLoop cur objs' j).findObjIdx? q =
        match objs'.findIdx? (·.id == q) with
        | some m => if j ≤ m then some m else cur.findObjIdx? q
        | none => cur.findObjIdx? q) := by
  unfold recordRemoveLoop
  split
  · rename_i hj
    have ih := recordRemoveLoop_props (cur.setObjIdx objs'[j].id (some j)) objs' (j + 1) hdist
    refine ⟨ih.1, ?_, ?_, ?_⟩
    · intro zk
      rw [ih.2.1 zk, setObjIdx_zoneIds?]
    · intro evs
      rw [ih.2.2.1 evs, setObjIdx_eventsValid]
    · intro q
      rw [ih.2.2.2 q]
      cases hf : objs'.findIdx? (·.id == q) with
      | none =>
        rw [setObjIdx_findObjIdx?]
        have hne : q ≠ objs'[j].id :=
          Ne.symm ((hdist.findIdx?_eq_none_iff q).mp hf objs'[j] (Array.getElem_mem hj))
        simp [hne]
      | some m =>
        obtain ⟨hm, hmid⟩ := (hdist.findIdx?_eq_some_iff q m).mp hf
        by_cases hjm : j = m
        · subst hjm
          have hnot : ¬ (j + 1 ≤ j) := by omega
          simp only [hnot, ↓reduceIte, Nat.le_refl, setObjIdx_findObjIdx?, hmid]
        · have hne : q ≠ objs'[j].id := fun h => hjm (hdist j m hj hm (h.symm.trans hmid.symm))
          by_cases hle : j ≤ m
          · have hle' : j + 1 ≤ m := by omega
            simp [hle, hle']
          · have hle' : ¬ (j + 1 ≤ m) := by omega
            simp [hle, hle', setObjIdx_findObjIdx?, hne]
  · rename_i hge
    refine ⟨rfl, fun _ => rfl, fun _ => Iff.rfl, fun q => ?_⟩
    cases hf : objs'.findIdx? (·.id == q) with
    | none => rfl
    | some m =>
      obtain ⟨hm, _⟩ := (hdist.findIdx?_eq_some_iff q m).mp hf
      have hnot : ¬ (j ≤ m) := by omega
      simp only [hnot, ↓reduceIte]
      rfl
termination_by objs'.size - j

theorem recordRemove_valid {ix : StateIndex} {objs : Array GameObject} {oldObj : GameObject}
    {k : Nat} (hval : ix.ObjectsValid objs) (hdist : Game.DistinctObjectIds objs)
    (hk : k < objs.size) (hold : objs[k] = oldObj) :
    (ix.recordRemove oldObj k (objs.eraseIdx k hk)).ObjectsValid (objs.eraseIdx k hk) := by
  obtain ⟨_, hfind, hzones⟩ := hval
  let objs' := objs.eraseIdx k hk
  have hdist' : Game.DistinctObjectIds objs' := hdist.eraseIdx hk
  let cur := (ix.setObjIdx oldObj.id none).removeZoneId oldObj.id oldObj.zone
  obtain ⟨hcnt, hcz, _, hcf⟩ := recordRemoveLoop_props cur objs' k hdist'
  refine ⟨hcnt, ?_, ?_⟩
  · intro q
    change (recordRemoveLoop cur objs' k).findObjIdx? q = objs'.findIdx? (·.id == q)
    rw [hcf q]
    cases hf : objs'.findIdx? (·.id == q) with
    | none =>
      dsimp only [cur]
      rw [removeZoneId_findObjIdx?, setObjIdx_findObjIdx?]
      by_cases hq : q = oldObj.id
      · simp [hq]
      · simp only [hq, ↓reduceIte]; rw [hfind q]
        rw [hdist.findIdx?_eq_none_iff]
        intro x hx
        obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hx
        by_cases hik : i = k
        · subst hik; rw [hold]; exact Ne.symm hq
        · have hmem' : objs[i] ∈ objs' := by
            rw [Array.mem_iff_getElem]
            by_cases hlt : i < k
            · refine ⟨i, by simp [objs']; omega, ?_⟩
              simp [objs', Array.getElem_eraseIdx, hlt]
            · refine ⟨i - 1, by simp [objs']; omega, ?_⟩
              have hnot : ¬ (i - 1 < k) := by omega
              have hadd : i - 1 + 1 = i := by omega
              simp [objs', Array.getElem_eraseIdx, hnot, hadd]
          exact (hdist'.findIdx?_eq_none_iff q).mp hf objs[i] hmem'
    | some m =>
      by_cases hkm : k ≤ m
      · simp [hkm]
      · simp only [hkm, ↓reduceIte]
        obtain ⟨hm, hmid⟩ := (hdist'.findIdx?_eq_some_iff q m).mp hf
        have hlt : m < k := by omega
        have hmObj : m < objs.size := by omega
        have hmEq : objs[m].id = q := by
          have : objs'[m] = objs[m] := by simp [objs', Array.getElem_eraseIdx, hlt]
          rw [← this, hmid]
        have hne : q ≠ oldObj.id := by
          intro h
          have : m = k := hdist m k hmObj hk (hmEq.trans (h.trans (congrArg GameObject.id hold).symm))
          omega
        dsimp only [cur]
        rw [removeZoneId_findObjIdx?, setObjIdx_findObjIdx?]; simp only [hne, ↓reduceIte]; rw [hfind q]
        exact (hdist.findIdx?_eq_some_iff q m).mpr ⟨hmObj, hmEq⟩
  · intro zk ids hzk
    change (recordRemoveLoop cur objs' k).zoneIds? zk = some ids at hzk
    rw [hcz zk] at hzk
    dsimp only [cur] at hzk
    rw [removeZoneId_zoneIds?, setObjIdx_zoneIds?] at hzk
    by_cases hok : oldObj.zone.kind = zk
    · simp only [hok, ↓reduceIte] at hzk
      cases hprev : ix.zoneIds? zk with
      | none => simp [hprev] at hzk
      | some prevIds =>
        simp only [hprev, Option.map_some, Option.some.injEq] at hzk
        subst hzk
        obtain ⟨hnodup, hmem⟩ := hzones zk prevIds hprev
        obtain ⟨hnodup', hmem'⟩ := eraseZoneId_spec prevIds oldObj.id hnodup
        refine ⟨hnodup', fun id => ?_⟩
        rw [hmem', hmem]
        constructor
        · rintro ⟨⟨x, hx, rfl, hzkx⟩, hne⟩
          obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hx
          have hik : i ≠ k := fun h => hne (by subst h; rw [hold])
          refine ⟨objs[i], ?_, rfl, hzkx⟩
          rw [Array.mem_iff_getElem]
          by_cases hlt : i < k
          · exact ⟨i, by simp; omega, by simp [Array.getElem_eraseIdx, hlt]⟩
          · have hnot : ¬ (i - 1 < k) := by omega
            have hadd : i - 1 + 1 = i := by omega
            exact ⟨i - 1, by simp; omega, by simp [Array.getElem_eraseIdx, hnot, hadd]⟩
        · rintro ⟨x, hx, rfl, hzkx⟩
          obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hx
          simp only [Array.size_eraseIdx] at hj
          rw [Array.getElem_eraseIdx] at hzkx ⊢
          by_cases hlt : j < k
          · simp only [hlt, ↓reduceDIte] at hzkx ⊢
            refine ⟨⟨objs[j], Array.getElem_mem (by omega), rfl, hzkx⟩, fun heq => ?_⟩
            have := hdist j k (by omega) hk (heq.trans (congrArg GameObject.id hold).symm); omega
          · simp only [hlt, ↓reduceDIte] at hzkx ⊢
            refine ⟨⟨objs[j + 1], Array.getElem_mem (by omega), rfl, hzkx⟩, fun heq => ?_⟩
            have := hdist (j + 1) k (by omega) hk (heq.trans (congrArg GameObject.id hold).symm); omega
    · simp only [hok, ↓reduceIte] at hzk
      obtain ⟨hnodup, hmem⟩ := hzones zk ids hzk
      refine ⟨hnodup, fun id => ?_⟩
      rw [hmem]
      constructor
      · rintro ⟨x, hx, rfl, hzkx⟩
        obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hx
        have hik : i ≠ k := fun h => hok (by subst h; rw [← hold]; exact hzkx)
        refine ⟨objs[i], ?_, rfl, hzkx⟩
        rw [Array.mem_iff_getElem]
        by_cases hlt : i < k
        · exact ⟨i, by simp; omega, by simp [Array.getElem_eraseIdx, hlt]⟩
        · have hnot : ¬ (i - 1 < k) := by omega
          have hadd : i - 1 + 1 = i := by omega
          exact ⟨i - 1, by simp; omega, by simp [Array.getElem_eraseIdx, hnot, hadd]⟩
      · rintro ⟨x, hx, rfl, hzkx⟩
        obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hx
        simp only [Array.size_eraseIdx] at hj
        rw [Array.getElem_eraseIdx] at hzkx ⊢
        by_cases hlt : j < k
        · simp only [hlt, ↓reduceDIte] at hzkx ⊢
          exact ⟨objs[j], Array.getElem_mem (by omega), rfl, hzkx⟩
        · simp only [hlt, ↓reduceDIte] at hzkx ⊢
          exact ⟨objs[j + 1], Array.getElem_mem (by omega), rfl, hzkx⟩

private theorem recordRemoveLoop_eventsValid (cur : StateIndex) (objs' : Array GameObject)
    (j : Nat) (evs : Array GameEvent) :
    (recordRemoveLoop cur objs' j).EventsValid evs ↔ cur.EventsValid evs := by
  unfold recordRemoveLoop
  split
  · rw [recordRemoveLoop_eventsValid _ objs' (j + 1) evs, setObjIdx_eventsValid]
  · exact Iff.rfl
termination_by objs'.size - j

theorem recordRemove_preserves_eventsValid (ix : StateIndex) (oldObj : GameObject)
    (k : Nat) (objs' : Array GameObject) (evs : Array GameEvent) :
    (ix.recordRemove oldObj k objs').EventsValid evs ↔ ix.EventsValid evs := by
  unfold recordRemove
  rw [recordRemoveLoop_eventsValid, removeZoneId_eventsValid, setObjIdx_eventsValid]

private def zoneArrFor (bf stk ex cmd ant out : Array ObjectId) : ZoneKind → Option (Array ObjectId)
  | .battlefield => some bf
  | .stack => some stk
  | .exile => some ex
  | .command => some cmd
  | .ante => some ant
  | .outside => some out
  | .library | .hand | .graveyard => none

private theorem rebuildObjectsLoop_valid (ix : StateIndex) (objs : Array GameObject)
    (hdist : Game.DistinctObjectIds objs)
    (i : Nat) (hi_le : i ≤ objs.size)
    (slots : Array Nat) (overflow : Std.HashMap ObjectId Nat)
    (bf stk ex cmd ant out : Array ObjectId)
    (hmax : ∀ k (hk : k < objs.size), objs[k].id.raw < stateIndexSlotCap → objs[k].id.raw < slots.size)
    (hslots : ∀ (id : ObjectId), id.raw < stateIndexSlotCap →
      (let v := slots[id.raw]?.getD 0; if v == 0 then none else some (v - 1)) =
        (objs.extract 0 i).findIdx? (·.id == id))
    (hover : ∀ (id : ObjectId), ¬ (id.raw < stateIndexSlotCap) →
      overflow.get? id = (objs.extract 0 i).findIdx? (·.id == id))
    (hz : ∀ (zk : ZoneKind) (ids : Array ObjectId),
      zoneArrFor bf stk ex cmd ant out zk = some ids →
      ids.toList.Nodup ∧
      ∀ id : ObjectId, id ∈ ids ↔ ∃ (m : Nat) (hm : m < i), (objs[m]'(by omega)).id = id ∧ (objs[m]'(by omega)).zone.kind = zk) :
    (rebuildObjectsLoop ix objs i slots overflow bf stk ex cmd ant out hmax).ObjectsValid objs := by
  have hdist_pref : ∀ (n : Nat), n ≤ objs.size → Game.DistinctObjectIds (objs.extract 0 n) := by
    intro n hn a b ha hb heq
    simp only [Array.size_extract, Nat.sub_zero, Nat.min_eq_left hn] at ha hb
    simp only [Array.getElem_extract, Nat.zero_add] at heq
    exact hdist a b (by omega) (by omega) heq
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
    have hpref_next : ∀ (id : ObjectId),
        (objs.extract 0 (i + 1)).findIdx? (·.id == id) =
          if id = o.id then some i else (objs.extract 0 i).findIdx? (·.id == id) := by
      intro id
      have hd1 := hdist_pref (i + 1) (by omega)
      have hd0 := hdist_pref i hi_le
      by_cases hid : id = o.id
      · subst hid
        simp only [↓reduceIte]
        rw [hd1.findIdx?_eq_some_iff]
        refine ⟨by simp; omega, by simp [o]⟩
      · simp only [hid, ↓reduceIte]
        cases hf : (objs.extract 0 i).findIdx? (·.id == id) with
        | none =>
          rw [hd1.findIdx?_eq_none_iff]
          intro x hx
          obtain ⟨m, hm, rfl⟩ := Array.mem_iff_getElem.mp hx
          simp only [Array.size_extract, Nat.sub_zero, Nat.min_eq_left (by omega : i + 1 ≤ objs.size)] at hm
          simp only [Array.getElem_extract, Nat.zero_add]
          by_cases hmi : m = i
          · subst hmi; exact Ne.symm hid
          · have hmem0 : objs[m]'(by omega) ∈ objs.extract 0 i := by
              rw [Array.mem_iff_getElem]
              exact ⟨m, by simp [Nat.min_eq_left hi_le]; omega, by simp⟩
            exact (hd0.findIdx?_eq_none_iff id).mp hf _ hmem0
        | some m =>
          obtain ⟨hm, hmid⟩ := (hd0.findIdx?_eq_some_iff id m).mp hf
          simp only [Array.size_extract, Nat.sub_zero, Nat.min_eq_left hi_le] at hm
          simp only [Array.getElem_extract, Nat.zero_add] at hmid
          rw [hd1.findIdx?_eq_some_iff]
          exact ⟨by simp [Nat.min_eq_left (by omega : i + 1 ≤ objs.size)]; omega, by simp [hmid]⟩
    have hslots' : ∀ (id : ObjectId), id.raw < stateIndexSlotCap →
        (let v := slots'[id.raw]?.getD 0; if v == 0 then none else some (v - 1)) =
          (objs.extract 0 (i + 1)).findIdx? (·.id == id) := by
      intro id hcap
      rw [hpref_next id]
      dsimp only [slots']
      split
      · rename_i hocap
        by_cases hid : id = o.id
        · subst hid
          simp
        · have hraw : id.raw ≠ o.id.raw := fun h => hid (objectId_eq_of_raw h)
          simp only [hid, ↓reduceIte]
          rw [Array.getElem?_set_ne (hmax i hi hocap) (Ne.symm hraw)]
          exact hslots id hcap
      · rename_i hocap
        have hid : id ≠ o.id := fun h => hocap (h ▸ hcap)
        simp only [hid, ↓reduceIte]
        exact hslots id hcap
    have hover' : ∀ (id : ObjectId), ¬ (id.raw < stateIndexSlotCap) →
        overflow'.get? id = (objs.extract 0 (i + 1)).findIdx? (·.id == id) := by
      intro id hcap
      rw [hpref_next id]
      dsimp only [overflow']
      split
      · rename_i hocap
        have hid : id ≠ o.id := fun h => hcap (h ▸ hocap)
        simp only [hid, ↓reduceIte]
        exact hover id hcap
      · rename_i hocap
        change (overflow.insert o.id i)[id]? = _
        rw [Std.HashMap.getElem?_insert]
        by_cases hid : id = o.id
        · subst hid; simp
        · have hne : (o.id == id) = false := beq_eq_false_iff_ne.mpr (Ne.symm hid)
          simp only [hne, Bool.false_eq_true, ↓reduceIte, hid]
          exact hover id hcap
    have hnotPrev : ∀ zk ids, zoneArrFor bf stk ex cmd ant out zk = some ids → o.id ∉ ids := by
      intro zk ids hzk hin
      obtain ⟨_, hmem⟩ := hz zk ids hzk
      obtain ⟨m, hm, hmid, _⟩ := (hmem o.id).mp hin
      have := hdist m i (by omega) hi hmid
      omega
    have hzPush : ∀ (bf' stk' ex' cmd' ant' out' : Array ObjectId),
        (∀ zk, zoneArrFor bf' stk' ex' cmd' ant' out' zk =
          if o.zone.kind = zk then (zoneArrFor bf stk ex cmd ant out zk).map (·.push o.id)
          else zoneArrFor bf stk ex cmd ant out zk) →
        ∀ (zk : ZoneKind) (ids : Array ObjectId),
          zoneArrFor bf' stk' ex' cmd' ant' out' zk = some ids →
          ids.toList.Nodup ∧
          ∀ id : ObjectId, id ∈ ids ↔ ∃ (m : Nat) (hm : m < i + 1), (objs[m]'(by omega)).id = id ∧ (objs[m]'(by omega)).zone.kind = zk := by
      intro bf' stk' ex' cmd' ant' out' heq zk ids hzk
      rw [heq zk] at hzk
      by_cases hkind : o.zone.kind = zk
      · simp only [hkind, ↓reduceIte] at hzk
        cases hprev : zoneArrFor bf stk ex cmd ant out zk with
        | none => simp [hprev] at hzk
        | some prevIds =>
          simp only [hprev, Option.map_some, Option.some.injEq] at hzk
          subst hzk
          obtain ⟨hnodup, hmem⟩ := hz zk prevIds hprev
          refine ⟨array_push_nodup hnodup (hnotPrev zk prevIds hprev), fun id => ?_⟩
          rw [Array.mem_push, hmem]
          constructor
          · rintro (⟨m, hm, hmid, hmz⟩ | rfl)
            · exact ⟨m, by omega, hmid, hmz⟩
            · exact ⟨i, by omega, rfl, hkind⟩
          · rintro ⟨m, hm, hmid, hmz⟩
            by_cases hmi : m = i
            · subst hmi; exact Or.inr hmid.symm
            · exact Or.inl ⟨m, by omega, hmid, hmz⟩
      · simp only [hkind, ↓reduceIte] at hzk
        obtain ⟨hnodup, hmem⟩ := hz zk ids hzk
        refine ⟨hnodup, fun id => ?_⟩
        rw [hmem]
        constructor
        · rintro ⟨m, hm, hmid, hmz⟩
          exact ⟨m, by omega, hmid, hmz⟩
        · rintro ⟨m, hm, hmid, hmz⟩
          by_cases hmi : m = i
          · subst hmi; exact absurd hmz hkind
          · exact ⟨m, by omega, hmid, hmz⟩
    cases hoz : o.zone <;>
      exact rebuildObjectsLoop_valid ix objs hdist (i + 1) (by omega) slots' overflow' _ _ _ _ _ _ _
        hslots' hover' (hzPush _ _ _ _ _ _ (fun zk => by cases zk <;> simp [o, zoneArrFor, hoz, Zone.kind]))
  · rename_i hge
    have hieq : i = objs.size := by omega
    subst hieq
    have hex : objs.extract 0 objs.size = objs := by simp
    refine ⟨rfl, ?_, ?_⟩
    · intro id
      by_cases hcap : id.raw < stateIndexSlotCap
      · rw [findObjIdx?_of_lt_cap _ id hcap]
        simpa [hex] using hslots id hcap
      · unfold findObjIdx?
        simp only [hcap, ↓reduceIte]
        simpa [hex] using hover id hcap
    · intro zk ids hzk
      obtain ⟨hnodup, hmem⟩ := hz zk ids hzk
      refine ⟨hnodup, fun id => ?_⟩
      rw [hmem]
      constructor
      · rintro ⟨m, hm, hmid, hmz⟩
        exact ⟨objs[m], Array.getElem_mem hm, hmid, hmz⟩
      · rintro ⟨x, hx, rfl, hxz⟩
        obtain ⟨m, hm, rfl⟩ := Array.mem_iff_getElem.mp hx
        exact ⟨m, hm, rfl, hxz⟩
termination_by objs.size - i

private theorem rebuildObjectsLoop_eventsValid (ix : StateIndex) (objs : Array GameObject)
    (i : Nat) (slots : Array Nat) (overflow : Std.HashMap ObjectId Nat)
    (bf stk ex cmd ant out : Array ObjectId)
    (hmax : ∀ k (hk : k < objs.size), objs[k].id.raw < stateIndexSlotCap → objs[k].id.raw < slots.size)
    (evs : Array GameEvent) :
    (rebuildObjectsLoop ix objs i slots overflow bf stk ex cmd ant out hmax).EventsValid evs ↔
      ix.EventsValid evs := by
  unfold rebuildObjectsLoop
  split
  · dsimp only
    cases objs[i].zone <;> exact rebuildObjectsLoop_eventsValid ..
  · exact Iff.rfl
termination_by objs.size - i

theorem rebuildObjects_valid (ix : StateIndex) (objs : Array GameObject)
    (hdist : Game.DistinctObjectIds objs) :
    (ix.rebuildObjects objs).ObjectsValid objs := by
  unfold rebuildObjects
  exact rebuildObjectsLoop_valid ix objs hdist 0 (Nat.zero_le _)
    (Array.replicate (maxSlotCap objs) 0) {} #[] #[] #[] #[] #[] #[] _
    (fun id _ => by
      have hex : objs.extract 0 0 = #[] := by simp
      rw [hex]
      by_cases hlt : id.raw < (Array.replicate (maxSlotCap objs) 0).size
      · simp [Array.getElem?_eq_getElem hlt]
      · simp [Array.getElem?_eq_none (Nat.le_of_not_lt hlt)])
    (fun id _ => by
      have hex : objs.extract 0 0 = #[] := by simp
      rw [hex]
      change (Std.HashMap.emptyWithCapacity : Std.HashMap ObjectId Nat)[id]? = (#[] : Array GameObject).findIdx? _
      simp)
    (fun zk ids hzk => by
      cases zk <;> simp [zoneArrFor] at hzk
      all_goals subst hzk; exact ⟨List.nodup_nil, fun _ => by simp⟩)

theorem rebuildObjects_preserves_eventsValid (ix : StateIndex) (objs : Array GameObject)
    (evs : Array GameEvent) :
    (ix.rebuildObjects objs).EventsValid evs ↔ ix.EventsValid evs :=
  rebuildObjectsLoop_eventsValid ..

theorem objectsValid_of_set_same_id_zone {ix : StateIndex} {objs : Array GameObject}
    {i : Nat} {o : GameObject} (hval : ix.ObjectsValid objs)
    (hi : i < objs.size) (hid : objs[i].id = o.id) (hzone : objs[i].zone = o.zone) :
    ix.ObjectsValid (objs.set i o hi) := by
  obtain ⟨hcnt, hfind, hzones⟩ := hval
  refine ⟨by simp [hcnt], ?_, ?_⟩
  · intro id
    rw [hfind id]
    have hpred : ∀ (j : Nat) (hj : j < objs.size),
        ((objs.set i o hi)[j]'(by simp [hj])).id = objs[j].id := by
      intro j hj
      by_cases hij : i = j
      · subst hij; simp [hid]
      · simp [Array.getElem_set, hij, ↓reduceIte]
    cases hf : objs.findIdx? (·.id == id) with
    | none =>
      symm
      rw [Array.findIdx?_eq_none_iff]
      intro x hx
      obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hx
      simp only [Array.size_set] at hj
      rw [hpred j hj]
      exact Array.findIdx?_eq_none_iff.mp hf objs[j] (Array.getElem_mem hj)
    | some k =>
      rcases Array.findIdx?_eq_some_iff_getElem.mp hf with ⟨hk, hbk, hmin⟩
      symm
      rw [Array.findIdx?_eq_some_iff_getElem]
      refine ⟨by simp [hk], ?_, ?_⟩
      · rw [hpred k hk]; exact hbk
      · intro j hj
        rw [hpred j (Nat.lt_trans hj hk)]
        exact hmin j hj
  · intro zk ids hzk
    obtain ⟨hnodup, hmem⟩ := hzones zk ids hzk
    refine ⟨hnodup, fun id => ?_⟩
    rw [hmem]
    constructor
    · rintro ⟨x, hx, rfl, hzkx⟩
      obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hx
      by_cases hij : i = j
      · subst hij
        refine ⟨o, ?_, hid.symm, hzone ▸ hzkx⟩
        rw [Array.mem_iff_getElem]
        exact ⟨i, by simp [hi], by simp⟩
      · refine ⟨objs[j], ?_, rfl, hzkx⟩
        rw [Array.mem_iff_getElem]
        exact ⟨j, by simp [hj], by simp [Array.getElem_set, hij, ↓reduceIte]⟩
    · rintro ⟨x, hx, rfl, hzkx⟩
      obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hx
      simp only [Array.size_set] at hj
      by_cases hij : i = j
      · subst hij
        simp only [Array.getElem_set_self] at hzkx ⊢
        exact ⟨objs[i], Array.getElem_mem hi, hid, hzone.symm ▸ hzkx⟩
      · simp only [Array.getElem_set, hij, ↓reduceIte] at hzkx ⊢
        exact ⟨objs[j], Array.getElem_mem hj, rfl, hzkx⟩

theorem objectsValid_of_map_id_zone {ix : StateIndex} {objs : Array GameObject}
    {f : GameObject → GameObject} (hval : ix.ObjectsValid objs)
    (hf : ∀ o ∈ objs, (f o).id = o.id ∧ (f o).zone = o.zone) :
    ix.ObjectsValid (objs.map f) := by
  obtain ⟨hcnt, hfind, hzones⟩ := hval
  refine ⟨by simp [hcnt], ?_, ?_⟩
  · intro id
    rw [hfind id]
    cases h0 : objs.findIdx? (·.id == id) with
    | none =>
      symm
      rw [Array.findIdx?_eq_none_iff]
      intro x hx
      obtain ⟨o, ho, rfl⟩ := Array.mem_map.mp hx
      rw [(hf o ho).1]
      exact Array.findIdx?_eq_none_iff.mp h0 o ho
    | some k =>
      rcases Array.findIdx?_eq_some_iff_getElem.mp h0 with ⟨hk, hbk, hmin⟩
      symm
      rw [Array.findIdx?_eq_some_iff_getElem]
      refine ⟨by simp [hk], ?_, ?_⟩
      · simp only [Array.getElem_map, (hf objs[k] (Array.getElem_mem hk)).1, hbk]
      · intro j hj
        simp only [Array.getElem_map, (hf objs[j] (Array.getElem_mem (Nat.lt_trans hj hk))).1]
        exact hmin j hj
  · intro zk ids hzk
    obtain ⟨hnodup, hmem⟩ := hzones zk ids hzk
    refine ⟨hnodup, fun id => ?_⟩
    rw [hmem]
    constructor
    · rintro ⟨o, ho, rfl, hzkx⟩
      exact ⟨f o, Array.mem_map.mpr ⟨o, ho, rfl⟩, (hf o ho).1, by rw [(hf o ho).2]; exact hzkx⟩
    · rintro ⟨x, hx, rfl, hzkx⟩
      obtain ⟨o, ho, rfl⟩ := Array.mem_map.mp hx
      exact ⟨o, ho, (hf o ho).1.symm, by rw [← (hf o ho).2]; exact hzkx⟩

/-! ### `StateIndex` Event-Mutator Preservation -/

theorem clearEventCaches_valid (ix : StateIndex) : ix.clearEventCaches.EventsValid #[] := by
  refine ⟨rfl, (fun _ _ hi _ _ => by cases hi), fun _ => ?_⟩
  refine ⟨(fun _ _ hi _ _ => by cases hi), (fun _ hi => by cases hi), (fun hne => by cases hne), fun t => ?_⟩
  simp [clearEventCaches, turnRangeFor]

theorem clearEventCaches_preserves_objectsValid (ix : StateIndex) (objs : Array GameObject) :
    ix.clearEventCaches.ObjectsValid objs ↔ ix.ObjectsValid objs :=
  Iff.rfl

private theorem recordEvent_effectCreatedIdx? (ix : StateIndex) (e : GameEvent) (evIdx : Nat)
    (eid : EffectId) :
    (ix.recordEvent e evIdx).effectCreatedIdx? eid =
      match e.change with
      | .rules (.continuousEffect (.created eid0 _)) =>
        if eid = eid0 then some evIdx else ix.effectCreatedIdx? eid
      | _ => ix.effectCreatedIdx? eid := by
  let ix1 :=
    match e.change with
    | .rules (.continuousEffect (.created eid0 _)) =>
      let raw := eid0.raw
      if raw < stateIndexSlotCap then
        { ix with effectCreatedSlots := setSlot ix.effectCreatedSlots raw (evIdx + 1) }
      else
        { ix with effectCreatedOverflow := ix.effectCreatedOverflow.insert eid0 evIdx }
    | _ => ix
  have hsame : (ix.recordEvent e evIdx).effectCreatedIdx? eid = ix1.effectCreatedIdx? eid := by
    unfold recordEvent
    dsimp only [ix1]
    split
    · rfl
    · split
      · split <;> rfl
      · rfl
  rw [hsame]
  dsimp only [ix1]
  cases hch : e.change with
  | engine _ => rfl
  | rules r =>
    cases r with
    | continuousEffect ce =>
      cases ce with
      | expired _ _ => rfl
      | created eid0 spec =>
        dsimp only
        by_cases hcap0 : eid0.raw < stateIndexSlotCap
        · simp only [hcap0, ↓reduceIte]
          by_cases hcap : eid.raw < stateIndexSlotCap
          · rw [effectCreatedIdx?_of_lt_cap _ eid hcap, effectCreatedIdx?_of_lt_cap ix eid hcap]
            simp only [setSlot_get]
            by_cases heq : eid = eid0
            · subst heq; simp
            · have hraw : eid.raw ≠ eid0.raw := fun h => heq (by cases eid; cases eid0; exact congrArg EffectId.mk h)
              simp [heq, hraw]
          · have heq : eid ≠ eid0 := fun h => hcap (h ▸ hcap0)
            simp only [heq, ↓reduceIte]
            unfold effectCreatedIdx?
            simp [hcap]
        · simp only [hcap0, ↓reduceIte]
          by_cases hcap : eid.raw < stateIndexSlotCap
          · have heq : eid ≠ eid0 := fun h => hcap0 (h ▸ hcap)
            simp only [heq, ↓reduceIte]
            unfold effectCreatedIdx?
            simp [hcap]
          · unfold effectCreatedIdx?
            simp only [hcap, ↓reduceIte]
            change (ix.effectCreatedOverflow.insert eid0 evIdx)[eid]? = _
            rw [Std.HashMap.getElem?_insert]
            by_cases heq : eid = eid0
            · subst heq; simp
            · have hne : (eid0 == eid) = false := beq_eq_false_iff_ne.mpr (Ne.symm heq)
              simp [heq, hne]
    | _ => rfl

private theorem getElem_grow_set {α : Type} [Inhabited α] (arr : Array α) (t : Nat)
    (pad val : α) (hle : arr.size ≤ t) (u : Nat) :
    let grown := arr ++ Array.replicate (t + 1 - arr.size) pad
    let tr := grown.set t val (by simp [grown]; omega)
    (if hu : u < tr.size then tr[u] else pad) =
      if u = t then val
      else if hu0 : u < arr.size then arr[u]
      else pad := by
  intro grown tr
  have htrSz : tr.size = t + 1 := by simp [tr, grown]; omega
  by_cases hut : u = t
  · subst hut
    have hlt : u < tr.size := by omega
    simp only [hlt, ↓reduceDIte, tr, Array.getElem_set_self, ↓reduceIte]
  · simp only [hut, ↓reduceIte]
    by_cases hu0 : u < arr.size
    · have hlt : u < tr.size := by omega
      simp only [hlt, ↓reduceDIte, hu0, tr, Array.getElem_set, (Ne.symm hut), ↓reduceIte,
        grown, Array.getElem_append_left hu0]
    · simp only [hu0, ↓reduceDIte]
      by_cases hlt : u < tr.size
      · simp only [hlt, ↓reduceDIte, tr, Array.getElem_set, (Ne.symm hut), ↓reduceIte,
          grown, Array.getElem_append_right (Nat.le_of_not_lt hu0), Array.getElem_replicate]
      · simp [hlt]

theorem recordEvent_valid {ix : StateIndex} {evs : Array GameEvent} {e : GameEvent}
    (hval : ix.EventsValid evs) :
    (ix.recordEvent e evs.size).EventsValid (evs.push e) := by
  obtain ⟨hsz, heff, hmono⟩ := hval
  refine ⟨?_, ?_, ?_⟩
  · -- indexedEventsSize
    unfold recordEvent
    dsimp only
    split
    · rename_i h0
      have hz : evs.size = 0 := beq_iff_eq.mp h0
      simp [hz]
    · split
      · split <;> simp
      · simp
  · -- effectCreatedIdx?
    intro eid i hi hcr hlast
    rw [recordEvent_effectCreatedIdx?]
    simp only [Array.size_push] at hi
    by_cases hieq : i = evs.size
    · subst hieq
      simp only [Array.getElem_push_eq] at hcr
      rcases hcr with ⟨spec, hch⟩
      rw [hch]
      simp
    · have hilt : i < evs.size := by omega
      simp only [Array.getElem_push_lt hilt] at hcr
      have hnotlast : ¬ isEffectCreatedEvent eid e := by
        have := hlast evs.size (by simp) hilt
        simpa [Array.getElem_push_eq] using this
      have hprev : ix.effectCreatedIdx? eid = some i := by
        refine heff eid i hilt hcr (fun j hj hij => ?_)
        have := hlast j (by simp; omega) hij
        simpa [Array.getElem_push_lt hj] using this
      cases hch : e.change with
      | engine _ => exact hprev
      | rules r =>
        cases r with
        | continuousEffect ce =>
          cases ce with
          | expired _ _ => exact hprev
          | created eid0 spec =>
            have hne : eid ≠ eid0 := fun heq => hnotlast ⟨spec, heq ▸ hch⟩
            simp [hne, hprev]
        | _ => exact hprev
  · -- turnsMonotonic
    intro htm
    let ix1 :=
      match e.change with
      | .rules (.continuousEffect (.created eid _)) =>
        let raw := eid.raw
        if raw < stateIndexSlotCap then
          { ix with effectCreatedSlots := setSlot ix.effectCreatedSlots raw (evs.size + 1) }
        else
          { ix with effectCreatedOverflow := ix.effectCreatedOverflow.insert eid evs.size }
      | _ => ix
    have hix1_tm : ix1.turnsMonotonic = ix.turnsMonotonic := by
      dsimp only [ix1]; split
      · split <;> rfl
      · rfl
    have hix1_max : ix1.maxRecordedTurn = ix.maxRecordedTurn := by
      dsimp only [ix1]; split
      · split <;> rfl
      · rfl
    have hix1_tr : ix1.turnRanges = ix.turnRanges := by
      dsimp only [ix1]; split
      · split <;> rfl
      · rfl
    by_cases h0 : evs.size = 0
    · have hrec : ix.recordEvent e evs.size =
          { ix1 with
            turnRanges := (Array.replicate (e.turn + 1) (0, 0)).set e.turn (0, 1) (by simp)
            turnsMonotonic := true
            maxRecordedTurn := e.turn
            indexedEventsSize := 1 } := by
        unfold recordEvent
        dsimp only
        have h0b : (evs.size == 0) = true := beq_iff_eq.mpr h0
        simp only [h0b, ↓reduceIte]
        rfl
      rw [hrec]
      have hpushSz : (evs.push e).size = 1 := by simp [h0]
      have hpush0 : (evs.push e)[0]'(by omega) = e := by
        have h0' : 0 = evs.size := h0.symm
        simp [h0']
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro a b ha hb _
        have ha0 : a = 0 := by omega
        have hb0 : b = 0 := by omega
        subst ha0; subst hb0; exact Nat.le_refl _
      · intro a ha
        have ha0 : a = 0 := by omega
        subst ha0; simp [hpush0]
      · intro _
        simp [h0, hpush0]
      · intro u
        unfold turnRangeFor
        dsimp only
        by_cases hu : u = e.turn
        · subst hu
          have hlt : e.turn < ((Array.replicate (e.turn + 1) (0, 0)).set e.turn (0, 1) (by simp)).size := by simp
          simp only [hlt, ↓reduceDIte, Array.getElem_set_self]
          refine ⟨by omega, by omega, by omega, fun j => ?_⟩
          constructor
          · intro hj
            have hj0 : j = 0 := by omega
            subst hj0
            exact ⟨by omega, by simp [hpush0]⟩
          · rintro ⟨hj, _⟩; omega
        · by_cases hlt : u < ((Array.replicate (e.turn + 1) (0, 0)).set e.turn (0, 1) (by simp)).size
          · simp only [hlt, ↓reduceDIte, Array.getElem_set, Ne.symm hu, ↓reduceIte, Array.getElem_replicate]
            refine ⟨Nat.le_refl _, Nat.zero_le _, fun _ => trivial, fun j => ?_⟩
            constructor
            · intro hj; omega
            · rintro ⟨hj, hturn⟩
              have hj0 : j = 0 := by omega
              subst hj0
              rw [hpush0] at hturn
              exact absurd hturn.symm hu
          · simp only [hlt, ↓reduceDIte]
            refine ⟨Nat.le_refl _, Nat.zero_le _, fun _ => trivial, fun j => ?_⟩
            constructor
            · intro hj; omega
            · rintro ⟨hj, hturn⟩
              have hj0 : j = 0 := by omega
              subst hj0
              rw [hpush0] at hturn
              exact absurd hturn.symm hu
    · have hpos : 0 < evs.size := Nat.pos_of_ne_zero h0
      have h0b : (evs.size == 0) = false := beq_eq_false_iff_ne.mpr h0
      by_cases hcond : ix.turnsMonotonic = true ∧ e.turn ≥ ix.maxRecordedTurn
      · obtain ⟨htmPrev, hgeMax⟩ := hcond
        obtain ⟨hinc, hleMax, hlastTurn, htr⟩ := hmono htmPrev
        have hcondB : (ix1.turnsMonotonic && decide (e.turn ≥ ix1.maxRecordedTurn)) = true := by
          simp [hix1_tm, hix1_max, htmPrev, hgeMax]
        by_cases heqMax : e.turn = ix.maxRecordedTurn
        · have heqMaxB : (e.turn == ix1.maxRecordedTurn) = true := by
            simp [hix1_max, heqMax]
          have hlastIsT : evs[evs.size - 1].turn = e.turn := (hlastTurn hpos).trans heqMax.symm
          have htrT := htr e.turn
          have hltSize : e.turn < ix.turnRanges.size := by
            apply Classical.byContradiction; intro hnot
            have h00 : ix.turnRangeFor e.turn = (0, 0) := by simp [turnRangeFor, hnot]
            rw [h00] at htrT
            have := (htrT.2.2.2 (evs.size - 1)).mpr ⟨by omega, hlastIsT⟩
            omega
          have htrTVal : ix.turnRangeFor e.turn = ix.turnRanges[e.turn] := by
            simp [turnRangeFor, hltSize]
          rw [htrTVal] at htrT
          rcases hpair : ix.turnRanges[e.turn] with ⟨loT, hiT⟩
          rw [hpair] at htrT
          have hhiT : hiT = evs.size := by
            have hin := (htrT.2.2.2 (evs.size - 1)).mpr ⟨by omega, hlastIsT⟩
            omega
          have htrUpdate :
              (if h : e.turn < ix1.turnRanges.size then
                let (lo, _) := ix1.turnRanges[e.turn]
                ix1.turnRanges.set e.turn (lo, evs.size + 1) h
              else
                let grown := ix1.turnRanges ++ Array.replicate (e.turn + 1 - ix1.turnRanges.size) (0, 0)
                grown.set e.turn (evs.size, evs.size + 1) (by simp [grown]; omega)) =
              ix.turnRanges.set e.turn (loT, evs.size + 1) hltSize := by
            simp only [hix1_tr, hltSize, ↓reduceDIte, hpair]
          have hrec : ix.recordEvent e evs.size =
              { ix1 with
                turnRanges := ix.turnRanges.set e.turn (loT, evs.size + 1) hltSize
                indexedEventsSize := evs.size + 1 } := by
            unfold recordEvent
            change (if (evs.size == 0) = true then _
              else if (ix1.turnsMonotonic && decide (e.turn ≥ ix1.maxRecordedTurn)) = true then
                if (e.turn == ix1.maxRecordedTurn) = true then
                  { ix1 with
                    turnRanges :=
                      if h : e.turn < ix1.turnRanges.size then
                        let (lo, _) := ix1.turnRanges[e.turn]
                        ix1.turnRanges.set e.turn (lo, evs.size + 1) h
                      else
                        let grown := ix1.turnRanges ++ Array.replicate (e.turn + 1 - ix1.turnRanges.size) (0, 0)
                        grown.set e.turn (evs.size, evs.size + 1) (by simp [grown]; omega)
                    indexedEventsSize := evs.size + 1 }
                else _
              else _) = _
            simp only [h0b, Bool.false_eq_true, ↓reduceIte, hcondB, heqMaxB]
            rw [htrUpdate]
          rw [hrec]
          refine ⟨?_, ?_, ?_, ?_⟩
          · intro a b ha hb hab
            simp only [Array.size_push] at ha hb
            by_cases hb' : b < evs.size
            · have ha' : a < evs.size := by omega
              simp only [Array.getElem_push_lt ha', Array.getElem_push_lt hb']
              exact hinc a b ha' hb' hab
            · have hbeq : b = evs.size := by omega
              subst hbeq
              simp only [Array.getElem_push_eq]
              by_cases ha' : a < evs.size
              · simp only [Array.getElem_push_lt ha']
                exact Nat.le_trans (hleMax a ha') hgeMax
              · have haeq : a = evs.size := by omega
                subst haeq
                simp only [Array.getElem_push_eq]
                exact Nat.le_refl _
          · intro a ha
            simp only [Array.size_push] at ha
            rw [hix1_max]
            by_cases ha' : a < evs.size
            · simp only [Array.getElem_push_lt ha']; exact hleMax a ha'
            · have haeq : a = evs.size := by omega
              subst haeq; simp [heqMax]
          · intro _
            simp [hix1_max, heqMax]
          · intro u
            unfold turnRangeFor
            dsimp only
            by_cases hu : u = e.turn
            · subst hu
              have hlt' : e.turn < (ix.turnRanges.set e.turn (loT, evs.size + 1) hltSize).size := by
                simpa using hltSize
              simp only [hlt', ↓reduceDIte, Array.getElem_set_self]
              refine ⟨by omega, by simp, by omega, fun j => ?_⟩
              constructor
              · intro hj
                by_cases hje : j = evs.size
                · subst hje; exact ⟨by simp, by simp⟩
                · have hj' : loT ≤ j ∧ j < hiT := by omega
                  obtain ⟨hjlt, hjt⟩ := (htrT.2.2.2 j).mp hj'
                  exact ⟨by simp; omega, by simp [Array.getElem_push_lt hjlt, hjt]⟩
              · rintro ⟨hj, hjt⟩
                simp only [Array.size_push] at hj
                by_cases hje : j = evs.size
                · subst hje; omega
                · have hjlt : j < evs.size := by omega
                  simp only [Array.getElem_push_lt hjlt] at hjt
                  have := (htrT.2.2.2 j).mpr ⟨hjlt, hjt⟩
                  omega
            · have htrU := htr u
              have hsameU : (if h : u < (ix.turnRanges.set e.turn (loT, evs.size + 1) hltSize).size then
                  (ix.turnRanges.set e.turn (loT, evs.size + 1) hltSize)[u] else (0, 0)) =
                  ix.turnRangeFor u := by
                unfold turnRangeFor
                simp only [Array.size_set]
                split
                · exact Array.getElem_set_ne _ _ (Ne.symm hu)
                · rfl
              rw [hsameU]
              rcases hpairU : ix.turnRangeFor u with ⟨loU, hiU⟩
              rw [hpairU] at htrU
              refine ⟨htrU.1, by simp; omega, htrU.2.2.1, fun j => ?_⟩
              rw [htrU.2.2.2 j]
              constructor
              · rintro ⟨hj, hjt⟩
                exact ⟨by simp; omega, by simp [Array.getElem_push_lt hj, hjt]⟩
              · rintro ⟨hj, hjt⟩
                simp only [Array.size_push] at hj
                by_cases hje : j = evs.size
                · subst hje; simp only [Array.getElem_push_eq] at hjt; exact absurd hjt.symm hu
                · have hjlt : j < evs.size := by omega
                  simp only [Array.getElem_push_lt hjlt] at hjt
                  exact ⟨hjlt, hjt⟩
        · -- e.turn > ix.maxRecordedTurn
          have hgtMax : ix.maxRecordedTurn < e.turn := by omega
          have heqMaxB : (e.turn == ix1.maxRecordedTurn) = false :=
            beq_eq_false_iff_ne.mpr (by rw [hix1_max]; exact heqMax)
          have hnoPrevT : ∀ (j : Nat) (hj : j < evs.size), evs[j].turn ≠ e.turn := by
            intro j hj hjt
            have := hleMax j hj
            omega
          let trNew :=
            if h : e.turn < ix.turnRanges.size then
              ix.turnRanges.set e.turn (evs.size, evs.size + 1) h
            else
              let grown := ix.turnRanges ++ Array.replicate (e.turn + 1 - ix.turnRanges.size) (0, 0)
              grown.set e.turn (evs.size, evs.size + 1) (by simp [grown]; omega)
          have htrNewEq :
              (if h : e.turn < ix1.turnRanges.size then
                ix1.turnRanges.set e.turn (evs.size, evs.size + 1) h
              else
                let grown := ix1.turnRanges ++ Array.replicate (e.turn + 1 - ix1.turnRanges.size) (0, 0)
                grown.set e.turn (evs.size, evs.size + 1) (by simp [grown]; omega)) = trNew := by
            simp only [trNew, hix1_tr]
          have hrec : ix.recordEvent e evs.size =
              { ix1 with
                turnRanges := trNew
                maxRecordedTurn := e.turn
                indexedEventsSize := evs.size + 1 } := by
            unfold recordEvent
            change (if (evs.size == 0) = true then _
              else if (ix1.turnsMonotonic && decide (e.turn ≥ ix1.maxRecordedTurn)) = true then
                if (e.turn == ix1.maxRecordedTurn) = true then _
                else
                  { ix1 with
                    turnRanges :=
                      if h : e.turn < ix1.turnRanges.size then
                        ix1.turnRanges.set e.turn (evs.size, evs.size + 1) h
                      else
                        let grown := ix1.turnRanges ++ Array.replicate (e.turn + 1 - ix1.turnRanges.size) (0, 0)
                        grown.set e.turn (evs.size, evs.size + 1) (by simp [grown]; omega)
                    maxRecordedTurn := e.turn
                    indexedEventsSize := evs.size + 1 }
              else _) = _
            simp only [h0b, Bool.false_eq_true, ↓reduceIte, hcondB, heqMaxB]
            rw [htrNewEq]
          rw [hrec]
          refine ⟨?_, ?_, ?_, ?_⟩
          · intro a b ha hb hab
            simp only [Array.size_push] at ha hb
            by_cases hb' : b < evs.size
            · have ha' : a < evs.size := by omega
              simp only [Array.getElem_push_lt ha', Array.getElem_push_lt hb']
              exact hinc a b ha' hb' hab
            · have hbeq : b = evs.size := by omega
              subst hbeq
              simp only [Array.getElem_push_eq]
              by_cases ha' : a < evs.size
              · simp only [Array.getElem_push_lt ha']
                exact Nat.le_trans (hleMax a ha') hgeMax
              · have haeq : a = evs.size := by omega
                subst haeq; simp
          · intro a ha
            simp only [Array.size_push] at ha
            by_cases ha' : a < evs.size
            · simp only [Array.getElem_push_lt ha']
              exact Nat.le_trans (hleMax a ha') hgeMax
            · have haeq : a = evs.size := by omega
              subst haeq; simp
          · intro _; simp
          · intro u
            unfold turnRangeFor
            dsimp only
            have htrLookup : (if h : u < trNew.size then trNew[u] else (0, 0)) =
                if u = e.turn then (evs.size, evs.size + 1) else ix.turnRangeFor u := by
              dsimp only [trNew]
              split
              · rename_i hlt
                by_cases hu : u = e.turn
                · subst hu
                  simp [hlt]
                · simp only [hu, ↓reduceIte]
                  unfold turnRangeFor
                  simp only [Array.size_set]
                  split
                  · exact Array.getElem_set_ne _ _ (Ne.symm hu)
                  · rfl
              · rename_i hge
                have hle : ix.turnRanges.size ≤ e.turn := Nat.le_of_not_lt hge
                simpa [turnRangeFor] using getElem_grow_set ix.turnRanges e.turn (0, 0) (evs.size, evs.size + 1) hle u
            rw [htrLookup]
            by_cases hu : u = e.turn
            · subst hu
              simp only [↓reduceIte]
              refine ⟨by omega, by simp, by omega, fun j => ?_⟩
              constructor
              · intro hj
                have hje : j = evs.size := by omega
                subst hje; exact ⟨by simp, by simp⟩
              · rintro ⟨hj, hjt⟩
                simp only [Array.size_push] at hj
                by_cases hje : j = evs.size
                · omega
                · have hjlt : j < evs.size := by omega
                  simp only [Array.getElem_push_lt hjlt] at hjt
                  exact absurd hjt (hnoPrevT j hjlt)
            · simp only [hu, ↓reduceIte]
              have htrU := htr u
              rcases hpairU : ix.turnRangeFor u with ⟨loU, hiU⟩
              rw [hpairU] at htrU
              refine ⟨htrU.1, by simp; omega, htrU.2.2.1, fun j => ?_⟩
              rw [htrU.2.2.2 j]
              constructor
              · rintro ⟨hj, hjt⟩
                exact ⟨by simp; omega, by simp [Array.getElem_push_lt hj, hjt]⟩
              · rintro ⟨hj, hjt⟩
                simp only [Array.size_push] at hj
                by_cases hje : j = evs.size
                · subst hje; simp only [Array.getElem_push_eq] at hjt; exact absurd hjt.symm hu
                · have hjlt : j < evs.size := by omega
                  simp only [Array.getElem_push_lt hjlt] at hjt
                  exact ⟨hjlt, hjt⟩
      · -- turnsMonotonic becomes false, contradicting htm
        have hcondB : (ix1.turnsMonotonic && decide (e.turn ≥ ix1.maxRecordedTurn)) = false := by
          rw [hix1_tm, hix1_max]
          cases h1 : ix.turnsMonotonic
          · rfl
          · simp only [Bool.true_and, decide_eq_false_iff_not]
            intro hge; exact hcond ⟨h1, hge⟩
        have htmFalse : (ix.recordEvent e evs.size).turnsMonotonic = false := by
          unfold recordEvent
          dsimp only
          simp only [h0b, Bool.false_eq_true, ↓reduceIte]
          change (if ix1.turnsMonotonic && decide (e.turn ≥ ix1.maxRecordedTurn) then _ else _ : StateIndex).turnsMonotonic = false
          simp [hcondB]
        rw [htmFalse] at htm
        cases htm

theorem recordEvent_preserves_objectsValid (ix : StateIndex) (e : GameEvent) (evIdx : Nat)
    (objs : Array GameObject) :
    (ix.recordEvent e evIdx).ObjectsValid objs ↔ ix.ObjectsValid objs := by
  unfold recordEvent
  let ix1 :=
    match e.change with
    | .rules (.continuousEffect (.created eid _)) =>
      let raw := eid.raw
      if raw < stateIndexSlotCap then
        { ix with effectCreatedSlots := setSlot ix.effectCreatedSlots raw (evIdx + 1) }
      else
        { ix with effectCreatedOverflow := ix.effectCreatedOverflow.insert eid evIdx }
    | _ => ix
  have h1 : ix1.ObjectsValid objs ↔ ix.ObjectsValid objs := by
    dsimp only [ix1]; split
    · split <;> exact Iff.rfl
    · exact Iff.rfl
  dsimp only
  split
  · exact h1
  · split
    · split <;> exact h1
    · exact h1

private theorem truncateTurnRanges_spec (evs : Array GameEvent) (newSize : Nat)
    (hpos : 0 < newSize) (hlt : newSize < evs.size)
    (hinc : ∀ (a b : Nat) (ha : a < evs.size) (hb : b < evs.size), a ≤ b → evs[a].turn ≤ evs[b].turn)
    (tr : Array (Nat × Nat)) (i : Nat) (hi : i ≤ tr.size)
    (htStar_lt : evs[newSize - 1].turn < i)
    (htr_lo : ∀ (u : Nat) (hu : u < i),
      let (lo, hiEnd) := tr[u]'(by omega)
      lo ≤ hiEnd ∧ hiEnd ≤ evs.size ∧ (lo = hiEnd → hiEnd = 0) ∧
      ∀ (j : Nat), (lo ≤ j ∧ j < hiEnd) ↔ ∃ hj : j < evs.size, evs[j].turn = u)
    (htr_hi : ∀ (u : Nat), i ≤ u →
      (if hu : u < tr.size then tr[u] else (0, 0)) = (0, 0) ∧
      ∀ (j : Nat) (hj : j < newSize), (evs[j]'(by omega)).turn ≠ u) :
    let (tr', newMax) := truncateTurnRanges tr i newSize hi
    newMax = evs[newSize - 1].turn ∧
    ∀ (u : Nat),
      let (lo, hiEnd) := if hu : u < tr'.size then tr'[u] else (0, 0)
      lo ≤ hiEnd ∧ hiEnd ≤ newSize ∧ (lo = hiEnd → hiEnd = 0) ∧
      ∀ (j : Nat), (lo ≤ j ∧ j < hiEnd) ↔ ∃ hj : j < newSize, (evs[j]'(by omega)).turn = u := by
  let tStar := evs[newSize - 1].turn
  induction i generalizing tr with
  | zero => omega
  | succ i' ih =>
    unfold truncateTurnRanges
    dsimp only
    rcases hpair : tr[i']'(by omega) with ⟨lo, endIdx⟩
    have hcur := htr_lo i' (Nat.lt_succ_self i')
    rw [hpair] at hcur
    by_cases hgt : tStar < i'
    · -- i' > tStar: no event in [0, newSize) has turn i'
      have hnoEarly : ∀ (j : Nat) (hj : j < newSize), (evs[j]'(by omega)).turn ≠ i' := by
        intro j hj hjt
        have hle : (evs[j]'(by omega)).turn ≤ tStar := hinc j (newSize - 1) (by omega) (by omega) (by omega)
        exact Nat.ne_of_lt (Nat.lt_of_le_of_lt hle hgt) hjt
      by_cases hend : endIdx > newSize
      · have hloGe : lo ≥ newSize := by
          apply Classical.byContradiction; intro hltLo
          have hloLt : lo < newSize := by omega
          have ⟨_, hjt⟩ := (hcur.2.2.2 lo).mp ⟨Nat.le_refl _, by omega⟩
          exact hnoEarly lo hloLt hjt
        simp only [hend, ↓reduceIte, hloGe]
        apply ih (tr.set i' (0, 0) (by omega)) (by simp; omega) hgt
        · intro u hu
          have hne : i' ≠ u := by omega
          simpa [Array.getElem_set, hne, ↓reduceIte] using htr_lo u (by omega)
        · intro u hu
          by_cases hui : u = i'
          · subst hui
            have hlt' : u < (tr.set u (0, 0) (by omega)).size := by simp; omega
            exact ⟨by simp, hnoEarly⟩
          · have huGe : i' + 1 ≤ u := by omega
            have hprev := htr_hi u huGe
            refine ⟨?_, hprev.2⟩
            have hsame : (if h : u < (tr.set i' (0, 0) (by omega)).size then
                (tr.set i' (0, 0) (by omega))[u] else (0, 0)) =
                (if h : u < tr.size then tr[u] else (0, 0)) := by
              simp only [Array.size_set]
              split
              · exact Array.getElem_set_ne _ _ (Ne.symm hui)
              · rfl
            rw [hsame]; exact hprev.1
      · have hnotGt : ¬ (endIdx > lo) := by
          intro hposRange
          have ⟨_, hjt⟩ := (hcur.2.2.2 lo).mp ⟨Nat.le_refl _, hposRange⟩
          have hloLt : lo < newSize := by omega
          exact hnoEarly lo hloLt hjt
        have hzero : lo = 0 ∧ endIdx = 0 := by
          have heq : lo = endIdx := by omega
          have hz : endIdx = 0 := hcur.2.2.1 heq
          exact ⟨by omega, hz⟩
        simp only [hend, hnotGt, ↓reduceIte]
        apply ih tr (by omega) hgt
        · intro u hu
          exact htr_lo u (by omega)
        · intro u hu
          by_cases hui : u = i'
          · subst hui
            have hlt' : u < tr.size := by omega
            refine ⟨?_, hnoEarly⟩
            simp only [hlt', ↓reduceDIte, hpair, hzero.1, hzero.2]
          · exact htr_hi u (by omega)
    · -- i' = tStar
      have hiEq : i' = tStar := by omega
      have hmemStar : lo ≤ newSize - 1 ∧ newSize - 1 < endIdx :=
        (hcur.2.2.2 (newSize - 1)).mpr ⟨by omega, hiEq.symm⟩
      have hltLo : ∀ (u : Nat) (hu : u < i'),
          let (loU, hiU) := tr[u]'(by omega)
          loU ≤ hiU ∧ hiU ≤ newSize ∧ (loU = hiU → hiU = 0) ∧
          ∀ (j : Nat), (loU ≤ j ∧ j < hiU) ↔ ∃ hj : j < newSize, (evs[j]'(by omega)).turn = u := by
        intro u hu
        have htrU := htr_lo u (by omega)
        rcases hpairU : tr[u]'(by omega) with ⟨loU, hiU⟩
        rw [hpairU] at htrU
        have hhiLe : hiU ≤ newSize := by
          by_cases heq : loU = hiU
          · have := htrU.2.2.1 heq; omega
          · have hltU : loU < hiU := by omega
            have ⟨hjlt, hjt⟩ := (htrU.2.2.2 (hiU - 1)).mp ⟨by omega, by omega⟩
            apply Classical.byContradiction; intro hgtNew
            have hle : tStar ≤ evs[hiU - 1].turn := hinc (newSize - 1) (hiU - 1) (by omega) hjlt (by omega)
            rw [hjt] at hle
            omega
        refine ⟨htrU.1, hhiLe, htrU.2.2.1, fun j => ?_⟩
        rw [htrU.2.2.2 j]
        constructor
        · rintro ⟨hj, hjt⟩
          have hjLt : j < newSize := by
            have := (htrU.2.2.2 j).mpr ⟨hj, hjt⟩
            omega
          exact ⟨hjLt, hjt⟩
        · rintro ⟨hj, hjt⟩
          exact ⟨by omega, hjt⟩
      by_cases hend : endIdx > newSize
      · have hnotLoGe : ¬ (lo ≥ newSize) := by omega
        simp only [hend, hnotLoGe, ↓reduceIte]
        refine ⟨hiEq, fun u => ?_⟩
        by_cases hui : u = i'
        · subst hui
          have hlt' : u < (tr.set u (lo, newSize) (by omega)).size := by simp; omega
          simp only [hlt', ↓reduceDIte, Array.getElem_set_self]
          refine ⟨by omega, Nat.le_refl _, by omega, fun j => ?_⟩
          constructor
          · intro hj
            have ⟨_, hjt⟩ := (hcur.2.2.2 j).mp ⟨hj.1, by omega⟩
            exact ⟨hj.2, hjt⟩
          · rintro ⟨hj, hjt⟩
            have ⟨hloJ, _⟩ := (hcur.2.2.2 j).mpr ⟨by omega, hjt⟩
            exact ⟨hloJ, hj⟩
        · have hsame : (if h : u < (tr.set i' (lo, newSize) (by omega)).size then
              (tr.set i' (lo, newSize) (by omega))[u] else (0, 0)) =
              (if h : u < tr.size then tr[u] else (0, 0)) := by
            simp only [Array.size_set]
            split
            · exact Array.getElem_set_ne _ _ (Ne.symm hui)
            · rfl
          rw [hsame]
          by_cases hltI : u < i'
          · have hltTr : u < tr.size := by omega
            simp only [hltTr, ↓reduceDIte]
            exact hltLo u hltI
          · have hprev := htr_hi u (by omega)
            rw [hprev.1]
            refine ⟨Nat.le_refl _, Nat.zero_le _, fun _ => rfl, fun j => ?_⟩
            exact ⟨fun hj => by omega, fun ⟨hj, hjt⟩ => absurd hjt (hprev.2 j hj)⟩
      · have hendEq : endIdx = newSize := by omega
        have hgtLo : endIdx > lo := by omega
        simp only [hend, hgtLo, ↓reduceIte]
        refine ⟨hiEq, fun u => ?_⟩
        by_cases hui : u = i'
        · subst hui
          have hltTr : u < tr.size := by omega
          simp only [hltTr, ↓reduceDIte, hpair, hendEq]
          refine ⟨by omega, Nat.le_refl _, by omega, fun j => ?_⟩
          constructor
          · intro hj
            have ⟨_, hjt⟩ := (hcur.2.2.2 j).mp ⟨hj.1, by omega⟩
            exact ⟨hj.2, hjt⟩
          · rintro ⟨hj, hjt⟩
            have ⟨hloJ, _⟩ := (hcur.2.2.2 j).mpr ⟨by omega, hjt⟩
            exact ⟨hloJ, hj⟩
        · by_cases hltI : u < i'
          · have hltTr : u < tr.size := by omega
            simp only [hltTr, ↓reduceDIte]
            exact hltLo u hltI
          · have hprev := htr_hi u (by omega)
            rw [hprev.1]
            refine ⟨Nat.le_refl _, Nat.zero_le _, fun _ => rfl, fun j => ?_⟩
            exact ⟨fun hj => by omega, fun ⟨hj, hjt⟩ => absurd hjt (hprev.2 j hj)⟩

theorem truncateEvents_valid {ix : StateIndex} {evs : Array GameEvent} {newSize : Nat}
    (hval : ix.EventsValid evs)
    (hdist : DistinctCreatedEffectIds evs)
    (hmono : ix.turnsMonotonic = true)
    (hle : newSize ≤ ix.indexedEventsSize) :
    (ix.truncateEvents newSize hle).EventsValid (evs.extract 0 newSize) := by
  obtain ⟨hsz, heff, htm⟩ := hval
  have hleEvs : newSize ≤ evs.size := hsz ▸ hle
  have hexSz : (evs.extract 0 newSize).size = newSize := by simp [Nat.min_eq_left hleEvs]
  unfold truncateEvents
  by_cases heq : newSize = ix.indexedEventsSize
  · have hbeq : (newSize == ix.indexedEventsSize) = true := beq_iff_eq.mpr heq
    have hexEq : evs.extract 0 newSize = evs := by
      have hns : newSize = evs.size := heq.trans hsz
      rw [hns]
      apply Array.ext
      · simp
      · intro i hi1 hi2; simp
    simp only [hbeq, ↓reduceIte, hexEq]
    exact ⟨hsz, heff, htm⟩
  · have hbeq : (newSize == ix.indexedEventsSize) = false := beq_eq_false_iff_ne.mpr heq
    simp only [hbeq]
    by_cases h0 : newSize = 0
    · subst h0
      have hexEmpty : evs.extract 0 0 = #[] := by apply Array.ext <;> simp
      simp only [beq_self_eq_true, ↓reduceIte, hexEmpty]
      exact clearEventCaches_valid ix
    · have h0b : (newSize == 0) = false := beq_eq_false_iff_ne.mpr h0
      have hpos : 0 < newSize := Nat.pos_of_ne_zero h0
      have hlt : newSize < evs.size := by omega
      simp only [h0b, Bool.false_eq_true, ↓reduceIte, hmono, Bool.not_true]
      obtain ⟨hinc, hleMax, hlastTurn, htr⟩ := htm hmono
      have htStar_lt : evs[newSize - 1].turn < ix.turnRanges.size := by
        apply Classical.byContradiction; intro hnot
        have htrS := htr evs[newSize - 1].turn
        have h00 : ix.turnRangeFor evs[newSize - 1].turn = (0, 0) := by simp [turnRangeFor, hnot]
        rw [h00] at htrS
        have := (htrS.2.2.2 (newSize - 1)).mpr ⟨by omega, rfl⟩
        omega
      have htr_lo : ∀ (u : Nat) (hu : u < ix.turnRanges.size),
          let (lo, hiEnd) := ix.turnRanges[u]
          lo ≤ hiEnd ∧ hiEnd ≤ evs.size ∧ (lo = hiEnd → hiEnd = 0) ∧
          ∀ (j : Nat), (lo ≤ j ∧ j < hiEnd) ↔ ∃ hj : j < evs.size, evs[j].turn = u := by
        intro u hu
        have := htr u
        simpa [turnRangeFor, hu] using this
      have htr_hi : ∀ (u : Nat), ix.turnRanges.size ≤ u →
          (if hu : u < ix.turnRanges.size then ix.turnRanges[u] else (0, 0)) = (0, 0) ∧
          ∀ (j : Nat) (hj : j < newSize), (evs[j]'(by omega)).turn ≠ u := by
        intro u hu
        have hnot : ¬ (u < ix.turnRanges.size) := Nat.not_lt.mpr hu
        refine ⟨by simp [hnot], fun j hj hjt => ?_⟩
        have htrU := htr u
        have h00 : ix.turnRangeFor u = (0, 0) := by simp [turnRangeFor, hnot]
        rw [h00] at htrU
        have := (htrU.2.2.2 j).mpr ⟨by omega, hjt⟩
        omega
      have hspec := truncateTurnRanges_spec evs newSize hpos hlt hinc
        ix.turnRanges ix.turnRanges.size (Nat.le_refl _) htStar_lt htr_lo htr_hi
      rcases htrRes : truncateTurnRanges ix.turnRanges ix.turnRanges.size newSize (Nat.le_refl _) with ⟨tr', newMax⟩
      rw [htrRes] at hspec
      dsimp only at hspec
      obtain ⟨hnewMax, htr'⟩ := hspec
      refine ⟨hexSz.symm, ?_, ?_⟩
      · -- effectCreatedIdx? preserved via DistinctCreatedEffectIds
        intro eid i hi hcr _
        have hiLt : i < newSize := by omega
        simp only [Array.getElem_extract, Nat.zero_add] at hcr
        exact heff eid i (by omega) hcr (fun j hj hij hcrj => by
          have := hdist i j (by omega) hj eid hcr hcrj; omega)
      · intro _
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro a b ha hb hab
          simp only [Array.getElem_extract, Nat.zero_add]
          exact hinc a b (by omega) (by omega) hab
        · intro a ha
          simp only [Array.getElem_extract, Nat.zero_add]
          rw [hnewMax]
          exact hinc a (newSize - 1) (by omega) (by omega) (by omega)
        · intro _
          simp only [Array.getElem_extract, Nat.zero_add, hexSz, hnewMax]
        · intro u
          have hu := htr' u
          unfold turnRangeFor
          dsimp only
          rcases hpairU : (if h : u < tr'.size then tr'[u] else (0, 0)) with ⟨lo, hiEnd⟩
          rw [hpairU] at hu
          refine ⟨hu.1, by omega, hu.2.2.1, fun j => ?_⟩
          rw [hu.2.2.2 j]
          constructor
          · rintro ⟨hj, hjt⟩
            exact ⟨by omega, by simp [Array.getElem_extract, hjt]⟩
          · rintro ⟨hj, hjt⟩
            simp only [Array.getElem_extract, Nat.zero_add] at hjt
            exact ⟨by omega, hjt⟩

theorem truncateEvents_invalidates_nonmonotonic {ix : StateIndex} {newSize : Nat}
    (hnonmono : ix.turnsMonotonic = false)
    (hpos : 0 < newSize) (hlt : newSize < ix.indexedEventsSize) :
    (ix.truncateEvents newSize (Nat.le_of_lt hlt)).indexedEventsSize = 0 := by
  have hne : (newSize == ix.indexedEventsSize) = false := beq_eq_false_iff_ne.mpr (Nat.ne_of_lt hlt)
  have h0 : (newSize == 0) = false := beq_eq_false_iff_ne.mpr (Nat.ne_of_gt hpos)
  unfold truncateEvents
  simp [hne, h0, hnonmono]

theorem truncateEvents_preserves_objectsValid (ix : StateIndex) (newSize : Nat)
    (hle : newSize ≤ ix.indexedEventsSize) (objs : Array GameObject) :
    (ix.truncateEvents newSize hle).ObjectsValid objs ↔ ix.ObjectsValid objs := by
  unfold truncateEvents
  split
  · exact Iff.rfl
  · split
    · exact clearEventCaches_preserves_objectsValid ix objs
    · split <;> exact Iff.rfl

private theorem rebuildEventsLoop_spec (cur : StateIndex) (evs : Array GameEvent)
    (i : Nat) (hi : i ≤ evs.size)
    (hval : cur.EventsValid (evs.extract 0 i)) :
    (rebuildEventsLoop cur evs i).EventsValid evs ∧
    (∀ objs, (rebuildEventsLoop cur evs i).ObjectsValid objs ↔ cur.ObjectsValid objs) := by
  unfold rebuildEventsLoop
  split
  · rename_i hlt
    have hexSz : (evs.extract 0 i).size = i := by simp [Nat.min_eq_left hi]
    have hpushEq : (evs.extract 0 i).push evs[i] = evs.extract 0 (i + 1) := by
      apply Array.ext
      · simp
      · intro k hk1 hk2
        simp only [Array.size_push, hexSz] at hk1
        simp only [Array.getElem_extract, Nat.zero_add]
        by_cases hki : k < i
        · simp
        · have hkeq : k = i := by omega
          subst hkeq
          simp
    have hnext : (cur.recordEvent evs[i] i).EventsValid (evs.extract 0 (i + 1)) := by
      have h1 := recordEvent_valid (e := evs[i]) hval
      rw [hexSz, hpushEq] at h1
      exact h1
    have ih := rebuildEventsLoop_spec (cur.recordEvent evs[i] i) evs (i + 1) (by omega) hnext
    refine ⟨ih.1, fun objs => ?_⟩
    rw [ih.2 objs, recordEvent_preserves_objectsValid]
  · rename_i hge
    have hieq : i = evs.size := by omega
    subst hieq
    have hexEq : evs.extract 0 evs.size = evs := by
      apply Array.ext
      · simp
      · intro k hk1 hk2; simp
    rw [hexEq] at hval
    exact ⟨hval, fun _ => Iff.rfl⟩
termination_by evs.size - i

theorem rebuildEvents_valid (ix : StateIndex) (evs : Array GameEvent) :
    (ix.rebuildEvents evs).EventsValid evs := by
  unfold rebuildEvents
  have hex0 : evs.extract 0 0 = #[] := by apply Array.ext <;> simp
  exact (rebuildEventsLoop_spec ix.clearEventCaches evs 0 (Nat.zero_le _)
    (hex0.symm ▸ clearEventCaches_valid ix)).1

theorem rebuildEvents_preserves_objectsValid (ix : StateIndex) (evs : Array GameEvent)
    (objs : Array GameObject) :
    (ix.rebuildEvents evs).ObjectsValid objs ↔ ix.ObjectsValid objs := by
  unfold rebuildEvents
  have hex0 : evs.extract 0 0 = #[] := by apply Array.ext <;> simp
  rw [(rebuildEventsLoop_spec ix.clearEventCaches evs 0 (Nat.zero_le _)
    (hex0.symm ▸ clearEventCaches_valid ix)).2 objs]
  exact clearEventCaches_preserves_objectsValid ix objs

end StateIndex

/-! ### Lifted `Game` Lookup & Mutator Contracts -/

namespace Game

theorem findObjectIdx?_eq_linear {g : Game}
    (hobj : g.stateIndex.ObjectsValid g.objects) (hdist : DistinctObjectIds g.objects)
    (id : ObjectId) :
    g.findObjectIdx? id = g.objects.findIdx? (·.id == id) := by
  obtain ⟨hcnt, hfind, _⟩ := hobj
  unfold findObjectIdx?
  dsimp only
  have hcntB : (g.stateIndex.objCount == g.objects.size) = true := beq_iff_eq.mpr hcnt
  simp only [hcntB, ↓reduceIte, hfind id]
  cases hf : g.objects.findIdx? (·.id == id) with
  | none => rfl
  | some idx =>
    obtain ⟨hidx, hid⟩ := (hdist.findIdx?_eq_some_iff id idx).mp hf
    simp [hidx, hid]

theorem findObject?_eq_linear {g : Game}
    (hobj : g.stateIndex.ObjectsValid g.objects) (hdist : DistinctObjectIds g.objects)
    (id : ObjectId) :
    g.findObject? id = (g.objects.findIdx? (·.id == id)).bind (fun i => g.objects[i]?) := by
  unfold findObject?
  rw [findObjectIdx?_eq_linear hobj hdist id]
  cases g.objects.findIdx? (·.id == id) <;> rfl

theorem hasObject_iff_mem {g : Game}
    (hobj : g.stateIndex.ObjectsValid g.objects) (hdist : DistinctObjectIds g.objects)
    (id : ObjectId) :
    g.HasObject id ↔ ∃ o ∈ g.objects, o.id = id := by
  unfold HasObject
  rw [findObject?_some_iff_findObjectIdx?_some, findObjectIdx?_eq_linear hobj hdist id]
  cases hf : g.objects.findIdx? (·.id == id) with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_exists, not_and]
    exact (hdist.findIdx?_eq_none_iff id).mp hf
  | some i =>
    obtain ⟨hi, hid⟩ := (hdist.findIdx?_eq_some_iff id i).mp hf
    simp only [Option.isSome_some, true_iff]
    exact ⟨g.objects[i], Array.getElem_mem hi, hid⟩

theorem setObjectAt_preserves_distinctIds {g : Game} {i : Nat} {o : GameObject}
    (hi : i < g.objects.size) (hid : g.objects[i].id = o.id) (hzone : g.objects[i].zone = o.zone)
    (hdist : DistinctObjectIds g.objects) :
    DistinctObjectIds (g.setObjectAt i o hi hid hzone).objects := by
  unfold setObjectAt
  exact hdist.set hi (fun j hj hne heq => hne (hdist j i hj hi (heq.trans hid.symm)))

theorem setObjectAt_preserves_objectsValid {g : Game} {i : Nat} {o : GameObject}
    (hi : i < g.objects.size) (hid : g.objects[i].id = o.id) (hzone : g.objects[i].zone = o.zone)
    (hval : g.stateIndex.ObjectsValid g.objects) :
    (g.setObjectAt i o hi hid hzone).stateIndex.ObjectsValid
      (g.setObjectAt i o hi hid hzone).objects :=
  StateIndex.objectsValid_of_set_same_id_zone hval hi hid hzone

theorem setObjectAt_preserves_eventsValid (g : Game) (i : Nat) (o : GameObject)
    (hi : i < g.objects.size) (hid : g.objects[i].id = o.id) (hzone : g.objects[i].zone = o.zone) :
    (g.setObjectAt i o hi hid hzone).stateIndex.EventsValid
      (g.setObjectAt i o hi hid hzone).events ↔ g.stateIndex.EventsValid g.events :=
  Iff.rfl

theorem setObjectAt_preserves_indexValid {g : Game} {i : Nat} {o : GameObject}
    (hi : i < g.objects.size) (hid : g.objects[i].id = o.id) (hzone : g.objects[i].zone = o.zone)
    (hval : g.stateIndex.Valid g.objects g.events) :
    (g.setObjectAt i o hi hid hzone).stateIndex.Valid
      (g.setObjectAt i o hi hid hzone).objects
      (g.setObjectAt i o hi hid hzone).events :=
  ⟨setObjectAt_preserves_objectsValid hi hid hzone hval.1, hval.2⟩

theorem withObjects_objectsValid (g : Game) (objs : Array GameObject)
    (hdist : DistinctObjectIds objs) :
    (g.withObjects objs).stateIndex.ObjectsValid (g.withObjects objs).objects :=
  StateIndex.rebuildObjects_valid g.stateIndex objs hdist

theorem withObjects_preserves_eventsValid (g : Game) (objs : Array GameObject) :
    (g.withObjects objs).stateIndex.EventsValid (g.withObjects objs).events ↔
      g.stateIndex.EventsValid g.events :=
  StateIndex.rebuildObjects_preserves_eventsValid g.stateIndex objs g.events

theorem withObjects_indexValid {g : Game} {objs : Array GameObject}
    (hdist : DistinctObjectIds objs) (hev : g.stateIndex.EventsValid g.events) :
    (g.withObjects objs).stateIndex.Valid (g.withObjects objs).objects (g.withObjects objs).events :=
  ⟨withObjects_objectsValid g objs hdist, (withObjects_preserves_eventsValid g objs).mpr hev⟩

theorem putObject_preserves_distinctIds {g : Game} (o : GameObject)
    (hval : g.stateIndex.ObjectsValid g.objects) (hdist : DistinctObjectIds g.objects) :
    DistinctObjectIds (g.putObject o).objects := by
  have hcntB : (g.stateIndex.objCount == g.objects.size) = true := beq_iff_eq.mpr hval.1
  unfold putObject
  dsimp only
  simp only [hcntB, ↓reduceIte]
  split
  · rename_i i hfind
    simp only [hcntB, ↓reduceIte] at hfind
    have hi : i < g.objects.size := g.findObjectIdx?_lt o.id i hfind
    have hid : g.objects[i].id = o.id := g.findObjectIdx?_get_id o.id i hfind
    exact hdist.set hi (fun j hj hne heq => hne (hdist j i hj hi (heq.trans hid.symm)))
  · rename_i hnone
    simp only [hcntB, ↓reduceIte] at hnone
    rw [findObjectIdx?_eq_linear hval hdist o.id] at hnone
    exact hdist.push ((hdist.findIdx?_eq_none_iff o.id).mp hnone)

theorem putObject_preserves_objectsValid {g : Game} (o : GameObject)
    (hval : g.stateIndex.ObjectsValid g.objects) (hdist : DistinctObjectIds g.objects) :
    (g.putObject o).stateIndex.ObjectsValid (g.putObject o).objects := by
  have hcntB : (g.stateIndex.objCount == g.objects.size) = true := beq_iff_eq.mpr hval.1
  unfold putObject
  dsimp only
  simp only [hcntB, ↓reduceIte]
  split
  · rename_i i hfind
    simp only [hcntB, ↓reduceIte] at hfind
    have hi : i < g.objects.size := g.findObjectIdx?_lt o.id i hfind
    have hid : g.objects[i].id = o.id := g.findObjectIdx?_get_id o.id i hfind
    exact StateIndex.recordReplace_valid hval hdist hi rfl
      (fun j hj hne heq => hne (hdist j i hj hi (heq.trans hid.symm)))
  · rename_i hnone
    simp only [hcntB, ↓reduceIte] at hnone
    rw [findObjectIdx?_eq_linear hval hdist o.id] at hnone
    exact StateIndex.recordInsert_valid hval hdist
      ((hdist.findIdx?_eq_none_iff o.id).mp hnone) hval.1.symm

theorem putObject_preserves_eventsValid (g : Game) (o : GameObject) :
    (g.putObject o).stateIndex.EventsValid (g.putObject o).events ↔
      g.stateIndex.EventsValid g.events := by
  unfold putObject
  let g0 :=
    if g.stateIndex.objCount == g.objects.size then g
    else { g with stateIndex := g.stateIndex.rebuildObjects g.objects }
  have hg0 : g0.stateIndex.EventsValid g0.events ↔ g.stateIndex.EventsValid g.events := by
    dsimp only [g0]; split
    · exact Iff.rfl
    · exact StateIndex.rebuildObjects_preserves_eventsValid g.stateIndex g.objects g.events
  dsimp only
  split
  · rw [StateIndex.recordReplace_preserves_eventsValid]; exact hg0
  · rw [StateIndex.recordInsert_preserves_eventsValid]; exact hg0

theorem putObject_preserves_indexValid {g : Game} (o : GameObject)
    (hval : g.stateIndex.Valid g.objects g.events) (hdist : DistinctObjectIds g.objects) :
    (g.putObject o).stateIndex.Valid (g.putObject o).objects (g.putObject o).events :=
  ⟨putObject_preserves_objectsValid o hval.1 hdist,
   (putObject_preserves_eventsValid g o).mpr hval.2⟩

theorem putObject_hasObject (g : Game) (o : GameObject) :
    (g.putObject o).HasObject o.id := by
  unfold HasObject
  rw [findObject?_some_iff_findObjectIdx?_some]
  unfold putObject
  let g0 :=
    if g.stateIndex.objCount == g.objects.size then g
    else { g with stateIndex := g.stateIndex.rebuildObjects g.objects }
  have hcnt : g0.stateIndex.objCount = g0.objects.size := by
    dsimp only [g0]; split
    · rename_i h; exact beq_iff_eq.mp h
    · exact StateIndex.rebuildObjects_objCount _ _
  have hcntB : (g0.stateIndex.objCount == g0.objects.size) = true := beq_iff_eq.mpr hcnt
  dsimp only
  split
  · rename_i i hfind
    have hi : i < g0.objects.size := g0.findObjectIdx?_lt o.id i hfind
    have hid : g0.objects[i].id = o.id := g0.findObjectIdx?_get_id o.id i hfind
    have hidxNotNone : g0.stateIndex.findObjIdx? o.id ≠ none := by
      intro hnone
      unfold findObjectIdx? at hfind
      dsimp only at hfind
      change (if (g0.stateIndex.objCount == g0.objects.size) = true then
        match g0.stateIndex.findObjIdx? o.id with
        | some idx =>
          if h : idx < g0.objects.size then
            if (g0.objects[idx].id == o.id) = true then some idx
            else g0.objects.findIdx? (fun x => x.id == o.id)
          else g0.objects.findIdx? (fun x => x.id == o.id)
        | none => none
      else g0.objects.findIdx? (fun x => x.id == o.id)) = some i at hfind
      rw [hcntB, hnone] at hfind
      cases hfind
    let g1 : Game :=
      { g0 with
        objects := g0.objects.set i o hi
        stateIndex := g0.stateIndex.recordReplace g0.objects[i] o i }
    have hg1Cnt : g1.stateIndex.objCount = g1.objects.size := by
      dsimp only [g1]
      simp only [Array.size_set, ← hcnt]
      unfold StateIndex.recordReplace
      dsimp only
      simp only [hid, beq_self_eq_true, ↓reduceIte, Bool.true_and]
      split
      · rfl
      · cases g0.objects[i].zone <;> cases o.zone <;> rfl
    have hg1Find : g1.stateIndex.findObjIdx? o.id = g0.stateIndex.findObjIdx? o.id := by
      dsimp only [g1]
      unfold StateIndex.recordReplace
      dsimp only
      simp only [hid, beq_self_eq_true, ↓reduceIte, Bool.true_and]
      split
      · rfl
      · rw [StateIndex.addZoneId_findObjIdx?, StateIndex.removeZoneId_findObjIdx?]
    have hlinSome : ((g0.objects.set i o hi).findIdx? (·.id == o.id)).isSome = true := by
      cases hf : (g0.objects.set i o hi).findIdx? (·.id == o.id) with
      | some _ => rfl
      | none =>
        have hfalse := Array.findIdx?_eq_none_iff.mp hf o (by
          rw [Array.mem_iff_getElem]
          exact ⟨i, by simp [hi], by simp⟩)
        simp at hfalse
    change (g1.findObjectIdx? o.id).isSome = true
    unfold findObjectIdx?
    dsimp only
    simp only [beq_iff_eq.mpr hg1Cnt, ↓reduceIte, hg1Find]
    cases h0 : g0.stateIndex.findObjIdx? o.id with
    | none => exact absurd h0 hidxNotNone
    | some j =>
      dsimp only
      split
      · split
        · rfl
        · exact hlinSome
      · exact hlinSome
  · rename_i hnone
    let idx := g0.objects.size
    let g1 : Game :=
      { g0 with
        objects := g0.objects.push o
        stateIndex := g0.stateIndex.recordInsert o idx hcnt.symm }
    have hg1Cnt : (g1.stateIndex.objCount == g1.objects.size) = true := by
      simp [g1, StateIndex.recordInsert, idx]
    have hg1Find : g1.stateIndex.findObjIdx? o.id = some idx := by
      change ((g0.stateIndex.setObjIdx o.id (some idx)).addZoneId o.id o.zone).findObjIdx? o.id = some idx
      rw [StateIndex.addZoneId_findObjIdx?, StateIndex.setObjIdx_findObjIdx?]
      simp
    have hltIdx : idx < g1.objects.size := by simp [g1, idx]
    have hgetIdx : (g1.objects[idx]'hltIdx).id = o.id := by simp [g1, idx]
    change (g1.findObjectIdx? o.id).isSome = true
    unfold findObjectIdx?
    dsimp only
    simp only [hg1Cnt, ↓reduceIte, hg1Find, hltIdx, ↓reduceDIte, hgetIdx, beq_self_eq_true, Option.isSome_some]

theorem putObject_preserves_hasObject {g : Game} (o : GameObject) {id : ObjectId}
    (hval : g.stateIndex.ObjectsValid g.objects) (hdist : DistinctObjectIds g.objects)
    (h : g.HasObject id) :
    (g.putObject o).HasObject id := by
  by_cases heq : id = o.id
  · subst heq; exact putObject_hasObject g o
  · rw [hasObject_iff_mem (putObject_preserves_objectsValid o hval hdist)
      (putObject_preserves_distinctIds o hval hdist)]
    obtain ⟨x, hx, hxid⟩ := (hasObject_iff_mem hval hdist id).mp h
    have hcntB : (g.stateIndex.objCount == g.objects.size) = true := beq_iff_eq.mpr hval.1
    unfold putObject
    dsimp only
    simp only [hcntB, ↓reduceIte]
    split
    · rename_i i hfind
      simp only [hcntB, ↓reduceIte] at hfind
      have hi : i < g.objects.size := g.findObjectIdx?_lt o.id i hfind
      have hid : g.objects[i].id = o.id := g.findObjectIdx?_get_id o.id i hfind
      obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hx
      have hne : i ≠ j := fun hji => heq (by subst hji; rw [← hxid, hid])
      refine ⟨g.objects[j], ?_, hxid⟩
      rw [Array.mem_iff_getElem]
      exact ⟨j, by simp [hj], by simp [Array.getElem_set, hne, ↓reduceIte]⟩
    · exact ⟨x, Array.mem_push_of_mem o hx, hxid⟩

theorem removeObjectById_preserves_distinctIds {g : Game} (id : ObjectId)
    (hdist : DistinctObjectIds g.objects) :
    DistinctObjectIds (g.removeObjectById id).objects := by
  unfold removeObjectById
  let g0 :=
    if g.stateIndex.objCount == g.objects.size then g
    else { g with stateIndex := g.stateIndex.rebuildObjects g.objects }
  have hobjs0 : g0.objects = g.objects := by dsimp only [g0]; split <;> rfl
  dsimp only
  split
  · rename_i k hfind
    have hk : k < g0.objects.size := g0.findObjectIdx?_lt id k hfind
    exact (hobjs0 ▸ hdist).eraseIdx hk
  · change DistinctObjectIds g0.objects
    exact hobjs0 ▸ hdist

theorem removeObjectById_preserves_objectsValid {g : Game} (id : ObjectId)
    (hval : g.stateIndex.ObjectsValid g.objects) (hdist : DistinctObjectIds g.objects) :
    (g.removeObjectById id).stateIndex.ObjectsValid (g.removeObjectById id).objects := by
  have hcntB : (g.stateIndex.objCount == g.objects.size) = true := beq_iff_eq.mpr hval.1
  unfold removeObjectById
  dsimp only
  simp only [hcntB, ↓reduceIte]
  split
  · rename_i k hfind
    simp only [hcntB, ↓reduceIte] at hfind
    have hk : k < g.objects.size := g.findObjectIdx?_lt id k hfind
    exact StateIndex.recordRemove_valid hval hdist hk rfl
  · exact hval

theorem removeObjectById_preserves_eventsValid (g : Game) (id : ObjectId) :
    (g.removeObjectById id).stateIndex.EventsValid (g.removeObjectById id).events ↔
      g.stateIndex.EventsValid g.events := by
  unfold removeObjectById
  let g0 :=
    if g.stateIndex.objCount == g.objects.size then g
    else { g with stateIndex := g.stateIndex.rebuildObjects g.objects }
  have hg0 : g0.stateIndex.EventsValid g0.events ↔ g.stateIndex.EventsValid g.events := by
    dsimp only [g0]; split
    · exact Iff.rfl
    · exact StateIndex.rebuildObjects_preserves_eventsValid g.stateIndex g.objects g.events
  dsimp only
  split
  · rw [StateIndex.recordRemove_preserves_eventsValid]; exact hg0
  · exact hg0

theorem removeObjectById_preserves_indexValid {g : Game} (id : ObjectId)
    (hval : g.stateIndex.Valid g.objects g.events) (hdist : DistinctObjectIds g.objects) :
    (g.removeObjectById id).stateIndex.Valid
      (g.removeObjectById id).objects (g.removeObjectById id).events :=
  ⟨removeObjectById_preserves_objectsValid id hval.1 hdist,
   (removeObjectById_preserves_eventsValid g id).mpr hval.2⟩

theorem removeObjectById_not_hasObject {g : Game} (id : ObjectId)
    (hval : g.stateIndex.ObjectsValid g.objects) (hdist : DistinctObjectIds g.objects) :
    ¬ (g.removeObjectById id).HasObject id := by
  rw [hasObject_iff_mem (removeObjectById_preserves_objectsValid id hval hdist)
    (removeObjectById_preserves_distinctIds id hdist)]
  have hcntB : (g.stateIndex.objCount == g.objects.size) = true := beq_iff_eq.mpr hval.1
  unfold removeObjectById
  dsimp only
  simp only [hcntB, ↓reduceIte]
  split
  · rename_i k hfind
    simp only [hcntB, ↓reduceIte] at hfind
    have hk : k < g.objects.size := g.findObjectIdx?_lt id k hfind
    have hid : g.objects[k].id = id := g.findObjectIdx?_get_id id k hfind
    rintro ⟨x, hx, hxid⟩
    obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hx
    simp only [Array.size_eraseIdx] at hj
    rw [Array.getElem_eraseIdx] at hxid
    split at hxid
    · have := hdist j k (by omega) hk (hxid.trans hid.symm); omega
    · have := hdist (j + 1) k (by omega) hk (hxid.trans hid.symm); omega
  · rename_i hnone
    simp only [hcntB, ↓reduceIte] at hnone
    rw [findObjectIdx?_eq_linear hval hdist id] at hnone
    rintro ⟨x, hx, hxid⟩
    exact (hdist.findIdx?_eq_none_iff id).mp hnone x hx hxid

theorem replaceObjectMoved_preserves_distinctIds {g : Game} (oldId : ObjectId) (fresh : GameObject)
    (hval : g.stateIndex.ObjectsValid g.objects) (hdist : DistinctObjectIds g.objects) :
    DistinctObjectIds (g.replaceObjectMoved oldId fresh).objects :=
  putObject_preserves_distinctIds fresh
    (removeObjectById_preserves_objectsValid oldId hval hdist)
    (removeObjectById_preserves_distinctIds oldId hdist)

theorem replaceObjectMoved_preserves_objectsValid {g : Game} (oldId : ObjectId) (fresh : GameObject)
    (hval : g.stateIndex.ObjectsValid g.objects) (hdist : DistinctObjectIds g.objects) :
    (g.replaceObjectMoved oldId fresh).stateIndex.ObjectsValid
      (g.replaceObjectMoved oldId fresh).objects :=
  putObject_preserves_objectsValid fresh
    (removeObjectById_preserves_objectsValid oldId hval hdist)
    (removeObjectById_preserves_distinctIds oldId hdist)

theorem replaceObjectMoved_preserves_eventsValid (g : Game) (oldId : ObjectId) (fresh : GameObject) :
    (g.replaceObjectMoved oldId fresh).stateIndex.EventsValid
      (g.replaceObjectMoved oldId fresh).events ↔ g.stateIndex.EventsValid g.events := by
  unfold replaceObjectMoved
  rw [putObject_preserves_eventsValid, removeObjectById_preserves_eventsValid]

theorem replaceObjectMoved_preserves_indexValid {g : Game} (oldId : ObjectId) (fresh : GameObject)
    (hval : g.stateIndex.Valid g.objects g.events) (hdist : DistinctObjectIds g.objects) :
    (g.replaceObjectMoved oldId fresh).stateIndex.Valid
      (g.replaceObjectMoved oldId fresh).objects
      (g.replaceObjectMoved oldId fresh).events :=
  ⟨replaceObjectMoved_preserves_objectsValid oldId fresh hval.1 hdist,
   (replaceObjectMoved_preserves_eventsValid g oldId fresh).mpr hval.2⟩

theorem swapObjectById_preserves_distinctIds {g : Game} (oldId : ObjectId) (fresh : GameObject)
    (hval : g.stateIndex.ObjectsValid g.objects) (hdist : DistinctObjectIds g.objects)
    (hfresh : ∀ o ∈ g.objects, o.id ≠ oldId → o.id ≠ fresh.id) :
    DistinctObjectIds (g.swapObjectById oldId fresh).objects := by
  have hcntB : (g.stateIndex.objCount == g.objects.size) = true := beq_iff_eq.mpr hval.1
  unfold swapObjectById
  dsimp only
  simp only [hcntB, ↓reduceIte]
  split
  · rename_i i hfind
    simp only [hcntB, ↓reduceIte] at hfind
    have hi : i < g.objects.size := g.findObjectIdx?_lt oldId i hfind
    have hid : g.objects[i].id = oldId := g.findObjectIdx?_get_id oldId i hfind
    exact hdist.set hi (fun j hj hne =>
      hfresh g.objects[j] (Array.getElem_mem hj) (fun heq => hne (hdist j i hj hi (heq.trans hid.symm))))
  · exact putObject_preserves_distinctIds fresh hval hdist

theorem swapObjectById_preserves_objectsValid {g : Game} (oldId : ObjectId) (fresh : GameObject)
    (hval : g.stateIndex.ObjectsValid g.objects) (hdist : DistinctObjectIds g.objects)
    (hfresh : ∀ o ∈ g.objects, o.id ≠ oldId → o.id ≠ fresh.id) :
    (g.swapObjectById oldId fresh).stateIndex.ObjectsValid
      (g.swapObjectById oldId fresh).objects := by
  have hcntB : (g.stateIndex.objCount == g.objects.size) = true := beq_iff_eq.mpr hval.1
  unfold swapObjectById
  dsimp only
  simp only [hcntB, ↓reduceIte]
  split
  · rename_i i hfind
    simp only [hcntB, ↓reduceIte] at hfind
    have hi : i < g.objects.size := g.findObjectIdx?_lt oldId i hfind
    have hid : g.objects[i].id = oldId := g.findObjectIdx?_get_id oldId i hfind
    exact StateIndex.recordReplace_valid hval hdist hi rfl (fun j hj hne =>
      hfresh g.objects[j] (Array.getElem_mem hj) (fun heq => hne (hdist j i hj hi (heq.trans hid.symm))))
  · exact putObject_preserves_objectsValid fresh hval hdist

theorem swapObjectById_preserves_eventsValid (g : Game) (oldId : ObjectId) (fresh : GameObject) :
    (g.swapObjectById oldId fresh).stateIndex.EventsValid
      (g.swapObjectById oldId fresh).events ↔ g.stateIndex.EventsValid g.events := by
  unfold swapObjectById
  let g0 :=
    if g.stateIndex.objCount == g.objects.size then g
    else { g with stateIndex := g.stateIndex.rebuildObjects g.objects }
  have hg0 : g0.stateIndex.EventsValid g0.events ↔ g.stateIndex.EventsValid g.events := by
    dsimp only [g0]; split
    · exact Iff.rfl
    · exact StateIndex.rebuildObjects_preserves_eventsValid g.stateIndex g.objects g.events
  dsimp only
  split
  · rw [StateIndex.recordReplace_preserves_eventsValid]; exact hg0
  · rw [putObject_preserves_eventsValid]; exact hg0

theorem swapObjectById_preserves_indexValid {g : Game} (oldId : ObjectId) (fresh : GameObject)
    (hval : g.stateIndex.Valid g.objects g.events) (hdist : DistinctObjectIds g.objects)
    (hfresh : ∀ o ∈ g.objects, o.id ≠ oldId → o.id ≠ fresh.id) :
    (g.swapObjectById oldId fresh).stateIndex.Valid
      (g.swapObjectById oldId fresh).objects
      (g.swapObjectById oldId fresh).events :=
  ⟨swapObjectById_preserves_objectsValid oldId fresh hval.1 hdist hfresh,
   (swapObjectById_preserves_eventsValid g oldId fresh).mpr hval.2⟩

theorem pushEvent_preserves_distinctIds (g : Game) (e : GameEvent) :
    DistinctObjectIds (g.pushEvent e).objects ↔ DistinctObjectIds g.objects :=
  Iff.rfl

theorem pushEvent_preserves_objectsValid (g : Game) (e : GameEvent) :
    (g.pushEvent e).stateIndex.ObjectsValid (g.pushEvent e).objects ↔
      g.stateIndex.ObjectsValid g.objects := by
  unfold pushEvent
  dsimp only
  split
  · exact StateIndex.recordEvent_preserves_objectsValid g.stateIndex e g.events.size g.objects
  · exact StateIndex.rebuildEvents_preserves_objectsValid g.stateIndex (g.events.push e) g.objects

theorem pushEvent_preserves_eventsValid {g : Game} (e : GameEvent)
    (hev : g.stateIndex.EventsValid g.events) :
    (g.pushEvent e).stateIndex.EventsValid (g.pushEvent e).events := by
  unfold pushEvent
  dsimp only
  split
  · exact StateIndex.recordEvent_valid hev
  · exact StateIndex.rebuildEvents_valid g.stateIndex (g.events.push e)

theorem pushEvent_preserves_indexValid {g : Game} (e : GameEvent)
    (hval : g.stateIndex.Valid g.objects g.events) :
    (g.pushEvent e).stateIndex.Valid (g.pushEvent e).objects (g.pushEvent e).events :=
  ⟨(pushEvent_preserves_objectsValid g e).mpr hval.1,
   pushEvent_preserves_eventsValid e hval.2⟩

theorem zoneObjects_mem_iff {g : Game}
    (hobj : g.stateIndex.ObjectsValid g.objects) (hdist : DistinctObjectIds g.objects)
    (zk : ZoneKind) (o : GameObject) :
    o ∈ g.zoneObjects zk ↔ o ∈ g.objects ∧ o.zone.kind = zk := by
  have ⟨hcnt, _, hzones⟩ := hobj
  have hcntB : (g.stateIndex.objCount == g.objects.size) = true := beq_iff_eq.mpr hcnt
  unfold zoneObjects
  dsimp only
  simp only [hcntB, ↓reduceIte]
  cases hzk : g.stateIndex.zoneIds? zk with
  | none =>
    simp [Array.mem_filter]
  | some ids =>
    obtain ⟨_, hmem⟩ := hzones zk ids hzk
    rw [Array.mem_filterMap]
    constructor
    · rintro ⟨id, _, hres⟩
      cases hf : g.findObject? id with
      | none => simp [hf] at hres
      | some o' =>
        simp only [hf] at hres
        split at hres
        · rename_i hkind
          simp only [Option.some.injEq] at hres
          subst hres
          rw [findObject?_eq_linear hobj hdist id] at hf
          cases hfi : g.objects.findIdx? (·.id == id) with
          | none => simp [hfi] at hf
          | some idx =>
            obtain ⟨hidx, _⟩ := (hdist.findIdx?_eq_some_iff id idx).mp hfi
            simp only [hfi, Option.bind_some, Array.getElem?_eq_getElem hidx, Option.some.injEq] at hf
            subst hf
            exact ⟨Array.getElem_mem hidx, beq_iff_eq.mp hkind⟩
        · cases hres
    · rintro ⟨hmo, hkind⟩
      obtain ⟨idx, hidx, rfl⟩ := Array.mem_iff_getElem.mp hmo
      refine ⟨g.objects[idx].id, (hmem _).mpr ⟨g.objects[idx], Array.getElem_mem hidx, rfl, hkind⟩, ?_⟩
      have hfi : g.objects.findIdx? (·.id == g.objects[idx].id) = some idx :=
        (hdist.findIdx?_eq_some_iff g.objects[idx].id idx).mpr ⟨hidx, rfl⟩
      have hf : g.findObject? g.objects[idx].id = some g.objects[idx] := by
        rw [findObject?_eq_linear hobj hdist, hfi]
        simp [Array.getElem?_eq_getElem hidx]
      simp [hf, hkind]

theorem turnEventRange_covers {g : Game}
    (hev : g.stateIndex.EventsValid g.events) (targetTurn : Nat) :
    let (lo, hi) := g.turnEventRange targetTurn
    lo ≤ hi ∧ hi ≤ g.events.size ∧
    ∀ (i : Nat) (h : i < g.events.size), g.events[i].turn = targetTurn → lo ≤ i ∧ i < hi := by
  obtain ⟨hsz, _, hmono⟩ := hev
  unfold turnEventRange
  dsimp only
  have hszB : (g.stateIndex.indexedEventsSize == g.events.size) = true := beq_iff_eq.mpr hsz
  simp only [hszB, Bool.true_and]
  cases htm : g.stateIndex.turnsMonotonic with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨Nat.zero_le _, Nat.le_refl _, fun i hi _ => ⟨Nat.zero_le _, hi⟩⟩
  | true =>
    simp only [↓reduceIte]
    have htr := (hmono htm).2.2.2 targetTurn
    rcases hpair : g.stateIndex.turnRangeFor targetTurn with ⟨lo, hi⟩
    rw [hpair] at htr
    exact ⟨htr.1, htr.2.1, fun i hiLt hturn => (htr.2.2.2 i).mpr ⟨hiLt, hturn⟩⟩

theorem empty_coreInv : ({} : Game).CoreInv :=
  { seatsAligned := fun _ h => by cases h
    distinctIds := fun _ _ hi => by cases hi
    indexValid := StateIndex.empty_valid
    objIdBounds := fun _ h => by simp at h
    effectIdBounds := fun _ h => by simp at h
    ownedZonesIntegrity := fun _ h => by simp at h
    stackIntegrity := fun _ h => by simp at h
    proposalScopePairing := ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩ }

end Game
end Mtg.Engine
