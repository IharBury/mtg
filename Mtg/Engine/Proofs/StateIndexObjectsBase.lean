import Mtg.Engine.Game.State.Core

/-!
# `StateIndex` Object-Index Base Lemmas (`Mtg.Engine.Proofs.StateIndexObjectsBase`)

Lightweight shared foundation for the parallel `StateIndex` object-index proof
suites (`StateIndexObjectsMutate`, `StateIndexObjectsRemove`,
`StateIndexObjectsRebuild`):
- `Game.DistinctObjectIds` preservation and `Array.findIdx?` characterizations
- Slot/overflow lookup and zone-list helpers (`setSlot_get`, `setObjIdx_*`,
  `addZoneId_*`, `removeZoneId_*`, `eraseZoneId_spec`, `array_push_nodup`)
- `empty_objectsValid`, `objectsValid_of_set_same_id_zone`,
  `objectsValid_of_map_id_zone`.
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

theorem objectId_eq_of_raw {a b : ObjectId} (h : a.raw = b.raw) : a = b := by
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

/-! ### `StateIndex` Slot, Zone & Base `ObjectsValid` Lemmas -/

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

theorem findObjIdx?_of_lt_cap (ix : StateIndex) (id : ObjectId)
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

theorem setObjIdx_zoneIds? (ix : StateIndex) (id : ObjectId) (idx? : Option Nat)
    (zk : ZoneKind) :
    (ix.setObjIdx id idx?).zoneIds? zk = ix.zoneIds? zk := by
  unfold setObjIdx
  dsimp only
  split
  · cases zk <;> rfl
  · cases idx? <;> cases zk <;> rfl

theorem setObjIdx_objCount (ix : StateIndex) (id : ObjectId) (idx? : Option Nat) :
    (ix.setObjIdx id idx?).objCount = ix.objCount := by
  unfold setObjIdx
  dsimp only
  split
  · rfl
  · cases idx? <;> rfl

theorem setObjIdx_eventsValid (ix : StateIndex) (id : ObjectId) (idx? : Option Nat)
    (evs : Array GameEvent) :
    (ix.setObjIdx id idx?).EventsValid evs ↔ ix.EventsValid evs := by
  unfold setObjIdx
  dsimp only
  split
  · exact Iff.rfl
  · cases idx? <;> exact Iff.rfl

theorem addZoneId_findObjIdx? (ix : StateIndex) (id q : ObjectId) (z : Zone) :
    (ix.addZoneId id z).findObjIdx? q = ix.findObjIdx? q := by
  cases z <;> rfl

theorem addZoneId_zoneIds? (ix : StateIndex) (id : ObjectId) (z : Zone) (zk : ZoneKind) :
    (ix.addZoneId id z).zoneIds? zk =
      if z.kind = zk then (ix.zoneIds? zk).map (·.push id) else ix.zoneIds? zk := by
  cases z <;> cases zk <;> rfl

theorem addZoneId_eventsValid (ix : StateIndex) (id : ObjectId) (z : Zone)
    (evs : Array GameEvent) :
    (ix.addZoneId id z).EventsValid evs ↔ ix.EventsValid evs := by
  cases z <;> exact Iff.rfl

theorem removeZoneId_findObjIdx? (ix : StateIndex) (id q : ObjectId) (z : Zone) :
    (ix.removeZoneId id z).findObjIdx? q = ix.findObjIdx? q := by
  cases z <;> rfl

theorem removeZoneId_zoneIds? (ix : StateIndex) (id : ObjectId) (z : Zone) (zk : ZoneKind) :
    (ix.removeZoneId id z).zoneIds? zk =
      if z.kind = zk then (ix.zoneIds? zk).map (eraseZoneId · id) else ix.zoneIds? zk := by
  cases z <;> cases zk <;> rfl

theorem removeZoneId_eventsValid (ix : StateIndex) (id : ObjectId) (z : Zone)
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

theorem eraseZoneId_spec (arr : Array ObjectId) (id : ObjectId)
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

theorem array_push_nodup {α : Type} {arr : Array α} {a : α}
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

end StateIndex

end Mtg.Engine
