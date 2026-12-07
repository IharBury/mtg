import Mtg.Engine.Game.State.Core

/-!
# `StateIndex` Object-Index Invariant Proofs (`Mtg.Engine.Proofs.StateIndexObjects`)

Non-precompiled Tier-B kernel-checked theorem suite for `DistinctObjectIds` and
`StateIndex.ObjectsValid` preservation across slot/overflow lookups and object
mutators (`setSlot_get`, `setObjIdx_findObjIdx?`, `empty_objectsValid`,
`recordInsert`, `recordReplace`, `recordRemove`, `rebuildObjects`,
`objectsValid_of_set_same_id_zone`, `objectsValid_of_map_id_zone`), elaborating
in parallel with `Mtg.Engine.Proofs.StateIndexEvents`.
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

theorem addZoneId_findObjIdx? (ix : StateIndex) (id q : ObjectId) (z : Zone) :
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

theorem removeZoneId_findObjIdx? (ix : StateIndex) (id q : ObjectId) (z : Zone) :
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

end StateIndex

end Mtg.Engine
