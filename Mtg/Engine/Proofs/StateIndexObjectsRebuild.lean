import Mtg.Engine.Proofs.StateIndexObjectsBase

/-!
# `StateIndex` Object Rebuild Proofs (`Mtg.Engine.Proofs.StateIndexObjectsRebuild`)

Parallel non-precompiled proof shard for `rebuildObjects` (`ObjectsValid` and
`EventsValid` preservation) over `StateIndexObjectsBase`.
-/

namespace Mtg.Engine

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

namespace StateIndex

private def zoneArrFor (bf stk ex cmd ant out : Array ObjectId) : ZoneKind → Option (Array ObjectId)
  | .battlefield => some bf
  | .stack => some stk
  | .exile => some ex
  | .command => some cmd
  | .ante => some ant
  | .outside => some out
  | .library | .hand | .graveyard => none

private theorem zoneArrFor_push_bf (bf stk ex cmd ant out : Array ObjectId) (id : ObjectId) (zk : ZoneKind) :
    zoneArrFor (bf.push id) stk ex cmd ant out zk =
      if ZoneKind.battlefield = zk then (zoneArrFor bf stk ex cmd ant out zk).map (·.push id)
      else zoneArrFor bf stk ex cmd ant out zk := by
  cases zk <;> rfl

private theorem zoneArrFor_push_stk (bf stk ex cmd ant out : Array ObjectId) (id : ObjectId) (zk : ZoneKind) :
    zoneArrFor bf (stk.push id) ex cmd ant out zk =
      if ZoneKind.stack = zk then (zoneArrFor bf stk ex cmd ant out zk).map (·.push id)
      else zoneArrFor bf stk ex cmd ant out zk := by
  cases zk <;> rfl

private theorem zoneArrFor_push_ex (bf stk ex cmd ant out : Array ObjectId) (id : ObjectId) (zk : ZoneKind) :
    zoneArrFor bf stk (ex.push id) cmd ant out zk =
      if ZoneKind.exile = zk then (zoneArrFor bf stk ex cmd ant out zk).map (·.push id)
      else zoneArrFor bf stk ex cmd ant out zk := by
  cases zk <;> rfl

private theorem zoneArrFor_push_cmd (bf stk ex cmd ant out : Array ObjectId) (id : ObjectId) (zk : ZoneKind) :
    zoneArrFor bf stk ex (cmd.push id) ant out zk =
      if ZoneKind.command = zk then (zoneArrFor bf stk ex cmd ant out zk).map (·.push id)
      else zoneArrFor bf stk ex cmd ant out zk := by
  cases zk <;> rfl

private theorem zoneArrFor_push_ant (bf stk ex cmd ant out : Array ObjectId) (id : ObjectId) (zk : ZoneKind) :
    zoneArrFor bf stk ex cmd (ant.push id) out zk =
      if ZoneKind.ante = zk then (zoneArrFor bf stk ex cmd ant out zk).map (·.push id)
      else zoneArrFor bf stk ex cmd ant out zk := by
  cases zk <;> rfl

private theorem zoneArrFor_push_out (bf stk ex cmd ant out : Array ObjectId) (id : ObjectId) (zk : ZoneKind) :
    zoneArrFor bf stk ex cmd ant (out.push id) zk =
      if ZoneKind.outside = zk then (zoneArrFor bf stk ex cmd ant out zk).map (·.push id)
      else zoneArrFor bf stk ex cmd ant out zk := by
  cases zk <;> rfl

private theorem zoneArrFor_noop_lib (bf stk ex cmd ant out : Array ObjectId) (id : ObjectId) (zk : ZoneKind) :
    zoneArrFor bf stk ex cmd ant out zk =
      if ZoneKind.library = zk then (zoneArrFor bf stk ex cmd ant out zk).map (·.push id)
      else zoneArrFor bf stk ex cmd ant out zk := by
  cases zk <;> rfl

private theorem zoneArrFor_noop_hand (bf stk ex cmd ant out : Array ObjectId) (id : ObjectId) (zk : ZoneKind) :
    zoneArrFor bf stk ex cmd ant out zk =
      if ZoneKind.hand = zk then (zoneArrFor bf stk ex cmd ant out zk).map (·.push id)
      else zoneArrFor bf stk ex cmd ant out zk := by
  cases zk <;> rfl

private theorem zoneArrFor_noop_gy (bf stk ex cmd ant out : Array ObjectId) (id : ObjectId) (zk : ZoneKind) :
    zoneArrFor bf stk ex cmd ant out zk =
      if ZoneKind.graveyard = zk then (zoneArrFor bf stk ex cmd ant out zk).map (·.push id)
      else zoneArrFor bf stk ex cmd ant out zk := by
  cases zk <;> rfl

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
    have hmax' : ∀ k (hk : k < objs.size), objs[k].id.raw < stateIndexSlotCap → objs[k].id.raw < slots'.size := by
      intro k hk hcap
      dsimp only [slots']
      split
      · simp [hmax k hk hcap]
      · exact hmax k hk hcap
    have hrec : ∀ (bf' stk' ex' cmd' ant' out' : Array ObjectId),
        (∀ zk, zoneArrFor bf' stk' ex' cmd' ant' out' zk =
          if o.zone.kind = zk then (zoneArrFor bf stk ex cmd ant out zk).map (·.push o.id)
          else zoneArrFor bf stk ex cmd ant out zk) →
        (rebuildObjectsLoop ix objs (i + 1) slots' overflow' bf' stk' ex' cmd' ant' out' hmax').ObjectsValid objs :=
      fun bf' stk' ex' cmd' ant' out' heq =>
        rebuildObjectsLoop_valid ix objs hdist (i + 1) (by omega) slots' overflow'
          bf' stk' ex' cmd' ant' out' hmax' hslots' hover' (hzPush bf' stk' ex' cmd' ant' out' heq)
    cases hoz : o.zone with
    | battlefield => exact hrec _ _ _ _ _ _ (fun zk => by rw [show o.zone.kind = .battlefield by rw [hoz]; rfl]; exact zoneArrFor_push_bf bf stk ex cmd ant out o.id zk)
    | stack => exact hrec _ _ _ _ _ _ (fun zk => by rw [show o.zone.kind = .stack by rw [hoz]; rfl]; exact zoneArrFor_push_stk bf stk ex cmd ant out o.id zk)
    | exile => exact hrec _ _ _ _ _ _ (fun zk => by rw [show o.zone.kind = .exile by rw [hoz]; rfl]; exact zoneArrFor_push_ex bf stk ex cmd ant out o.id zk)
    | command => exact hrec _ _ _ _ _ _ (fun zk => by rw [show o.zone.kind = .command by rw [hoz]; rfl]; exact zoneArrFor_push_cmd bf stk ex cmd ant out o.id zk)
    | ante => exact hrec _ _ _ _ _ _ (fun zk => by rw [show o.zone.kind = .ante by rw [hoz]; rfl]; exact zoneArrFor_push_ant bf stk ex cmd ant out o.id zk)
    | outside _ => exact hrec _ _ _ _ _ _ (fun zk => by rw [show o.zone.kind = .outside by rw [hoz]; rfl]; exact zoneArrFor_push_out bf stk ex cmd ant out o.id zk)
    | library _ => exact hrec _ _ _ _ _ _ (fun zk => by rw [show o.zone.kind = .library by rw [hoz]; rfl]; exact zoneArrFor_noop_lib bf stk ex cmd ant out o.id zk)
    | hand _ => exact hrec _ _ _ _ _ _ (fun zk => by rw [show o.zone.kind = .hand by rw [hoz]; rfl]; exact zoneArrFor_noop_hand bf stk ex cmd ant out o.id zk)
    | graveyard _ => exact hrec _ _ _ _ _ _ (fun zk => by rw [show o.zone.kind = .graveyard by rw [hoz]; rfl]; exact zoneArrFor_noop_gy bf stk ex cmd ant out o.id zk)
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
  · rename_i hi
    dsimp only
    have hstep : ∀ bf' stk' ex' cmd' ant' out' slots' overflow' hmax',
        (rebuildObjectsLoop ix objs (i + 1) slots' overflow' bf' stk' ex' cmd' ant' out' hmax').EventsValid evs ↔
          ix.EventsValid evs :=
      fun bf' stk' ex' cmd' ant' out' slots' overflow' hmax' =>
        rebuildObjectsLoop_eventsValid ix objs (i + 1) slots' overflow' bf' stk' ex' cmd' ant' out' hmax' evs
    cases objs[i].zone <;> exact hstep ..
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

end StateIndex

end Mtg.Engine
