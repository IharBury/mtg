import Mtg.Engine.Proofs.StateIndexObjectsBase

/-!
# `StateIndex` Object Removal Proofs (`Mtg.Engine.Proofs.StateIndexObjectsRemove`)

Parallel non-precompiled proof shard for `recordRemove` (`ObjectsValid` and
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

namespace StateIndex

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

end StateIndex

end Mtg.Engine
