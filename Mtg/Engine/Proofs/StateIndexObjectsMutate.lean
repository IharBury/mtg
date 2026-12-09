import Mtg.Engine.Proofs.StateIndexObjectsBase

/-!
# `StateIndex` Object Insert/Replace Proofs (`Mtg.Engine.Proofs.StateIndexObjectsMutate`)

Parallel non-precompiled proof shard for `recordInsert` and `recordReplace`
(`ObjectsValid` and `EventsValid` preservation) over `StateIndexObjectsBase`.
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

namespace StateIndex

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

end StateIndex

end Mtg.Engine
