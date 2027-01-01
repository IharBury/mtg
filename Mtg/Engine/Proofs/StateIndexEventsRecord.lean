import Mtg.Engine.Proofs.StateIndexEventsBase

/-!
# `StateIndex` Event Record & Rebuild Proofs (`Mtg.Engine.Proofs.StateIndexEventsRecord`)

Parallel non-precompiled proof shard for `recordEvent` and `rebuildEvents`
(`EventsValid` and `ObjectsValid` preservation) over `StateIndexEventsBase`.
-/

namespace Mtg.Engine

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

namespace StateIndex

private theorem recordEventFlags_preserves_nonFlagFields (ix : StateIndex) (e : GameEvent) :
    (ix.recordEventFlags e).effectCreatedSlots = ix.effectCreatedSlots ∧
    (ix.recordEventFlags e).effectCreatedOverflow = ix.effectCreatedOverflow ∧
    (ix.recordEventFlags e).turnsMonotonic = ix.turnsMonotonic ∧
    (ix.recordEventFlags e).maxRecordedTurn = ix.maxRecordedTurn ∧
    (ix.recordEventFlags e).turnRanges = ix.turnRanges ∧
    (ix.recordEventFlags e).ObjectsValid = ix.ObjectsValid := by
  unfold recordEventFlags
  dsimp only
  split
  · split
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · split
      · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      · split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem recordEventFlags_monotone (ix : StateIndex) (e : GameEvent) :
    (ix.hasEvokeCast = true → (ix.recordEventFlags e).hasEvokeCast = true) ∧
    (ix.hasBlitzCast = true → (ix.recordEventFlags e).hasBlitzCast = true) ∧
    (ix.hasDashCast = true → (ix.recordEventFlags e).hasDashCast = true) ∧
    (ix.hasDrawFromEmpty = true → (ix.recordEventFlags e).hasDrawFromEmpty = true) ∧
    (ix.hasPlayFromExilePerm = true → (ix.recordEventFlags e).hasPlayFromExilePerm = true) ∧
    (ix.hasFlashbackPerm = true → (ix.recordEventFlags e).hasFlashbackPerm = true) ∧
    (ix.hasHarmonizePerm = true → (ix.recordEventFlags e).hasHarmonizePerm = true) ∧
    (ix.hasChosenXEvent = true → (ix.recordEventFlags e).hasChosenXEvent = true) ∧
    (ix.hasMonstrosityLkiEvent = true → (ix.recordEventFlags e).hasMonstrosityLkiEvent = true) ∧
    (ix.hasPausedBatchEvent = true → (ix.recordEventFlags e).hasPausedBatchEvent = true) := by
  unfold recordEventFlags
  dsimp only
  split
  · split
    · exact ⟨fun _ => rfl, id, id, id, id, id, id,
        fun h => by simp [h], fun h => by simp [h], fun h => by simp [h]⟩
    · split
      · exact ⟨id, fun _ => rfl, id, id, id, id, id,
          fun h => by simp [h], fun h => by simp [h], fun h => by simp [h]⟩
      · split
        · exact ⟨id, id, fun _ => rfl, id, id, id, id,
            fun h => by simp [h], fun h => by simp [h], fun h => by simp [h]⟩
        · exact ⟨id, id, id, id, id, id, id,
            fun h => by simp [h], fun h => by simp [h], fun h => by simp [h]⟩
  · exact ⟨fun h => by simp [h], fun h => by simp [h], fun h => by simp [h], id, id, id, id,
      fun h => by simp [h], fun h => by simp [h], fun h => by simp [h]⟩
  · exact ⟨id, id, id, fun _ => rfl, id, id, id,
      fun h => by simp [h], fun h => by simp [h], fun h => by simp [h]⟩
  · split
    · exact ⟨id, id, id, id, fun _ => rfl, id, id,
        fun h => by simp [h], fun h => by simp [h], fun h => by simp [h]⟩
    · exact ⟨id, id, id, id, id, fun _ => rfl, id,
        fun h => by simp [h], fun h => by simp [h], fun h => by simp [h]⟩
    · exact ⟨id, id, id, id, id, id, fun _ => rfl,
        fun h => by simp [h], fun h => by simp [h], fun h => by simp [h]⟩
    · exact ⟨id, id, id, id, id, id, id,
        fun h => by simp [h], fun h => by simp [h], fun h => by simp [h]⟩
  · exact ⟨id, id, id, id, id, id, id,
      fun h => by simp [h], fun h => by simp [h], fun h => by simp [h]⟩

private theorem recordEventFlags_sets (ix : StateIndex) (e : GameEvent) :
    (isEvokeCastEvent e = true → (ix.recordEventFlags e).hasEvokeCast = true) ∧
    (isBlitzCastEvent e = true → (ix.recordEventFlags e).hasBlitzCast = true) ∧
    (isDashCastEvent e = true → (ix.recordEventFlags e).hasDashCast = true) ∧
    (isDrawFromEmptyEvent e = true → (ix.recordEventFlags e).hasDrawFromEmpty = true) ∧
    (isPlayFromExilePermEvent e = true → (ix.recordEventFlags e).hasPlayFromExilePerm = true) ∧
    (isFlashbackPermEvent e = true → (ix.recordEventFlags e).hasFlashbackPerm = true) ∧
    (isHarmonizePermEvent e = true → (ix.recordEventFlags e).hasHarmonizePerm = true) ∧
    (isChosenXEvent e = true → (ix.recordEventFlags e).hasChosenXEvent = true) ∧
    (isMonstrosityLkiEvent e = true → (ix.recordEventFlags e).hasMonstrosityLkiEvent = true) ∧
    (isPausedBatchEvent e = true → (ix.recordEventFlags e).hasPausedBatchEvent = true) := by
  have htail :
      (isChosenXEvent e = true → (ix.recordEventFlags e).hasChosenXEvent = true) ∧
      (isMonstrosityLkiEvent e = true → (ix.recordEventFlags e).hasMonstrosityLkiEvent = true) ∧
      (isPausedBatchEvent e = true → (ix.recordEventFlags e).hasPausedBatchEvent = true) := by
    unfold recordEventFlags
    exact ⟨fun h => by simp [h], fun h => by simp [h], fun h => by simp [h]⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, htail.1, htail.2.1, htail.2.2⟩
  · intro h
    unfold isEvokeCastEvent at h
    unfold recordEventFlags
    cases hch : e.change with
    | engine _ => simp [hch] at h
    | rules r =>
      cases r with
      | cast c =>
        cases c with
        | proposed _ _ _ way =>
          cases way with
          | alternative s =>
            simp only [hch] at h ⊢
            by_cases hs : s = "evoke"
            · subst hs; rfl
            · simp [hs] at h
          | _ => simp [hch] at h
        | announced _ _ _ costs =>
          simp only [hch] at h ⊢
          simp [h]
        | _ => simp [hch] at h
      | _ => simp [hch] at h
  · intro h
    unfold isBlitzCastEvent at h
    unfold recordEventFlags
    cases hch : e.change with
    | engine _ => simp [hch] at h
    | rules r =>
      cases r with
      | cast c =>
        cases c with
        | proposed _ _ _ way =>
          cases way with
          | alternative s =>
            simp only [hch] at h ⊢
            by_cases hs : s = "blitz"
            · subst hs; rfl
            · simp [hs] at h
          | _ => simp [hch] at h
        | announced _ _ _ costs =>
          simp only [hch] at h ⊢
          simp [h]
        | _ => simp [hch] at h
      | _ => simp [hch] at h
  · intro h
    unfold isDashCastEvent at h
    unfold recordEventFlags
    cases hch : e.change with
    | engine _ => simp [hch] at h
    | rules r =>
      cases r with
      | cast c =>
        cases c with
        | proposed _ _ _ way =>
          cases way with
          | alternative s =>
            simp only [hch] at h ⊢
            by_cases hs : s = "dash"
            · subst hs; rfl
            · simp [hs] at h
          | _ => simp [hch] at h
        | announced _ _ _ costs =>
          simp only [hch] at h ⊢
          simp [h]
        | _ => simp [hch] at h
      | _ => simp [hch] at h
  · intro h
    unfold isDrawFromEmptyEvent at h
    unfold recordEventFlags
    cases hch : e.change with
    | engine _ => simp [hch] at h
    | rules r =>
      cases r with
      | player p =>
        cases p with
        | drawFromEmptyAttempted _ => simp
        | _ => simp [hch] at h
      | _ => simp [hch] at h
  · intro h
    unfold isPlayFromExilePermEvent at h
    unfold recordEventFlags
    cases hch : e.change with
    | engine _ => simp [hch] at h
    | rules r =>
      cases r with
      | continuousEffect ce =>
        cases ce with
        | created _ spec =>
          cases spec with
          | permission _ perm _ =>
            cases perm with
            | playFromExile _ _ => simp
            | _ => simp [hch] at h
          | _ => simp [hch] at h
        | _ => simp [hch] at h
      | _ => simp [hch] at h
  · intro h
    unfold isFlashbackPermEvent at h
    unfold recordEventFlags
    cases hch : e.change with
    | engine _ => simp [hch] at h
    | rules r =>
      cases r with
      | continuousEffect ce =>
        cases ce with
        | created _ spec =>
          cases spec with
          | permission _ perm _ =>
            cases perm with
            | flashback _ _ => simp
            | _ => simp [hch] at h
          | _ => simp [hch] at h
        | _ => simp [hch] at h
      | _ => simp [hch] at h
  · intro h
    unfold isHarmonizePermEvent at h
    unfold recordEventFlags
    cases hch : e.change with
    | engine _ => simp [hch] at h
    | rules r =>
      cases r with
      | continuousEffect ce =>
        cases ce with
        | created _ spec =>
          cases spec with
          | permission _ perm _ =>
            cases perm with
            | harmonize _ => simp
            | _ => simp [hch] at h
          | _ => simp [hch] at h
        | _ => simp [hch] at h
      | _ => simp [hch] at h

private theorem recordEvent_flags_eq (ix : StateIndex) (e : GameEvent) (evIdx : Nat) :
    (ix.recordEvent e evIdx).hasEvokeCast = (ix.recordEventFlags e).hasEvokeCast ∧
    (ix.recordEvent e evIdx).hasBlitzCast = (ix.recordEventFlags e).hasBlitzCast ∧
    (ix.recordEvent e evIdx).hasDashCast = (ix.recordEventFlags e).hasDashCast ∧
    (ix.recordEvent e evIdx).hasDrawFromEmpty = (ix.recordEventFlags e).hasDrawFromEmpty ∧
    (ix.recordEvent e evIdx).hasPlayFromExilePerm = (ix.recordEventFlags e).hasPlayFromExilePerm ∧
    (ix.recordEvent e evIdx).hasFlashbackPerm = (ix.recordEventFlags e).hasFlashbackPerm ∧
    (ix.recordEvent e evIdx).hasHarmonizePerm = (ix.recordEventFlags e).hasHarmonizePerm ∧
    (ix.recordEvent e evIdx).hasChosenXEvent = (ix.recordEventFlags e).hasChosenXEvent ∧
    (ix.recordEvent e evIdx).hasMonstrosityLkiEvent = (ix.recordEventFlags e).hasMonstrosityLkiEvent ∧
    (ix.recordEvent e evIdx).hasPausedBatchEvent = (ix.recordEventFlags e).hasPausedBatchEvent := by
  unfold recordEvent
  let ix0 := ix.recordEventFlags e
  let ix1 :=
    match e.change with
    | .rules (.continuousEffect (.created eid _)) =>
      let raw := eid.raw
      if raw < stateIndexSlotCap then
        { ix0 with effectCreatedSlots := setSlot ix0.effectCreatedSlots raw (evIdx + 1) }
      else
        { ix0 with effectCreatedOverflow := ix0.effectCreatedOverflow.insert eid evIdx }
    | _ => ix0
  have h1 :
      ix1.hasEvokeCast = ix0.hasEvokeCast ∧
      ix1.hasBlitzCast = ix0.hasBlitzCast ∧
      ix1.hasDashCast = ix0.hasDashCast ∧
      ix1.hasDrawFromEmpty = ix0.hasDrawFromEmpty ∧
      ix1.hasPlayFromExilePerm = ix0.hasPlayFromExilePerm ∧
      ix1.hasFlashbackPerm = ix0.hasFlashbackPerm ∧
      ix1.hasHarmonizePerm = ix0.hasHarmonizePerm ∧
      ix1.hasChosenXEvent = ix0.hasChosenXEvent ∧
      ix1.hasMonstrosityLkiEvent = ix0.hasMonstrosityLkiEvent ∧
      ix1.hasPausedBatchEvent = ix0.hasPausedBatchEvent := by
    dsimp only [ix1]
    split
    · split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  dsimp only
  split
  · exact h1
  · split
    · split <;> exact h1
    · exact h1

private theorem recordEvent_effectCreatedIdx? (ix : StateIndex) (e : GameEvent) (evIdx : Nat)
    (eid : EffectId) :
    (ix.recordEvent e evIdx).effectCreatedIdx? eid =
      match e.change with
      | .rules (.continuousEffect (.created eid0 _)) =>
        if eid = eid0 then some evIdx else ix.effectCreatedIdx? eid
      | _ => ix.effectCreatedIdx? eid := by
  have hnf := recordEventFlags_preserves_nonFlagFields ix e
  let ix0 := ix.recordEventFlags e
  have hix0_eff : ix0.effectCreatedIdx? eid = ix.effectCreatedIdx? eid := by
    unfold effectCreatedIdx?
    dsimp only [ix0]
    rw [hnf.1, hnf.2.1]
  let ix1 :=
    match e.change with
    | .rules (.continuousEffect (.created eid0 _)) =>
      let raw := eid0.raw
      if raw < stateIndexSlotCap then
        { ix0 with effectCreatedSlots := setSlot ix0.effectCreatedSlots raw (evIdx + 1) }
      else
        { ix0 with effectCreatedOverflow := ix0.effectCreatedOverflow.insert eid0 evIdx }
    | _ => ix0
  have hsame : (ix.recordEvent e evIdx).effectCreatedIdx? eid = ix1.effectCreatedIdx? eid := by
    unfold recordEvent
    dsimp only [ix1, ix0]
    split
    · rfl
    · split
      · split <;> rfl
      · rfl
  rw [hsame]
  dsimp only [ix1]
  cases hch : e.change with
  | engine _ => exact hix0_eff
  | rules r =>
    cases r with
    | continuousEffect ce =>
      cases ce with
      | expired _ _ => exact hix0_eff
      | created eid0 spec =>
        dsimp only
        by_cases hcap0 : eid0.raw < stateIndexSlotCap
        · simp only [hcap0, ↓reduceIte]
          by_cases hcap : eid.raw < stateIndexSlotCap
          · rw [effectCreatedIdx?_of_lt_cap _ eid hcap, effectCreatedIdx?_of_lt_cap ix eid hcap]
            simp only [setSlot_get_events, ix0, hnf.1]
            by_cases heq : eid = eid0
            · subst heq; simp
            · have hraw : eid.raw ≠ eid0.raw := fun h => heq (by cases eid; cases eid0; exact congrArg EffectId.mk h)
              simp [heq, hraw]
          · have heq : eid ≠ eid0 := fun h => hcap (h ▸ hcap0)
            simp only [heq, ↓reduceIte]
            unfold effectCreatedIdx?
            simp [hcap, ix0, hnf.2.1]
        · simp only [hcap0, ↓reduceIte]
          by_cases hcap : eid.raw < stateIndexSlotCap
          · have heq : eid ≠ eid0 := fun h => hcap0 (h ▸ hcap)
            simp only [heq, ↓reduceIte]
            unfold effectCreatedIdx?
            simp [hcap, ix0, hnf.1]
          · unfold effectCreatedIdx?
            simp only [hcap, ↓reduceIte]
            change (ix0.effectCreatedOverflow.insert eid0 evIdx)[eid]? = _
            rw [Std.HashMap.getElem?_insert, hnf.2.1]
            by_cases heq : eid = eid0
            · subst heq; simp
            · have hne : (eid0 == eid) = false := beq_eq_false_iff_ne.mpr (Ne.symm heq)
              simp [heq, hne]
    | _ => exact hix0_eff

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
  obtain ⟨hsz, heff, hmono, hflags⟩ := hval
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold recordEvent
    dsimp only
    split
    · rename_i h0
      have hz : evs.size = 0 := beq_iff_eq.mp h0
      simp [hz]
    · split
      · split <;> simp
      · simp
  · intro eid i hi hcr hlast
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
  · intro htm
    have hnf := recordEventFlags_preserves_nonFlagFields ix e
    let ix0 := ix.recordEventFlags e
    let ix1 :=
      match e.change with
      | .rules (.continuousEffect (.created eid _)) =>
        let raw := eid.raw
        if raw < stateIndexSlotCap then
          { ix0 with effectCreatedSlots := setSlot ix0.effectCreatedSlots raw (evs.size + 1) }
        else
          { ix0 with effectCreatedOverflow := ix0.effectCreatedOverflow.insert eid evs.size }
      | _ => ix0
    have hix1_fields : ix1.turnsMonotonic = ix.turnsMonotonic ∧
        ix1.maxRecordedTurn = ix.maxRecordedTurn ∧ ix1.turnRanges = ix.turnRanges := by
      dsimp only [ix1, ix0]
      cases e.change with
      | engine _ => exact ⟨hnf.2.2.1, hnf.2.2.2.1, hnf.2.2.2.2.1⟩
      | rules r =>
        cases r with
        | continuousEffect ce =>
          cases ce with
          | expired _ _ => exact ⟨hnf.2.2.1, hnf.2.2.2.1, hnf.2.2.2.2.1⟩
          | created eid _ =>
            dsimp only
            split <;> exact ⟨hnf.2.2.1, hnf.2.2.2.1, hnf.2.2.2.2.1⟩
        | _ => exact ⟨hnf.2.2.1, hnf.2.2.2.1, hnf.2.2.2.2.1⟩
    obtain ⟨hix1_tm, hix1_max, hix1_tr⟩ := hix1_fields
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
        · have hgtMax : ix.maxRecordedTurn < e.turn := by omega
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
      · have hcondB : (ix1.turnsMonotonic && decide (e.turn ≥ ix1.maxRecordedTurn)) = false := by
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
  · intro i hi
    have hfeq := recordEvent_flags_eq ix e evs.size
    have hmon := recordEventFlags_monotone ix e
    have hset := recordEventFlags_sets ix e
    simp only [Array.size_push] at hi
    by_cases hieq : i = evs.size
    · subst hieq
      simp only [Array.getElem_push_eq]
      rw [hfeq.1, hfeq.2.1, hfeq.2.2.1, hfeq.2.2.2.1, hfeq.2.2.2.2.1, hfeq.2.2.2.2.2.1,
        hfeq.2.2.2.2.2.2.1, hfeq.2.2.2.2.2.2.2.1, hfeq.2.2.2.2.2.2.2.2.1, hfeq.2.2.2.2.2.2.2.2.2]
      exact hset
    · have hilt : i < evs.size := by omega
      simp only [Array.getElem_push_lt hilt]
      have hf := hflags i hilt
      rw [hfeq.1, hfeq.2.1, hfeq.2.2.1, hfeq.2.2.2.1, hfeq.2.2.2.2.1, hfeq.2.2.2.2.2.1,
        hfeq.2.2.2.2.2.2.1, hfeq.2.2.2.2.2.2.2.1, hfeq.2.2.2.2.2.2.2.2.1, hfeq.2.2.2.2.2.2.2.2.2]
      exact ⟨fun h => hmon.1 (hf.1 h), fun h => hmon.2.1 (hf.2.1 h),
        fun h => hmon.2.2.1 (hf.2.2.1 h), fun h => hmon.2.2.2.1 (hf.2.2.2.1 h),
        fun h => hmon.2.2.2.2.1 (hf.2.2.2.2.1 h), fun h => hmon.2.2.2.2.2.1 (hf.2.2.2.2.2.1 h),
        fun h => hmon.2.2.2.2.2.2.1 (hf.2.2.2.2.2.2.1 h),
        fun h => hmon.2.2.2.2.2.2.2.1 (hf.2.2.2.2.2.2.2.1 h),
        fun h => hmon.2.2.2.2.2.2.2.2.1 (hf.2.2.2.2.2.2.2.2.1 h),
        fun h => hmon.2.2.2.2.2.2.2.2.2 (hf.2.2.2.2.2.2.2.2.2 h)⟩

theorem recordEvent_preserves_objectsValid (ix : StateIndex) (e : GameEvent) (evIdx : Nat)
    (objs : Array GameObject) :
    (ix.recordEvent e evIdx).ObjectsValid objs ↔ ix.ObjectsValid objs := by
  have hnf := recordEventFlags_preserves_nonFlagFields ix e
  have hobj0 : (ix.recordEventFlags e).ObjectsValid objs ↔ ix.ObjectsValid objs := by
    rw [hnf.2.2.2.2.2]
  unfold recordEvent
  let ix0 := ix.recordEventFlags e
  let ix1 :=
    match e.change with
    | .rules (.continuousEffect (.created eid _)) =>
      let raw := eid.raw
      if raw < stateIndexSlotCap then
        { ix0 with effectCreatedSlots := setSlot ix0.effectCreatedSlots raw (evIdx + 1) }
      else
        { ix0 with effectCreatedOverflow := ix0.effectCreatedOverflow.insert eid evIdx }
    | _ => ix0
  have h1 : ix1.ObjectsValid objs ↔ ix.ObjectsValid objs := by
    dsimp only [ix1]
    cases e.change with
    | engine _ => exact hobj0
    | rules r =>
      cases r with
      | continuousEffect ce =>
        cases ce with
        | expired _ _ => exact hobj0
        | created _ _ => dsimp only; split <;> exact hobj0
      | _ => exact hobj0
  dsimp only
  split
  · exact h1
  · split
    · split <;> exact h1
    · exact h1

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

end Mtg.Engine
