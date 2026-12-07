import Mtg.Engine.Game.State.Index

/-!
# `StateIndex` Event-Cache Invariant Proofs (`Mtg.Engine.Proofs.StateIndexEvents`)

Non-precompiled Tier-B kernel-checked theorem suite for `StateIndex.EventsValid`
preservation across `empty_eventsValid`, `clearEventCaches`, `recordEvent`,
`truncateEvents` (monotonic preservation + non-monotonic cache invalidation),
and `rebuildEvents`. Imports only `Mtg.Engine.Game.State.Index` so it elaborates
in parallel with `Mtg.Engine.Proofs.StateIndexObjects` and `State.Core`.
-/

namespace Mtg.Engine

/-! ### Local Lawful `BEq` / `Hashable` Instances -/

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

private theorem setSlot_get (slots : Array Nat) (raw val r : Nat) :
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

theorem empty_eventsValid : ({} : StateIndex).EventsValid #[] := by
  refine ⟨rfl, (fun _ _ hi _ _ => by cases hi), fun _ => ?_⟩
  refine ⟨(fun _ _ hi _ _ => by cases hi), (fun _ hi => by cases hi), (fun hne => by cases hne), fun t => ?_⟩
  simp [turnRangeFor]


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

end Mtg.Engine
