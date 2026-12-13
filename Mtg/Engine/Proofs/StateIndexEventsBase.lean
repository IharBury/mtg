import Mtg.Engine.Game.State.Index

/-!
# `StateIndex` Event-Cache Base Lemmas (`Mtg.Engine.Proofs.StateIndexEventsBase`)

Lightweight shared foundation for the parallel `StateIndex` event-cache proof
suites (`StateIndexEventsRecord` ∥ `StateIndexEventsTruncate`). Imports only
`Mtg.Engine.Game.State.Index` so the entire `StateIndexEvents*` branch
elaborates in parallel with `State.Core` and `StateIndexObjects*`.
-/

namespace Mtg.Engine

namespace StateIndex

theorem setSlot_get_events (slots : Array Nat) (raw val r : Nat) :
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

theorem effectCreatedIdx?_of_lt_cap (ix : StateIndex) (eid : EffectId)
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
  refine ⟨rfl, (fun _ _ hi _ _ => by cases hi), (fun _ => ?_), (fun _ hi => by cases hi)⟩
  refine ⟨(fun _ _ hi _ _ => by cases hi), (fun _ hi => by cases hi), (fun hne => by cases hne), fun t => ?_⟩
  simp [turnRangeFor]

theorem clearEventCaches_valid (ix : StateIndex) : ix.clearEventCaches.EventsValid #[] := by
  refine ⟨rfl, (fun _ _ hi _ _ => by cases hi), (fun _ => ?_), (fun _ hi => by cases hi)⟩
  refine ⟨(fun _ _ hi _ _ => by cases hi), (fun _ hi => by cases hi), (fun hne => by cases hne), fun t => ?_⟩
  simp [clearEventCaches, turnRangeFor]

theorem clearEventCaches_preserves_objectsValid (ix : StateIndex) (objs : Array GameObject) :
    ix.clearEventCaches.ObjectsValid objs ↔ ix.ObjectsValid objs :=
  Iff.rfl

end StateIndex

end Mtg.Engine
