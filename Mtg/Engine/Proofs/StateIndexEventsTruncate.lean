import Mtg.Engine.Proofs.StateIndexEventsBase

/-!
# `StateIndex` Event Truncation Proofs (`Mtg.Engine.Proofs.StateIndexEventsTruncate`)

Parallel non-precompiled proof shard for `truncateTurnRanges` and
`truncateEvents` (monotonic preservation, non-monotonic cache invalidation,
and `ObjectsValid` preservation) over `StateIndexEventsBase`.
-/

namespace Mtg.Engine

namespace StateIndex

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
    · have hnoEarly : ∀ (j : Nat) (hj : j < newSize), (evs[j]'(by omega)).turn ≠ i' := by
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
    · have hiEq : i' = tStar := by omega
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
  obtain ⟨hsz, heff, htm, hflags⟩ := hval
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
    exact ⟨hsz, heff, htm, hflags⟩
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
      refine ⟨hexSz.symm, ?_, ?_, ?_⟩
      · intro eid i hi hcr _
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
      · intro i hi
        have hiLt : i < newSize := by omega
        simp only [Array.getElem_extract, Nat.zero_add]
        exact hflags i (by omega)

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

end StateIndex

end Mtg.Engine
