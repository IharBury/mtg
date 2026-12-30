import Mtg.Engine.Game.ManaSolver.Uniqueness

/-!
# Mana Solver & Activation-Cost Search Contract Proofs (`Mtg.Engine.Proofs.ManaSolver`)

Non-precompiled Tier-B kernel-checked post-condition suite for Phase 6
(`Game/ManaSolver/*` and `Game/ActivationCosts/*`):
- `ManaVec` algebraic laws (`manaVecTotal_zero`, `manaVecTotal_addAt`,
  `manaVecTotal_add`, `manaVecTotal_addScaled`, `manaVecSingleIdx?_some_iff`)
- `maxAffordableX` binary-search post-conditions (`bracketMaxTrue_post`,
  `bsearchMaxTrue_post`, `maxAffordableXSearch_post`, `maxAffordableXFrom_post`,
  `maxAffordableX_post`)
- `searchCombinations` size, subset, strictly-increasing index, and `Nodup`
  guarantees (`searchCombinations_size_and_subset`)
- `searchDisjointPicks` disjointness invariant across tapped, removed,
  pre-tapped, and already-used objects (`searchDisjointPicks_disjoint`)
- `ManaSpentInterest.merge` commutativity, idempotence, and associativity on
  field membership (`ManaSpentInterest.merge_comm`, `ManaSpentInterest.merge_idem`,
  `ManaSpentInterest.merge_assoc`)

`solveSingleUnitFlow` soundness (`solveSingleUnitFlow_sound`) lives in the
parallel `Mtg.Engine.Proofs.ManaSolverFlow` suite (rooted on `Mtg.Engine.ManaFlow`).
-/

namespace Mtg.Engine
namespace Game

/-! ### Local `LawfulBEq` Instances -/

private local instance instLawfulBEqObjectId : LawfulBEq ObjectId where
  eq_of_beq {a b} h := by
    cases a with | mk va =>
    cases b with | mk vb =>
    have hv : (va == vb) = true := h
    rw [eq_of_beq hv]
  rfl {a} := by
    cases a with | mk va =>
    change (va == va) = true
    exact beq_self_eq_true va

private local instance instLawfulBEqColor : LawfulBEq Color where
  eq_of_beq {a b} h := by
    cases a <;> cases b <;> first | rfl | cases h
  rfl {a} := by
    cases a <;> rfl

private theorem manaObjectPred_beq_eq : ∀ {a b : ManaObjectPred}, (a == b) = true → a = b := by
  intro a
  induction a with
  | any => intro b h; cases b <;> first | rfl | exact nomatch h
  | hasType t1 =>
    intro b h; cases b with
    | hasType t2 =>
      exact congrArg ManaObjectPred.hasType (by
        change (t1 == t2) = true at h
        cases t1 <;> cases t2 <;> first | rfl | cases h)
    | _ => exact nomatch h
  | hasSupertype s1 =>
    intro b h; cases b with
    | hasSupertype s2 =>
      exact congrArg ManaObjectPred.hasSupertype (by
        change (s1 == s2) = true at h
        cases s1 <;> cases s2 <;> first | rfl | cases h)
    | _ => exact nomatch h
  | hasSubtype s1 =>
    intro b h; cases b with
    | hasSubtype s2 =>
      cases s1; cases s2; rename_i i1 i2
      change (i1 == i2) = true at h
      exact congrArg ManaObjectPred.hasSubtype (congrArg CardSubtype.mk (eq_of_beq h))
    | _ => exact nomatch h
  | hasChosenSubtype => intro b h; cases b <;> first | rfl | exact nomatch h
  | isCommander => intro b h; cases b <;> first | rfl | exact nomatch h
  | isColorless => intro b h; cases b <;> first | rfl | exact nomatch h
  | isMulticolored => intro b h; cases b <;> first | rfl | exact nomatch h
  | isMonocoloredOfColor c1 =>
    intro b h; cases b with
    | isMonocoloredOfColor c2 =>
      exact congrArg ManaObjectPred.isMonocoloredOfColor (eq_of_beq (show (c1 == c2) = true from h))
    | _ => exact nomatch h
  | isMonocoloredOfChosenColor => intro b h; cases b <;> first | rfl | exact nomatch h
  | manaValueAtLeast n1 =>
    intro b h; cases b with
    | manaValueAtLeast n2 =>
      exact congrArg ManaObjectPred.manaValueAtLeast (eq_of_beq (show (n1 == n2) = true from h))
    | _ => exact nomatch h
  | manaValueAtMost n1 =>
    intro b h; cases b with
    | manaValueAtMost n2 =>
      exact congrArg ManaObjectPred.manaValueAtMost (eq_of_beq (show (n1 == n2) = true from h))
    | _ => exact nomatch h
  | hasXInManaCost => intro b h; cases b <;> first | rfl | exact nomatch h
  | hasFreerunning => intro b h; cases b <;> first | rfl | exact nomatch h
  | hasDevoid => intro b h; cases b <;> first | rfl | exact nomatch h
  | isOutlaw => intro b h; cases b <;> first | rfl | exact nomatch h
  | notOwnedByCaster => intro b h; cases b <;> first | rfl | exact nomatch h
  | faceDown => intro b h; cases b <;> first | rfl | exact nomatch h
  | not p1 ih =>
    intro b h; cases b with
    | not p2 => exact congrArg ManaObjectPred.not (ih (show (p1 == p2) = true from h))
    | _ => exact nomatch h
  | and a1 b1 iha ihb =>
    intro b h; cases b with
    | and a2 b2 =>
      change ((a1 == a2) && (b1 == b2)) = true at h
      rw [Bool.and_eq_true] at h
      rw [iha h.1, ihb h.2]
    | _ => exact nomatch h
  | or a1 b1 iha ihb =>
    intro b h; cases b with
    | or a2 b2 =>
      change ((a1 == a2) && (b1 == b2)) = true at h
      rw [Bool.and_eq_true] at h
      rw [iha h.1, ihb h.2]
    | _ => exact nomatch h

private theorem manaObjectPred_beq_refl : ∀ (a : ManaObjectPred), (a == a) = true
  | .any => rfl
  | .hasType t => by cases t <;> rfl
  | .hasSupertype s => by cases s <;> rfl
  | .hasSubtype s => by cases s with | mk i => change (i == i) = true; exact beq_self_eq_true i
  | .hasChosenSubtype => rfl
  | .isCommander => rfl
  | .isColorless => rfl
  | .isMulticolored => rfl
  | .isMonocoloredOfColor c => by cases c <;> rfl
  | .isMonocoloredOfChosenColor => rfl
  | .manaValueAtLeast n => beq_self_eq_true n
  | .manaValueAtMost n => beq_self_eq_true n
  | .hasXInManaCost => rfl
  | .hasFreerunning => rfl
  | .hasDevoid => rfl
  | .isOutlaw => rfl
  | .notOwnedByCaster => rfl
  | .faceDown => rfl
  | .not p => manaObjectPred_beq_refl p
  | .and a b => by
      change ((a == a) && (b == b)) = true
      rw [manaObjectPred_beq_refl a, manaObjectPred_beq_refl b]; rfl
  | .or a b => by
      change ((a == a) && (b == b)) = true
      rw [manaObjectPred_beq_refl a, manaObjectPred_beq_refl b]; rfl

private local instance instLawfulBEqSpellRiderSpec : LawfulBEq SpellRiderSpec where
  eq_of_beq {a b} h := by
    cases a with
    | cantBeCountered => cases b <;> first | rfl | cases h
    | cantBeCounteredIf p1 =>
      cases b with
      | cantBeCounteredIf p2 => rw [manaObjectPred_beq_eq h]
      | _ => cases h
    | gainsHaste => cases b <;> first | rfl | cases h
    | gainsHasteIf p1 =>
      cases b with
      | gainsHasteIf p2 => rw [manaObjectPred_beq_eq h]
      | _ => cases h
    | entersWithPlusOneCounters n =>
      cases b with
      | entersWithPlusOneCounters m =>
        have hnm : (n == m) = true := h
        rw [eq_of_beq hnm]
      | _ => cases h
    | entersWithPlusOneCountersIf p1 n1 =>
      cases b with
      | entersWithPlusOneCountersIf p2 n2 =>
        change ((p1 == p2) && (n1 == n2)) = true at h
        rw [Bool.and_eq_true] at h
        rw [manaObjectPred_beq_eq h.1, eq_of_beq h.2]
      | _ => cases h
    | commanderCastCountPlusOneCounters => cases b <;> first | rfl | cases h
    | onCommanderCastScryCount => cases b <;> first | rfl | cases h
    | copySpellOrAbility => cases b <;> first | rfl | cases h
    | onCastMayExileLinkedToSource p1 =>
      cases b with
      | onCastMayExileLinkedToSource p2 => rw [manaObjectPred_beq_eq h]
      | _ => cases h
  rfl {a} := by
    cases a with
    | cantBeCountered => rfl
    | cantBeCounteredIf p => exact manaObjectPred_beq_refl p
    | gainsHaste => rfl
    | gainsHasteIf p => exact manaObjectPred_beq_refl p
    | entersWithPlusOneCounters n =>
      change (n == n) = true
      exact beq_self_eq_true n
    | entersWithPlusOneCountersIf p n =>
      change ((p == p) && (n == n)) = true
      rw [manaObjectPred_beq_refl p, beq_self_eq_true n]; rfl
    | commanderCastCountPlusOneCounters => rfl
    | onCommanderCastScryCount => rfl
    | copySpellOrAbility => rfl
    | onCastMayExileLinkedToSource p => exact manaObjectPred_beq_refl p

/-! ### 1. `ManaVec` Algebra & Single-Type Classification -/

theorem manaVecTotal_zero :
    manaVecTotal manaVecZero manaVecZero_valid = 0 := rfl

theorem manaVecTotal_addAt (v : ManaVec) (hv : v.Valid) (i : Nat) (hi : i < 6) (delta : Nat) :
    manaVecTotal (manaVecAddAt v hv i hi delta) (manaVecAddAt_valid v hv i hi delta) =
      manaVecTotal v hv + delta := by
  have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [manaVecTotal, manaVecAddAt, Array.getElem_set]; simp; omega)

theorem manaVecTotal_add (a b : ManaVec) (ha : a.Valid) (hb : b.Valid) :
    manaVecTotal (manaVecAdd a b ha hb) (manaVecAdd_valid a b ha hb) =
      manaVecTotal a ha + manaVecTotal b hb := by
  unfold manaVecTotal manaVecAdd
  simp
  omega

theorem manaVecTotal_addScaled (a b : ManaVec) (ha : a.Valid) (hb : b.Valid) (k : Nat) :
    manaVecTotal (manaVecAddScaled a b ha hb k) (manaVecAddScaled_valid a b ha hb k) =
      manaVecTotal a ha + manaVecTotal b hb * k := by
  unfold manaVecTotal manaVecAddScaled
  simp [Nat.add_mul]
  omega

theorem manaVecSingleIdx?_eq_some (v : ManaVec) (hv : v.Valid) (i : Nat)
    (h : manaVecSingleIdx? v hv = some i) :
    ∃ (hi : i < 6), v[i]'(by rw [hv]; exact hi) = 1 ∧ manaVecTotal v hv = 1 := by
  unfold manaVecSingleIdx? at h
  split at h
  · cases h
  · rename_i htotNe
    have htot : manaVecTotal v hv = 1 := by
      simp only [bne_iff_ne, ne_eq, Decidable.not_not] at htotNe
      exact htotNe
    split at h
    · rename_i h0
      cases h
      exact ⟨by decide, beq_iff_eq.mp h0, htot⟩
    · split at h
      · rename_i h1
        cases h
        exact ⟨by decide, beq_iff_eq.mp h1, htot⟩
      · split at h
        · rename_i h2
          cases h
          exact ⟨by decide, beq_iff_eq.mp h2, htot⟩
        · split at h
          · rename_i h3
            cases h
            exact ⟨by decide, beq_iff_eq.mp h3, htot⟩
          · split at h
            · rename_i h4
              cases h
              exact ⟨by decide, beq_iff_eq.mp h4, htot⟩
            · rename_i h0 h1 h2 h3 h4
              cases h
              have h0' : v[0]'(by rw [hv]; decide) ≠ 1 := by simpa using h0
              have h1' : v[1]'(by rw [hv]; decide) ≠ 1 := by simpa using h1
              have h2' : v[2]'(by rw [hv]; decide) ≠ 1 := by simpa using h2
              have h3' : v[3]'(by rw [hv]; decide) ≠ 1 := by simpa using h3
              have h4' : v[4]'(by rw [hv]; decide) ≠ 1 := by simpa using h4
              unfold manaVecTotal at htot
              exact ⟨by decide, by omega, htot⟩

theorem manaVecSingleIdx?_some_iff (v : ManaVec) (hv : v.Valid) (i : Nat) :
    manaVecSingleIdx? v hv = some i ↔
      (∃ (hi : i < 6), v[i]'(by rw [hv]; exact hi) = 1) ∧ manaVecTotal v hv = 1 := by
  constructor
  · intro h
    obtain ⟨hi, hvi, htot⟩ := manaVecSingleIdx?_eq_some v hv i h
    exact ⟨⟨hi, hvi⟩, htot⟩
  · rintro ⟨⟨hi, hvi⟩, htot⟩
    have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
    unfold manaVecSingleIdx?
    have htot' : (manaVecTotal v hv != 1) = false := by simp [htot]
    rw [htot']
    simp only [Bool.false_eq_true, ↓reduceIte]
    unfold manaVecTotal at htot
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
    · simp [hvi]
    · have h0 : v[0]'(by rw [hv]; decide) = 0 := by omega
      simp [h0, hvi]
    · have h0 : v[0]'(by rw [hv]; decide) = 0 := by omega
      have h1 : v[1]'(by rw [hv]; decide) = 0 := by omega
      simp [h0, h1, hvi]
    · have h0 : v[0]'(by rw [hv]; decide) = 0 := by omega
      have h1 : v[1]'(by rw [hv]; decide) = 0 := by omega
      have h2 : v[2]'(by rw [hv]; decide) = 0 := by omega
      simp [h0, h1, h2, hvi]
    · have h0 : v[0]'(by rw [hv]; decide) = 0 := by omega
      have h1 : v[1]'(by rw [hv]; decide) = 0 := by omega
      have h2 : v[2]'(by rw [hv]; decide) = 0 := by omega
      have h3 : v[3]'(by rw [hv]; decide) = 0 := by omega
      simp [h0, h1, h2, h3, hvi]
    · have h0 : v[0]'(by rw [hv]; decide) = 0 := by omega
      have h1 : v[1]'(by rw [hv]; decide) = 0 := by omega
      have h2 : v[2]'(by rw [hv]; decide) = 0 := by omega
      have h3 : v[3]'(by rw [hv]; decide) = 0 := by omega
      have h4 : v[4]'(by rw [hv]; decide) = 0 := by omega
      simp [h0, h1, h2, h3, h4]

/-! ### 2. Binary-Searched `maxAffordableX` Post-Conditions -/

theorem bracketMaxTrue_post (canPayAt : Nat → Bool) (probeCap lo hi : Nat)
    (hhiPos : 0 < hi) (hlt : lo < hi) (hle : hi ≤ probeCap) (hlo : canPayAt lo = true) :
    let res := bracketMaxTrue canPayAt probeCap lo hi hhiPos
    res.1 < res.2 ∧ res.2 ≤ probeCap ∧ canPayAt res.1 = true ∧
      (res.2 < probeCap → canPayAt res.2 = false) := by
  unfold bracketMaxTrue
  split
  · rename_i hstep
    exact bracketMaxTrue_post canPayAt probeCap hi (min probeCap (hi * 2))
      (by omega) (by omega) (by omega) hstep.2
  · rename_i hstop
    refine ⟨hlt, hle, hlo, fun hltCap => ?_⟩
    cases hpay : canPayAt hi with
    | false => rfl
    | true => exact absurd ⟨hltCap, hpay⟩ hstop
termination_by probeCap - hi

theorem bsearchMaxTrue_post (canPayAt : Nat → Bool) (lo hi : Nat)
    (hlt : lo < hi) (hlo : canPayAt lo = true) (hhi : canPayAt hi = false) :
    let x := bsearchMaxTrue canPayAt lo hi
    lo ≤ x ∧ x < hi ∧ canPayAt x = true ∧ canPayAt (x + 1) = false := by
  unfold bsearchMaxTrue
  split
  · rename_i hgap
    dsimp only
    have hmidGt : lo < lo + (hi - lo) / 2 := by omega
    have hmidLt : lo + (hi - lo) / 2 < hi := by omega
    cases hmid : canPayAt (lo + (hi - lo) / 2) with
    | true =>
      simp only [↓reduceIte]
      have ih := bsearchMaxTrue_post canPayAt (lo + (hi - lo) / 2) hi hmidLt hmid hhi
      exact ⟨by omega, ih.2.1, ih.2.2.1, ih.2.2.2⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have ih := bsearchMaxTrue_post canPayAt lo (lo + (hi - lo) / 2) hmidGt hlo hmid
      exact ⟨ih.1, by omega, ih.2.2.1, ih.2.2.2⟩
  · rename_i hnogap
    have heq : lo + 1 = hi := by omega
    refine ⟨Nat.le_refl _, hlt, hlo, ?_⟩
    rw [heq]; exact hhi
termination_by hi - lo

/-- Full post-condition of `maxAffordableXSearch`:
- `x ≤ probeCap`;
- if `x > 0`, then `canPayAt x = true`;
- if `canPayAt 0 = true` and `x < probeCap`, then `canPayAt (x + 1) = false`;
- if `canPayAt` is antitone (downward-closed), then `x` is the exact maximum
  affordable value in `[0, probeCap]`. -/
theorem maxAffordableXSearch_post (canPayAt : Nat → Bool) (probeCap : Nat) :
    let x := maxAffordableXSearch canPayAt probeCap
    x ≤ probeCap ∧
    (x > 0 → canPayAt x = true) ∧
    (canPayAt 0 = true → x < probeCap → canPayAt (x + 1) = false) ∧
    ((∀ a b, a ≤ b → canPayAt b = true → canPayAt a = true) →
      ∀ y, y ≤ probeCap → (canPayAt y = true ↔ y ≤ x ∧ canPayAt 0 = true)) := by
  unfold maxAffordableXSearch
  cases h0 : canPayAt 0 with
  | false =>
    simp only [Bool.not_false, ↓reduceIte]
    refine ⟨Nat.zero_le _, fun h => by omega, fun h _ => (by cases h), ?_⟩
    intro hanti y _
    constructor
    · intro hy
      have := hanti 0 y (Nat.zero_le y) hy
      rw [h0] at this; cases this
    · rintro ⟨_, hzero⟩; cases hzero
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases hcap : probeCap = 0
    · subst hcap
      have hbr : bracketMaxTrue canPayAt 0 0 1 (by omega) = (0, 1) := by
        unfold bracketMaxTrue; simp
      have hbs : bsearchMaxTrue canPayAt 0 1 = 0 := by
        unfold bsearchMaxTrue; simp
      simp only [hbr, hbs]
      refine ⟨by simp, fun h => by simp at h, fun _ h => by omega, ?_⟩
      intro _ y hy
      have hy0 : y = 0 := by omega
      subst hy0
      simp [h0]
    · have hcapPos : 1 ≤ probeCap := by omega
      have hbr := bracketMaxTrue_post canPayAt probeCap 0 1 (by omega) (by omega) hcapPos h0
      dsimp only at hbr
      split
      · rename_i hsat
        simp only [Bool.and_eq_true, beq_iff_eq] at hsat
        refine ⟨Nat.le_refl _, fun _ => hsat.2, fun _ hlt => by omega, ?_⟩
        intro hanti y hy
        constructor
        · intro _; exact ⟨hy, True.intro⟩
        · intro _; exact hanti y probeCap hy hsat.2
      · rename_i hunsat
        have hhiFalse : canPayAt (bracketMaxTrue canPayAt probeCap 0 1 (by omega)).2 = false := by
          by_cases hlt : (bracketMaxTrue canPayAt probeCap 0 1 (by omega)).2 < probeCap
          · exact hbr.2.2.2 hlt
          · have heq : (bracketMaxTrue canPayAt probeCap 0 1 (by omega)).2 = probeCap := by omega
            rw [heq]
            cases hpc : canPayAt probeCap with
            | false => rfl
            | true =>
              exfalso
              apply hunsat
              simp [heq, hpc]
        have hbs := bsearchMaxTrue_post canPayAt
          (bracketMaxTrue canPayAt probeCap 0 1 (by omega)).1
          (bracketMaxTrue canPayAt probeCap 0 1 (by omega)).2
          hbr.1 hbr.2.2.1 hhiFalse
        dsimp only at hbs
        refine ⟨by omega, fun _ => hbs.2.2.1, fun _ _ => hbs.2.2.2, ?_⟩
        intro hanti y _
        constructor
        · intro hy
          refine ⟨?_, True.intro⟩
          by_cases hle : y ≤ bsearchMaxTrue canPayAt
              (bracketMaxTrue canPayAt probeCap 0 1 (by omega)).1
              (bracketMaxTrue canPayAt probeCap 0 1 (by omega)).2
          · exact hle
          · have hx1 : bsearchMaxTrue canPayAt
                (bracketMaxTrue canPayAt probeCap 0 1 (by omega)).1
                (bracketMaxTrue canPayAt probeCap 0 1 (by omega)).2 + 1 ≤ y := by omega
            have htrue := hanti _ y hx1 hy
            rw [hbs.2.2.2] at htrue
            cases htrue
        · rintro ⟨hle, _⟩
          exact hanti y _ hle hbs.2.2.1

/-- Post-condition for `maxAffordableXFrom`: whenever `x > 0`, `canPayAt x = true`,
and whenever `canPayAt 0 = true ∧ x < probeCap` (and the growth guard passes),
`canPayAt (x + 1) = false`. -/
theorem maxAffordableXFrom_post (g : Game) (pool : ManaPool)
    (rawSources : Array (GameObject × Array ManaType))
    (cost : ManaCost) (effSpend : ManaSpend)
    (costForX? : Option (Nat → ManaCost)) (prop? : Option ProposedSpell) :
    let poolVec := pool.spendableVec effSpend
    let hpoolVec : poolVec.Valid := pool.spendableVec_valid effSpend
    let costAt (x : Nat) : ManaCost :=
      match costForX? with
      | some f => f x
      | none => cost.substituteX x
    let c0 := costAt 0
    let prepared := prepareSourcesValid g rawSources c0 effSpend prop? false
    let hprepared : ∀ s ∈ prepared, s.Valid :=
      prepareSourcesValid_valid g rawSources c0 effSpend prop? false
    let maxPossibleMana : Nat :=
      prepared.foldl (fun acc s => acc + s.maxSpendable) (manaVecTotal poolVec hpoolVec)
    let probeCap : Nat := maxPossibleMana + 4096
    let canPayAt (x : Nat) : Bool :=
      let cx := costAt x
      let pc := parseManaCost cx effSpend
      pc.minUnits ≤ maxPossibleMana &&
        canPayPreparedExact pool prepared hprepared cx effSpend
    let x := maxAffordableXFrom g pool rawSources cost effSpend costForX? prop?
    x ≤ probeCap ∧
    (x > 0 → canPayAt x = true) ∧
    (¬((costForX?.isNone && !cost.containsX) ||
        minManaUnitsForCost (costAt probeCap) ≤ minManaUnitsForCost c0) = true →
      canPayAt 0 = true → x < probeCap → canPayAt (x + 1) = false) := by
  dsimp only
  let poolVec := pool.spendableVec effSpend
  let hpoolVec : poolVec.Valid := pool.spendableVec_valid effSpend
  let costAt (x : Nat) : ManaCost :=
    match costForX? with
    | some f => f x
    | none => cost.substituteX x
  let c0 := costAt 0
  let prepared := prepareSourcesValid g rawSources c0 effSpend prop? false
  let hprepared : ∀ s ∈ prepared, s.Valid :=
    prepareSourcesValid_valid g rawSources c0 effSpend prop? false
  let maxPossibleMana : Nat :=
    prepared.foldl (fun acc s => acc + s.maxSpendable) (manaVecTotal poolVec hpoolVec)
  let probeCap : Nat := maxPossibleMana + 4096
  let canPayAt (x : Nat) : Bool :=
    let cx := costAt x
    let pc := parseManaCost cx effSpend
    pc.minUnits ≤ maxPossibleMana &&
      canPayPreparedExact pool prepared hprepared cx effSpend
  let guard : Bool :=
    (costForX?.isNone && !cost.containsX) ||
      minManaUnitsForCost (costAt probeCap) ≤ minManaUnitsForCost c0
  have hdef : maxAffordableXFrom g pool rawSources cost effSpend costForX? prop? =
      if guard then 0 else maxAffordableXSearch canPayAt probeCap := rfl
  change (maxAffordableXFrom g pool rawSources cost effSpend costForX? prop?) ≤ probeCap ∧
    ((maxAffordableXFrom g pool rawSources cost effSpend costForX? prop?) > 0 →
      canPayAt (maxAffordableXFrom g pool rawSources cost effSpend costForX? prop?) = true) ∧
    (¬guard = true → canPayAt 0 = true →
      (maxAffordableXFrom g pool rawSources cost effSpend costForX? prop?) < probeCap →
      canPayAt ((maxAffordableXFrom g pool rawSources cost effSpend costForX? prop?) + 1) = false)
  rw [hdef]
  cases hg : guard with
  | true =>
    simp only [↓reduceIte]
    exact ⟨Nat.zero_le _, fun h => by omega, fun hnot _ _ => absurd True.intro hnot⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hsearch := maxAffordableXSearch_post canPayAt probeCap
    exact ⟨hsearch.1, hsearch.2.1, fun _ h0 hlt => hsearch.2.2.1 h0 hlt⟩

/-- Post-condition for `Game.maxAffordableX`, lifting `maxAffordableXFrom_post`. -/
theorem maxAffordableX_post (g : Game) (p : PlayerId) (cost : ManaCost)
    (spend : ManaSpend := {}) (exclude : Option ObjectId := none)
    (excludeIds : Array ObjectId := #[])
    (costForX? : Option (Nat → ManaCost) := none)
    (prop? : Option ProposedSpell := none) :
    let ids :=
      match exclude with
      | some id => if excludeIds.contains id then excludeIds else excludeIds.push id
      | none => excludeIds
    let rawSources := (g.manaSources p).filter (fun (src, _) => !ids.contains src.id)
    let effSpend := g.withSpendAsAnyColor p spend (forSource? := prop?.bind (·.sourceId))
    let pool : ManaPool := ((g.findPlayer? p).map Player.manaPool).getD {}
    let poolVec := pool.spendableVec effSpend
    let hpoolVec : poolVec.Valid := pool.spendableVec_valid effSpend
    let costAt (x : Nat) : ManaCost :=
      match costForX? with
      | some f => f x
      | none => cost.substituteX x
    let c0 := costAt 0
    let prepared := prepareSourcesValid g rawSources c0 effSpend prop? false
    let hprepared : ∀ s ∈ prepared, s.Valid :=
      prepareSourcesValid_valid g rawSources c0 effSpend prop? false
    let maxPossibleMana : Nat :=
      prepared.foldl (fun acc s => acc + s.maxSpendable) (manaVecTotal poolVec hpoolVec)
    let probeCap : Nat := maxPossibleMana + 4096
    let canPayAt (x : Nat) : Bool :=
      let cx := costAt x
      let pc := parseManaCost cx effSpend
      pc.minUnits ≤ maxPossibleMana &&
        canPayPreparedExact pool prepared hprepared cx effSpend
    let x := g.maxAffordableX p cost spend exclude excludeIds costForX? prop?
    x ≤ probeCap ∧
    (x > 0 → canPayAt x = true) ∧
    (¬((costForX?.isNone && !cost.containsX) ||
        minManaUnitsForCost (costAt probeCap) ≤ minManaUnitsForCost c0) = true →
      canPayAt 0 = true → x < probeCap → canPayAt (x + 1) = false) :=
  maxAffordableXFrom_post g (((g.findPlayer? p).map Player.manaPool).getD ({} : ManaPool)) _ cost _ costForX? prop?

/-! ### 3. `searchCombinations` Size, Subset & Distinctness Contracts -/

/-- Index-witness invariant for a partial combination drawn from `cands[0..start)`. -/
private def CombWitness (cands picked : Array ObjectId) (bound : Nat) : Prop :=
  ∃ (idxs : Array Nat) (hsz : idxs.size = picked.size),
    (∀ i (hi : i < idxs.size),
      idxs[i]'hi < bound ∧
      ∃ (hlt : idxs[i]'hi < cands.size),
        picked[i]'(by omega) = cands[idxs[i]'hi]'hlt) ∧
    (∀ i j (hij : i < j) (hj : j < idxs.size),
      idxs[i]'(by omega) < idxs[j]'hj)

private theorem combWitness_mono {cands picked : Array ObjectId} {b1 b2 : Nat}
    (hw : CombWitness cands picked b1) (hle : b1 ≤ b2) :
    CombWitness cands picked b2 := by
  obtain ⟨idxs, hsz, hmem, hinc⟩ := hw
  refine ⟨idxs, hsz, fun i hi => ?_, hinc⟩
  obtain ⟨hltb, hltc, heq⟩ := hmem i hi
  exact ⟨by omega, hltc, heq⟩

private theorem combWitness_push {cands picked : Array ObjectId} {start : Nat}
    (hw : CombWitness cands picked start) (hstart : start < cands.size) :
    CombWitness cands (picked.push (cands[start]'hstart)) (start + 1) := by
  obtain ⟨idxs, hsz, hmem, hinc⟩ := hw
  refine ⟨idxs.push start, by simp [hsz], ?_, ?_⟩
  · intro i hi
    have hisz : i < idxs.size + 1 := by simpa using hi
    by_cases hlt : i < idxs.size
    · have hget : (idxs.push start)[i]'hi = idxs[i]'hlt := Array.getElem_push_lt hlt
      obtain ⟨hltb, hltc, heq⟩ := hmem i hlt
      refine ⟨by rw [hget]; omega, by rw [hget]; exact hltc, ?_⟩
      simp only [Array.getElem_push_lt (by omega : i < picked.size), hget]
      exact heq
    · have hiEq : i = idxs.size := by omega
      subst hiEq
      have hget : (idxs.push start)[idxs.size]'hi = start := Array.getElem_push_eq
      refine ⟨by rw [hget]; omega, by rw [hget]; exact hstart, ?_⟩
      simp only [hget]
      have hpeq : (picked.push (cands[start]'hstart))[idxs.size]'(by simp [hsz]) =
          cands[start]'hstart := by
        simp [hsz]
      exact hpeq
  · intro i j hij hj
    have hjsz : j < idxs.size + 1 := by simpa using hj
    by_cases hjlt : j < idxs.size
    · have hilt : i < idxs.size := by omega
      rw [Array.getElem_push_lt hilt, Array.getElem_push_lt hjlt]
      exact hinc i j hij hjlt
    · have hjEq : j = idxs.size := by omega
      subst hjEq
      have hilt : i < idxs.size := by omega
      rw [Array.getElem_push_lt hilt, Array.getElem_push_eq]
      exact (hmem i hilt).1

private theorem combWitness_subset {cands picked : Array ObjectId} {bound : Nat}
    (hw : CombWitness cands picked bound) :
    ∀ x ∈ picked, x ∈ cands := by
  obtain ⟨idxs, hsz, hmem, _⟩ := hw
  intro x hx
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hx
  have hi' : i < idxs.size := by omega
  obtain ⟨_, hltc, heq⟩ := hmem i hi'
  rw [heq]
  exact Array.getElem_mem hltc

private theorem combWitness_nodup {cands picked : Array ObjectId} {bound : Nat}
    (hw : CombWitness cands picked bound) (hnodup : cands.toList.Nodup) :
    picked.toList.Nodup := by
  obtain ⟨idxs, hsz, hmem, hinc⟩ := hw
  rw [List.Nodup, List.pairwise_iff_getElem] at hnodup ⊢
  intro i j hi hj hij
  have hi' : i < idxs.size := by simp only [Array.length_toList] at hi; omega
  have hj' : j < idxs.size := by simp only [Array.length_toList] at hj; omega
  obtain ⟨_, hlti, heqi⟩ := hmem i hi'
  obtain ⟨_, hltj, heqj⟩ := hmem j hj'
  have hpi : picked.toList[i]'hi = cands.toList[idxs[i]'hi']'(by simpa using hlti) := by
    simpa [Array.getElem_toList] using heqi
  have hpj : picked.toList[j]'hj = cands.toList[idxs[j]'hj']'(by simpa using hltj) := by
    simpa [Array.getElem_toList] using heqj
  rw [hpi, hpj]
  exact hnodup (idxs[i]'hi') (idxs[j]'hj') (by simpa using hlti) (by simpa using hltj)
    (hinc i j hij hj')

private theorem searchCombinationsGo_preserves {α : Type}
    (cands : Array ObjectId) (isDone : α → Bool)
    (onPicked : Array ObjectId → α → α)
    (P : α → Prop) (k : Nat)
    (honPicked : ∀ arr acc,
      arr.size = k →
      (∀ x ∈ arr, x ∈ cands) →
      (cands.toList.Nodup → arr.toList.Nodup) →
      P acc → P (onPicked arr acc))
    (start left : Nat) (picked : Array ObjectId) (acc : α)
    (hsize : picked.size + left = k)
    (hw : CombWitness cands picked start)
    (hacc : P acc) :
    P (searchCombinationsGo cands isDone onPicked start left picked acc) := by
  unfold searchCombinationsGo
  split
  · exact hacc
  · split
    · rename_i hleft
      have hsz : picked.size = k := by omega
      exact honPicked picked acc hsz (combWitness_subset hw) (combWitness_nodup hw) hacc
    · split
      · exact hacc
      · rename_i _ hleft hnotGt
        dsimp only
        have hstart : start < cands.size := by omega
        have hacc1 :=
          searchCombinationsGo_preserves cands isDone onPicked P k honPicked
            (start + 1) (left - 1) (picked.push (cands[start]'hstart)) acc
            (by simp; omega) (combWitness_push hw hstart) hacc
        split
        · exact hacc1
        · exact searchCombinationsGo_preserves cands isDone onPicked P k honPicked
            (start + 1) left picked _ hsize (combWitness_mono hw (by omega)) hacc1
termination_by cands.size - start

/-- Every combination passed to `onPicked` by `searchCombinations cands k` has
size `k`, draws every element from `cands`, and is duplicate-free whenever
`cands.toList.Nodup`. -/
theorem searchCombinations_size_and_subset {α : Type}
    (cands : Array ObjectId) (k : Nat)
    (init : α) (isDone : α → Bool)
    (onPicked : Array ObjectId → α → α)
    (P : α → Prop)
    (hinit : P init)
    (honPicked : ∀ arr acc,
      arr.size = k →
      (∀ x ∈ arr, x ∈ cands) →
      (cands.toList.Nodup → arr.toList.Nodup) →
      P acc → P (onPicked arr acc)) :
    P (searchCombinations cands k init isDone onPicked) :=
  searchCombinationsGo_preserves cands isDone onPicked P k honPicked 0 k #[] init
    (by simp) ⟨#[], rfl, fun _ hi => by simp at hi, fun _ _ _ hj => by simp at hj⟩ hinit

/-! ### 4. `searchDisjointPicks` Disjointness Contract -/

theorem CostPick.not_tap_and_removal (pk : CostPick) (h : pk.isTapPick = true) :
    pk.isBfSacRemoval = false ∧ pk.isNonBfRemoval = false := by
  cases pk with
  | custom item =>
    cases item with
    | tapObjects _ _ => exact ⟨rfl, rfl⟩
    | _ => simp [CostPick.isTapPick] at h

private theorem mem_foldl_removeCounters (g : Game) (kind? : Option CounterKind)
    (allowedKinds : Array CounterKind)
    (baseCands : Array ObjectId) (init : Array ObjectId) (y : ObjectId)
    (hy : y ∈ baseCands.foldl (fun acc cid =>
      match g.findObject? cid with
      | some o => acc ++ Array.replicate (matchingCounterCount o kind? allowedKinds) cid
      | none => acc) init) :
    y ∈ init ∨ y ∈ baseCands := by
  rw [← Array.foldl_toList] at hy
  suffices h : ∀ (l : List ObjectId) (acc : Array ObjectId),
      y ∈ l.foldl (fun a cid =>
        match g.findObject? cid with
        | some o => a ++ Array.replicate (matchingCounterCount o kind? allowedKinds) cid
        | none => a) acc →
      y ∈ acc ∨ y ∈ l by
    rcases h baseCands.toList init hy with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (Array.mem_def.mpr h2)
  intro l
  induction l with
  | nil => intro acc hmem; exact Or.inl hmem
  | cons x rest ih =>
    intro acc hmem
    simp only [List.foldl_cons] at hmem
    rcases ih _ hmem with hacc | hrest
    · cases hfind : g.findObject? x with
      | none =>
        rw [hfind] at hacc
        exact Or.inl hacc
      | some o =>
        rw [hfind] at hacc
        rcases Array.mem_append.mp hacc with h1 | h2
        · exact Or.inl h1
        · have hyx : y = x := (Array.mem_replicate.mp h2).2
          subst hyx
          exact Or.inr List.mem_cons_self
    · exact Or.inr (List.mem_cons_of_mem x hrest)

private theorem costPickStepCands_disjoint (g : Game) (p : PlayerId)
    (picks : Array CostPick) (cfg : CostPickSearchCfg)
    (idx : Nat) (hidx : idx < picks.size) (used tappedIds : Array ObjectId)
    (cid : ObjectId) (hcid : cid ∈ costPickStepCands g p picks cfg idx hidx used tappedIds) :
    cid ∉ used ∧
    ((picks[idx]'hidx).isTapPick = true → cid ∉ cfg.preTappedIds ∧ cid ∉ tappedIds) := by
  unfold costPickStepCands at hcid
  dsimp only at hcid
  let baseCands :=
    (g.costPickCandidates p cfg.sourceId (picks[idx]'hidx)
      (tapSource := cfg.tapSource)
      (sacrificeOrExileSource := cfg.sacrificeOrExileSource ||
        ((picks[idx]'hidx).isBfSacRemoval &&
          (picks.extract (idx + 1) picks.size).any CostPick.isSacrificeEquipmentAttachedToSource))
      (discardOrExileHandSource := cfg.discardOrExileHandSource)
      (exileGraveyardSource := cfg.exileGraveyardSource)
      (untapSource := cfg.untapSource)).filter fun cid =>
        !used.contains cid &&
          !((picks[idx]'hidx).isTapPick && (cfg.preTappedIds.contains cid || tappedIds.contains cid)) &&
          !((picks[idx]'hidx).isBfSacRemoval && cfg.bfSacReservedIds.contains cid &&
            (g.findObject? cid).any (·.isOnBattlefield)) &&
          !((picks[idx]'hidx).isNonBfRemoval && cfg.nonBfReservedIds.contains cid &&
            (g.findObject? cid).any (!·.isOnBattlefield))
  have hInBase : cid ∈ baseCands := by
    change cid ∈ match picks[idx]'hidx with
      | .custom (.removeCounters _ kind? _ _ allowedKinds) =>
        baseCands.foldl (fun acc cid =>
          match g.findObject? cid with
          | some o => acc ++ Array.replicate (matchingCounterCount o kind? allowedKinds) cid
          | none => acc) #[]
      | _ => baseCands at hcid
    split at hcid
    · rename_i _ kind? _ _ allowedKinds _
      rcases mem_foldl_removeCounters g kind? allowedKinds baseCands #[] cid hcid with hnil | hmem
      · simp at hnil
      · exact hmem
    · exact hcid
  have hpred := (Array.mem_filter.mp hInBase).2
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpred
  refine ⟨?_, ?_⟩
  · intro hmem
    have hcont : used.contains cid = true := Array.contains_iff_mem.mpr hmem
    rw [hcont] at hpred
    cases hpred.1.1.1
  · intro htap
    have htapCond := hpred.1.1.2
    rw [htap, Bool.true_and, Bool.or_eq_false_iff] at htapCond
    constructor
    · intro hmem
      have hcont : cfg.preTappedIds.contains cid = true := Array.contains_iff_mem.mpr hmem
      rw [hcont] at htapCond
      cases htapCond.1
    · intro hmem
      have hcont : tappedIds.contains cid = true := Array.contains_iff_mem.mpr hmem
      rw [hcont] at htapCond
      cases htapCond.2

private theorem searchMinMvSubsetsGo_subset {α : Type} (cands : Array (ObjectId × Nat)) (minMv : Nat)
    (isDone : α → Bool) (onPicked : Array ObjectId → α → α)
    (P : α → Prop)
    (honPicked : ∀ picked acc, (∀ x ∈ picked, ∃ mv, (x, mv) ∈ cands) → P acc → P (onPicked picked acc))
    (start curSum remSum : Nat) (picked : Array ObjectId) (acc : α)
    (hsub : ∀ x ∈ picked, ∃ mv, (x, mv) ∈ cands) (hacc : P acc) :
    P (searchMinMvSubsetsGo cands minMv isDone onPicked start curSum remSum picked acc) := by
  unfold searchMinMvSubsetsGo
  split
  · exact hacc
  · split
    · exact honPicked picked acc hsub hacc
    · split
      · exact hacc
      · split
        · rename_i hstart
          dsimp only
          have hmem : cands[start]'hstart ∈ cands := Array.getElem_mem hstart
          have hsub1 : ∀ x ∈ picked.push (cands[start]'hstart).1, ∃ mv, (x, mv) ∈ cands := by
            intro x hx
            rcases Array.mem_push.mp hx with hp | rfl
            · exact hsub x hp
            · exact ⟨(cands[start]'hstart).2, hmem⟩
          have hacc1 := searchMinMvSubsetsGo_subset cands minMv isDone onPicked P honPicked
            (start + 1) (curSum + (cands[start]'hstart).2) (remSum - (cands[start]'hstart).2)
            (picked.push (cands[start]'hstart).1) acc hsub1 hacc
          split
          · exact hacc1
          · exact searchMinMvSubsetsGo_subset cands minMv isDone onPicked P honPicked
              (start + 1) curSum (remSum - (cands[start]'hstart).2) picked _ hsub hacc1
        · exact hacc
termination_by cands.size - start

private theorem searchExactMvSubsetsGo_subset {α : Type} (cands : Array (ObjectId × Nat)) (targetMv : Nat)
    (nonEmpty : Bool) (isDone : α → Bool) (onPicked : Array ObjectId → α → α)
    (P : α → Prop)
    (honPicked : ∀ picked acc, (∀ x ∈ picked, ∃ mv, (x, mv) ∈ cands) → P acc → P (onPicked picked acc))
    (start curSum remSum : Nat) (picked : Array ObjectId) (acc : α)
    (hsub : ∀ x ∈ picked, ∃ mv, (x, mv) ∈ cands) (hacc : P acc) :
    P (searchExactMvSubsetsGo cands targetMv nonEmpty isDone onPicked start curSum remSum picked acc) := by
  unfold searchExactMvSubsetsGo
  split
  · exact hacc
  · split
    · exact hacc
    · split
      · rename_i hstart
        dsimp only
        have hmem : cands[start]'hstart ∈ cands := Array.getElem_mem hstart
        have hsub1 : ∀ x ∈ picked.push (cands[start]'hstart).1, ∃ mv, (x, mv) ∈ cands := by
          intro x hx
          rcases Array.mem_push.mp hx with hp | rfl
          · exact hsub x hp
          · exact ⟨(cands[start]'hstart).2, hmem⟩
        split
        · have hacc1 := searchExactMvSubsetsGo_subset cands targetMv nonEmpty isDone onPicked P honPicked
            (start + 1) curSum (remSum - (cands[start]'hstart).2) picked acc hsub hacc
          split
          · exact hacc1
          · exact searchExactMvSubsetsGo_subset cands targetMv nonEmpty isDone onPicked P honPicked
              (start + 1) curSum (remSum - (cands[start]'hstart).2)
              (picked.push (cands[start]'hstart).1) _ hsub1 hacc1
        · split
          · have hacc1 := searchExactMvSubsetsGo_subset cands targetMv nonEmpty isDone onPicked P honPicked
              (start + 1) (curSum + (cands[start]'hstart).2) (remSum - (cands[start]'hstart).2)
              (picked.push (cands[start]'hstart).1) acc hsub1 hacc
            split
            · exact hacc1
            · exact searchExactMvSubsetsGo_subset cands targetMv nonEmpty isDone onPicked P honPicked
                (start + 1) curSum (remSum - (cands[start]'hstart).2) picked _ hsub hacc1
          · exact searchExactMvSubsetsGo_subset cands targetMv nonEmpty isDone onPicked P honPicked
              (start + 1) curSum (remSum - (cands[start]'hstart).2) picked acc hsub hacc
      · split
        · exact honPicked picked acc hsub hacc
        · exact hacc
termination_by cands.size - start

private theorem searchOneOfEachSubsetsGo_subset {α : Type} (slotCands : Array (Array ObjectId))
    (isDone : α → Bool) (onPicked : Array ObjectId → α → α)
    (P : α → Prop)
    (honPicked : ∀ picked acc, (∀ x ∈ picked, ∃ sc ∈ slotCands, x ∈ sc) → P acc → P (onPicked picked acc))
    (slot : Nat) (picked : Array ObjectId) (acc : α)
    (hsub : ∀ x ∈ picked, ∃ sc ∈ slotCands, x ∈ sc) (hacc : P acc) :
    P (searchOneOfEachSubsetsGo slotCands isDone onPicked slot picked acc) := by
  unfold searchOneOfEachSubsetsGo
  split
  · exact hacc
  · split
    · rename_i hslot
      have hscMem : slotCands[slot]'hslot ∈ slotCands := Array.getElem_mem hslot
      rw [← Array.foldl_toList]
      suffices ∀ (xs : List ObjectId) (a : α), (∀ cid ∈ xs, cid ∈ slotCands[slot]'hslot) → P a →
          P (xs.foldl (fun curAcc cid =>
            if isDone curAcc || picked.contains cid then curAcc
            else searchOneOfEachSubsetsGo slotCands isDone onPicked (slot + 1) (picked.push cid) curAcc) a) by
        exact this (slotCands[slot]'hslot).toList acc (fun cid hc => Array.mem_toList_iff.mp hc) hacc
      intro xs
      induction xs with
      | nil => intro a _ ha; exact ha
      | cons cid rest ih =>
        intro a hxs ha
        simp only [List.foldl_cons]
        apply ih _ (fun c hc => hxs c (List.mem_cons_of_mem cid hc))
        split
        · exact ha
        · have hsub1 : ∀ x ∈ picked.push cid, ∃ sc ∈ slotCands, x ∈ sc := by
            intro x hx
            rcases Array.mem_push.mp hx with hp | rfl
            · exact hsub x hp
            · exact ⟨slotCands[slot]'hslot, hscMem, hxs x List.mem_cons_self⟩
          exact searchOneOfEachSubsetsGo_subset slotCands isDone onPicked P honPicked
            (slot + 1) (picked.push cid) a hsub1 ha
    · exact honPicked picked acc hsub hacc
termination_by slotCands.size - slot

private theorem searchMinTypesSubsetsGo_subset {α : Type} (cands : Array (ObjectId × Array CardType)) (minTypes : Nat)
    (isDone : α → Bool) (onPicked : Array ObjectId → α → α)
    (P : α → Prop)
    (honPicked : ∀ picked acc, (∀ x ∈ picked, ∃ ts, (x, ts) ∈ cands) → P acc → P (onPicked picked acc))
    (start : Nat) (seen : Array CardType) (picked : Array ObjectId) (acc : α)
    (hsub : ∀ x ∈ picked, ∃ ts, (x, ts) ∈ cands) (hacc : P acc) :
    P (searchMinTypesSubsetsGo cands minTypes isDone onPicked start seen picked acc) := by
  unfold searchMinTypesSubsetsGo
  split
  · exact hacc
  · split
    · exact honPicked picked acc hsub hacc
    · split
      · rename_i hstart
        dsimp only
        have hmem : cands[start]'hstart ∈ cands := Array.getElem_mem hstart
        split
        · exact searchMinTypesSubsetsGo_subset cands minTypes isDone onPicked P honPicked
            (start + 1) seen picked acc hsub hacc
        · have hsub1 : ∀ x ∈ picked.push (cands[start]'hstart).1, ∃ ts, (x, ts) ∈ cands := by
            intro x hx
            rcases Array.mem_push.mp hx with hp | rfl
            · exact hsub x hp
            · exact ⟨(cands[start]'hstart).2, hmem⟩
          have hacc1 := searchMinTypesSubsetsGo_subset cands minTypes isDone onPicked P honPicked
            (start + 1) (seen ++ (cands[start]'hstart).2.filter (!seen.contains ·))
            (picked.push (cands[start]'hstart).1) acc hsub1 hacc
          split
          · exact hacc1
          · exact searchMinTypesSubsetsGo_subset cands minTypes isDone onPicked P honPicked
              (start + 1) seen picked _ hsub hacc1
      · exact hacc
termination_by cands.size - start

private theorem searchDistinctNameSubsetsGo_subset {α : Type} (cands : Array (ObjectId × String))
    (isDone : α → Bool) (onPicked : Array ObjectId → α → α)
    (P : α → Prop)
    (honPicked : ∀ picked acc, (∀ x ∈ picked, ∃ nm, (x, nm) ∈ cands) → P acc → P (onPicked picked acc))
    (start left : Nat) (seenNames : Array String) (picked : Array ObjectId) (acc : α)
    (hsub : ∀ x ∈ picked, ∃ nm, (x, nm) ∈ cands) (hacc : P acc) :
    P (searchDistinctNameSubsetsGo cands isDone onPicked start left seenNames picked acc) := by
  unfold searchDistinctNameSubsetsGo
  split
  · exact hacc
  · split
    · exact honPicked picked acc hsub hacc
    · split
      · exact hacc
      · rename_i hleft hle
        have hstart : start < cands.size := by omega
        dsimp only
        have hmem : cands[start]'hstart ∈ cands := Array.getElem_mem hstart
        split
        · exact searchDistinctNameSubsetsGo_subset cands isDone onPicked P honPicked
            (start + 1) left seenNames picked acc hsub hacc
        · have hsub1 : ∀ x ∈ picked.push (cands[start]'hstart).1, ∃ nm, (x, nm) ∈ cands := by
            intro x hx
            rcases Array.mem_push.mp hx with hp | rfl
            · exact hsub x hp
            · exact ⟨(cands[start]'hstart).2, hmem⟩
          have hacc1 := searchDistinctNameSubsetsGo_subset cands isDone onPicked P honPicked
            (start + 1) (left - 1) (seenNames.push (cands[start]'hstart).2)
            (picked.push (cands[start]'hstart).1) acc hsub1 hacc
          split
          · exact hacc1
          · exact searchDistinctNameSubsetsGo_subset cands isDone onPicked P honPicked
              (start + 1) left seenNames picked _ hsub hacc1
termination_by cands.size - start

private theorem searchSharedCardTypeSubsetsGo_subset {α : Type} (cands : Array (ObjectId × Array CardType))
    (isDone : α → Bool) (onPicked : Array ObjectId → α → α)
    (P : α → Prop)
    (honPicked : ∀ picked acc, (∀ x ∈ picked, ∃ tys, (x, tys) ∈ cands) → P acc → P (onPicked picked acc))
    (start left : Nat) (commonTys? : Option (Array CardType)) (picked : Array ObjectId) (acc : α)
    (hsub : ∀ x ∈ picked, ∃ tys, (x, tys) ∈ cands) (hacc : P acc) :
    P (searchSharedCardTypeSubsetsGo cands isDone onPicked start left commonTys? picked acc) := by
  unfold searchSharedCardTypeSubsetsGo
  split
  · exact hacc
  · split
    · exact honPicked picked acc hsub hacc
    · split
      · exact hacc
      · rename_i hleft hle
        have hstart : start < cands.size := by omega
        dsimp only
        have hmem : cands[start]'hstart ∈ cands := Array.getElem_mem hstart
        have hstep : ∀ (nextCommon : Array CardType),
            let acc1 :=
              if nextCommon.isEmpty = true then acc
              else searchSharedCardTypeSubsetsGo cands isDone onPicked (start + 1) (left - 1)
                (some nextCommon) (picked.push (cands[start]'hstart).1) acc
            P (if isDone acc1 = true then acc1
              else searchSharedCardTypeSubsetsGo cands isDone onPicked (start + 1) left commonTys? picked acc1) := by
          intro nextCommon
          dsimp only
          have hacc1 : P (if nextCommon.isEmpty = true then acc
              else searchSharedCardTypeSubsetsGo cands isDone onPicked (start + 1) (left - 1)
                (some nextCommon) (picked.push (cands[start]'hstart).1) acc) := by
            split
            · exact hacc
            · have hsub1 : ∀ x ∈ picked.push (cands[start]'hstart).1, ∃ tys, (x, tys) ∈ cands := by
                intro x hx
                rcases Array.mem_push.mp hx with hp | rfl
                · exact hsub x hp
                · exact ⟨(cands[start]'hstart).2, hmem⟩
              exact searchSharedCardTypeSubsetsGo_subset cands isDone onPicked P honPicked
                (start + 1) (left - 1) (some nextCommon) (picked.push (cands[start]'hstart).1) acc hsub1 hacc
          have hdoneStep : ∀ (acc1 : α), P acc1 →
              P (if isDone acc1 = true then acc1
                else searchSharedCardTypeSubsetsGo cands isDone onPicked (start + 1) left commonTys? picked acc1) := by
            intro acc1 h1
            split
            · exact h1
            · exact searchSharedCardTypeSubsetsGo_subset cands isDone onPicked P honPicked
                (start + 1) left commonTys? picked acc1 hsub h1
          exact hdoneStep _ hacc1
        exact hstep _
termination_by cands.size - start

private theorem searchSharedCreatureTypeSubsetsGo_subset {α : Type} (cands : Array (ObjectId × Array CardSubtype))
    (isDone : α → Bool) (onPicked : Array ObjectId → α → α)
    (P : α → Prop)
    (honPicked : ∀ picked acc, (∀ x ∈ picked, ∃ subs, (x, subs) ∈ cands) → P acc → P (onPicked picked acc))
    (start left : Nat) (commonSubs? : Option (Array CardSubtype)) (picked : Array ObjectId) (acc : α)
    (hsub : ∀ x ∈ picked, ∃ subs, (x, subs) ∈ cands) (hacc : P acc) :
    P (searchSharedCreatureTypeSubsetsGo cands isDone onPicked start left commonSubs? picked acc) := by
  unfold searchSharedCreatureTypeSubsetsGo
  split
  · exact hacc
  · split
    · exact honPicked picked acc hsub hacc
    · split
      · exact hacc
      · rename_i hleft hle
        have hstart : start < cands.size := by omega
        dsimp only
        have hmem : cands[start]'hstart ∈ cands := Array.getElem_mem hstart
        have hstep : ∀ (nextCommon : Array CardSubtype),
            let acc1 :=
              if nextCommon.isEmpty = true then acc
              else searchSharedCreatureTypeSubsetsGo cands isDone onPicked (start + 1) (left - 1)
                (some nextCommon) (picked.push (cands[start]'hstart).1) acc
            P (if isDone acc1 = true then acc1
              else searchSharedCreatureTypeSubsetsGo cands isDone onPicked (start + 1) left commonSubs? picked acc1) := by
          intro nextCommon
          dsimp only
          have hacc1 : P (if nextCommon.isEmpty = true then acc
              else searchSharedCreatureTypeSubsetsGo cands isDone onPicked (start + 1) (left - 1)
                (some nextCommon) (picked.push (cands[start]'hstart).1) acc) := by
            split
            · exact hacc
            · have hsub1 : ∀ x ∈ picked.push (cands[start]'hstart).1, ∃ subs, (x, subs) ∈ cands := by
                intro x hx
                rcases Array.mem_push.mp hx with hp | rfl
                · exact hsub x hp
                · exact ⟨(cands[start]'hstart).2, hmem⟩
              exact searchSharedCreatureTypeSubsetsGo_subset cands isDone onPicked P honPicked
                (start + 1) (left - 1) (some nextCommon) (picked.push (cands[start]'hstart).1) acc hsub1 hacc
          have hdoneStep : ∀ (acc1 : α), P acc1 →
              P (if isDone acc1 = true then acc1
                else searchSharedCreatureTypeSubsetsGo cands isDone onPicked (start + 1) left commonSubs? picked acc1) := by
            intro acc1 h1
            split
            · exact h1
            · exact searchSharedCreatureTypeSubsetsGo_subset cands isDone onPicked P honPicked
                (start + 1) left commonSubs? picked acc1 hsub h1
          exact hdoneStep _ hacc1
        exact hstep _
termination_by cands.size - start

/-- Running disjointness invariant maintained across `searchDisjointPicks*`. -/
private def DisjointPicksInv (cfg : CostPickSearchCfg)
    (used tappedIds removedIds : Array ObjectId) : Prop :=
  (∀ x ∈ cfg.used, x ∈ used) ∧
  (∀ x ∈ tappedIds, x ∈ used) ∧
  (∀ x ∈ removedIds, x ∈ used) ∧
  (∀ x ∈ tappedIds, x ∉ cfg.used) ∧
  (∀ x ∈ removedIds, x ∉ cfg.used) ∧
  (∀ x ∈ tappedIds, x ∉ cfg.preTappedIds) ∧
  (∀ x ∈ tappedIds, x ∉ removedIds)

private theorem disjointPicksInv_step (g : Game) (p : PlayerId)
    (picks : Array CostPick) (cfg : CostPickSearchCfg)
    (idx : Nat) (hidx : idx < picks.size)
    (used tappedIds removedIds picked : Array ObjectId)
    (hinv : DisjointPicksInv cfg used tappedIds removedIds)
    (hsub : ∀ x ∈ picked, x ∈ costPickStepCands g p picks cfg idx hidx used tappedIds) :
    let pick := picks[idx]'hidx
    let nextTap := if pick.isTapPick then tappedIds ++ picked else tappedIds
    let nextRem := if pick.isBfSacRemoval || pick.isNonBfRemoval then removedIds ++ picked else removedIds
    DisjointPicksInv cfg (used ++ picked) nextTap nextRem := by
  obtain ⟨hcfgUsed, htapUsed, hremUsed, htapNotCfg, hremNotCfg, htapNotPre, htapNotRem⟩ := hinv
  dsimp only
  cases htap : (picks[idx]'hidx).isTapPick with
  | true =>
    have hnotRem := CostPick.not_tap_and_removal (picks[idx]'hidx) htap
    simp only [hnotRem.1, hnotRem.2, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    refine ⟨fun x hx => Array.mem_append.mpr (Or.inl (hcfgUsed x hx)), ?_, ?_, ?_, hremNotCfg, ?_, ?_⟩
    · intro x hx
      rcases Array.mem_append.mp hx with h1 | h2
      · exact Array.mem_append.mpr (Or.inl (htapUsed x h1))
      · exact Array.mem_append.mpr (Or.inr h2)
    · intro x hx
      exact Array.mem_append.mpr (Or.inl (hremUsed x hx))
    · intro x hx
      rcases Array.mem_append.mp hx with h1 | h2
      · exact htapNotCfg x h1
      · intro hcfg
        exact (costPickStepCands_disjoint g p picks cfg idx hidx used tappedIds x (hsub x h2)).1
          (hcfgUsed x hcfg)
    · intro x hx
      rcases Array.mem_append.mp hx with h1 | h2
      · exact htapNotPre x h1
      · exact ((costPickStepCands_disjoint g p picks cfg idx hidx used tappedIds x (hsub x h2)).2 htap).1
    · intro x hx
      rcases Array.mem_append.mp hx with h1 | h2
      · exact htapNotRem x h1
      · intro hrem
        exact (costPickStepCands_disjoint g p picks cfg idx hidx used tappedIds x (hsub x h2)).1
          (hremUsed x hrem)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    split
    · refine ⟨fun x hx => Array.mem_append.mpr (Or.inl (hcfgUsed x hx)),
        fun x hx => Array.mem_append.mpr (Or.inl (htapUsed x hx)), ?_, htapNotCfg, ?_, htapNotPre, ?_⟩
      · intro x hx
        rcases Array.mem_append.mp hx with h1 | h2
        · exact Array.mem_append.mpr (Or.inl (hremUsed x h1))
        · exact Array.mem_append.mpr (Or.inr h2)
      · intro x hx
        rcases Array.mem_append.mp hx with h1 | h2
        · exact hremNotCfg x h1
        · intro hcfg
          exact (costPickStepCands_disjoint g p picks cfg idx hidx used tappedIds x (hsub x h2)).1
            (hcfgUsed x hcfg)
      · intro x hx hrem
        rcases Array.mem_append.mp hrem with h1 | h2
        · exact htapNotRem x hx h1
        · exact (costPickStepCands_disjoint g p picks cfg idx hidx used tappedIds x (hsub x h2)).1
            (htapUsed x hx)
    · exact ⟨fun x hx => Array.mem_append.mpr (Or.inl (hcfgUsed x hx)),
        fun x hx => Array.mem_append.mpr (Or.inl (htapUsed x hx)),
        fun x hx => Array.mem_append.mpr (Or.inl (hremUsed x hx)),
        htapNotCfg, hremNotCfg, htapNotPre, htapNotRem⟩

private theorem searchDisjointPicksGo_preserves {α : Type} (g : Game) (p : PlayerId)
    (picks : Array CostPick) (cfg : CostPickSearchCfg)
    (isDone : α → Bool)
    (onComplete : Array ObjectId → Array ObjectId → Array ObjectId → α → α)
    (canContinue : Array ObjectId → α → Bool)
    (P : α → Prop)
    (honComplete : ∀ firstSlice tappedIds removedIds acc,
      (∀ x ∈ tappedIds, x ∉ removedIds) →
      (∀ x ∈ tappedIds, x ∉ cfg.used) →
      (∀ x ∈ removedIds, x ∉ cfg.used) →
      (∀ x ∈ tappedIds, x ∉ cfg.preTappedIds) →
      P acc → P (onComplete firstSlice tappedIds removedIds acc))
    (idx : Nat) (used tappedIds removedIds firstSlice : Array ObjectId) (acc : α)
    (hinv : DisjointPicksInv cfg used tappedIds removedIds)
    (hacc : P acc) :
    P (searchDisjointPicksGo g p picks cfg isDone onComplete canContinue
      idx used tappedIds removedIds firstSlice acc) := by
  unfold searchDisjointPicksGo
  split
  · exact hacc
  · split
    · rename_i hidx
      split
      · dsimp only
        split
        · exact honComplete firstSlice tappedIds removedIds acc
            hinv.2.2.2.2.2.2 hinv.2.2.2.1 hinv.2.2.2.2.1 hinv.2.2.2.2.2.1 hacc
        · exact hacc
      · dsimp only
        split
        · rename_i hforage
          have hstep : ∀ (picked : Array ObjectId) (curAcc : α),
              (∀ x ∈ picked, x ∈ costPickStepCands g p picks cfg idx hidx used tappedIds) →
              P curAcc →
              P (searchDisjointPicksGo g p picks cfg isDone onComplete canContinue
                (idx + 1) (used ++ picked) tappedIds (removedIds ++ picked)
                (if idx == 0 then picked else firstSlice) curAcc) := by
            intro picked curAcc hsub hcur
            have hinv' := disjointPicksInv_step g p picks cfg idx hidx used tappedIds removedIds picked hinv hsub
            simp only [hforage, CostPick.isTapPick, CostPick.isBfSacRemoval, CostPick.isNonBfRemoval,
              Bool.false_eq_true, ↓reduceIte] at hinv'
            exact searchDisjointPicksGo_preserves g p picks cfg isDone onComplete canContinue P
              honComplete (idx + 1) (used ++ picked) tappedIds (removedIds ++ picked)
              (if idx == 0 then picked else firstSlice) curAcc hinv' hcur
          have hgy : ∀ a, P a →
              P (if isDone a || (Array.filter (fun cid => (g.findObject? cid).any (!·.isOnBattlefield))
                  (costPickStepCands g p picks cfg idx hidx used tappedIds)).size < 3 then a
                else searchCombinations
                  (Array.filter (fun cid => (g.findObject? cid).any (!·.isOnBattlefield))
                    (costPickStepCands g p picks cfg idx hidx used tappedIds))
                  3 a isDone (fun picked curAcc =>
                    searchDisjointPicksGo g p picks cfg isDone onComplete canContinue
                      (idx + 1) (used ++ picked) tappedIds (removedIds ++ picked)
                      (if idx == 0 then picked else firstSlice) curAcc)) := by
            intro a ha
            split
            · exact ha
            · apply searchCombinations_size_and_subset _ _ a isDone _ P ha
              intro picked curAcc _ hsub _ hcur
              exact hstep picked curAcc (fun x hx => (Array.mem_filter.mp (hsub x hx)).1) hcur
          apply hgy
          split
          · apply searchCombinations_size_and_subset _ _ acc isDone _ P hacc
            intro picked curAcc _ hsub _ hcur
            exact hstep picked curAcc (fun x hx => (Array.mem_filter.mp (hsub x hx)).1) hcur
          · exact hacc
        · split
          · rename_i minMv hmv
            have hnotTap : (picks[idx]'hidx).isTapPick = false := by
              cases hpick : picks[idx]'hidx with
              | custom item =>
                cases item <;> simp [CostPick.collectEvidenceMinMv?, hpick] at hmv
                rfl
            split
            · exact hacc
            · apply searchMinMvSubsetsGo_subset _ minMv isDone _ P
              · intro picked curAcc hsubW hcur
                have hsub : ∀ x ∈ picked, x ∈ costPickStepCands g p picks cfg idx hidx used tappedIds := by
                  intro x hx
                  obtain ⟨mv, hmem⟩ := hsubW x hx
                  obtain ⟨cid, hcid, heq⟩ := Array.mem_map.mp hmem
                  cases heq
                  exact Array.mem_reverse.mp hcid
                have hinv' := disjointPicksInv_step g p picks cfg idx hidx used tappedIds removedIds picked hinv hsub
                simp only [hnotTap, Bool.false_eq_true, ↓reduceIte] at hinv'
                exact searchDisjointPicksGo_preserves g p picks cfg isDone onComplete canContinue P
                  honComplete (idx + 1) (used ++ picked) tappedIds _ _ curAcc hinv' hcur
              · intro _ h; exact absurd h (by simp)
              · exact hacc
          · split
            · rename_i targetMv nonEmpty hex
              have hnotTap : (picks[idx]'hidx).isTapPick = false := by
                cases hpick : picks[idx]'hidx with
                | custom item =>
                  cases item <;> simp [CostPick.exactTotalMv?, hpick] at hex
                  rfl
              split
              · exact hacc
              · apply searchExactMvSubsetsGo_subset _ targetMv nonEmpty isDone _ P
                · intro picked curAcc hsubW hcur
                  have hsub : ∀ x ∈ picked, x ∈ costPickStepCands g p picks cfg idx hidx used tappedIds := by
                    intro x hx
                    obtain ⟨mv, hmem⟩ := hsubW x hx
                    obtain ⟨cid, hcid, heq⟩ := Array.mem_map.mp hmem
                    cases heq
                    exact Array.mem_reverse.mp hcid
                  have hinv' := disjointPicksInv_step g p picks cfg idx hidx used tappedIds removedIds picked hinv hsub
                  simp only [hnotTap, Bool.false_eq_true, ↓reduceIte] at hinv'
                  exact searchDisjointPicksGo_preserves g p picks cfg isDone onComplete canContinue P
                    honComplete (idx + 1) (used ++ picked) tappedIds _ _ curAcc hinv' hcur
                · intro _ h; exact absurd h (by simp)
                · exact hacc
            · split
              · rename_i preds _
                split
                · exact hacc
                · apply searchOneOfEachSubsetsGo_subset _ isDone _ P
                  · intro picked curAcc hsubS hcur
                    have hsub : ∀ x ∈ picked, x ∈ costPickStepCands g p picks cfg idx hidx used tappedIds := by
                      intro x hx
                      obtain ⟨sc, hsc, hxsc⟩ := hsubS x hx
                      obtain ⟨_, _, heq⟩ := Array.mem_map.mp hsc
                      subst heq
                      exact (Array.mem_filter.mp hxsc).1
                    exact searchDisjointPicksGo_preserves g p picks cfg isDone onComplete canContinue P
                      honComplete (idx + 1) (used ++ picked) _ _ _ curAcc
                      (disjointPicksInv_step g p picks cfg idx hidx used tappedIds removedIds picked hinv hsub)
                      hcur
                  · intro _ h; exact absurd h (by simp)
                  · exact hacc
              · split
                · rename_i minTypes hty
                  have hnotTap : (picks[idx]'hidx).isTapPick = false := by
                    cases hpick : picks[idx]'hidx with
                    | custom item =>
                      cases item <;> simp [CostPick.distinctCardTypesMin?, hpick] at hty
                      rfl
                  split
                  · exact hacc
                  · apply searchMinTypesSubsetsGo_subset _ minTypes isDone _ P
                    · intro picked curAcc hsubT hcur
                      have hsub : ∀ x ∈ picked, x ∈ costPickStepCands g p picks cfg idx hidx used tappedIds := by
                        intro x hx
                        obtain ⟨ts, hmem⟩ := hsubT x hx
                        obtain ⟨cid, hcid, heq⟩ := Array.mem_map.mp hmem
                        cases heq
                        exact hcid
                      have hinv' := disjointPicksInv_step g p picks cfg idx hidx used tappedIds removedIds picked hinv hsub
                      simp only [hnotTap, Bool.false_eq_true, ↓reduceIte] at hinv'
                      exact searchDisjointPicksGo_preserves g p picks cfg isDone onComplete canContinue P
                        honComplete (idx + 1) (used ++ picked) tappedIds _ _ curAcc hinv' hcur
                    · intro _ h; exact absurd h (by simp)
                    · exact hacc
                · split
                  · split
                    · exact hacc
                    · apply searchDistinctNameSubsetsGo_subset _ isDone _ P
                      · intro picked curAcc hsubN hcur
                        have hsub : ∀ x ∈ picked, x ∈ costPickStepCands g p picks cfg idx hidx used tappedIds := by
                          intro x hx
                          obtain ⟨nm, hmem⟩ := hsubN x hx
                          obtain ⟨cid, hcid, heq⟩ := Array.mem_map.mp hmem
                          cases heq
                          exact hcid
                        exact searchDisjointPicksGo_preserves g p picks cfg isDone onComplete canContinue P
                          honComplete (idx + 1) (used ++ picked) _ _ _ curAcc
                          (disjointPicksInv_step g p picks cfg idx hidx used tappedIds removedIds picked hinv hsub)
                          hcur
                      · intro _ h; exact absurd h (by simp)
                      · exact hacc
                  · split
                    · split
                      · exact hacc
                      · apply searchSharedCardTypeSubsetsGo_subset _ isDone _ P
                        · intro picked curAcc hsubT hcur
                          have hsub : ∀ x ∈ picked, x ∈ costPickStepCands g p picks cfg idx hidx used tappedIds := by
                            intro x hx
                            obtain ⟨tys, hmem⟩ := hsubT x hx
                            obtain ⟨cid, hcid, heq⟩ := Array.mem_map.mp hmem
                            cases heq
                            exact hcid
                          exact searchDisjointPicksGo_preserves g p picks cfg isDone onComplete canContinue P
                            honComplete (idx + 1) (used ++ picked) _ _ _ curAcc
                            (disjointPicksInv_step g p picks cfg idx hidx used tappedIds removedIds picked hinv hsub)
                            hcur
                        · intro _ h; exact absurd h (by simp)
                        · exact hacc
                    · split
                      · split
                        · exact hacc
                        · apply searchSharedCreatureTypeSubsetsGo_subset _ isDone _ P
                          · intro picked curAcc hsubS hcur
                            have hsub : ∀ x ∈ picked, x ∈ costPickStepCands g p picks cfg idx hidx used tappedIds := by
                              intro x hx
                              obtain ⟨subs, hmem⟩ := hsubS x hx
                              obtain ⟨cid, hcid, heq⟩ := Array.mem_map.mp hmem
                              cases heq
                              exact hcid
                            exact searchDisjointPicksGo_preserves g p picks cfg isDone onComplete canContinue P
                              honComplete (idx + 1) (used ++ picked) _ _ _ curAcc
                              (disjointPicksInv_step g p picks cfg idx hidx used tappedIds removedIds picked hinv hsub)
                              hcur
                          · intro _ h; exact absurd h (by simp)
                          · exact hacc
                      · split
                        · exact hacc
                        · apply searchCombinations_size_and_subset _ _ acc isDone _ P hacc
                          intro picked curAcc _ hsub _ hcur
                          exact searchDisjointPicksGo_preserves g p picks cfg isDone onComplete canContinue P
                            honComplete (idx + 1) (used ++ picked) _ _ _ curAcc
                            (disjointPicksInv_step g p picks cfg idx hidx used tappedIds removedIds picked hinv hsub)
                            hcur
    · exact honComplete firstSlice tappedIds removedIds acc
        hinv.2.2.2.2.2.2 hinv.2.2.2.1 hinv.2.2.2.2.1 hinv.2.2.2.2.2.1 hacc
termination_by picks.size - idx

/-- Every full assignment `(firstSlice, tappedIds, removedIds)` passed to `onComplete`
by `searchDisjointPicks` has pairwise disjoint `tappedIds` and `removedIds`, both
disjoint from `cfg.used`, and `tappedIds` disjoint from `cfg.preTappedIds`. -/
theorem searchDisjointPicks_disjoint {α : Type} (g : Game) (p : PlayerId)
    (picks : Array CostPick) (cfg : CostPickSearchCfg)
    (init : α) (isDone : α → Bool)
    (onComplete : Array ObjectId → Array ObjectId → Array ObjectId → α → α)
    (canContinue : Array ObjectId → α → Bool := fun _ _ => true)
    (P : α → Prop)
    (hinit : P init)
    (honComplete : ∀ firstSlice tappedIds removedIds acc,
      (∀ x ∈ tappedIds, x ∉ removedIds) →
      (∀ x ∈ tappedIds, x ∉ cfg.used) →
      (∀ x ∈ removedIds, x ∉ cfg.used) →
      (∀ x ∈ tappedIds, x ∉ cfg.preTappedIds) →
      P acc → P (onComplete firstSlice tappedIds removedIds acc)) :
    P (g.searchDisjointPicks p picks cfg init isDone onComplete canContinue) :=
  searchDisjointPicksGo_preserves g p picks cfg isDone onComplete canContinue P honComplete
    0 cfg.used #[] #[] #[] init
    ⟨fun _ hx => hx, fun _ hx => by simp at hx, fun _ hx => by simp at hx,
     fun _ hx => by simp at hx, fun _ hx => by simp at hx,
     fun _ hx => by simp at hx, fun _ hx => by simp at hx⟩
    hinit

/-! ### 5. `ManaSpentInterest.merge` Commutativity & Idempotence -/

/-- Extensional field-membership equivalence on `ManaSpentInterest`. -/
def ManaSpentInterest.MemEquiv (a b : ManaSpentInterest) : Prop :=
  a.fromTreasure = b.fromTreasure ∧
  a.fromArtifact = b.fromArtifact ∧
  a.anyAmount = b.anyAmount ∧
  a.anyColorCount = b.anyColorCount ∧
  (∀ id, id ∈ a.fromSourceIds ↔ id ∈ b.fromSourceIds) ∧
  (∀ c, c ∈ a.colors ↔ c ∈ b.colors) ∧
  (∀ r, r ∈ a.riders ↔ r ∈ b.riders)

private theorem pushUnique_mem {α : Type} [BEq α] [LawfulBEq α]
    (xs : Array α) (x y : α) :
    y ∈ ManaSpentInterest.pushUnique xs x ↔ y ∈ xs ∨ y = x := by
  unfold ManaSpentInterest.pushUnique
  cases hcont : xs.contains x with
  | true =>
    simp only [↓reduceIte]
    have hx : x ∈ xs := Array.contains_iff_mem.mp hcont
    constructor
    · exact Or.inl
    · rintro (hy | rfl)
      · exact hy
      · exact hx
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Array.mem_push]

private theorem foldl_pushUnique_mem {α : Type} [BEq α] [LawfulBEq α]
    (xs ys : Array α) (y : α) :
    y ∈ ys.foldl ManaSpentInterest.pushUnique xs ↔ y ∈ xs ∨ y ∈ ys := by
  rw [← Array.foldl_toList]
  suffices h : ∀ (l : List α) (acc : Array α),
      y ∈ l.foldl ManaSpentInterest.pushUnique acc ↔ y ∈ acc ∨ y ∈ l by
    rw [h ys.toList xs, ← Array.mem_def]
  intro l
  induction l with
  | nil => intro acc; simp
  | cons x rest ih =>
    intro acc
    simp only [List.foldl_cons, ih, pushUnique_mem, List.mem_cons]
    exact or_assoc

theorem ManaSpentInterest.merge_comm (a b : ManaSpentInterest) :
    (a.merge b).MemEquiv (b.merge a) := by
  refine ⟨Bool.or_comm _ _, Bool.or_comm _ _, Bool.or_comm _ _, Bool.or_comm _ _, ?_, ?_, ?_⟩
  · intro id; simp only [ManaSpentInterest.merge, foldl_pushUnique_mem]; exact Or.comm
  · intro c; simp only [ManaSpentInterest.merge, foldl_pushUnique_mem]; exact Or.comm
  · intro r; simp only [ManaSpentInterest.merge, foldl_pushUnique_mem]; exact Or.comm

theorem ManaSpentInterest.merge_idem (a : ManaSpentInterest) :
    (a.merge a).MemEquiv a := by
  refine ⟨Bool.or_self _, Bool.or_self _, Bool.or_self _, Bool.or_self _, ?_, ?_, ?_⟩
  · intro id; simp only [ManaSpentInterest.merge, foldl_pushUnique_mem, or_self]
  · intro c; simp only [ManaSpentInterest.merge, foldl_pushUnique_mem, or_self]
  · intro r; simp only [ManaSpentInterest.merge, foldl_pushUnique_mem, or_self]

theorem ManaSpentInterest.merge_assoc (a b c : ManaSpentInterest) :
    ((a.merge b).merge c).MemEquiv (a.merge (b.merge c)) := by
  refine ⟨Bool.or_assoc _ _ _, Bool.or_assoc _ _ _, Bool.or_assoc _ _ _, Bool.or_assoc _ _ _, ?_, ?_, ?_⟩
  · intro id; simp only [ManaSpentInterest.merge, foldl_pushUnique_mem, or_assoc]
  · intro col; simp only [ManaSpentInterest.merge, foldl_pushUnique_mem, or_assoc]
  · intro r; simp only [ManaSpentInterest.merge, foldl_pushUnique_mem, or_assoc]

end Game
end Mtg.Engine
