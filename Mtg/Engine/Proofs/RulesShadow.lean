import Mtg.Engine.Game.Layers.CombatQueries
import Mtg.Engine.Proofs.LayersLayer6Agreement

/-!
# CR 702.28 Shadow Rule Proofs (`Mtg.Engine.Proofs.RulesShadow`)

Non-precompiled Tier-B kernel-checked formal proof suite covering every subrule
of **CR 702.28 (Shadow)** and its interactions with CR 113.6, CR 113.7a,
CR 122.1b, CR 612.2 / 613.1c, CR 613.1f, and CR 708.2a:

- **CR 702.28a** (evasion ability, AST / canonical name / tag matching / direct
  empty `KeywordAbility.expand` / zero expanded triggers / Layer-3 text-change
  invariance)
- **CR 702.28c** (redundancy of multiple instances: `isCumulative = false`,
  `KeywordAbility.add`/`merge`/`mergeAll` deduplication, `countSimple ... .shadow ≤ 1`
  preservation, and end-to-end Layer-6 `currentKeywords_shadow_count_le_one` /
  `currentKeywords_shadow_count` whenever the base card or LKI snapshot has at
  most one printed shadow instance)
- **CR 122.1b** (shadow keyword counters: `CounterKind.shadow.grantedKeyword?`,
  `keywordCounterAbilities_hasShadow_iff`, and single-instance deduplication
  across arbitrary positive shadow-counter counts)
- **CR 113.6 / 113.7a / 613.1f / 708.2a** (battlefield-only zone scope,
  `resolveProtectionKeywords` and `baseKeywordsWithCounters` characterizations
  for LKI snapshots, face-down permanents, and face-up permanents,
  `hasShadow_lkiSnapshot`, `mkLayer6InitState` masked/count bounds,
  `applyLayer6Removal` / `applyLayer6Entry` / `finalizeLayer6State` /
  `evalLayer6Loop` / `runLayer6Entries` / `evalLayer6Aux` shadow semantics and
  `countSimple ≤ 1` preservation, and `evalLayer6Fast` vs. `evalLayer6`
  agreement)
- **CR 702.28b** (symmetric blocking evasion & restriction in `Game.canBlock`:
  a creature with shadow can't be blocked by creatures without shadow, a
  creature with shadow can't block creatures without shadow, necessity
  `canBlock_shadow_eq`, contrapositive `canBlock_false_of_shadow_ne`, and exact
  equivalence `canBlock_shadow_clause_iff`).
-/

namespace Mtg.Engine

/-! ### Private `BEq` & Array Helpers for `Keyword.shadow` -/

private theorem simpleKeyword_beq_shadow_iff (sk : SimpleKeyword) :
    (sk == SimpleKeyword.shadow) = true ↔ sk = .shadow := by
  cases sk <;>
    first
    | exact ⟨fun _ => rfl, fun _ => rfl⟩
    | exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem shadow_beq_simpleKeyword_iff (sk : SimpleKeyword) :
    (SimpleKeyword.shadow == sk) = true ↔ sk = .shadow := by
  cases sk <;>
    first
    | exact ⟨fun _ => rfl, fun _ => rfl⟩
    | exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem keyword_beq_shadow_iff (k : KeywordAbility) :
    (k == KeywordAbility.simple .shadow) = true ↔ k = .simple .shadow := by
  cases k with
  | simple sk =>
    change (sk == SimpleKeyword.shadow) = true ↔ KeywordAbility.simple sk = .simple .shadow
    rw [simpleKeyword_beq_shadow_iff]
    exact ⟨fun h => congrArg KeywordAbility.simple h, fun h => KeywordAbility.simple.inj h⟩
  | _ =>
    exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem shadow_beq_keyword_iff (k : KeywordAbility) :
    (KeywordAbility.simple .shadow == k) = true ↔ k = .simple .shadow := by
  cases k with
  | simple sk =>
    change (SimpleKeyword.shadow == sk) = true ↔ KeywordAbility.simple sk = .simple .shadow
    rw [shadow_beq_simpleKeyword_iff]
    exact ⟨fun h => congrArg KeywordAbility.simple h, fun h => KeywordAbility.simple.inj h⟩
  | _ =>
    exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem keyword_beq_shadow_symm (k : KeywordAbility) :
    (KeywordAbility.simple .shadow == k) = (k == KeywordAbility.simple .shadow) :=
  Bool.eq_iff_iff.mpr ((shadow_beq_keyword_iff k).trans (keyword_beq_shadow_iff k).symm)

private theorem list_countShadow_foldl (xs : List KeywordAbility) (init : Nat) :
    xs.foldl (fun n k => if k == KeywordAbility.simple .shadow then n + 1 else n) init =
      init + xs.foldl (fun n k => if k == KeywordAbility.simple .shadow then n + 1 else n) 0 := by
  induction xs generalizing init with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons]
    by_cases hk : (k == KeywordAbility.simple .shadow) = true
    · simp only [hk, ↓reduceIte]
      rw [ih (init + 1), ih 1]
      omega
    · simp only [hk]
      exact ih init

private theorem countSimple_shadow_push (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.countSimple (ks.push k) .shadow =
      KeywordAbility.countSimple ks .shadow +
        if (k == KeywordAbility.simple .shadow) then 1 else 0 := by
  unfold KeywordAbility.countSimple
  rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_push, List.foldl_append,
    List.foldl_cons, List.foldl_nil]
  by_cases hk : (k == KeywordAbility.simple .shadow) = true
  · simp [hk]
  · simp [hk]

private theorem hasShadow_eq_any_list (ks : Array KeywordAbility) :
    KeywordAbility.hasShadow ks = ks.toList.any (· == KeywordAbility.simple .shadow) := by
  unfold KeywordAbility.hasShadow KeywordAbility.hasSimple
  rw [Array.contains_eq_any_beq, ← Array.any_toList]
  have hfun : (fun x : KeywordAbility => KeywordAbility.simple .shadow == x) =
      (fun x : KeywordAbility => x == KeywordAbility.simple .shadow) := by
    funext x
    exact keyword_beq_shadow_symm x
  exact congrArg (List.any ks.toList) hfun

private theorem list_countShadow_eq_zero_of_any_false {xs : List KeywordAbility}
    (h : xs.any (· == KeywordAbility.simple .shadow) = false) :
    xs.foldl (fun n k => if k == KeywordAbility.simple .shadow then n + 1 else n) 0 = 0 := by
  induction xs with
  | nil => rfl
  | cons k rest ih =>
    simp only [List.any_cons, Bool.or_eq_false_iff] at h
    rcases h with ⟨hk, hrest⟩
    simp only [List.foldl_cons, hk, Bool.false_eq_true, ↓reduceIte]
    exact ih hrest

private theorem countSimple_shadow_eq_zero_of_not_hasShadow {ks : Array KeywordAbility}
    (h : KeywordAbility.hasShadow ks = false) :
    KeywordAbility.countSimple ks .shadow = 0 := by
  rw [hasShadow_eq_any_list] at h
  unfold KeywordAbility.countSimple
  rw [← Array.foldl_toList]
  exact list_countShadow_eq_zero_of_any_false h

private theorem list_countShadow_pos_of_any_true {xs : List KeywordAbility}
    (h : xs.any (· == KeywordAbility.simple .shadow) = true) :
    0 < xs.foldl (fun n k => if k == KeywordAbility.simple .shadow then n + 1 else n) 0 := by
  induction xs with
  | nil => simp at h
  | cons k rest ih =>
    simp only [List.any_cons, Bool.or_eq_true] at h
    simp only [List.foldl_cons]
    by_cases hk : (k == KeywordAbility.simple .shadow) = true
    · simp only [hk, ↓reduceIte]
      rw [list_countShadow_foldl rest 1]
      omega
    · have hrest : rest.any (· == KeywordAbility.simple .shadow) = true := by
        rcases h with h1 | h2
        · exact absurd h1 hk
        · exact h2
      simp only [hk]
      exact ih hrest

private theorem countSimple_shadow_pos_of_hasShadow {ks : Array KeywordAbility}
    (h : KeywordAbility.hasShadow ks = true) :
    0 < KeywordAbility.countSimple ks .shadow := by
  rw [hasShadow_eq_any_list] at h
  unfold KeywordAbility.countSimple
  rw [← Array.foldl_toList]
  exact list_countShadow_pos_of_any_true h

private theorem list_filter_countShadow_le (xs : List KeywordAbility)
    (p : KeywordAbility → Bool) :
    (xs.filter p).foldl (fun n k => if k == KeywordAbility.simple .shadow then n + 1 else n) 0 ≤
      xs.foldl (fun n k => if k == KeywordAbility.simple .shadow then n + 1 else n) 0 := by
  induction xs with
  | nil => simp
  | cons k rest ih =>
    simp only [List.filter_cons, List.foldl_cons]
    cases hp : p k
    · simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hk : (k == KeywordAbility.simple .shadow) = true
      · simp only [hk, ↓reduceIte]
        rw [list_countShadow_foldl rest 1]
        omega
      · simp only [hk]
        exact ih
    · simp only [↓reduceIte, List.foldl_cons]
      by_cases hk : (k == KeywordAbility.simple .shadow) = true
      · simp only [hk, ↓reduceIte]
        rw [list_countShadow_foldl (rest.filter p) 1, list_countShadow_foldl rest 1]
        omega
      · simp only [hk]
        exact ih

private theorem array_filter_countSimple_shadow_le (ks : Array KeywordAbility)
    (p : KeywordAbility → Bool) :
    KeywordAbility.countSimple (ks.filter p) .shadow ≤ KeywordAbility.countSimple ks .shadow := by
  unfold KeywordAbility.countSimple
  rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_filter]
  exact list_filter_countShadow_le ks.toList p

/-! ### 1. CR 702.28a — Evasion Ability AST, Canonical Name, Tag Matching, Expansion & Layer 3 -/

namespace SimpleKeyword

/-- CR 702.28a: Canonical Oracle text name of `SimpleKeyword.shadow`. -/
theorem shadow_oracleName : SimpleKeyword.shadow.oracleName = "shadow" := rfl

/-- CR 702.28a: `SimpleKeyword.shadow` belongs to the canonical `SimpleKeyword.all` list. -/
theorem shadow_mem_all : SimpleKeyword.shadow ∈ SimpleKeyword.all := by
  simp [SimpleKeyword.all]

/-- CR 702.28c: Multiple instances of shadow on the same creature are redundant
(`SimpleKeyword.isCumulative = false`). -/
theorem shadow_not_cumulative : SimpleKeyword.shadow.isCumulative = false := rfl

end SimpleKeyword

namespace HasTextChange

/-- CR 612.2 / 613.1c / 702.28a: Layer-3 text-changing effects leave `Keyword.shadow`
unchanged. -/
theorem applyTextChanges_shadow (tcs : Array TextChange) :
    HasTextChange.applyTextChanges tcs Keyword.shadow = Keyword.shadow := by
  change (if tcs.isEmpty then Keyword.shadow else _) = Keyword.shadow
  split <;> rfl

end HasTextChange

namespace KeywordAbility

/-- CR 702.28a: `Keyword.shadow` matches the simple keyword tag `.simple sk` if and only if
`sk = .shadow`. -/
theorem matchesTag_shadow_simple_iff (sk : SimpleKeyword) :
    Keyword.shadow.matchesTag (.simple sk) = true ↔ sk = .shadow := by
  change (SimpleKeyword.shadow == sk) = true ↔ sk = .shadow
  exact shadow_beq_simpleKeyword_iff sk

/-- CR 702.28a: `Keyword.shadow` never matches any parameterized keyword tag. -/
theorem matchesTag_shadow_param (pt : ParamKeywordTag) :
    Keyword.shadow.matchesTag (.param pt) = false := rfl

/-- CR 702.28a: Shadow is a direct evasion ability with an empty `KeywordAbility.expand`
(no expanded triggered, static, activated, special-action, or spell-instruction abilities). -/
theorem expand_shadow_empty :
    KeywordAbility.expand Keyword.shadow = ExpandedKeyword.empty := rfl

/-- CR 612.2 / 613.1c / 702.28a: Layer-3 text-changing effects neither add nor remove
shadow from any keyword array. -/
theorem hasShadow_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.hasShadow (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.hasShadow ks := by
  have hsingle : ∀ k : KeywordAbility,
      (HasTextChange.applyTextChanges tcs k == KeywordAbility.simple .shadow) =
        (k == KeywordAbility.simple .shadow) := by
    intro k
    change ((if tcs.isEmpty then k else _) == KeywordAbility.simple .shadow) = _
    split
    · rfl
    · cases k <;> rfl
  change KeywordAbility.hasShadow
      (if tcs.isEmpty || ks.isEmpty then ks else ks.map (HasTextChange.applyTextChanges tcs)) =
    KeywordAbility.hasShadow ks
  split
  · rfl
  · rw [hasShadow_eq_any_list, hasShadow_eq_any_list, Array.toList_map, List.any_map]
    have hcomp : ((· == KeywordAbility.simple .shadow) ∘ HasTextChange.applyTextChanges tcs) =
        (· == KeywordAbility.simple .shadow) := by
      funext k
      exact hsingle k
    rw [hcomp]

/-- CR 612.2 / 613.1c / 702.28a: Layer-3 text-changing effects preserve the exact number of
shadow instances in any keyword array. -/
theorem countSimple_applyTextChanges_shadow (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.countSimple (HasTextChange.applyTextChanges tcs ks) .shadow =
      KeywordAbility.countSimple ks .shadow := by
  have hsingle : ∀ k : KeywordAbility,
      (HasTextChange.applyTextChanges tcs k == KeywordAbility.simple .shadow) =
        (k == KeywordAbility.simple .shadow) := by
    intro k
    change ((if tcs.isEmpty then k else _) == KeywordAbility.simple .shadow) = _
    split
    · rfl
    · cases k <;> rfl
  change KeywordAbility.countSimple
      (if tcs.isEmpty || ks.isEmpty then ks else ks.map (HasTextChange.applyTextChanges tcs)) .shadow =
    KeywordAbility.countSimple ks .shadow
  split
  · rfl
  · unfold KeywordAbility.countSimple
    rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_map, List.foldl_map]
    have hstep : ∀ (n : Nat) (k : KeywordAbility),
        (if (HasTextChange.applyTextChanges tcs k == KeywordAbility.simple .shadow) = true then n + 1 else n) =
        (if (k == KeywordAbility.simple .shadow) = true then n + 1 else n) := by
      intro n k
      rw [hsingle k]
    have hfn :
        (fun n k => if (HasTextChange.applyTextChanges tcs k == KeywordAbility.simple .shadow) = true then n + 1 else n) =
        (fun n k => if (k == KeywordAbility.simple .shadow) = true then n + 1 else n) := by
      funext n k; exact hstep n k
    exact congrArg (fun f => List.foldl f 0 ks.toList) hfn

/-! ### 2. CR 702.28c — Redundancy & Deduplication of Multiple Shadow Instances -/

/-- CR 702.28c: Multiple instances of shadow on the same creature are redundant. -/
theorem shadow_not_cumulative : Keyword.shadow.isCumulative = false := rfl

/-- `KeywordAbility.hasShadow ks = true` if and only if `Keyword.shadow ∈ ks`. -/
theorem hasShadow_iff_mem (ks : Array KeywordAbility) :
    KeywordAbility.hasShadow ks = true ↔ Keyword.shadow ∈ ks := by
  rw [hasShadow_eq_any_list, List.any_eq_true, ← Array.mem_toList_iff]
  constructor
  · rintro ⟨k, hmem, hbeq⟩
    rw [(keyword_beq_shadow_iff k).mp hbeq] at hmem
    exact hmem
  · intro hmem
    exact ⟨Keyword.shadow, hmem, rfl⟩

/-- `0 < KeywordAbility.countSimple ks .shadow` if and only if `KeywordAbility.hasShadow ks = true`. -/
theorem countSimple_shadow_pos_iff (ks : Array KeywordAbility) :
    0 < KeywordAbility.countSimple ks .shadow ↔ KeywordAbility.hasShadow ks = true := by
  constructor
  · intro hpos
    cases h : KeywordAbility.hasShadow ks with
    | true => rfl
    | false =>
      have hz := countSimple_shadow_eq_zero_of_not_hasShadow h
      omega
  · exact countSimple_shadow_pos_of_hasShadow

/-- CR 702.28c: Adding `Keyword.shadow` to a keyword array that already has shadow is a no-op. -/
theorem add_shadow_of_hasShadow {ks : Array KeywordAbility}
    (h : KeywordAbility.hasShadow ks = true) :
    KeywordAbility.add ks Keyword.shadow = ks := by
  unfold add
  have hcont : ks.contains Keyword.shadow = true := h
  simp [shadow_not_cumulative, hcont]

/-- Adding `Keyword.shadow` guarantees `hasShadow = true`. -/
theorem add_shadow_hasShadow (ks : Array KeywordAbility) :
    KeywordAbility.hasShadow (KeywordAbility.add ks Keyword.shadow) = true := by
  by_cases h : KeywordAbility.hasShadow ks = true
  · rw [add_shadow_of_hasShadow h]; exact h
  · have hfalse : ks.contains Keyword.shadow = false := Bool.eq_false_iff.mpr h
    rw [hasShadow_iff_mem]
    unfold add
    simp only [shadow_not_cumulative, hfalse, Bool.not_false, Bool.or_true, ↓reduceIte]
    exact Array.mem_push_self

/-- Adding any keyword `k` yields `hasShadow = true` iff `ks` already had shadow or `k = Keyword.shadow`. -/
theorem add_hasShadow_iff (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.hasShadow (KeywordAbility.add ks k) = true ↔
      KeywordAbility.hasShadow ks = true ∨ k = Keyword.shadow := by
  rw [hasShadow_iff_mem, hasShadow_iff_mem]
  unfold add
  split
  · rw [Array.mem_push]
    exact ⟨fun h => h.imp id Eq.symm, fun h => h.imp id Eq.symm⟩
  · rename_i hnot
    simp only [Bool.or_eq_true, Bool.not_eq_true', not_or] at hnot
    have hcont : ks.contains k = true := by
      cases hc : ks.contains k with
      | true => rfl
      | false => exact absurd hc hnot.2
    constructor
    · intro hm; exact Or.inl hm
    · rintro (hm | rfl)
      · exact hm
      · exact (hasShadow_iff_mem ks).mp hcont

/-- CR 702.28c: Merging two shadow instances deduplicates to a single instance. -/
theorem merge_shadow_dup :
    KeywordAbility.merge #[Keyword.shadow] #[Keyword.shadow] = #[Keyword.shadow] := by
  have hsh : KeywordAbility.hasShadow #[Keyword.shadow] = true :=
    (hasShadow_iff_mem _).mpr (by simp)
  unfold merge
  simp [add_shadow_of_hasShadow hsh]

/-- CR 702.28c: Merging `#[Keyword.shadow]` into an array that already has shadow is a no-op. -/
theorem merge_shadow_of_hasShadow {ks : Array KeywordAbility}
    (h : KeywordAbility.hasShadow ks = true) :
    KeywordAbility.merge ks #[Keyword.shadow] = ks := by
  unfold merge
  simp [add_shadow_of_hasShadow h]

private theorem foldl_add_hasShadow_iff (xs : List KeywordAbility) (a : Array KeywordAbility) :
    KeywordAbility.hasShadow (xs.foldl add a) = true ↔
      KeywordAbility.hasShadow a = true ∨ Keyword.shadow ∈ xs := by
  induction xs generalizing a with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih (add a k), add_hasShadow_iff]
    constructor
    · rintro ((ha | rfl) | hrest)
      · exact Or.inl ha
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr hrest)
    · rintro (ha | (rfl | hrest))
      · exact Or.inl (Or.inl ha)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr hrest

/-- Merging two keyword arrays has shadow iff either input array has shadow. -/
theorem merge_hasShadow_iff (a b : Array KeywordAbility) :
    KeywordAbility.hasShadow (KeywordAbility.merge a b) = true ↔
      KeywordAbility.hasShadow a = true ∨ KeywordAbility.hasShadow b = true := by
  unfold merge
  rw [← Array.foldl_toList, foldl_add_hasShadow_iff, Array.mem_toList_iff, ← hasShadow_iff_mem]

/-- CR 702.28c: Adding `Keyword.shadow` to an array with at most one shadow instance produces
exactly one shadow instance (never two). -/
theorem countSimple_add_shadow_of_le_one {ks : Array KeywordAbility}
    (hle : KeywordAbility.countSimple ks .shadow ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.add ks Keyword.shadow) .shadow = 1 := by
  by_cases h : KeywordAbility.hasShadow ks = true
  · rw [add_shadow_of_hasShadow h]
    have hpos := countSimple_shadow_pos_of_hasShadow h
    omega
  · have hfalse : KeywordAbility.hasShadow ks = false := Bool.eq_false_iff.mpr h
    have hz := countSimple_shadow_eq_zero_of_not_hasShadow hfalse
    have hcont : ks.contains Keyword.shadow = false := hfalse
    unfold add
    simp only [shadow_not_cumulative, hcont, Bool.not_false, Bool.or_true, ↓reduceIte]
    rw [countSimple_shadow_push, hz]
    have hbeq : (Keyword.shadow == KeywordAbility.simple .shadow) = true := rfl
    simp [hbeq]

/-- CR 702.28c: Adding any keyword `k` to an array with at most one shadow instance preserves
`countSimple ... .shadow ≤ 1`. -/
theorem countSimple_add_shadow_le_one (ks : Array KeywordAbility) (k : KeywordAbility)
    (hle : KeywordAbility.countSimple ks .shadow ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.add ks k) .shadow ≤ 1 := by
  by_cases hk : (k == KeywordAbility.simple .shadow) = true
  · have heq : k = Keyword.shadow := (keyword_beq_shadow_iff k).mp hk
    subst heq
    rw [countSimple_add_shadow_of_le_one hle]
    exact Nat.le_refl 1
  · unfold add
    split
    · rw [countSimple_shadow_push]
      have hkF : (k == KeywordAbility.simple .shadow) = false := Bool.eq_false_iff.mpr hk
      simp only [hkF, Bool.false_eq_true, ↓reduceIte]
      omega
    · exact hle

/-- CR 702.28c: Merging any keyword array `b` (even containing repeated shadow entries) into an
array `a` with at most one shadow instance never exceeds one shadow instance. -/
theorem countSimple_merge_shadow_le_one (a b : Array KeywordAbility)
    (hle : KeywordAbility.countSimple a .shadow ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.merge a b) .shadow ≤ 1 := by
  unfold merge
  rw [← Array.foldl_toList]
  induction b.toList generalizing a with
  | nil => exact hle
  | cons k rest ih =>
    simp only [List.foldl_cons]
    exact ih (add a k) (countSimple_add_shadow_le_one a k hle)

private theorem foldl_merge_hasShadow_iff (xss : List (Array KeywordAbility))
    (acc : Array KeywordAbility) :
    KeywordAbility.hasShadow (xss.foldl merge acc) = true ↔
      KeywordAbility.hasShadow acc = true ∨ ∃ ks ∈ xss, KeywordAbility.hasShadow ks = true := by
  induction xss generalizing acc with
  | nil => simp
  | cons ks rest ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih (merge acc ks), merge_hasShadow_iff]
    constructor
    · rintro ((hacc | hks) | ⟨ys, hys, hsh⟩)
      · exact Or.inl hacc
      · exact Or.inr ⟨ks, Or.inl rfl, hks⟩
      · exact Or.inr ⟨ys, Or.inr hys, hsh⟩
    · rintro (hacc | ⟨ys, (rfl | hys), hsh⟩)
      · exact Or.inl (Or.inl hacc)
      · exact Or.inl (Or.inr hsh)
      · exact Or.inr ⟨ys, hys, hsh⟩

/-- `KeywordAbility.mergeAll kss` has shadow iff some input array in `kss` has shadow. -/
theorem mergeAll_hasShadow_iff (kss : Array (Array KeywordAbility)) :
    KeywordAbility.hasShadow (KeywordAbility.mergeAll kss) = true ↔
      ∃ ks ∈ kss, KeywordAbility.hasShadow ks = true := by
  unfold mergeAll
  rw [← Array.foldl_toList, foldl_merge_hasShadow_iff]
  have hempty : KeywordAbility.hasShadow #[] = false := by
    simp [KeywordAbility.hasShadow, KeywordAbility.hasSimple]
  simp only [hempty, Bool.false_eq_true, false_or, Array.mem_toList_iff]

/-- CR 702.28c: `KeywordAbility.mergeAll kss` unconditionally contains at most one
`Keyword.shadow` instance, regardless of how many shadow entries appear across `kss`. -/
theorem countSimple_mergeAll_shadow_le_one (kss : Array (Array KeywordAbility)) :
    KeywordAbility.countSimple (KeywordAbility.mergeAll kss) .shadow ≤ 1 := by
  unfold mergeAll
  rw [← Array.foldl_toList]
  suffices ∀ (xss : List (Array KeywordAbility)) (acc : Array KeywordAbility),
      KeywordAbility.countSimple acc .shadow ≤ 1 →
      KeywordAbility.countSimple (xss.foldl merge acc) .shadow ≤ 1 by
    exact this kss.toList #[] (by decide)
  intro xss
  induction xss with
  | nil => intro acc hacc; exact hacc
  | cons ks rest ih =>
    intro acc hacc
    simp only [List.foldl_cons]
    exact ih (merge acc ks) (countSimple_merge_shadow_le_one acc ks hacc)

end KeywordAbility

/-! ### 3. CR 122.1b — Shadow Keyword Counters -/

namespace CounterKind

/-- CR 122.1b / 702.28a: A shadow counter grants `Keyword.shadow`. -/
theorem shadow_grantedKeyword? :
    CounterKind.shadow.grantedKeyword? = some Keyword.shadow := rfl

/-- CR 122.1b: Only `CounterKind.shadow` grants `Keyword.shadow` among all counter kinds. -/
theorem grantedKeyword?_eq_shadow_iff (k : CounterKind) :
    k.grantedKeyword? = some Keyword.shadow ↔ k = .shadow := by
  cases k <;> simp [grantedKeyword?, Keyword.shadow]

/-- CR 122.1b: `(.shadow, Keyword.shadow)` is present in `CounterKind.keywordCounters`. -/
theorem shadow_mem_keywordCounters :
    (CounterKind.shadow, Keyword.shadow) ∈ CounterKind.keywordCounters := by
  rw [← Array.mem_toList_iff]
  simp [CounterKind.keywordCounters, CounterKind.all, CounterKind.grantedKeyword?, Keyword.shadow]

end CounterKind

namespace Game

private theorem counterBag_count_eq_zero_of_isEmpty {bag : CounterBag}
    (hemp : bag.isEmpty = true) (k : CounterKind) :
    bag.count k = 0 := by
  have hsz : bag.size = 0 := by simpa [Array.isEmpty] using hemp
  have hnil : bag = #[] := Array.eq_empty_of_size_eq_zero hsz
  subst hnil
  rfl

private theorem foldl_keywordCounters_hasShadow (o : GameObject)
    (entries : List (CounterKind × KeywordAbility)) (acc : Array KeywordAbility)
    (huniq : ∀ p ∈ entries, p.2 = Keyword.shadow ↔ p.1 = .shadow) :
    KeywordAbility.hasShadow
      (entries.foldl (fun acc (k, kw) =>
        let cnt := o.status.counterCount k
        if cnt > 0 then
          let kwArr := if kw.isCumulative then Array.replicate cnt kw else #[kw]
          KeywordAbility.merge acc kwArr
        else acc) acc) = true ↔
      KeywordAbility.hasShadow acc = true ∨
        ((.shadow, Keyword.shadow) ∈ entries ∧ 0 < o.status.counterCount .shadow) := by
  induction entries generalizing acc with
  | nil => simp
  | cons p rest ih =>
    rcases p with ⟨k, kw⟩
    have hrest : ∀ q ∈ rest, q.2 = Keyword.shadow ↔ q.1 = .shadow :=
      fun q hq => huniq q (List.mem_cons_of_mem _ hq)
    have hp : kw = Keyword.shadow ↔ k = .shadow := huniq (k, kw) List.mem_cons_self
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih _ hrest]
    by_cases hcnt : o.status.counterCount k > 0
    · simp only [hcnt, ↓reduceIte]
      rw [KeywordAbility.merge_hasShadow_iff]
      by_cases hk : k = .shadow
      · subst hk
        have hkw : kw = Keyword.shadow := hp.mpr rfl
        subst hkw
        have hsing : KeywordAbility.hasShadow #[Keyword.shadow] = true :=
          (KeywordAbility.hasShadow_iff_mem _).mpr (by simp)
        simp only [KeywordAbility.shadow_not_cumulative, Bool.false_eq_true, ↓reduceIte,
          hsing, hcnt, true_or, or_true, and_true]
      · have hkw : kw ≠ Keyword.shadow := fun h => hk (hp.mp h)
        have hnePair : (CounterKind.shadow, Keyword.shadow) ≠ (k, kw) := by
          intro heq; injection heq with h1 _; exact hk h1.symm
        have hnoSh : KeywordAbility.hasShadow
            (if kw.isCumulative then Array.replicate (o.status.counterCount k) kw else #[kw]) = false := by
          apply Bool.eq_false_iff.mpr
          intro hsh
          rw [KeywordAbility.hasShadow_iff_mem] at hsh
          split at hsh
          · exact hkw (Array.eq_of_mem_replicate hsh).symm
          · rw [← Array.mem_toList_iff] at hsh
            simp only [List.mem_singleton] at hsh
            exact hkw hsh.symm
        simp only [hnoSh, Bool.false_eq_true, or_false, hnePair, false_or]
    · simp only [hcnt, ↓reduceIte]
      by_cases hk : k = .shadow
      · subst hk
        have hnotpos : ¬(0 < o.status.counterCount .shadow) := hcnt
        simp [hnotpos]
      · have hnePair : (CounterKind.shadow, Keyword.shadow) ≠ (k, kw) := by
          intro heq; injection heq with h1 _; exact hk h1.symm
        simp [hnePair]

/-- CR 122.1b / 702.28a: `keywordCounterAbilities o` grants `Keyword.shadow` if and only if
`o` has at least one shadow counter. -/
theorem keywordCounterAbilities_hasShadow_iff (o : GameObject) :
    KeywordAbility.hasShadow (keywordCounterAbilities o) = true ↔
      0 < o.status.counterCount .shadow := by
  unfold keywordCounterAbilities
  by_cases hemp : o.status.counters.isEmpty = true
  · simp only [hemp, ↓reduceIte]
    have hz : o.status.counterCount .shadow = 0 := counterBag_count_eq_zero_of_isEmpty hemp .shadow
    simp [KeywordAbility.hasShadow, KeywordAbility.hasSimple, hz]
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
    rw [← Array.foldl_toList]
    have huniq : ∀ p ∈ CounterKind.keywordCounters.toList, p.2 = Keyword.shadow ↔ p.1 = .shadow := by
      intro p hp
      simp only [CounterKind.keywordCounters, List.toList_toArray, List.mem_filterMap] at hp
      rcases hp with ⟨k, _, hmap⟩
      cases k <;> simp [CounterKind.grantedKeyword?] at hmap
      all_goals (rcases hmap with rfl; simp [Keyword.shadow])
    rw [foldl_keywordCounters_hasShadow o CounterKind.keywordCounters.toList #[] huniq]
    have hmem : (CounterKind.shadow, Keyword.shadow) ∈ CounterKind.keywordCounters.toList :=
      Array.mem_toList_iff.mpr CounterKind.shadow_mem_keywordCounters
    simp [KeywordAbility.hasShadow, KeywordAbility.hasSimple, hmem]

/-- CR 122.1b / 702.28c: Regardless of how many shadow counters are on `o`,
`keywordCounterAbilities o` contains `1` shadow instance when `o` has at least one shadow
counter and `0` otherwise. -/
theorem keywordCounterAbilities_shadow_count (o : GameObject) :
    KeywordAbility.countSimple (keywordCounterAbilities o) .shadow =
      if 0 < o.status.counterCount .shadow then 1 else 0 := by
  have hle : KeywordAbility.countSimple (keywordCounterAbilities o) .shadow ≤ 1 := by
    unfold keywordCounterAbilities
    by_cases hemp : o.status.counters.isEmpty = true
    · simp [hemp, KeywordAbility.countSimple]
    · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
      rw [← Array.foldl_toList]
      suffices ∀ (entries : List (CounterKind × KeywordAbility)) (acc : Array KeywordAbility),
          KeywordAbility.countSimple acc .shadow ≤ 1 →
          KeywordAbility.countSimple
            (entries.foldl (fun acc (k, kw) =>
              let cnt := o.status.counterCount k
              if cnt > 0 then
                let kwArr := if kw.isCumulative then Array.replicate cnt kw else #[kw]
                KeywordAbility.merge acc kwArr
              else acc) acc) .shadow ≤ 1 by
        exact this CounterKind.keywordCounters.toList #[] (by decide)
      intro entries
      induction entries with
      | nil => intro acc hacc; exact hacc
      | cons p rest ih =>
        intro acc hacc
        rcases p with ⟨k, kw⟩
        simp only [List.foldl_cons]
        apply ih
        split
        · exact KeywordAbility.countSimple_merge_shadow_le_one acc _ hacc
        · exact hacc
  by_cases hpos : 0 < o.status.counterCount .shadow
  · simp only [hpos, ↓reduceIte]
    have hsh : KeywordAbility.hasShadow (keywordCounterAbilities o) = true :=
      (keywordCounterAbilities_hasShadow_iff o).mpr hpos
    have hgt : 0 < KeywordAbility.countSimple (keywordCounterAbilities o) .shadow :=
      (KeywordAbility.countSimple_shadow_pos_iff _).mpr hsh
    omega
  · simp only [hpos, ↓reduceIte]
    have hsh : KeywordAbility.hasShadow (keywordCounterAbilities o) = false :=
      Bool.eq_false_iff.mpr (fun h => hpos ((keywordCounterAbilities_hasShadow_iff o).mp h))
    exact countSimple_shadow_eq_zero_of_not_hasShadow hsh

/-! ### 4. CR 113.6 Zone Scope, CR 113.7a LKI, CR 708.2a Face-Down & CR 613.1f Layer 6 -/

/-- CR 113.6 / 702.28a / 702.178b: Shadow functions exclusively on the battlefield. -/
theorem keywordFunctionsInZone_shadow (zk : ZoneKind) :
    keywordFunctionsInZone zk Keyword.shadow = (zk == .battlefield) := by
  cases zk <;> rfl

/-- CR 702.28a: Any multiplicity of `Keyword.shadow` expands to zero triggered abilities in
`expandedKeywordTriggers`. -/
theorem expandedKeywordTriggers_shadow_replicate (n : Nat) :
    expandedKeywordTriggers (Array.replicate n Keyword.shadow) = #[] := by
  unfold expandedKeywordTriggers
  rw [← Array.foldl_toList, Array.toList_replicate]
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ, List.foldl_cons]
    exact ih

private def resolveProtStep (src : GameObject) (cmdId? : Option ColorSet) (dropUnchosen : Bool)
    (acc : Array KeywordAbility) (k : KeywordAbility) : Array KeywordAbility :=
  match k with
  | .protection .chosenCardType =>
    match src.status.chosenCardType with
    | some t => acc.push (.protection (.cardType t))
    | none => if dropUnchosen then acc else acc.push (.protection .chosenCardType)
  | .protection (.color .chosenOnSource) =>
    match src.status.chosenColor with
    | some c => acc.push (.protection (.color (.literal c)))
    | none => if dropUnchosen then acc else acc.push (.protection (.color .chosenOnSource))
  | .protection (.subtype .chosenOnSource) =>
    match src.status.chosenCreatureType with
    | some ty => acc.push (.protection (.subtype (.literal ty)))
    | none => if dropUnchosen then acc else acc.push (.protection (.subtype .chosenOnSource))
  | .protection .notInCommanderIdentity =>
    match cmdId? with
    | some cmdCI =>
      Color.all.foldl (fun a c =>
        if cmdCI.contains c then a else a.push (.protection (.color (.literal c)))) acc
    | none => if dropUnchosen then acc else acc.push (.protection .notInCommanderIdentity)
  | .hexproof (some (.color .chosenOnSource)) =>
    match src.status.chosenColor with
    | some c => acc.push (.hexproof (some (.color (.literal c))))
    | none => if dropUnchosen then acc else acc.push (.hexproof (some (.color .chosenOnSource)))
  | .hexproof (some (.subtype .chosenOnSource)) =>
    match src.status.chosenCreatureType with
    | some ty => acc.push (.hexproof (some (.subtype (.literal ty))))
    | none => if dropUnchosen then acc else acc.push (.hexproof (some (.subtype .chosenOnSource)))
  | other => acc.push other

private theorem hasShadow_push (a : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.hasShadow (a.push k) =
      (KeywordAbility.hasShadow a || (k == KeywordAbility.simple .shadow)) := by
  rw [hasShadow_eq_any_list, hasShadow_eq_any_list, Array.toList_push, List.any_append,
    List.any_cons, List.any_nil, Bool.or_false]

private theorem resolveProtStep_hasShadow (src : GameObject) (cmdId? : Option ColorSet)
    (dropUnchosen : Bool) (acc : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.hasShadow (resolveProtStep src cmdId? dropUnchosen acc k) =
      (KeywordAbility.hasShadow acc || (k == KeywordAbility.simple .shadow)) := by
  have hcmdFold : ∀ (cols : List Color) (cmdCI : ColorSet) (a : Array KeywordAbility),
      KeywordAbility.hasShadow
        (cols.foldl (fun a c =>
          if cmdCI.contains c then a else a.push (.protection (.color (.literal c)))) a) =
        KeywordAbility.hasShadow a := by
    intro cols cmdCI
    induction cols with
    | nil => intro a; rfl
    | cons c rest ihc =>
      intro a
      simp only [List.foldl_cons]
      split
      · exact ihc a
      · rw [ihc, hasShadow_push]
        change (KeywordAbility.hasShadow a || false) = KeywordAbility.hasShadow a
        exact Bool.or_false _
  unfold resolveProtStep
  cases k with
  | protection q =>
    have hne : (KeywordAbility.protection q == KeywordAbility.simple .shadow) = false := rfl
    rw [hne, Bool.or_false]
    cases q with
    | chosenCardType =>
      cases src.status.chosenCardType with
      | some _ => dsimp only; rw [hasShadow_push]; exact Bool.or_false _
      | none =>
        dsimp only
        split
        · rfl
        · rw [hasShadow_push]; exact Bool.or_false _
    | color cr =>
      cases cr with
      | chosenOnSource =>
        cases src.status.chosenColor with
        | some _ => dsimp only; rw [hasShadow_push]; exact Bool.or_false _
        | none =>
          dsimp only
          split
          · rfl
          · rw [hasShadow_push]; exact Bool.or_false _
      | _ => dsimp only; rw [hasShadow_push]; exact Bool.or_false _
    | subtype sr =>
      cases sr with
      | chosenOnSource =>
        cases src.status.chosenCreatureType with
        | some _ => dsimp only; rw [hasShadow_push]; exact Bool.or_false _
        | none =>
          dsimp only
          split
          · rfl
          · rw [hasShadow_push]; exact Bool.or_false _
      | _ => dsimp only; rw [hasShadow_push]; exact Bool.or_false _
    | notInCommanderIdentity =>
      cases cmdId? with
      | some cmdCI => exact hcmdFold Color.all cmdCI acc
      | none =>
        dsimp only
        split
        · rfl
        · rw [hasShadow_push]; exact Bool.or_false _
    | _ => dsimp only; rw [hasShadow_push]; exact Bool.or_false _
  | hexproof q? =>
    have hne : (KeywordAbility.hexproof q? == KeywordAbility.simple .shadow) = false := rfl
    rw [hne, Bool.or_false]
    cases q? with
    | some q =>
      cases q with
      | color cr =>
        cases cr with
        | chosenOnSource =>
          cases src.status.chosenColor with
          | some _ => dsimp only; rw [hasShadow_push]; exact Bool.or_false _
          | none =>
            dsimp only
            split
            · rfl
            · rw [hasShadow_push]; exact Bool.or_false _
        | _ => dsimp only; rw [hasShadow_push]; exact Bool.or_false _
      | subtype sr =>
        cases sr with
        | chosenOnSource =>
          cases src.status.chosenCreatureType with
          | some _ => dsimp only; rw [hasShadow_push]; exact Bool.or_false _
          | none =>
            dsimp only
            split
            · rfl
            · rw [hasShadow_push]; exact Bool.or_false _
        | _ => dsimp only; rw [hasShadow_push]; exact Bool.or_false _
      | _ => dsimp only; rw [hasShadow_push]; exact Bool.or_false _
    | none => dsimp only; rw [hasShadow_push]; exact Bool.or_false _
  | _ => exact hasShadow_push acc _

private theorem resolveProtectionKeywords_foldl_hasShadow (src : GameObject)
    (cmdId? : Option ColorSet) (dropUnchosen : Bool)
    (ks : List KeywordAbility) (acc : Array KeywordAbility) :
    KeywordAbility.hasShadow (ks.foldl (resolveProtStep src cmdId? dropUnchosen) acc) =
      (KeywordAbility.hasShadow acc || ks.any (· == KeywordAbility.simple .shadow)) := by
  induction ks generalizing acc with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons, List.any_cons]
    rw [ih, resolveProtStep_hasShadow, Bool.or_assoc]

/-- Resolving source-bound protection/hexproof keywords never adds or removes `Keyword.shadow`. -/
theorem resolveProtectionKeywords_hasShadow (src : GameObject) (ks : Array KeywordAbility)
    (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.hasShadow (resolveProtectionKeywords src ks dropUnchosen cmdId?) =
      KeywordAbility.hasShadow ks := by
  have hdef : resolveProtectionKeywords src ks dropUnchosen cmdId? =
      ks.toList.foldl (resolveProtStep src cmdId? dropUnchosen) #[] := by
    unfold resolveProtectionKeywords
    rw [← Array.foldl_toList]
    rfl
  rw [hdef, resolveProtectionKeywords_foldl_hasShadow, hasShadow_eq_any_list ks]
  have hempty : KeywordAbility.hasShadow #[] = false := by
    simp [KeywordAbility.hasShadow, KeywordAbility.hasSimple]
  rw [hempty]
  exact Bool.false_or _

private theorem resolveProtStep_countSimple_shadow (src : GameObject) (cmdId? : Option ColorSet)
    (dropUnchosen : Bool) (acc : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.countSimple (resolveProtStep src cmdId? dropUnchosen acc k) .shadow =
      KeywordAbility.countSimple acc .shadow +
        if (k == KeywordAbility.simple .shadow) then 1 else 0 := by
  have hcmdFold : ∀ (cols : List Color) (cmdCI : ColorSet) (a : Array KeywordAbility),
      KeywordAbility.countSimple
        (cols.foldl (fun a c =>
          if cmdCI.contains c then a else a.push (.protection (.color (.literal c)))) a) .shadow =
        KeywordAbility.countSimple a .shadow := by
    intro cols cmdCI
    induction cols with
    | nil => intro a; rfl
    | cons c rest ihc =>
      intro a
      simp only [List.foldl_cons]
      split
      · exact ihc a
      · rw [ihc, countSimple_shadow_push]
        change KeywordAbility.countSimple a .shadow + (if false = true then 1 else 0) = _
        simp
  unfold resolveProtStep
  cases k with
  | protection q =>
    have hne : (KeywordAbility.protection q == KeywordAbility.simple .shadow) = false := rfl
    simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    cases q with
    | chosenCardType =>
      cases src.status.chosenCardType with
      | some _ => dsimp only; rw [countSimple_shadow_push]; exact Nat.add_zero _
      | none =>
        dsimp only
        split
        · rfl
        · rw [countSimple_shadow_push]; exact Nat.add_zero _
    | color cr =>
      cases cr with
      | chosenOnSource =>
        cases src.status.chosenColor with
        | some _ => dsimp only; rw [countSimple_shadow_push]; exact Nat.add_zero _
        | none =>
          dsimp only
          split
          · rfl
          · rw [countSimple_shadow_push]; exact Nat.add_zero _
      | _ => dsimp only; rw [countSimple_shadow_push]; exact Nat.add_zero _
    | subtype sr =>
      cases sr with
      | chosenOnSource =>
        cases src.status.chosenCreatureType with
        | some _ => dsimp only; rw [countSimple_shadow_push]; exact Nat.add_zero _
        | none =>
          dsimp only
          split
          · rfl
          · rw [countSimple_shadow_push]; exact Nat.add_zero _
      | _ => dsimp only; rw [countSimple_shadow_push]; exact Nat.add_zero _
    | notInCommanderIdentity =>
      cases cmdId? with
      | some cmdCI => exact hcmdFold Color.all cmdCI acc
      | none =>
        dsimp only
        split
        · rfl
        · rw [countSimple_shadow_push]; exact Nat.add_zero _
    | _ => dsimp only; rw [countSimple_shadow_push]; exact Nat.add_zero _
  | hexproof q? =>
    have hne : (KeywordAbility.hexproof q? == KeywordAbility.simple .shadow) = false := rfl
    simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    cases q? with
    | some q =>
      cases q with
      | color cr =>
        cases cr with
        | chosenOnSource =>
          cases src.status.chosenColor with
          | some _ => dsimp only; rw [countSimple_shadow_push]; exact Nat.add_zero _
          | none =>
            dsimp only
            split
            · rfl
            · rw [countSimple_shadow_push]; exact Nat.add_zero _
        | _ => dsimp only; rw [countSimple_shadow_push]; exact Nat.add_zero _
      | subtype sr =>
        cases sr with
        | chosenOnSource =>
          cases src.status.chosenCreatureType with
          | some _ => dsimp only; rw [countSimple_shadow_push]; exact Nat.add_zero _
          | none =>
            dsimp only
            split
            · rfl
            · rw [countSimple_shadow_push]; exact Nat.add_zero _
        | _ => dsimp only; rw [countSimple_shadow_push]; exact Nat.add_zero _
      | _ => dsimp only; rw [countSimple_shadow_push]; exact Nat.add_zero _
    | none => dsimp only; rw [countSimple_shadow_push]; exact Nat.add_zero _
  | _ => exact countSimple_shadow_push acc _

private theorem resolveProtectionKeywords_foldl_countSimple_shadow (src : GameObject)
    (cmdId? : Option ColorSet) (dropUnchosen : Bool)
    (ks : List KeywordAbility) (acc : Array KeywordAbility) :
    KeywordAbility.countSimple (ks.foldl (resolveProtStep src cmdId? dropUnchosen) acc) .shadow =
      KeywordAbility.countSimple acc .shadow +
        ks.foldl (fun n k => if k == KeywordAbility.simple .shadow then n + 1 else n) 0 := by
  induction ks generalizing acc with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons]
    rw [ih, resolveProtStep_countSimple_shadow]
    by_cases hk : (k == KeywordAbility.simple .shadow) = true
    · simp only [hk, ↓reduceIte]
      rw [list_countShadow_foldl rest 1]
      omega
    · simp only [hk, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]

/-- Resolving source-bound protection/hexproof keywords preserves the exact count of
`Keyword.shadow`. -/
theorem resolveProtectionKeywords_countSimple_shadow (src : GameObject) (ks : Array KeywordAbility)
    (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.countSimple (resolveProtectionKeywords src ks dropUnchosen cmdId?) .shadow =
      KeywordAbility.countSimple ks .shadow := by
  have hdef : resolveProtectionKeywords src ks dropUnchosen cmdId? =
      ks.toList.foldl (resolveProtStep src cmdId? dropUnchosen) #[] := by
    unfold resolveProtectionKeywords
    rw [← Array.foldl_toList]
    rfl
  rw [hdef, resolveProtectionKeywords_foldl_countSimple_shadow]
  unfold KeywordAbility.countSimple
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  exact Nat.zero_add _

/-- CR 113.7a / 702.28a: On an LKI snapshot, `baseKeywordsWithCounters` preserves the
snapshot's recorded shadow status. -/
theorem baseKeywordsWithCounters_lki_hasShadow (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    KeywordAbility.hasShadow (g.baseKeywordsWithCounters o) =
      KeywordAbility.hasShadow o.printed.keywords := by
  unfold baseKeywordsWithCounters
  simp only [hlki, ↓reduceIte]
  exact resolveProtectionKeywords_hasShadow o o.printed.keywords false

/-- CR 708.2a / 122.1b / 702.28a: A face-down masked non-LKI object has no printed shadow in
`baseKeywordsWithCounters`; it has shadow there iff it has a shadow counter. -/
theorem baseKeywordsWithCounters_faceDown_hasShadow_iff (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = true) :
    KeywordAbility.hasShadow (g.baseKeywordsWithCounters o) = true ↔
      0 < o.status.counterCount .shadow := by
  unfold baseKeywordsWithCounters
  simp only [hlki, Bool.false_eq_true, ↓reduceIte, hfd]
  exact keywordCounterAbilities_hasShadow_iff o

/-- CR 613.1a / 613.1c / 122.1b / 702.28a: A face-up non-LKI object has shadow in
`baseKeywordsWithCounters` iff its Layer-1 copy-evaluated base card has shadow or it has a
shadow counter (regardless of Layer-3 text changes). -/
theorem baseKeywordsWithCounters_faceUp_hasShadow_iff (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = false) :
    KeywordAbility.hasShadow (g.baseKeywordsWithCounters o) = true ↔
      KeywordAbility.hasShadow (g.baseCard o).keywords = true ∨
        0 < o.status.counterCount .shadow := by
  unfold baseKeywordsWithCounters
  simp only [hlki, hfd, Bool.false_eq_true, ↓reduceIte]
  rw [KeywordAbility.merge_hasShadow_iff, resolveProtectionKeywords_hasShadow,
    keywordCounterAbilities_hasShadow_iff]
  by_cases hemp : (g.evalLayer3 o).isEmpty = true
  · simp [hemp]
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte, KeywordAbility.hasShadow_applyTextChanges]

/-- CR 113.7a / 702.28a: On an LKI snapshot, `Game.hasShadow` evaluates directly to
`KeywordAbility.hasShadow o.printed.keywords`. -/
theorem hasShadow_lkiSnapshot (g : Game) (o : GameObject) (hlki : o.isLkiSnapshot = true) :
    g.hasShadow o = KeywordAbility.hasShadow o.printed.keywords := by
  unfold hasShadow hasSimpleKeyword currentKeywords evalLayer6Aux evalLayer6Step evalLayer6LkiSnapshot
  simp only [hlki, ↓reduceIte, reduceCtorEq]
  exact resolveProtectionKeywords_hasShadow o o.printed.keywords false

/-- CR 613.1f / 702.28a: `"loses all abilities"` (`AbilityRemoval.all`) removes shadow. -/
theorem applyLayer6Removal_all_hasShadow (trackKw isOnBf : Bool) (st : Layer6State) :
    KeywordAbility.hasShadow (applyLayer6Removal trackKw isOnBf .all st).kw = false := by
  simp [applyLayer6Removal, KeywordAbility.hasShadow, KeywordAbility.hasSimple]

/-- CR 613.1f / 702.28a: `"loses indestructible"` leaves shadow untouched. -/
theorem applyLayer6Removal_loseIndestructible_hasShadow (trackKw isOnBf : Bool) (st : Layer6State) :
    KeywordAbility.hasShadow (applyLayer6Removal trackKw isOnBf .loseIndestructible st).kw =
      KeywordAbility.hasShadow st.kw := by
  dsimp only [applyLayer6Removal]
  split
  · apply Bool.eq_iff_iff.mpr
    rw [KeywordAbility.hasShadow_iff_mem, KeywordAbility.hasShadow_iff_mem, Array.mem_filter]
    exact ⟨fun h => h.1, fun h => ⟨h, rfl⟩⟩
  · rfl

/-- CR 613.1f / 702.28a: `"loses [keywords]"` removes shadow when `Keyword.shadow ∈ ks`. -/
theorem applyLayer6Removal_loseShadow_hasShadow (isOnBf : Bool) (ks : Array KeywordAbility)
    (st : Layer6State) (hmem : Keyword.shadow ∈ ks) :
    KeywordAbility.hasShadow (applyLayer6Removal true isOnBf (.loseKeywords ks) st).kw = false := by
  dsimp only [applyLayer6Removal]
  simp only [↓reduceIte]
  apply Bool.eq_false_iff.mpr
  intro hsh
  rw [KeywordAbility.hasShadow_iff_mem, Array.mem_filter] at hsh
  rcases hsh with ⟨_, hkeep⟩
  simp only [Bool.not_eq_true', ← Array.any_toList, List.any_eq_false] at hkeep
  have hbad := hkeep Keyword.shadow (Array.mem_toList_iff.mpr hmem)
  exact hbad rfl

/-- CR 613.1f / 702.28a: `"loses [keywords]"` leaves shadow untouched when `Keyword.shadow ∉ ks`. -/
theorem applyLayer6Removal_loseKeywords_preserves_shadow (trackKw isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State) (hnot : Keyword.shadow ∉ ks) :
    KeywordAbility.hasShadow (applyLayer6Removal trackKw isOnBf (.loseKeywords ks) st).kw =
      KeywordAbility.hasShadow st.kw := by
  dsimp only [applyLayer6Removal]
  split
  · apply Bool.eq_iff_iff.mpr
    rw [KeywordAbility.hasShadow_iff_mem, KeywordAbility.hasShadow_iff_mem, Array.mem_filter]
    constructor
    · exact fun h => h.1
    · intro hmem
      refine ⟨hmem, ?_⟩
      simp only [Bool.not_eq_true', ← Array.any_toList, List.any_eq_false]
      intro r hr hmatch
      have hr' : r ∈ ks := Array.mem_toList_iff.mp hr
      cases r with
      | simple sk =>
        have hsk : sk = .shadow := (simpleKeyword_beq_shadow_iff sk).mp hmatch
        subst hsk
        exact hnot hr'
      | hexproof q? =>
        cases q? <;> exact Bool.noConfusion hmatch
      | ward _ => exact Bool.noConfusion hmatch
      | _ => exact Bool.noConfusion hmatch
  · rfl

/-- CR 613.1f / 702.28c: Layer-6 ability removals never increase the count of shadow instances. -/
theorem applyLayer6Removal_countSimple_shadow_le (trackKw isOnBf : Bool)
    (rem : AbilityRemoval) (st : Layer6State) :
    KeywordAbility.countSimple (applyLayer6Removal trackKw isOnBf rem st).kw .shadow ≤
      KeywordAbility.countSimple st.kw .shadow := by
  cases rem with
  | none => exact Nat.le_refl _
  | loseIndestructible =>
    dsimp only [applyLayer6Removal]
    split
    · exact array_filter_countSimple_shadow_le st.kw _
    · exact Nat.le_refl _
  | loseKeywords ks =>
    dsimp only [applyLayer6Removal]
    split
    · exact array_filter_countSimple_shadow_le st.kw _
    · exact Nat.le_refl _
  | all =>
    change KeywordAbility.countSimple #[] .shadow ≤ _
    exact Nat.zero_le _

/-- CR 613.1f / 702.28a: Any Layer-6 entry whose `addKw` contains shadow grants shadow to the
resulting `Layer6State` (across `.keywords`, `.statics`, and `.full` modes with `trackKw = true`). -/
theorem applyLayer6Entry_hasShadow_of_addShadow (mode : Layer6Mode) (isOnBf : Bool)
    (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State) (e : Layer6UnifiedEntry)
    (hadd : KeywordAbility.hasShadow e.addKw = true) :
    KeywordAbility.hasShadow (applyLayer6Entry mode true isOnBf tsOf cur e).kw = true := by
  unfold applyLayer6Entry
  cases mode with
  | keywords =>
    simp only [↓reduceIte]
    exact (KeywordAbility.merge_hasShadow_iff _ _).mpr (Or.inr hadd)
  | statics =>
    simp only [↓reduceIte]
    exact (KeywordAbility.merge_hasShadow_iff _ _).mpr (Or.inr hadd)
  | full =>
    simp only [↓reduceIte]
    exact (KeywordAbility.merge_hasShadow_iff _ _).mpr (Or.inr hadd)

/-- CR 613.1f / 702.28c: Applying any Layer-6 entry preserves the single-instance shadow
bound `countSimple ... .shadow ≤ 1`. -/
theorem applyLayer6Entry_countSimple_shadow_le_one (mode : Layer6Mode) (trackKw isOnBf : Bool)
    (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State) (e : Layer6UnifiedEntry)
    (hle : KeywordAbility.countSimple cur.kw .shadow ≤ 1) :
    KeywordAbility.countSimple (applyLayer6Entry mode trackKw isOnBf tsOf cur e).kw .shadow ≤ 1 := by
  have hbase : KeywordAbility.countSimple (applyLayer6Removal trackKw isOnBf e.rem cur).kw .shadow ≤ 1 :=
    Nat.le_trans (applyLayer6Removal_countSimple_shadow_le trackKw isOnBf e.rem cur) hle
  unfold applyLayer6Entry
  cases mode with
  | keywords =>
    exact KeywordAbility.countSimple_merge_shadow_le_one _ _ hbase
  | statics =>
    cases trackKw with
    | true =>
      exact KeywordAbility.countSimple_merge_shadow_le_one _ _ hbase
    | false =>
      exact hbase
  | full =>
    exact KeywordAbility.countSimple_merge_shadow_le_one _ _ hbase

/-- CR 613.1f / 702.28a: `evalLayer6Fast` and `evalLayer6` agree on `KeywordAbility.hasShadow`. -/
theorem evalLayer6Fast_hasShadow_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.hasShadow (g.evalLayer6Fast o).kw =
      KeywordAbility.hasShadow (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.hasShadow (g.evalLayer6Fast_kw o)

/-- CR 708.2a / 305.7 / 613.1f: When an object is face-down masked or stripped by a Layer-4
basic-land-type change, `mkLayer6InitState` starts with no printed shadow. -/
theorem mkLayer6InitState_masked_hasShadow (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (initBaseTs : Nat × Nat) :
    KeywordAbility.hasShadow
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = false := by
  simp [mkLayer6InitState, KeywordAbility.hasShadow, KeywordAbility.hasSimple]

/-- CR 613.1f / 702.28c: `mkLayer6InitState` produces at most as many shadow instances as the
evaluated base card's printed `keywords`. -/
theorem mkLayer6InitState_countSimple_shadow_le (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (isMaskedOrStripped : Bool) (initBaseTs : Nat × Nat) :
    KeywordAbility.countSimple
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        isMaskedOrStripped initBaseTs).kw .shadow ≤
      KeywordAbility.countSimple bc.keywords .shadow := by
  unfold mkLayer6InitState
  dsimp only
  split
  · exact Nat.zero_le _
  · split
    · exact Nat.zero_le _
    · dsimp only
      rw [resolveProtectionKeywords_countSimple_shadow]
      split
      · exact Nat.le_refl _
      · rw [KeywordAbility.countSimple_applyTextChanges_shadow]
        exact Nat.le_refl _

/-- CR 613.1f / 702.28c: `finalizeLayer6State` (including CR 101.2 `cantHaveKeywords`
filtering) never increases the count of shadow instances. -/
theorem finalizeLayer6State_countSimple_shadow_le (g : Game) (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility))
    (st : Layer6State) :
    KeywordAbility.countSimple
      (finalizeLayer6State g mode trackKw o bc oTcs intrinsicLandMana peerStaticsOf? st).kw .shadow ≤
      KeywordAbility.countSimple st.kw .shadow := by
  unfold finalizeLayer6State
  dsimp only
  split
  · split
    · split
      · exact Nat.le_refl _
      · exact applyLayer6Removal_countSimple_shadow_le true true _ st
    · exact Nat.le_refl _
  · split
    · dsimp only
      split
      · split
        · exact Nat.le_refl _
        · exact applyLayer6Removal_countSimple_shadow_le true true _ st
      · exact Nat.le_refl _
    · dsimp only
      split
      · split
        · exact Nat.le_refl _
        · exact applyLayer6Removal_countSimple_shadow_le true true _ st
      · exact Nat.le_refl _

/-- CR 613.1f / 702.28c: The Layer-6 dependency/timestamp fixpoint loop `evalLayer6Loop`
preserves `countSimple ... .shadow ≤ 1` across arbitrary numbers of grants, counters, and
removals. -/
theorem evalLayer6Loop_countSimple_shadow_le_one (mode : Layer6Mode) (trackKw isOnBf : Bool)
    (tsOf : Layer6UnifiedEntry → Nat × Nat)
    (entryApplies : Layer6State → Layer6UnifiedEntry → Bool)
    (fuel : Nat) (rem : Array Layer6UnifiedEntry) (cur : Layer6State)
    (hle : KeywordAbility.countSimple cur.kw .shadow ≤ 1) :
    KeywordAbility.countSimple
      (evalLayer6Loop entryApplies (applyLayer6Entry mode trackKw isOnBf tsOf) fuel rem cur).kw
      .shadow ≤ 1 := by
  induction fuel generalizing rem cur with
  | zero => exact hle
  | succ f ih =>
    unfold evalLayer6Loop
    dsimp only
    split
    · exact ih _ _ (applyLayer6Entry_countSimple_shadow_le_one mode trackKw isOnBf tsOf cur _ hle)
    · exact hle

/-- CR 613.1f / 702.28c: `runLayer6Entries` preserves `countSimple ... .shadow ≤ 1` whenever
`initState` has at most one shadow instance and `finalize` does not increase shadow count. -/
theorem runLayer6Entries_countSimple_shadow_le_one (needStaticsTs : Bool) (mode : Layer6Mode)
    (trackKw isOnBf : Bool) (oObjTs : Unit → Nat × Nat)
    (mkResolveTs : (Nat × Nat) → L6TsSource → Nat × Nat)
    (entryApplies : Layer6State → Layer6UnifiedEntry → Bool)
    (finalize : Layer6State → Layer6State)
    (hfin : ∀ s, KeywordAbility.countSimple (finalize s).kw .shadow ≤
      KeywordAbility.countSimple s.kw .shadow)
    (pending : Array (L6TsSource × Layer6UnifiedEntry)) (initState : Layer6State)
    (hle : KeywordAbility.countSimple initState.kw .shadow ≤ 1) :
    KeywordAbility.countSimple
      (runLayer6Entries needStaticsTs mode trackKw isOnBf oObjTs mkResolveTs entryApplies
        finalize pending initState).kw .shadow ≤ 1 := by
  unfold runLayer6Entries
  dsimp only
  split
  · exact Nat.le_trans (hfin initState) hle
  · split
    · split
      · exact Nat.le_trans (hfin _)
          (applyLayer6Entry_countSimple_shadow_le_one mode trackKw isOnBf _ initState _ hle)
      · exact Nat.le_trans (hfin initState) hle
    · exact Nat.le_trans (hfin _)
        (evalLayer6Loop_countSimple_shadow_le_one mode trackKw isOnBf _ entryApplies _ _ initState hle)

/-- CR 613.1f / 702.28c: Full Layer-6 evaluation (`evalLayer6Aux`) produces at most one
shadow instance on any object whose base card (or LKI snapshot) has at most one printed shadow
instance, regardless of shadow counters, Auras, Equipment, static abilities, or continuous
effects in `g`. -/
theorem evalLayer6Aux_countSimple_shadow_le_one (g : Game) (needStaticsTs : Bool)
    (mode : Layer6Mode) (fuel : Nat) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords) .shadow ≤ 1) :
    KeywordAbility.countSimple (evalLayer6Aux g needStaticsTs mode fuel o).kw .shadow ≤ 1 := by
  have hstep : ∀ evalPeer?,
      KeywordAbility.countSimple (evalLayer6Step g needStaticsTs mode evalPeer? o).kw .shadow ≤ 1 := by
    intro evalPeer?
    unfold evalLayer6Step
    by_cases hlki : o.isLkiSnapshot = true
    · simp only [hlki, ↓reduceIte] at hle ⊢
      unfold evalLayer6LkiSnapshot
      dsimp only
      split
      · exact Nat.zero_le _
      · rw [resolveProtectionKeywords_countSimple_shadow]
        exact hle
    · simp only [hlki, Bool.false_eq_true, ↓reduceIte] at hle ⊢
      unfold evalLayer6FromPrepared
      dsimp only
      have hbc : (if needStaticsTs = true then g.baseCardWithTs o else (g.baseCard o, (0, 0))).1 =
          g.baseCard o := by
        cases needStaticsTs with
        | false => rfl
        | true => exact g.baseCardWithTs_fst o
      apply runLayer6Entries_countSimple_shadow_le_one
      · intro s
        exact finalizeLayer6State_countSimple_shadow_le g mode _ o _ _ _ _ s
      · exact Nat.le_trans
          (mkLayer6InitState_countSimple_shadow_le mode _ o _ _ _ _ _ _)
          (by rw [hbc]; exact hle)
  cases fuel with
  | zero => exact hstep none
  | succ f => exact hstep (some (fun need m x => evalLayer6Aux g need m f x))

/-- CR 702.28c / 613.1f: `Game.evalLayer6Fast g o` contains at most one `Keyword.shadow`
instance whenever `o`'s base card (or LKI snapshot) has at most one printed shadow instance. -/
theorem evalLayer6Fast_shadow_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords) .shadow ≤ 1) :
    KeywordAbility.countSimple (g.evalLayer6Fast o).kw .shadow ≤ 1 :=
  evalLayer6Aux_countSimple_shadow_le_one g false .full 2 o hle

/-- CR 702.28c / 613.1f: `Game.evalLayer6 g o` contains at most one `Keyword.shadow`
instance whenever `o`'s base card (or LKI snapshot) has at most one printed shadow instance. -/
theorem evalLayer6_shadow_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords) .shadow ≤ 1) :
    KeywordAbility.countSimple (g.evalLayer6 o).kw .shadow ≤ 1 :=
  evalLayer6Aux_countSimple_shadow_le_one g true .full 2 o hle

/-- CR 702.28c / 613.1f: `Game.currentKeywords g o` contains at most one `Keyword.shadow`
instance whenever `o`'s base card (or LKI snapshot) has at most one printed shadow instance. -/
theorem currentKeywords_shadow_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords) .shadow ≤ 1) :
    KeywordAbility.countSimple (g.currentKeywords o) .shadow ≤ 1 :=
  evalLayer6Aux_countSimple_shadow_le_one g false .keywords 2 o hle

/-- CR 702.28c / 613.1f: Exact shadow-instance count in `Game.currentKeywords g o` (`1` if
`g.hasShadow o = true` and `0` if `g.hasShadow o = false`) whenever `o`'s base card (or LKI
snapshot) has at most one printed shadow instance (`hle`). -/
theorem currentKeywords_shadow_count (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords) .shadow ≤ 1) :
    KeywordAbility.countSimple (g.currentKeywords o) .shadow =
      if g.hasShadow o then 1 else 0 := by
  have hbound := currentKeywords_shadow_count_le_one g o hle
  cases hsh : g.hasShadow o with
  | true =>
    simp only [↓reduceIte]
    have hpos : 0 < KeywordAbility.countSimple (g.currentKeywords o) .shadow :=
      (KeywordAbility.countSimple_shadow_pos_iff _).mpr hsh
    omega
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact countSimple_shadow_eq_zero_of_not_hasShadow hsh

/-! ### 5. CR 702.28b — Symmetric Combat Blocking Evasion & Restriction (`Game.canBlock`) -/

/-- CR 702.28b (part 1): A creature with shadow can't be blocked by creatures without shadow. -/
theorem canBlock_false_of_shadow_attacker_without (g : Game) (blocker attacker : GameObject)
    (hatk : g.hasShadow attacker = true)
    (hblk : g.hasShadow blocker = false) :
    g.canBlock blocker attacker = false := by
  unfold canBlock
  simp [hatk, hblk]

/-- CR 702.28b (part 2): A creature with shadow can't block creatures without shadow. -/
theorem canBlock_false_of_shadow_blocker_without (g : Game) (blocker attacker : GameObject)
    (hblk : g.hasShadow blocker = true)
    (hatk : g.hasShadow attacker = false) :
    g.canBlock blocker attacker = false := by
  unfold canBlock
  simp [hatk, hblk]

/-- CR 702.28b (necessity): Every legal `(blocker, attacker)` pair under `Game.canBlock`
must agree on `hasShadow` (either both have shadow or neither has shadow). -/
theorem canBlock_shadow_eq (g : Game) (blocker attacker : GameObject)
    (h : g.canBlock blocker attacker = true) :
    g.hasShadow blocker = g.hasShadow attacker := by
  cases hblk : g.hasShadow blocker <;> cases hatk : g.hasShadow attacker
  · rfl
  · exact absurd (canBlock_false_of_shadow_attacker_without g blocker attacker hatk hblk ▸ h)
      Bool.noConfusion
  · exact absurd (canBlock_false_of_shadow_blocker_without g blocker attacker hblk hatk ▸ h)
      Bool.noConfusion
  · rfl

/-- CR 702.28b (contrapositive): Any mismatch in shadow status prevents blocking. -/
theorem canBlock_false_of_shadow_ne (g : Game) (blocker attacker : GameObject)
    (hne : g.hasShadow blocker ≠ g.hasShadow attacker) :
    g.canBlock blocker attacker = false := by
  cases h : g.canBlock blocker attacker with
  | false => rfl
  | true => exact absurd (canBlock_shadow_eq g blocker attacker h) hne

/-- CR 702.28b (exact clause characterization): The symmetric shadow evasion/restriction
clause in `Game.canBlock` holds if and only if `blocker` and `attacker` have the same shadow
status — permitting shadow-blocks-shadow and non-shadow-blocks-non-shadow while forbidding
both mixed cases. -/
theorem canBlock_shadow_clause_iff (g : Game) (blocker attacker : GameObject) :
    ((!(g.hasShadow attacker) || g.hasShadow blocker) &&
      (!(g.hasShadow blocker) || g.hasShadow attacker)) = true ↔
      g.hasShadow blocker = g.hasShadow attacker := by
  cases g.hasShadow blocker <;> cases g.hasShadow attacker <;> decide

end Game
end Mtg.Engine
