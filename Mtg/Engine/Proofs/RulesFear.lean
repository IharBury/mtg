import Mtg.Engine.Game.Layers.CombatQueries
import Mtg.Engine.Proofs.LayersLayer6Agreement

/-!
# CR 702.36 Fear Rule Proofs (`Mtg.Engine.Proofs.RulesFear`)

Non-precompiled Tier-B kernel-checked formal proof suite covering every subrule
of **CR 702.36 (Fear)** and its interactions with CR 105.2c, CR 113.6,
CR 113.7a, CR 122.1b, CR 305.7, CR 612.2 / 613.1c, CR 613.1f, and CR 708.2a:

- **CR 702.36a** (evasion ability, AST / canonical name / `ofName?` / tag
  matching / direct empty `KeywordAbility.expand` / zero expanded triggers /
  Layer-3 text-change invariance, including immunity to color-word text changes)
- **CR 702.36c** (redundancy of multiple instances: `isCumulative = false`,
  `KeywordAbility.add`/`merge`/`mergeAll` deduplication,
  `countSimple ... .fear ≤ 1` preservation, and end-to-end Layer-6
  `currentKeywords_fear_count_le_one` / `currentKeywords_fear_count` whenever
  the base card or LKI snapshot has at most one printed fear instance)
- **CR 122.1b** (no keyword counter grants fear:
  `CounterKind.grantedKeyword?_ne_fear`,
  `keywordCounterAbilities_hasFear_false`, and
  `keywordCounterAbilities_fear_count_zero`)
- **CR 113.6 / 113.7a / 305.7 / 613.1f / 708.2a** (battlefield-only zone scope,
  `resolveProtectionKeywords` and `baseKeywordsWithCounters` characterizations
  for LKI snapshots, face-down permanents, and face-up permanents,
  `hasFear_lkiSnapshot`, `mkLayer6InitState` masked/count bounds,
  `applyLayer6Removal` / `applyLayer6Entry` / `finalizeLayer6State` /
  `evalLayer6Loop` / `runLayer6Entries` / `evalLayer6Aux` fear semantics and
  `countSimple ≤ 1` preservation, and `evalLayer6Fast` vs. `evalLayer6`
  agreement)
- **CR 702.36b & CR 105.2c** (combat blocking evasion in `Game.canBlock`: a
  creature with fear can't be blocked except by artifact creatures and/or black
  creatures, colorless exclusion for colorless non-artifact blockers, necessity
  `canBlock_fear_requires_artifact_or_black_creature`, exact conjunct
  characterization `canBlock_fear_clause_iff`, asymmetry showing a blocker's own
  fear imposes no restriction when the attacker lacks fear, and sufficiency of
  artifact or black blockers for the fear conjunct regardless of the attacker's
  colors).
-/

namespace Mtg.Engine

/-! ### Private `BEq`, `ColorSet` & Array Helpers for `Keyword.fear` -/

private theorem simpleKeyword_beq_fear_iff (sk : SimpleKeyword) :
    (sk == SimpleKeyword.fear) = true ↔ sk = .fear := by
  cases sk <;>
    first
    | exact ⟨fun _ => rfl, fun _ => rfl⟩
    | exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem fear_beq_simpleKeyword_iff (sk : SimpleKeyword) :
    (SimpleKeyword.fear == sk) = true ↔ sk = .fear := by
  cases sk <;>
    first
    | exact ⟨fun _ => rfl, fun _ => rfl⟩
    | exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem keyword_beq_fear_iff (k : KeywordAbility) :
    (k == Keyword.fear) = true ↔ k = Keyword.fear := by
  cases k with
  | simple sk =>
    change (sk == SimpleKeyword.fear) = true ↔
      KeywordAbility.simple sk = .simple .fear
    rw [simpleKeyword_beq_fear_iff]
    exact ⟨fun h => congrArg KeywordAbility.simple h, fun h => KeywordAbility.simple.inj h⟩
  | _ =>
    exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem fear_beq_keyword_iff (k : KeywordAbility) :
    (Keyword.fear == k) = true ↔ k = Keyword.fear := by
  cases k with
  | simple sk =>
    change (SimpleKeyword.fear == sk) = true ↔
      KeywordAbility.simple sk = .simple .fear
    rw [fear_beq_simpleKeyword_iff]
    exact ⟨fun h => congrArg KeywordAbility.simple h, fun h => KeywordAbility.simple.inj h⟩
  | _ =>
    exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem keyword_beq_fear_symm (k : KeywordAbility) :
    (Keyword.fear == k) = (k == Keyword.fear) :=
  Bool.eq_iff_iff.mpr ((fear_beq_keyword_iff k).trans (keyword_beq_fear_iff k).symm)

private theorem list_countFear_foldl (xs : List KeywordAbility) (init : Nat) :
    xs.foldl (fun n k => if k == Keyword.fear then n + 1 else n) init =
      init + xs.foldl (fun n k => if k == Keyword.fear then n + 1 else n) 0 := by
  induction xs generalizing init with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons]
    by_cases hk : (k == Keyword.fear) = true
    · simp only [hk, ↓reduceIte]
      rw [ih (init + 1), ih 1]
      omega
    · simp only [hk]
      exact ih init

private theorem countSimple_fear_push (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.countSimple (ks.push k) .fear =
      KeywordAbility.countSimple ks .fear +
        if (k == Keyword.fear) then 1 else 0 := by
  unfold KeywordAbility.countSimple
  rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_push, List.foldl_append,
    List.foldl_cons, List.foldl_nil]
  by_cases hk : (k == Keyword.fear) = true
  · simp [Keyword.fear] at hk ⊢
    simp [hk]
  · simp [Keyword.fear] at hk ⊢
    simp [hk]

private theorem hasFear_eq_any_list (ks : Array KeywordAbility) :
    KeywordAbility.hasFear ks = ks.toList.any (· == Keyword.fear) := by
  unfold KeywordAbility.hasFear KeywordAbility.hasSimple
  rw [Array.contains_eq_any_beq, ← Array.any_toList]
  have hfun : (fun x : KeywordAbility => Keyword.fear == x) =
      (fun x : KeywordAbility => x == Keyword.fear) := by
    funext x
    exact keyword_beq_fear_symm x
  exact congrArg (List.any ks.toList) hfun

private theorem list_countFear_eq_zero_of_any_false {xs : List KeywordAbility}
    (h : xs.any (· == Keyword.fear) = false) :
    xs.foldl (fun n k => if k == Keyword.fear then n + 1 else n) 0 = 0 := by
  induction xs with
  | nil => rfl
  | cons k rest ih =>
    simp only [List.any_cons, Bool.or_eq_false_iff] at h
    rcases h with ⟨hk, hrest⟩
    simp only [List.foldl_cons, hk, Bool.false_eq_true, ↓reduceIte]
    exact ih hrest

private theorem countSimple_fear_eq_zero_of_not_hasFear {ks : Array KeywordAbility}
    (h : KeywordAbility.hasFear ks = false) :
    KeywordAbility.countSimple ks .fear = 0 := by
  rw [hasFear_eq_any_list] at h
  unfold KeywordAbility.countSimple
  rw [← Array.foldl_toList]
  exact list_countFear_eq_zero_of_any_false h

private theorem list_countFear_pos_of_any_true {xs : List KeywordAbility}
    (h : xs.any (· == Keyword.fear) = true) :
    0 < xs.foldl (fun n k => if k == Keyword.fear then n + 1 else n) 0 := by
  induction xs with
  | nil => simp at h
  | cons k rest ih =>
    simp only [List.any_cons, Bool.or_eq_true] at h
    simp only [List.foldl_cons]
    by_cases hk : (k == Keyword.fear) = true
    · simp only [hk, ↓reduceIte]
      rw [list_countFear_foldl rest 1]
      omega
    · have hrest : rest.any (· == Keyword.fear) = true := by
        rcases h with h1 | h2
        · exact absurd h1 hk
        · exact h2
      simp only [hk]
      exact ih hrest

private theorem countSimple_fear_pos_of_hasFear {ks : Array KeywordAbility}
    (h : KeywordAbility.hasFear ks = true) :
    0 < KeywordAbility.countSimple ks .fear := by
  rw [hasFear_eq_any_list] at h
  unfold KeywordAbility.countSimple
  rw [← Array.foldl_toList]
  exact list_countFear_pos_of_any_true h

private theorem list_filter_countFear_le (xs : List KeywordAbility)
    (p : KeywordAbility → Bool) :
    (xs.filter p).foldl (fun n k => if k == Keyword.fear then n + 1 else n) 0 ≤
      xs.foldl (fun n k => if k == Keyword.fear then n + 1 else n) 0 := by
  induction xs with
  | nil => simp
  | cons k rest ih =>
    simp only [List.filter_cons, List.foldl_cons]
    cases hp : p k
    · simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hk : (k == Keyword.fear) = true
      · simp only [hk, ↓reduceIte]
        rw [list_countFear_foldl rest 1]
        omega
      · simp only [hk]
        exact ih
    · simp only [↓reduceIte, List.foldl_cons]
      by_cases hk : (k == Keyword.fear) = true
      · simp only [hk, ↓reduceIte]
        rw [list_countFear_foldl (rest.filter p) 1, list_countFear_foldl rest 1]
        omega
      · simp only [hk]
        exact ih

private theorem array_filter_countSimple_fear_le (ks : Array KeywordAbility)
    (p : KeywordAbility → Bool) :
    KeywordAbility.countSimple (ks.filter p) .fear ≤
      KeywordAbility.countSimple ks .fear := by
  unfold KeywordAbility.countSimple
  rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_filter]
  exact list_filter_countFear_le ks.toList p

private theorem colorSet_contains_black_of_isColorless {s : ColorSet}
    (h : s.isColorless = true) : s.contains .black = false := by
  cases s with
  | mk w u b r g =>
    cases w <;> cases u <;> cases b <;> cases r <;> cases g <;>
      simp [ColorSet.isColorless, ColorSet.count] at h <;> rfl

private theorem trimAscii_copy_eq_self_of_no_ws (s : String)
    (hno : ∀ c ∈ s.toList, c.isWhitespace = false) :
    s.trimAscii.copy = s := by
  have hstart : s.startsWith Char.isWhitespace = false := by
    rw [String.startsWith_bool_eq_head?]
    cases hl : s.toList with
    | nil => rfl
    | cons c rest =>
      simp [hno c (by rw [hl]; exact List.mem_cons_self)]
  have hend : s.toSlice.endsWith Char.isWhitespace = false := by
    rw [String.Slice.endsWith_bool_eq_getLast?, String.copy_toSlice]
    cases hl : s.toList.getLast? with
    | none => rfl
    | some c =>
      simp [hno c (List.mem_of_getLast? hl)]
  change (s.toSlice.trimAsciiStart.trimAsciiEnd).copy = s
  unfold String.Slice.trimAsciiStart String.Slice.trimAsciiEnd
  rw [String.dropWhile_toSlice, String.dropWhile_eq_toSlice hstart,
    String.Slice.dropEndWhile_eq_self hend, String.copy_toSlice]

/-! ### 1. CR 702.36a — Evasion Ability AST, Canonical Name, Tag Matching, Expansion & Layer 3 -/

namespace SimpleKeyword

/-- CR 702.36a: Canonical Oracle text name of `SimpleKeyword.fear`. -/
theorem fear_oracleName : SimpleKeyword.fear.oracleName = "fear" := rfl

/-- CR 702.36a: `SimpleKeyword.fear` belongs to `SimpleKeyword.all`. -/
theorem fear_mem_all : SimpleKeyword.fear ∈ SimpleKeyword.all := by
  simp [SimpleKeyword.all]

/-- CR 702.36a: `SimpleKeyword.ofName?` parses `"fear"` to `some .fear`. -/
theorem fear_ofName? : SimpleKeyword.ofName? "fear" = some .fear := by
  unfold SimpleKeyword.ofName?
  have htr : "fear".trimAscii.copy = "fear" :=
    trimAscii_copy_eq_self_of_no_ws "fear" (by decide)
  have hlow : "fear".map Char.toLower = "fear" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.36a: `SimpleKeyword.ofName?` parses capitalized Oracle text `"Fear"` to `some .fear`. -/
theorem fear_ofName?_title : SimpleKeyword.ofName? "Fear" = some .fear := by
  unfold SimpleKeyword.ofName?
  have htr : "Fear".trimAscii.copy = "Fear" :=
    trimAscii_copy_eq_self_of_no_ws "Fear" (by decide)
  have hlow : "Fear".map Char.toLower = "fear" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.36c: Multiple instances of fear on the same creature are redundant
(`SimpleKeyword.isCumulative = false`). -/
theorem fear_not_cumulative : SimpleKeyword.fear.isCumulative = false := rfl

end SimpleKeyword

namespace HasTextChange

/-- CR 612.2 / 613.1c / 702.36a: Layer-3 text-changing effects (including color-word text changes)
leave `Keyword.fear` unchanged. -/
theorem applyTextChanges_fear (tcs : Array TextChange) :
    HasTextChange.applyTextChanges tcs Keyword.fear = Keyword.fear := by
  change (if tcs.isEmpty then Keyword.fear else _) = Keyword.fear
  split <;> rfl

end HasTextChange

namespace KeywordAbility

/-- CR 702.36a: `Keyword.fear` matches the simple keyword tag `.simple sk` if and only if
`sk = .fear`. -/
theorem matchesTag_fear_simple_iff (sk : SimpleKeyword) :
    Keyword.fear.matchesTag (.simple sk) = true ↔ sk = .fear := by
  change (SimpleKeyword.fear == sk) = true ↔ sk = .fear
  exact fear_beq_simpleKeyword_iff sk

/-- CR 702.36a: `Keyword.fear` never matches any parameterized keyword tag. -/
theorem matchesTag_fear_param (pt : ParamKeywordTag) :
    Keyword.fear.matchesTag (.param pt) = false := rfl

/-- CR 702.36a: Fear is a direct evasion ability with an empty `KeywordAbility.expand` (no
expanded triggered, static, activated, special-action, or spell-instruction abilities). -/
theorem expand_fear_empty :
    KeywordAbility.expand Keyword.fear = ExpandedKeyword.empty := rfl

/-- CR 612.2 / 613.1c / 702.36a: Layer-3 text-changing effects neither add nor remove fear from
any keyword array. -/
theorem hasFear_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.hasFear (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.hasFear ks := by
  have hsingle : ∀ k : KeywordAbility,
      (HasTextChange.applyTextChanges tcs k == Keyword.fear) = (k == Keyword.fear) := by
    intro k
    change ((if tcs.isEmpty then k else _) == Keyword.fear) = _
    split
    · rfl
    · cases k <;> rfl
  change KeywordAbility.hasFear
      (if tcs.isEmpty || ks.isEmpty then ks else ks.map (HasTextChange.applyTextChanges tcs)) =
    KeywordAbility.hasFear ks
  split
  · rfl
  · rw [hasFear_eq_any_list, hasFear_eq_any_list, Array.toList_map, List.any_map]
    have hcomp : ((· == Keyword.fear) ∘ HasTextChange.applyTextChanges tcs) =
        (· == Keyword.fear) := by
      funext k
      exact hsingle k
    rw [hcomp]

/-- CR 612.2 / 613.1c / 702.36a: Layer-3 text-changing effects preserve the exact number of fear
instances in any keyword array. -/
theorem countSimple_applyTextChanges_fear (tcs : Array TextChange)
    (ks : Array KeywordAbility) :
    KeywordAbility.countSimple (HasTextChange.applyTextChanges tcs ks) .fear =
      KeywordAbility.countSimple ks .fear := by
  have hsingle : ∀ k : KeywordAbility,
      (HasTextChange.applyTextChanges tcs k == Keyword.fear) = (k == Keyword.fear) := by
    intro k
    change ((if tcs.isEmpty then k else _) == Keyword.fear) = _
    split
    · rfl
    · cases k <;> rfl
  change KeywordAbility.countSimple
      (if tcs.isEmpty || ks.isEmpty then ks else ks.map (HasTextChange.applyTextChanges tcs))
      .fear =
    KeywordAbility.countSimple ks .fear
  split
  · rfl
  · unfold KeywordAbility.countSimple
    rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_map, List.foldl_map]
    have hstep : ∀ (n : Nat) (k : KeywordAbility),
        (if (HasTextChange.applyTextChanges tcs k == Keyword.fear) = true then n + 1 else n) =
        (if (k == Keyword.fear) = true then n + 1 else n) := by
      intro n k
      rw [hsingle k]
    have hfn :
        (fun n k => if (HasTextChange.applyTextChanges tcs k == Keyword.fear) = true then n + 1 else n) =
        (fun n k => if (k == Keyword.fear) = true then n + 1 else n) := by
      funext n k; exact hstep n k
    exact congrArg (fun f => List.foldl f 0 ks.toList) hfn

/-! ### 2. CR 702.36c — Redundancy & Deduplication of Multiple Fear Instances -/

/-- CR 702.36c: Multiple instances of fear on the same creature are redundant. -/
theorem fear_not_cumulative : Keyword.fear.isCumulative = false := rfl

/-- `KeywordAbility.hasFear ks = true` if and only if `Keyword.fear ∈ ks`. -/
theorem hasFear_iff_mem (ks : Array KeywordAbility) :
    KeywordAbility.hasFear ks = true ↔ Keyword.fear ∈ ks := by
  rw [hasFear_eq_any_list, List.any_eq_true, ← Array.mem_toList_iff]
  constructor
  · rintro ⟨k, hmem, hbeq⟩
    rw [(keyword_beq_fear_iff k).mp hbeq] at hmem
    exact hmem
  · intro hmem
    exact ⟨Keyword.fear, hmem, rfl⟩

/-- `0 < KeywordAbility.countSimple ks .fear` if and only if `KeywordAbility.hasFear ks = true`. -/
theorem countSimple_fear_pos_iff (ks : Array KeywordAbility) :
    0 < KeywordAbility.countSimple ks .fear ↔ KeywordAbility.hasFear ks = true := by
  constructor
  · intro hpos
    cases h : KeywordAbility.hasFear ks with
    | true => rfl
    | false =>
      have hz := countSimple_fear_eq_zero_of_not_hasFear h
      omega
  · exact countSimple_fear_pos_of_hasFear

/-- CR 702.36c: Adding `Keyword.fear` to a keyword array that already has fear is a no-op. -/
theorem add_fear_of_hasFear {ks : Array KeywordAbility}
    (h : KeywordAbility.hasFear ks = true) :
    KeywordAbility.add ks Keyword.fear = ks := by
  unfold add
  have hcont : ks.contains Keyword.fear = true := h
  simp [fear_not_cumulative, hcont]

/-- Adding `Keyword.fear` guarantees `hasFear = true`. -/
theorem add_fear_hasFear (ks : Array KeywordAbility) :
    KeywordAbility.hasFear (KeywordAbility.add ks Keyword.fear) = true := by
  by_cases h : KeywordAbility.hasFear ks = true
  · rw [add_fear_of_hasFear h]; exact h
  · have hfalse : ks.contains Keyword.fear = false := Bool.eq_false_iff.mpr h
    rw [hasFear_iff_mem]
    unfold add
    simp only [fear_not_cumulative, hfalse, Bool.not_false, Bool.or_true, ↓reduceIte]
    exact Array.mem_push_self

/-- Adding any keyword `k` yields `hasFear = true` iff `ks` already had fear or
`k = Keyword.fear`. -/
theorem add_hasFear_iff (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.hasFear (KeywordAbility.add ks k) = true ↔
      KeywordAbility.hasFear ks = true ∨ k = Keyword.fear := by
  rw [hasFear_iff_mem, hasFear_iff_mem]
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
      · exact (hasFear_iff_mem ks).mp hcont

/-- CR 702.36c: Merging two fear instances deduplicates to a single instance. -/
theorem merge_fear_dup :
    KeywordAbility.merge #[Keyword.fear] #[Keyword.fear] = #[Keyword.fear] := by
  have hfear : KeywordAbility.hasFear #[Keyword.fear] = true :=
    (hasFear_iff_mem _).mpr (by simp)
  unfold merge
  simp [add_fear_of_hasFear hfear]

/-- CR 702.36c: Merging `#[Keyword.fear]` into an array that already has fear is a no-op. -/
theorem merge_fear_of_hasFear {ks : Array KeywordAbility}
    (h : KeywordAbility.hasFear ks = true) :
    KeywordAbility.merge ks #[Keyword.fear] = ks := by
  unfold merge
  simp [add_fear_of_hasFear h]

private theorem foldl_add_hasFear_iff (xs : List KeywordAbility) (a : Array KeywordAbility) :
    KeywordAbility.hasFear (xs.foldl add a) = true ↔
      KeywordAbility.hasFear a = true ∨ Keyword.fear ∈ xs := by
  induction xs generalizing a with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih (add a k), add_hasFear_iff]
    constructor
    · rintro ((ha | rfl) | hrest)
      · exact Or.inl ha
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr hrest)
    · rintro (ha | (rfl | hrest))
      · exact Or.inl (Or.inl ha)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr hrest

/-- Merging two keyword arrays has fear iff either input array has fear. -/
theorem merge_hasFear_iff (a b : Array KeywordAbility) :
    KeywordAbility.hasFear (KeywordAbility.merge a b) = true ↔
      KeywordAbility.hasFear a = true ∨ KeywordAbility.hasFear b = true := by
  unfold merge
  rw [← Array.foldl_toList, foldl_add_hasFear_iff, Array.mem_toList_iff,
    ← hasFear_iff_mem]

/-- CR 702.36c: Adding `Keyword.fear` to an array with at most one fear instance produces exactly
one fear instance (never two). -/
theorem countSimple_add_fear_of_le_one {ks : Array KeywordAbility}
    (hle : KeywordAbility.countSimple ks .fear ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.add ks Keyword.fear) .fear = 1 := by
  by_cases h : KeywordAbility.hasFear ks = true
  · rw [add_fear_of_hasFear h]
    have hpos := countSimple_fear_pos_of_hasFear h
    omega
  · have hfalse : KeywordAbility.hasFear ks = false := Bool.eq_false_iff.mpr h
    have hz := countSimple_fear_eq_zero_of_not_hasFear hfalse
    have hcont : ks.contains Keyword.fear = false := hfalse
    unfold add
    simp only [fear_not_cumulative, hcont, Bool.not_false, Bool.or_true, ↓reduceIte]
    rw [countSimple_fear_push, hz]
    have hbeq : (Keyword.fear == Keyword.fear) = true := rfl
    simp [hbeq]

/-- CR 702.36c: Adding any keyword `k` to an array with at most one fear instance preserves
`countSimple ... .fear ≤ 1`. -/
theorem countSimple_add_fear_le_one (ks : Array KeywordAbility) (k : KeywordAbility)
    (hle : KeywordAbility.countSimple ks .fear ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.add ks k) .fear ≤ 1 := by
  by_cases hk : (k == Keyword.fear) = true
  · have heq : k = Keyword.fear := (keyword_beq_fear_iff k).mp hk
    subst heq
    rw [countSimple_add_fear_of_le_one hle]
    exact Nat.le_refl 1
  · unfold add
    split
    · rw [countSimple_fear_push]
      have hkF : (k == Keyword.fear) = false := Bool.eq_false_iff.mpr hk
      simp only [hkF, Bool.false_eq_true, ↓reduceIte]
      omega
    · exact hle

/-- CR 702.36c: Merging any keyword array `b` (even containing repeated fear entries) into an array
`a` with at most one fear instance never exceeds one fear instance. -/
theorem countSimple_merge_fear_le_one (a b : Array KeywordAbility)
    (hle : KeywordAbility.countSimple a .fear ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.merge a b) .fear ≤ 1 := by
  unfold merge
  rw [← Array.foldl_toList]
  induction b.toList generalizing a with
  | nil => exact hle
  | cons k rest ih =>
    simp only [List.foldl_cons]
    exact ih (add a k) (countSimple_add_fear_le_one a k hle)

private theorem foldl_merge_hasFear_iff (xss : List (Array KeywordAbility))
    (acc : Array KeywordAbility) :
    KeywordAbility.hasFear (xss.foldl merge acc) = true ↔
      KeywordAbility.hasFear acc = true ∨
        ∃ ks ∈ xss, KeywordAbility.hasFear ks = true := by
  induction xss generalizing acc with
  | nil => simp
  | cons ks rest ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih (merge acc ks), merge_hasFear_iff]
    constructor
    · rintro ((hacc | hks) | ⟨ys, hys, hfear⟩)
      · exact Or.inl hacc
      · exact Or.inr ⟨ks, Or.inl rfl, hks⟩
      · exact Or.inr ⟨ys, Or.inr hys, hfear⟩
    · rintro (hacc | ⟨ys, (rfl | hys), hfear⟩)
      · exact Or.inl (Or.inl hacc)
      · exact Or.inl (Or.inr hfear)
      · exact Or.inr ⟨ys, hys, hfear⟩

/-- `KeywordAbility.mergeAll kss` has fear iff some input array in `kss` has fear. -/
theorem mergeAll_hasFear_iff (kss : Array (Array KeywordAbility)) :
    KeywordAbility.hasFear (KeywordAbility.mergeAll kss) = true ↔
      ∃ ks ∈ kss, KeywordAbility.hasFear ks = true := by
  unfold mergeAll
  rw [← Array.foldl_toList, foldl_merge_hasFear_iff]
  have hempty : KeywordAbility.hasFear #[] = false := by
    simp [KeywordAbility.hasFear, KeywordAbility.hasSimple]
  simp only [hempty, Bool.false_eq_true, false_or, Array.mem_toList_iff]

/-- CR 702.36c: `KeywordAbility.mergeAll kss` unconditionally contains at most one `Keyword.fear`
instance, regardless of how many fear entries appear across `kss`. -/
theorem countSimple_mergeAll_fear_le_one (kss : Array (Array KeywordAbility)) :
    KeywordAbility.countSimple (KeywordAbility.mergeAll kss) .fear ≤ 1 := by
  unfold mergeAll
  rw [← Array.foldl_toList]
  suffices ∀ (xss : List (Array KeywordAbility)) (acc : Array KeywordAbility),
      KeywordAbility.countSimple acc .fear ≤ 1 →
      KeywordAbility.countSimple (xss.foldl merge acc) .fear ≤ 1 by
    exact this kss.toList #[] (by decide)
  intro xss
  induction xss with
  | nil => intro acc hacc; exact hacc
  | cons ks rest ih =>
    intro acc hacc
    simp only [List.foldl_cons]
    exact ih (merge acc ks) (countSimple_merge_fear_le_one acc ks hacc)

end KeywordAbility

/-! ### 3. CR 122.1b — No Fear Keyword Counter Exists -/

namespace CounterKind

/-- CR 122.1b: None of the 15 CR 122.1b keyword counters grants `Keyword.fear`. -/
theorem grantedKeyword?_ne_fear (k : CounterKind) :
    k.grantedKeyword? ≠ some Keyword.fear := by
  cases k <;> simp [grantedKeyword?, Keyword.fear]

end CounterKind

namespace Game

private theorem foldl_keywordCounters_hasFear_false (o : GameObject)
    (entries : List (CounterKind × KeywordAbility)) (acc : Array KeywordAbility)
    (hnone : ∀ p ∈ entries, p.2 ≠ Keyword.fear)
    (hacc : KeywordAbility.hasFear acc = false) :
    KeywordAbility.hasFear
      (entries.foldl (fun acc (k, kw) =>
        let cnt := o.status.counterCount k
        if cnt > 0 then
          let kwArr := if kw.isCumulative then Array.replicate cnt kw else #[kw]
          KeywordAbility.merge acc kwArr
        else acc) acc) = false := by
  induction entries generalizing acc with
  | nil => exact hacc
  | cons p rest ih =>
    rcases p with ⟨k, kw⟩
    have hrest : ∀ q ∈ rest, q.2 ≠ Keyword.fear :=
      fun q hq => hnone q (List.mem_cons_of_mem _ hq)
    have hkw : kw ≠ Keyword.fear := hnone (k, kw) List.mem_cons_self
    simp only [List.foldl_cons]
    apply ih _ hrest
    split
    · apply Bool.eq_false_iff.mpr
      intro hmem
      rw [KeywordAbility.merge_hasFear_iff] at hmem
      rcases hmem with haccT | hkwArr
      · exact Bool.noConfusion (hacc.symm.trans haccT)
      · rw [KeywordAbility.hasFear_iff_mem] at hkwArr
        split at hkwArr
        · exact hkw (Array.eq_of_mem_replicate hkwArr).symm
        · rw [← Array.mem_toList_iff] at hkwArr
          simp only [List.mem_singleton] at hkwArr
          exact hkw hkwArr.symm
    · exact hacc

/-- CR 122.1b / 702.36a: Keyword counters on `o` never grant `Keyword.fear`. -/
theorem keywordCounterAbilities_hasFear_false (o : GameObject) :
    KeywordAbility.hasFear (keywordCounterAbilities o) = false := by
  unfold keywordCounterAbilities
  by_cases hemp : o.status.counters.isEmpty = true
  · simp [hemp, KeywordAbility.hasFear, KeywordAbility.hasSimple]
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
    rw [← Array.foldl_toList]
    have hnone : ∀ p ∈ CounterKind.keywordCounters.toList, p.2 ≠ Keyword.fear := by
      intro p hp
      simp only [CounterKind.keywordCounters, List.toList_toArray, List.mem_filterMap] at hp
      rcases hp with ⟨k, _, hmap⟩
      cases hgk : k.grantedKeyword? with
      | none => simp [hgk] at hmap
      | some kw =>
        simp [hgk] at hmap
        subst hmap
        intro heq
        exact CounterKind.grantedKeyword?_ne_fear k (hgk.trans (congrArg some heq))
    exact foldl_keywordCounters_hasFear_false o CounterKind.keywordCounters.toList #[]
      hnone (by simp [KeywordAbility.hasFear, KeywordAbility.hasSimple])

/-- CR 122.1b / 702.36c: `keywordCounterAbilities o` always contains zero `Keyword.fear`
instances. -/
theorem keywordCounterAbilities_fear_count_zero (o : GameObject) :
    KeywordAbility.countSimple (keywordCounterAbilities o) .fear = 0 :=
  countSimple_fear_eq_zero_of_not_hasFear (keywordCounterAbilities_hasFear_false o)

/-! ### 4. CR 113.6 Zone Scope, CR 113.7a LKI, CR 305.7, CR 708.2a Face-Down & CR 613.1f Layer 6 -/

/-- CR 113.6 / 702.36a / 702.178b: Fear functions exclusively on the battlefield. -/
theorem keywordFunctionsInZone_fear (zk : ZoneKind) :
    keywordFunctionsInZone zk Keyword.fear = (zk == .battlefield) := by
  cases zk <;> rfl

/-- CR 702.36a: Any multiplicity of `Keyword.fear` expands to zero triggered abilities in
`expandedKeywordTriggers`. -/
theorem expandedKeywordTriggers_fear_replicate (n : Nat) :
    expandedKeywordTriggers (Array.replicate n Keyword.fear) = #[] := by
  unfold expandedKeywordTriggers
  rw [← Array.foldl_toList, Array.toList_replicate]
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ, List.foldl_cons]
    exact ih

private def resolveProtStepFear (src : GameObject) (cmdId? : Option ColorSet)
    (dropUnchosen : Bool) (acc : Array KeywordAbility) (k : KeywordAbility) :
    Array KeywordAbility :=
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

private theorem hasFear_push (a : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.hasFear (a.push k) =
      (KeywordAbility.hasFear a || (k == Keyword.fear)) := by
  rw [hasFear_eq_any_list, hasFear_eq_any_list, Array.toList_push, List.any_append,
    List.any_cons, List.any_nil, Bool.or_false]

private theorem resolveProtStepFear_hasFear (src : GameObject)
    (cmdId? : Option ColorSet) (dropUnchosen : Bool) (acc : Array KeywordAbility)
    (k : KeywordAbility) :
    KeywordAbility.hasFear (resolveProtStepFear src cmdId? dropUnchosen acc k) =
      (KeywordAbility.hasFear acc || (k == Keyword.fear)) := by
  have hcmdFold : ∀ (cols : List Color) (cmdCI : ColorSet) (a : Array KeywordAbility),
      KeywordAbility.hasFear
        (cols.foldl (fun a c =>
          if cmdCI.contains c then a else a.push (.protection (.color (.literal c)))) a) =
        KeywordAbility.hasFear a := by
    intro cols cmdCI
    induction cols with
    | nil => intro a; rfl
    | cons c rest ihc =>
      intro a
      simp only [List.foldl_cons]
      split
      · exact ihc a
      · rw [ihc, hasFear_push]
        change (KeywordAbility.hasFear a || false) = KeywordAbility.hasFear a
        exact Bool.or_false _
  unfold resolveProtStepFear
  cases k with
  | protection q =>
    have hne : (KeywordAbility.protection q == Keyword.fear) = false := rfl
    rw [hne, Bool.or_false]
    cases q with
    | chosenCardType =>
      cases src.status.chosenCardType with
      | some _ => dsimp only; rw [hasFear_push]; exact Bool.or_false _
      | none =>
        dsimp only
        split
        · rfl
        · rw [hasFear_push]; exact Bool.or_false _
    | color cr =>
      cases cr with
      | chosenOnSource =>
        cases src.status.chosenColor with
        | some _ => dsimp only; rw [hasFear_push]; exact Bool.or_false _
        | none =>
          dsimp only
          split
          · rfl
          · rw [hasFear_push]; exact Bool.or_false _
      | _ => dsimp only; rw [hasFear_push]; exact Bool.or_false _
    | subtype sr =>
      cases sr with
      | chosenOnSource =>
        cases src.status.chosenCreatureType with
        | some _ => dsimp only; rw [hasFear_push]; exact Bool.or_false _
        | none =>
          dsimp only
          split
          · rfl
          · rw [hasFear_push]; exact Bool.or_false _
      | _ => dsimp only; rw [hasFear_push]; exact Bool.or_false _
    | notInCommanderIdentity =>
      cases cmdId? with
      | some cmdCI => exact hcmdFold Color.all cmdCI acc
      | none =>
        dsimp only
        split
        · rfl
        · rw [hasFear_push]; exact Bool.or_false _
    | _ => dsimp only; rw [hasFear_push]; exact Bool.or_false _
  | hexproof q? =>
    have hne : (KeywordAbility.hexproof q? == Keyword.fear) = false := rfl
    rw [hne, Bool.or_false]
    cases q? with
    | some q =>
      cases q with
      | color cr =>
        cases cr with
        | chosenOnSource =>
          cases src.status.chosenColor with
          | some _ => dsimp only; rw [hasFear_push]; exact Bool.or_false _
          | none =>
            dsimp only
            split
            · rfl
            · rw [hasFear_push]; exact Bool.or_false _
        | _ => dsimp only; rw [hasFear_push]; exact Bool.or_false _
      | subtype sr =>
        cases sr with
        | chosenOnSource =>
          cases src.status.chosenCreatureType with
          | some _ => dsimp only; rw [hasFear_push]; exact Bool.or_false _
          | none =>
            dsimp only
            split
            · rfl
            · rw [hasFear_push]; exact Bool.or_false _
        | _ => dsimp only; rw [hasFear_push]; exact Bool.or_false _
      | _ => dsimp only; rw [hasFear_push]; exact Bool.or_false _
    | none => dsimp only; rw [hasFear_push]; exact Bool.or_false _
  | _ => exact hasFear_push acc _

private theorem resolveProtectionKeywords_foldl_hasFear (src : GameObject)
    (cmdId? : Option ColorSet) (dropUnchosen : Bool)
    (ks : List KeywordAbility) (acc : Array KeywordAbility) :
    KeywordAbility.hasFear
      (ks.foldl (resolveProtStepFear src cmdId? dropUnchosen) acc) =
      (KeywordAbility.hasFear acc || ks.any (· == Keyword.fear)) := by
  induction ks generalizing acc with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons, List.any_cons]
    rw [ih, resolveProtStepFear_hasFear, Bool.or_assoc]

/-- Resolving source-bound protection/hexproof keywords never adds or removes `Keyword.fear`. -/
theorem resolveProtectionKeywords_hasFear (src : GameObject) (ks : Array KeywordAbility)
    (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.hasFear (resolveProtectionKeywords src ks dropUnchosen cmdId?) =
      KeywordAbility.hasFear ks := by
  have hdef : resolveProtectionKeywords src ks dropUnchosen cmdId? =
      ks.toList.foldl (resolveProtStepFear src cmdId? dropUnchosen) #[] := by
    unfold resolveProtectionKeywords
    rw [← Array.foldl_toList]
    rfl
  rw [hdef, resolveProtectionKeywords_foldl_hasFear, hasFear_eq_any_list ks]
  have hempty : KeywordAbility.hasFear #[] = false := by
    simp [KeywordAbility.hasFear, KeywordAbility.hasSimple]
  rw [hempty]
  exact Bool.false_or _

private theorem resolveProtStepFear_countSimple_fear (src : GameObject)
    (cmdId? : Option ColorSet) (dropUnchosen : Bool) (acc : Array KeywordAbility)
    (k : KeywordAbility) :
    KeywordAbility.countSimple
      (resolveProtStepFear src cmdId? dropUnchosen acc k) .fear =
      KeywordAbility.countSimple acc .fear +
        if (k == Keyword.fear) then 1 else 0 := by
  have hcmdFold : ∀ (cols : List Color) (cmdCI : ColorSet) (a : Array KeywordAbility),
      KeywordAbility.countSimple
        (cols.foldl (fun a c =>
          if cmdCI.contains c then a else a.push (.protection (.color (.literal c)))) a)
        .fear =
        KeywordAbility.countSimple a .fear := by
    intro cols cmdCI
    induction cols with
    | nil => intro a; rfl
    | cons c rest ihc =>
      intro a
      simp only [List.foldl_cons]
      split
      · exact ihc a
      · rw [ihc, countSimple_fear_push]
        change KeywordAbility.countSimple a .fear + (if false = true then 1 else 0) = _
        simp
  unfold resolveProtStepFear
  cases k with
  | protection q =>
    have hne : (KeywordAbility.protection q == Keyword.fear) = false := rfl
    simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    cases q with
    | chosenCardType =>
      cases src.status.chosenCardType with
      | some _ => dsimp only; rw [countSimple_fear_push]; exact Nat.add_zero _
      | none =>
        dsimp only
        split
        · rfl
        · rw [countSimple_fear_push]; exact Nat.add_zero _
    | color cr =>
      cases cr with
      | chosenOnSource =>
        cases src.status.chosenColor with
        | some _ => dsimp only; rw [countSimple_fear_push]; exact Nat.add_zero _
        | none =>
          dsimp only
          split
          · rfl
          · rw [countSimple_fear_push]; exact Nat.add_zero _
      | _ => dsimp only; rw [countSimple_fear_push]; exact Nat.add_zero _
    | subtype sr =>
      cases sr with
      | chosenOnSource =>
        cases src.status.chosenCreatureType with
        | some _ => dsimp only; rw [countSimple_fear_push]; exact Nat.add_zero _
        | none =>
          dsimp only
          split
          · rfl
          · rw [countSimple_fear_push]; exact Nat.add_zero _
      | _ => dsimp only; rw [countSimple_fear_push]; exact Nat.add_zero _
    | notInCommanderIdentity =>
      cases cmdId? with
      | some cmdCI => exact hcmdFold Color.all cmdCI acc
      | none =>
        dsimp only
        split
        · rfl
        · rw [countSimple_fear_push]; exact Nat.add_zero _
    | _ => dsimp only; rw [countSimple_fear_push]; exact Nat.add_zero _
  | hexproof q? =>
    have hne : (KeywordAbility.hexproof q? == Keyword.fear) = false := rfl
    simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    cases q? with
    | some q =>
      cases q with
      | color cr =>
        cases cr with
        | chosenOnSource =>
          cases src.status.chosenColor with
          | some _ => dsimp only; rw [countSimple_fear_push]; exact Nat.add_zero _
          | none =>
            dsimp only
            split
            · rfl
            · rw [countSimple_fear_push]; exact Nat.add_zero _
        | _ => dsimp only; rw [countSimple_fear_push]; exact Nat.add_zero _
      | subtype sr =>
        cases sr with
        | chosenOnSource =>
          cases src.status.chosenCreatureType with
          | some _ => dsimp only; rw [countSimple_fear_push]; exact Nat.add_zero _
          | none =>
            dsimp only
            split
            · rfl
            · rw [countSimple_fear_push]; exact Nat.add_zero _
        | _ => dsimp only; rw [countSimple_fear_push]; exact Nat.add_zero _
      | _ => dsimp only; rw [countSimple_fear_push]; exact Nat.add_zero _
    | none => dsimp only; rw [countSimple_fear_push]; exact Nat.add_zero _
  | _ => exact countSimple_fear_push acc _

private theorem resolveProtectionKeywords_foldl_countSimple_fear (src : GameObject)
    (cmdId? : Option ColorSet) (dropUnchosen : Bool)
    (ks : List KeywordAbility) (acc : Array KeywordAbility) :
    KeywordAbility.countSimple
      (ks.foldl (resolveProtStepFear src cmdId? dropUnchosen) acc) .fear =
      KeywordAbility.countSimple acc .fear +
        ks.foldl (fun n k => if k == Keyword.fear then n + 1 else n) 0 := by
  induction ks generalizing acc with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons]
    rw [ih, resolveProtStepFear_countSimple_fear]
    by_cases hk : (k == Keyword.fear) = true
    · simp only [hk, ↓reduceIte]
      rw [list_countFear_foldl rest 1]
      omega
    · simp only [hk, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]

/-- Resolving source-bound protection/hexproof keywords preserves the exact count of
`Keyword.fear`. -/
theorem resolveProtectionKeywords_countSimple_fear (src : GameObject)
    (ks : Array KeywordAbility) (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.countSimple (resolveProtectionKeywords src ks dropUnchosen cmdId?) .fear =
      KeywordAbility.countSimple ks .fear := by
  have hdef : resolveProtectionKeywords src ks dropUnchosen cmdId? =
      ks.toList.foldl (resolveProtStepFear src cmdId? dropUnchosen) #[] := by
    unfold resolveProtectionKeywords
    rw [← Array.foldl_toList]
    rfl
  rw [hdef, resolveProtectionKeywords_foldl_countSimple_fear]
  unfold KeywordAbility.countSimple
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  exact Nat.zero_add _

/-- CR 113.7a / 702.36a: On an LKI snapshot, `baseKeywordsWithCounters` preserves the snapshot's
recorded fear status. -/
theorem baseKeywordsWithCounters_lki_hasFear (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    KeywordAbility.hasFear (g.baseKeywordsWithCounters o) =
      KeywordAbility.hasFear o.printed.keywords := by
  unfold baseKeywordsWithCounters
  simp only [hlki, ↓reduceIte]
  exact resolveProtectionKeywords_hasFear o o.printed.keywords false

/-- CR 708.2a / 122.1b / 702.36a: A face-down masked non-LKI object has no fear in
`baseKeywordsWithCounters` (printed abilities are masked and no keyword counter grants fear). -/
theorem baseKeywordsWithCounters_faceDown_hasFear (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = true) :
    KeywordAbility.hasFear (g.baseKeywordsWithCounters o) = false := by
  unfold baseKeywordsWithCounters
  simp only [hlki, Bool.false_eq_true, ↓reduceIte, hfd]
  exact keywordCounterAbilities_hasFear_false o

/-- CR 613.1a / 613.1c / 122.1b / 702.36a: A face-up non-LKI object has fear in
`baseKeywordsWithCounters` iff its Layer-1 copy-evaluated base card has fear (regardless of
Layer-3 text changes or keyword counters). -/
theorem baseKeywordsWithCounters_faceUp_hasFear (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = false) :
    KeywordAbility.hasFear (g.baseKeywordsWithCounters o) =
      KeywordAbility.hasFear (g.baseCard o).keywords := by
  apply Bool.eq_iff_iff.mpr
  unfold baseKeywordsWithCounters
  simp only [hlki, hfd, Bool.false_eq_true, ↓reduceIte]
  rw [KeywordAbility.merge_hasFear_iff, resolveProtectionKeywords_hasFear,
    keywordCounterAbilities_hasFear_false]
  by_cases hemp : (g.evalLayer3 o).isEmpty = true
  · simp [hemp]
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte,
      KeywordAbility.hasFear_applyTextChanges, or_false]

/-- CR 113.7a / 702.36a: On an LKI snapshot, `Game.hasFear` evaluates directly to
`KeywordAbility.hasFear o.printed.keywords`. -/
theorem hasFear_lkiSnapshot (g : Game) (o : GameObject) (hlki : o.isLkiSnapshot = true) :
    g.hasFear o = KeywordAbility.hasFear o.printed.keywords := by
  unfold hasFear hasSimpleKeyword currentKeywords evalLayer6Aux evalLayer6Step
    evalLayer6LkiSnapshot
  simp only [hlki, ↓reduceIte, reduceCtorEq]
  exact resolveProtectionKeywords_hasFear o o.printed.keywords false

/-- CR 613.1f / 702.36a: `"loses all abilities"` (`AbilityRemoval.all`) removes fear. -/
theorem applyLayer6Removal_all_hasFear (trackKw isOnBf : Bool) (st : Layer6State) :
    KeywordAbility.hasFear (applyLayer6Removal trackKw isOnBf .all st).kw = false := by
  simp [applyLayer6Removal, KeywordAbility.hasFear, KeywordAbility.hasSimple]

/-- CR 613.1f / 702.36a: `"loses indestructible"` leaves fear untouched. -/
theorem applyLayer6Removal_loseIndestructible_hasFear (trackKw isOnBf : Bool)
    (st : Layer6State) :
    KeywordAbility.hasFear (applyLayer6Removal trackKw isOnBf .loseIndestructible st).kw =
      KeywordAbility.hasFear st.kw := by
  dsimp only [applyLayer6Removal]
  split
  · apply Bool.eq_iff_iff.mpr
    rw [KeywordAbility.hasFear_iff_mem, KeywordAbility.hasFear_iff_mem, Array.mem_filter]
    exact ⟨fun h => h.1, fun h => ⟨h, rfl⟩⟩
  · rfl

/-- CR 613.1f / 702.36a: `"loses [keywords]"` removes fear when `Keyword.fear ∈ ks`. -/
theorem applyLayer6Removal_loseFear_hasFear (isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State) (hmem : Keyword.fear ∈ ks) :
    KeywordAbility.hasFear (applyLayer6Removal true isOnBf (.loseKeywords ks) st).kw = false := by
  dsimp only [applyLayer6Removal]
  simp only [↓reduceIte]
  apply Bool.eq_false_iff.mpr
  intro hfear
  rw [KeywordAbility.hasFear_iff_mem, Array.mem_filter] at hfear
  rcases hfear with ⟨_, hkeep⟩
  simp only [Bool.not_eq_true', ← Array.any_toList, List.any_eq_false] at hkeep
  have hbad := hkeep Keyword.fear (Array.mem_toList_iff.mpr hmem)
  exact hbad rfl

/-- CR 613.1f / 702.36a: `"loses [keywords]"` leaves fear untouched when `Keyword.fear ∉ ks`. -/
theorem applyLayer6Removal_loseKeywords_preserves_fear (trackKw isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State) (hnot : Keyword.fear ∉ ks) :
    KeywordAbility.hasFear (applyLayer6Removal trackKw isOnBf (.loseKeywords ks) st).kw =
      KeywordAbility.hasFear st.kw := by
  dsimp only [applyLayer6Removal]
  split
  · apply Bool.eq_iff_iff.mpr
    rw [KeywordAbility.hasFear_iff_mem, KeywordAbility.hasFear_iff_mem, Array.mem_filter]
    constructor
    · exact fun h => h.1
    · intro hmem
      refine ⟨hmem, ?_⟩
      simp only [Bool.not_eq_true', ← Array.any_toList, List.any_eq_false]
      intro r hr hmatch
      have hr' : r ∈ ks := Array.mem_toList_iff.mp hr
      cases r with
      | simple sk =>
        have hsk : sk = .fear := (simpleKeyword_beq_fear_iff sk).mp hmatch
        subst hsk
        exact hnot hr'
      | hexproof q? =>
        cases q? <;> exact Bool.noConfusion hmatch
      | ward _ => exact Bool.noConfusion hmatch
      | _ => exact Bool.noConfusion hmatch
  · rfl

/-- CR 613.1f / 702.36c: Layer-6 ability removals never increase the count of fear instances. -/
theorem applyLayer6Removal_countSimple_fear_le (trackKw isOnBf : Bool)
    (rem : AbilityRemoval) (st : Layer6State) :
    KeywordAbility.countSimple (applyLayer6Removal trackKw isOnBf rem st).kw .fear ≤
      KeywordAbility.countSimple st.kw .fear := by
  cases rem with
  | none => exact Nat.le_refl _
  | loseIndestructible =>
    dsimp only [applyLayer6Removal]
    split
    · exact array_filter_countSimple_fear_le st.kw _
    · exact Nat.le_refl _
  | loseKeywords ks =>
    dsimp only [applyLayer6Removal]
    split
    · exact array_filter_countSimple_fear_le st.kw _
    · exact Nat.le_refl _
  | all =>
    change KeywordAbility.countSimple #[] .fear ≤ _
    exact Nat.zero_le _

/-- CR 613.1f / 702.36a: Any Layer-6 entry whose `addKw` contains fear grants fear to the
resulting `Layer6State` (across `.keywords`, `.statics`, and `.full` modes with
`trackKw = true`). -/
theorem applyLayer6Entry_hasFear_of_addFear (mode : Layer6Mode) (isOnBf : Bool)
    (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State) (e : Layer6UnifiedEntry)
    (hadd : KeywordAbility.hasFear e.addKw = true) :
    KeywordAbility.hasFear (applyLayer6Entry mode true isOnBf tsOf cur e).kw = true := by
  unfold applyLayer6Entry
  cases mode with
  | keywords =>
    simp only [↓reduceIte]
    exact (KeywordAbility.merge_hasFear_iff _ _).mpr (Or.inr hadd)
  | statics =>
    simp only [↓reduceIte]
    exact (KeywordAbility.merge_hasFear_iff _ _).mpr (Or.inr hadd)
  | full =>
    simp only [↓reduceIte]
    exact (KeywordAbility.merge_hasFear_iff _ _).mpr (Or.inr hadd)

/-- CR 613.1f / 702.36c: Applying any Layer-6 entry preserves the single-instance fear bound
`countSimple ... .fear ≤ 1`. -/
theorem applyLayer6Entry_countSimple_fear_le_one (mode : Layer6Mode)
    (trackKw isOnBf : Bool) (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State)
    (e : Layer6UnifiedEntry)
    (hle : KeywordAbility.countSimple cur.kw .fear ≤ 1) :
    KeywordAbility.countSimple (applyLayer6Entry mode trackKw isOnBf tsOf cur e).kw .fear ≤ 1 := by
  have hbase : KeywordAbility.countSimple (applyLayer6Removal trackKw isOnBf e.rem cur).kw .fear ≤ 1 :=
    Nat.le_trans (applyLayer6Removal_countSimple_fear_le trackKw isOnBf e.rem cur) hle
  unfold applyLayer6Entry
  cases mode with
  | keywords =>
    exact KeywordAbility.countSimple_merge_fear_le_one _ _ hbase
  | statics =>
    cases trackKw with
    | true =>
      exact KeywordAbility.countSimple_merge_fear_le_one _ _ hbase
    | false =>
      exact hbase
  | full =>
    exact KeywordAbility.countSimple_merge_fear_le_one _ _ hbase

/-- CR 613.1f / 702.36a: `evalLayer6Fast` and `evalLayer6` agree on `KeywordAbility.hasFear`. -/
theorem evalLayer6Fast_hasFear_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.hasFear (g.evalLayer6Fast o).kw =
      KeywordAbility.hasFear (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.hasFear (g.evalLayer6Fast_kw o)

/-- CR 708.2a / 305.7 / 613.1f: When an object is face-down masked or stripped by a Layer-4
basic-land-type change, `mkLayer6InitState` starts with no printed fear. -/
theorem mkLayer6InitState_masked_hasFear (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (initBaseTs : Nat × Nat) :
    KeywordAbility.hasFear
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = false := by
  simp [mkLayer6InitState, KeywordAbility.hasFear, KeywordAbility.hasSimple]

/-- CR 613.1f / 702.36c: `mkLayer6InitState` produces at most as many fear instances as the
evaluated base card's printed `keywords`. -/
theorem mkLayer6InitState_countSimple_fear_le (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (isMaskedOrStripped : Bool) (initBaseTs : Nat × Nat) :
    KeywordAbility.countSimple
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        isMaskedOrStripped initBaseTs).kw .fear ≤
      KeywordAbility.countSimple bc.keywords .fear := by
  unfold mkLayer6InitState
  dsimp only
  split
  · exact Nat.zero_le _
  · split
    · exact Nat.zero_le _
    · dsimp only
      rw [resolveProtectionKeywords_countSimple_fear]
      split
      · exact Nat.le_refl _
      · rw [KeywordAbility.countSimple_applyTextChanges_fear]
        exact Nat.le_refl _

/-- CR 613.1f / 702.36c: `finalizeLayer6State` (including CR 101.2 `cantHaveKeywords` filtering)
never increases the count of fear instances. -/
theorem finalizeLayer6State_countSimple_fear_le (g : Game) (mode : Layer6Mode)
    (trackKw : Bool) (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility))
    (st : Layer6State) :
    KeywordAbility.countSimple
      (finalizeLayer6State g mode trackKw o bc oTcs intrinsicLandMana peerStaticsOf? st).kw .fear ≤
      KeywordAbility.countSimple st.kw .fear := by
  unfold finalizeLayer6State
  dsimp only
  split
  · split
    · split
      · exact Nat.le_refl _
      · exact applyLayer6Removal_countSimple_fear_le true true _ st
    · exact Nat.le_refl _
  · split
    · dsimp only
      split
      · split
        · exact Nat.le_refl _
        · exact applyLayer6Removal_countSimple_fear_le true true _ st
      · exact Nat.le_refl _
    · dsimp only
      split
      · split
        · exact Nat.le_refl _
        · exact applyLayer6Removal_countSimple_fear_le true true _ st
      · exact Nat.le_refl _

/-- CR 613.1f / 702.36c: The Layer-6 dependency/timestamp fixpoint loop `evalLayer6Loop`
preserves `countSimple ... .fear ≤ 1` across arbitrary numbers of grants, counters, and
removals. -/
theorem evalLayer6Loop_countSimple_fear_le_one (mode : Layer6Mode) (trackKw isOnBf : Bool)
    (tsOf : Layer6UnifiedEntry → Nat × Nat)
    (entryApplies : Layer6State → Layer6UnifiedEntry → Bool)
    (fuel : Nat) (rem : Array Layer6UnifiedEntry) (cur : Layer6State)
    (hle : KeywordAbility.countSimple cur.kw .fear ≤ 1) :
    KeywordAbility.countSimple
      (evalLayer6Loop entryApplies (applyLayer6Entry mode trackKw isOnBf tsOf) fuel rem cur).kw
      .fear ≤ 1 := by
  induction fuel generalizing rem cur with
  | zero => exact hle
  | succ f ih =>
    unfold evalLayer6Loop
    dsimp only
    split
    · exact ih _ _
        (applyLayer6Entry_countSimple_fear_le_one mode trackKw isOnBf tsOf cur _ hle)
    · exact hle

/-- CR 613.1f / 702.36c: `runLayer6Entries` preserves `countSimple ... .fear ≤ 1` whenever
`initState` has at most one fear instance and `finalize` does not increase fear count. -/
theorem runLayer6Entries_countSimple_fear_le_one (needStaticsTs : Bool) (mode : Layer6Mode)
    (trackKw isOnBf : Bool) (oObjTs : Unit → Nat × Nat)
    (mkResolveTs : (Nat × Nat) → L6TsSource → Nat × Nat)
    (entryApplies : Layer6State → Layer6UnifiedEntry → Bool)
    (finalize : Layer6State → Layer6State)
    (hfin : ∀ s, KeywordAbility.countSimple (finalize s).kw .fear ≤
      KeywordAbility.countSimple s.kw .fear)
    (pending : Array (L6TsSource × Layer6UnifiedEntry)) (initState : Layer6State)
    (hle : KeywordAbility.countSimple initState.kw .fear ≤ 1) :
    KeywordAbility.countSimple
      (runLayer6Entries needStaticsTs mode trackKw isOnBf oObjTs mkResolveTs entryApplies
        finalize pending initState).kw .fear ≤ 1 := by
  unfold runLayer6Entries
  dsimp only
  split
  · exact Nat.le_trans (hfin initState) hle
  · split
    · split
      · exact Nat.le_trans (hfin _)
          (applyLayer6Entry_countSimple_fear_le_one mode trackKw isOnBf _ initState _ hle)
      · exact Nat.le_trans (hfin initState) hle
    · exact Nat.le_trans (hfin _)
        (evalLayer6Loop_countSimple_fear_le_one mode trackKw isOnBf _ entryApplies _ _
          initState hle)

/-- CR 613.1f / 702.36c: Full Layer-6 evaluation (`evalLayer6Aux`) produces at most one fear
instance on any object whose base card (or LKI snapshot) has at most one printed fear instance
(`hle`), regardless of Auras, Equipment, static abilities, or continuous effects in `g`. -/
theorem evalLayer6Aux_countSimple_fear_le_one (g : Game) (needStaticsTs : Bool)
    (mode : Layer6Mode) (fuel : Nat) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords) .fear ≤ 1) :
    KeywordAbility.countSimple (evalLayer6Aux g needStaticsTs mode fuel o).kw .fear ≤ 1 := by
  have hstep : ∀ evalPeer?,
      KeywordAbility.countSimple (evalLayer6Step g needStaticsTs mode evalPeer? o).kw .fear ≤ 1 := by
    intro evalPeer?
    unfold evalLayer6Step
    by_cases hlki : o.isLkiSnapshot = true
    · simp only [hlki, ↓reduceIte] at hle ⊢
      unfold evalLayer6LkiSnapshot
      dsimp only
      split
      · exact Nat.zero_le _
      · rw [resolveProtectionKeywords_countSimple_fear]
        exact hle
    · simp only [hlki, Bool.false_eq_true, ↓reduceIte] at hle ⊢
      unfold evalLayer6FromPrepared
      dsimp only
      have hbc : (if needStaticsTs = true then g.baseCardWithTs o else (g.baseCard o, (0, 0))).1 =
          g.baseCard o := by
        cases needStaticsTs with
        | false => rfl
        | true => exact g.baseCardWithTs_fst o
      apply runLayer6Entries_countSimple_fear_le_one
      · intro s
        exact finalizeLayer6State_countSimple_fear_le g mode _ o _ _ _ _ s
      · exact Nat.le_trans
          (mkLayer6InitState_countSimple_fear_le mode _ o _ _ _ _ _ _)
          (by rw [hbc]; exact hle)
  cases fuel with
  | zero => exact hstep none
  | succ f => exact hstep (some (fun need m x => evalLayer6Aux g need m f x))

/-- CR 702.36c / 613.1f: `Game.evalLayer6Fast g o` contains at most one `Keyword.fear` instance
whenever `o`'s base card (or LKI snapshot) has at most one printed fear instance (`hle`). -/
theorem evalLayer6Fast_fear_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords) .fear ≤ 1) :
    KeywordAbility.countSimple (g.evalLayer6Fast o).kw .fear ≤ 1 :=
  evalLayer6Aux_countSimple_fear_le_one g false .full 2 o hle

/-- CR 702.36c / 613.1f: `Game.evalLayer6 g o` contains at most one `Keyword.fear` instance
whenever `o`'s base card (or LKI snapshot) has at most one printed fear instance (`hle`). -/
theorem evalLayer6_fear_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords) .fear ≤ 1) :
    KeywordAbility.countSimple (g.evalLayer6 o).kw .fear ≤ 1 :=
  evalLayer6Aux_countSimple_fear_le_one g true .full 2 o hle

/-- CR 702.36c / 613.1f: `Game.currentKeywords g o` contains at most one `Keyword.fear` instance
whenever `o`'s base card (or LKI snapshot) has at most one printed fear instance (`hle`). -/
theorem currentKeywords_fear_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords) .fear ≤ 1) :
    KeywordAbility.countSimple (g.currentKeywords o) .fear ≤ 1 :=
  evalLayer6Aux_countSimple_fear_le_one g false .keywords 2 o hle

/-- CR 702.36c / 613.1f: Exact fear-instance count in `Game.currentKeywords g o` (`1` if
`g.hasFear o = true` and `0` if `g.hasFear o = false`) whenever `o`'s base card (or LKI snapshot)
has at most one printed fear instance (`hle`). -/
theorem currentKeywords_fear_count (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords) .fear ≤ 1) :
    KeywordAbility.countSimple (g.currentKeywords o) .fear =
      if g.hasFear o then 1 else 0 := by
  have hbound := currentKeywords_fear_count_le_one g o hle
  cases hfear : g.hasFear o with
  | true =>
    simp only [↓reduceIte]
    have hpos : 0 < KeywordAbility.countSimple (g.currentKeywords o) .fear :=
      (KeywordAbility.countSimple_fear_pos_iff _).mpr hfear
    omega
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact countSimple_fear_eq_zero_of_not_hasFear hfear

/-! ### 5. CR 702.36b & CR 105.2c — Combat Blocking Evasion (`Game.canBlock`) -/

/-- CR 702.36b: A creature with fear can't be blocked by a non-artifact, non-black creature
(regardless of the attacker's colors or whether `blocker` shares a non-black color with
`attacker`). -/
theorem canBlock_false_of_fear_nonartifact_nonblack (g : Game)
    (blocker attacker : GameObject)
    (hatk : g.hasFear attacker = true)
    (hnonart : g.isArtifact blocker = false)
    (hnonblack : (g.colors blocker).contains .black = false) :
    g.canBlock blocker attacker = false := by
  unfold canBlock
  simp [hatk, hnonart, hnonblack]

/-- CR 702.36b / 105.2c: A colorless non-artifact creature (including Devoid or face-down
creatures) can't block any creature with fear, because colorless is not a color (and in
particular not black). -/
theorem canBlock_false_of_fear_colorless_blocker_nonartifact (g : Game)
    (blocker attacker : GameObject)
    (hatk : g.hasFear attacker = true)
    (hcol : (g.colors blocker).isColorless = true)
    (hnonart : g.isArtifact blocker = false) :
    g.canBlock blocker attacker = false :=
  canBlock_false_of_fear_nonartifact_nonblack g blocker attacker hatk hnonart
    (colorSet_contains_black_of_isColorless hcol)

/-- CR 702.36b (necessity): Every legal blocker of an attacking creature with fear must be an
artifact or black. -/
theorem canBlock_fear_artifact_or_black (g : Game) (blocker attacker : GameObject)
    (h : g.canBlock blocker attacker = true)
    (hatk : g.hasFear attacker = true) :
    g.isArtifact blocker = true ∨ (g.colors blocker).contains .black = true := by
  cases hart : g.isArtifact blocker with
  | true => exact Or.inl rfl
  | false =>
    cases hblk : (g.colors blocker).contains .black with
    | true => exact Or.inr rfl
    | false =>
      exact absurd
        ((canBlock_false_of_fear_nonartifact_nonblack g blocker attacker hatk hart hblk) ▸ h)
        Bool.noConfusion

/-- CR 702.36b (full necessity): Every legal blocker of an attacking creature with fear is a
creature that is either an artifact creature or a black creature. -/
theorem canBlock_fear_requires_artifact_or_black_creature (g : Game)
    (blocker attacker : GameObject)
    (h : g.canBlock blocker attacker = true)
    (hatk : g.hasFear attacker = true) :
    g.isCreature blocker = true ∧
      (g.isArtifact blocker = true ∨ (g.colors blocker).contains .black = true) := by
  have hcr : g.isCreature blocker = true := by
    cases hcb : g.isCreature blocker with
    | true => rfl
    | false =>
      have hfalse : g.canBlock blocker attacker = false := by
        unfold canBlock
        simp [hcb]
      exact absurd (hfalse ▸ h) Bool.noConfusion
  exact ⟨hcr, canBlock_fear_artifact_or_black g blocker attacker h hatk⟩

/-- CR 702.36b (exact conjunct characterization): The fear evasion conjunct in `Game.canBlock`
holds if and only if whenever `attacker` has fear, `blocker` is an artifact or is black. (This
characterizes only the fear conjunct; other blocking legality conditions and evasions in
`Game.canBlock` still apply.) -/
theorem canBlock_fear_clause_iff (g : Game) (blocker attacker : GameObject) :
    (!g.hasFear attacker || g.isArtifact blocker ||
      (g.colors blocker).contains .black) = true ↔
      (g.hasFear attacker = true →
        g.isArtifact blocker = true ∨ (g.colors blocker).contains .black = true) := by
  cases g.hasFear attacker <;>
    cases g.isArtifact blocker <;>
    cases (g.colors blocker).contains .black <;>
    decide

/-- CR 702.36b (asymmetry): Unlike shadow, fear is one-directional — a blocker's own fear imposes
no blocking restriction when `attacker` does not have fear (the fear conjunct in `Game.canBlock`
holds vacuously). -/
theorem canBlock_fear_clause_of_no_attacker_fear (g : Game)
    (blocker attacker : GameObject)
    (hatk : g.hasFear attacker = false) :
    (!g.hasFear attacker || g.isArtifact blocker ||
      (g.colors blocker).contains .black) = true := by
  simp [hatk]

/-- CR 702.36b: Any artifact blocker satisfies the fear conjunct in `Game.canBlock` regardless of
its colors (including colorless or non-black artifact creatures) or the attacker's colors. -/
theorem canBlock_fear_clause_of_artifact_blocker (g : Game)
    (blocker attacker : GameObject)
    (hart : g.isArtifact blocker = true) :
    (!g.hasFear attacker || g.isArtifact blocker ||
      (g.colors blocker).contains .black) = true := by
  simp [hart]

/-- CR 702.36b: Any black blocker (monocolored or multicolored) satisfies the fear conjunct in
`Game.canBlock` regardless of whether it is an artifact or what colors the attacker has. -/
theorem canBlock_fear_clause_of_black_blocker (g : Game)
    (blocker attacker : GameObject)
    (hblack : (g.colors blocker).contains .black = true) :
    (!g.hasFear attacker || g.isArtifact blocker ||
      (g.colors blocker).contains .black) = true := by
  simp [hblack]

end Game
end Mtg.Engine
