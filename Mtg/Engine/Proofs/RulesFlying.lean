import Mtg.Engine.Game.Layers.CombatQueries
import Mtg.Engine.Proofs.LayersLayer6Agreement

/-!
# CR 702.9 Flying Rule Proofs (`Mtg.Engine.Proofs.RulesFlying`)

Non-precompiled Tier-B kernel-checked formal proof suite covering every subrule
of **CR 702.9 (Flying)** and its interactions with CR 113.6, CR 113.7a,
CR 122.1b, CR 305.7, CR 506.3, CR 509.1b, CR 612.2 / 613.1c, CR 613.1f,
CR 702.17b, and CR 708.2a:

- **CR 702.9a** (evasion ability, AST / canonical name / `SimpleKeyword.ofName?`
  / `KeywordAbility.ofSimpleName?` / tag matching / direct empty
  `KeywordAbility.expand` / zero expanded triggers / Layer-3 text-change
  invariance / `EventObject.hasFlying` LKI consistency)
- **CR 702.9c** (redundancy of multiple instances: `isCumulative = false`,
  `KeywordAbility.add`/`merge`/`mergeAll` deduplication,
  `countSimple ... .flying ≤ 1` preservation, and end-to-end Layer-6
  `currentKeywords_flying_count_le_one` / `currentKeywords_flying_count`
  whenever the base card or LKI snapshot has at most one printed flying
  instance)
- **CR 122.1b** (flying keyword counters: `CounterKind.flying.grantedKeyword?`,
  `CounterKind.grantedKeyword?_eq_flying_iff`,
  `CounterKind.flying_mem_keywordCounters`,
  `keywordCounterAbilities_hasFlying_iff`, and single-instance deduplication
  across arbitrary positive flying-counter counts in
  `keywordCounterAbilities_flying_count`)
- **CR 113.6 / 113.7a / 305.7 / 613.1f / 708.2a** (battlefield-only zone scope,
  `resolveProtectionKeywords` and `baseKeywordsWithCounters` characterizations
  for LKI snapshots, face-down permanents, and face-up permanents,
  `hasFlying_lkiSnapshot`, `mkLayer6InitState` masked/count bounds,
  `applyLayer6Removal` / `applyLayer6Entry` / `finalizeLayer6State` /
  `evalLayer6Loop` / `runLayer6Entries` / `evalLayer6Aux` flying semantics and
  `countSimple ≤ 1` preservation, and `evalLayer6Fast` vs. `evalLayer6`
  agreement)
- **CR 702.9b, CR 702.17b, CR 506.3 & CR 509.1b** (combat blocking evasion in
  `Game.canBlock`: a creature with flying can't be blocked by creatures without
  flying or reach, necessity `canBlock_flying_requires_flying_or_reach` and
  `canBlock_flying_requires_creature_and_flying_or_reach`, exact conjunct
  characterization `canBlock_flying_clause_iff`, asymmetry showing a blocker's
  own flying imposes no restriction in the flying evasion conjunct when the
  attacker lacks flying, and sufficiency of a flying or reach blocker for the
  flying evasion conjunct).
-/

namespace Mtg.Engine

/-! ### Private `BEq` & Array Helpers for `Keyword.flying` -/

private theorem simpleKeyword_beq_flying_iff (sk : SimpleKeyword) :
    (sk == SimpleKeyword.flying) = true ↔ sk = .flying := by
  cases sk <;>
    first
    | exact ⟨fun _ => rfl, fun _ => rfl⟩
    | exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem flying_beq_simpleKeyword_iff (sk : SimpleKeyword) :
    (SimpleKeyword.flying == sk) = true ↔ sk = .flying := by
  cases sk <;>
    first
    | exact ⟨fun _ => rfl, fun _ => rfl⟩
    | exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem keyword_beq_flying_iff (k : KeywordAbility) :
    (k == Keyword.flying) = true ↔ k = Keyword.flying := by
  cases k with
  | simple sk =>
    change (sk == SimpleKeyword.flying) = true ↔
      KeywordAbility.simple sk = .simple .flying
    rw [simpleKeyword_beq_flying_iff]
    exact ⟨fun h => congrArg KeywordAbility.simple h, fun h => KeywordAbility.simple.inj h⟩
  | _ =>
    exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem flying_beq_keyword_iff (k : KeywordAbility) :
    (Keyword.flying == k) = true ↔ k = Keyword.flying := by
  cases k with
  | simple sk =>
    change (SimpleKeyword.flying == sk) = true ↔
      KeywordAbility.simple sk = .simple .flying
    rw [flying_beq_simpleKeyword_iff]
    exact ⟨fun h => congrArg KeywordAbility.simple h, fun h => KeywordAbility.simple.inj h⟩
  | _ =>
    exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem keyword_beq_flying_symm (k : KeywordAbility) :
    (Keyword.flying == k) = (k == Keyword.flying) :=
  Bool.eq_iff_iff.mpr ((flying_beq_keyword_iff k).trans (keyword_beq_flying_iff k).symm)

private theorem list_countFlying_foldl (xs : List KeywordAbility) (init : Nat) :
    xs.foldl (fun n k => if k == Keyword.flying then n + 1 else n) init =
      init + xs.foldl (fun n k => if k == Keyword.flying then n + 1 else n) 0 := by
  induction xs generalizing init with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons]
    by_cases hk : (k == Keyword.flying) = true
    · simp only [hk, ↓reduceIte]
      rw [ih (init + 1), ih 1]
      omega
    · simp only [hk]
      exact ih init

private theorem countSimple_flying_push (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.countSimple (ks.push k) .flying =
      KeywordAbility.countSimple ks .flying +
        if (k == Keyword.flying) then 1 else 0 := by
  unfold KeywordAbility.countSimple
  rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_push, List.foldl_append,
    List.foldl_cons, List.foldl_nil]
  by_cases hk : (k == Keyword.flying) = true
  · simp [Keyword.flying] at hk ⊢
    simp [hk]
  · simp [Keyword.flying] at hk ⊢
    simp [hk]

private theorem hasFlying_eq_any_list (ks : Array KeywordAbility) :
    KeywordAbility.hasFlying ks = ks.toList.any (· == Keyword.flying) := by
  unfold KeywordAbility.hasFlying KeywordAbility.hasSimple
  rw [Array.contains_eq_any_beq, ← Array.any_toList]
  have hfun : (fun x : KeywordAbility => Keyword.flying == x) =
      (fun x : KeywordAbility => x == Keyword.flying) := by
    funext x
    exact keyword_beq_flying_symm x
  exact congrArg (List.any ks.toList) hfun

private theorem list_countFlying_eq_zero_of_any_false {xs : List KeywordAbility}
    (h : xs.any (· == Keyword.flying) = false) :
    xs.foldl (fun n k => if k == Keyword.flying then n + 1 else n) 0 = 0 := by
  induction xs with
  | nil => rfl
  | cons k rest ih =>
    simp only [List.any_cons, Bool.or_eq_false_iff] at h
    rcases h with ⟨hk, hrest⟩
    simp only [List.foldl_cons, hk, Bool.false_eq_true, ↓reduceIte]
    exact ih hrest

private theorem countSimple_flying_eq_zero_of_not_hasFlying {ks : Array KeywordAbility}
    (h : KeywordAbility.hasFlying ks = false) :
    KeywordAbility.countSimple ks .flying = 0 := by
  rw [hasFlying_eq_any_list] at h
  unfold KeywordAbility.countSimple
  rw [← Array.foldl_toList]
  exact list_countFlying_eq_zero_of_any_false h

private theorem list_countFlying_pos_of_any_true {xs : List KeywordAbility}
    (h : xs.any (· == Keyword.flying) = true) :
    0 < xs.foldl (fun n k => if k == Keyword.flying then n + 1 else n) 0 := by
  induction xs with
  | nil => simp at h
  | cons k rest ih =>
    simp only [List.any_cons, Bool.or_eq_true] at h
    simp only [List.foldl_cons]
    by_cases hk : (k == Keyword.flying) = true
    · simp only [hk, ↓reduceIte]
      rw [list_countFlying_foldl rest 1]
      omega
    · have hrest : rest.any (· == Keyword.flying) = true := by
        rcases h with h1 | h2
        · exact absurd h1 hk
        · exact h2
      simp only [hk]
      exact ih hrest

private theorem countSimple_flying_pos_of_hasFlying {ks : Array KeywordAbility}
    (h : KeywordAbility.hasFlying ks = true) :
    0 < KeywordAbility.countSimple ks .flying := by
  rw [hasFlying_eq_any_list] at h
  unfold KeywordAbility.countSimple
  rw [← Array.foldl_toList]
  exact list_countFlying_pos_of_any_true h

private theorem list_filter_countFlying_le (xs : List KeywordAbility)
    (p : KeywordAbility → Bool) :
    (xs.filter p).foldl (fun n k => if k == Keyword.flying then n + 1 else n) 0 ≤
      xs.foldl (fun n k => if k == Keyword.flying then n + 1 else n) 0 := by
  induction xs with
  | nil => simp
  | cons k rest ih =>
    simp only [List.filter_cons, List.foldl_cons]
    cases hp : p k
    · simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hk : (k == Keyword.flying) = true
      · simp only [hk, ↓reduceIte]
        rw [list_countFlying_foldl rest 1]
        omega
      · simp only [hk]
        exact ih
    · simp only [↓reduceIte, List.foldl_cons]
      by_cases hk : (k == Keyword.flying) = true
      · simp only [hk, ↓reduceIte]
        rw [list_countFlying_foldl (rest.filter p) 1, list_countFlying_foldl rest 1]
        omega
      · simp only [hk]
        exact ih

private theorem array_filter_countSimple_flying_le (ks : Array KeywordAbility)
    (p : KeywordAbility → Bool) :
    KeywordAbility.countSimple (ks.filter p) .flying ≤
      KeywordAbility.countSimple ks .flying := by
  unfold KeywordAbility.countSimple
  rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_filter]
  exact list_filter_countFlying_le ks.toList p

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

/-! ### 1. CR 702.9a — Evasion Ability AST, Canonical Name, Tag Matching, Expansion & Layer 3 -/

namespace SimpleKeyword

/-- CR 702.9a: Canonical Oracle text name of `SimpleKeyword.flying`. -/
theorem flying_oracleName : SimpleKeyword.flying.oracleName = "flying" := rfl

/-- CR 702.9a: `SimpleKeyword.flying` belongs to `SimpleKeyword.all`. -/
theorem flying_mem_all : SimpleKeyword.flying ∈ SimpleKeyword.all := by
  simp [SimpleKeyword.all]

/-- CR 702.9a: `SimpleKeyword.ofName?` parses `"flying"` to `some .flying`. -/
theorem flying_ofName? : SimpleKeyword.ofName? "flying" = some .flying := by
  unfold SimpleKeyword.ofName?
  have htr : "flying".trimAscii.copy = "flying" :=
    trimAscii_copy_eq_self_of_no_ws "flying" (by decide)
  have hlow : "flying".map Char.toLower = "flying" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.9a: `SimpleKeyword.ofName?` parses capitalized Oracle text `"Flying"` to
`some .flying`. -/
theorem flying_ofName?_title : SimpleKeyword.ofName? "Flying" = some .flying := by
  unfold SimpleKeyword.ofName?
  have htr : "Flying".trimAscii.copy = "Flying" :=
    trimAscii_copy_eq_self_of_no_ws "Flying" (by decide)
  have hlow : "Flying".map Char.toLower = "flying" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.9c: Multiple instances of flying on the same creature are redundant
(`SimpleKeyword.isCumulative = false`). -/
theorem flying_not_cumulative : SimpleKeyword.flying.isCumulative = false := rfl

end SimpleKeyword

namespace HasTextChange

/-- CR 612.2 / 613.1c / 702.9a: Layer-3 text-changing effects leave `Keyword.flying`
unchanged. -/
theorem applyTextChanges_flying (tcs : Array TextChange) :
    HasTextChange.applyTextChanges tcs Keyword.flying = Keyword.flying := by
  change (if tcs.isEmpty then Keyword.flying else _) = Keyword.flying
  split <;> rfl

end HasTextChange

namespace KeywordAbility

/-- CR 702.9a: `KeywordAbility.ofSimpleName?` parses `"flying"` to `some Keyword.flying`. -/
theorem ofSimpleName?_flying : KeywordAbility.ofSimpleName? "flying" = some Keyword.flying := by
  unfold KeywordAbility.ofSimpleName?
  have htr : "flying".trimAscii.copy = "flying" :=
    trimAscii_copy_eq_self_of_no_ws "flying" (by decide)
  have hlow : "flying".map Char.toLower = "flying" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  dsimp only
  rw [SimpleKeyword.flying_ofName?]
  rfl

/-- CR 702.9a: `KeywordAbility.ofSimpleName?` parses capitalized Oracle text `"Flying"` to
`some Keyword.flying`. -/
theorem ofSimpleName?_flying_title :
    KeywordAbility.ofSimpleName? "Flying" = some Keyword.flying := by
  unfold KeywordAbility.ofSimpleName?
  have htr : "Flying".trimAscii.copy = "Flying" :=
    trimAscii_copy_eq_self_of_no_ws "Flying" (by decide)
  have hlow : "Flying".map Char.toLower = "flying" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  dsimp only
  rw [SimpleKeyword.flying_ofName?]
  rfl

/-- CR 702.9a: `Keyword.flying` matches the simple keyword tag `.simple sk` if and only if
`sk = .flying`. -/
theorem matchesTag_flying_simple_iff (sk : SimpleKeyword) :
    Keyword.flying.matchesTag (.simple sk) = true ↔ sk = .flying := by
  change (SimpleKeyword.flying == sk) = true ↔ sk = .flying
  exact flying_beq_simpleKeyword_iff sk

/-- CR 702.9a: `Keyword.flying` never matches any parameterized keyword tag. -/
theorem matchesTag_flying_param (pt : ParamKeywordTag) :
    Keyword.flying.matchesTag (.param pt) = false := rfl

/-- CR 702.9a: Flying is a direct evasion ability with an empty `KeywordAbility.expand` (no
expanded triggered, static, activated, special-action, or spell-instruction abilities). -/
theorem expand_flying_empty :
    KeywordAbility.expand Keyword.flying = ExpandedKeyword.empty := rfl

/-- CR 612.2 / 613.1c / 702.9a: Layer-3 text-changing effects neither add nor remove flying
from any keyword array. -/
theorem hasFlying_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.hasFlying (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.hasFlying ks := by
  have hsingle : ∀ k : KeywordAbility,
      (HasTextChange.applyTextChanges tcs k == Keyword.flying) = (k == Keyword.flying) := by
    intro k
    change ((if tcs.isEmpty then k else _) == Keyword.flying) = _
    split
    · rfl
    · cases k <;> rfl
  change KeywordAbility.hasFlying
      (if tcs.isEmpty || ks.isEmpty then ks else ks.map (HasTextChange.applyTextChanges tcs)) =
    KeywordAbility.hasFlying ks
  split
  · rfl
  · rw [hasFlying_eq_any_list, hasFlying_eq_any_list, Array.toList_map, List.any_map]
    have hcomp : ((· == Keyword.flying) ∘ HasTextChange.applyTextChanges tcs) =
        (· == Keyword.flying) := by
      funext k
      exact hsingle k
    rw [hcomp]

/-- CR 612.2 / 613.1c / 702.9a: Layer-3 text-changing effects preserve the exact number of
flying instances in any keyword array. -/
theorem countSimple_applyTextChanges_flying (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.countSimple (HasTextChange.applyTextChanges tcs ks) .flying =
      KeywordAbility.countSimple ks .flying := by
  have hsingle : ∀ k : KeywordAbility,
      (HasTextChange.applyTextChanges tcs k == Keyword.flying) = (k == Keyword.flying) := by
    intro k
    change ((if tcs.isEmpty then k else _) == Keyword.flying) = _
    split
    · rfl
    · cases k <;> rfl
  change KeywordAbility.countSimple
      (if tcs.isEmpty || ks.isEmpty then ks else ks.map (HasTextChange.applyTextChanges tcs))
      .flying =
    KeywordAbility.countSimple ks .flying
  split
  · rfl
  · unfold KeywordAbility.countSimple
    rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_map, List.foldl_map]
    have hstep : ∀ (n : Nat) (k : KeywordAbility),
        (if (HasTextChange.applyTextChanges tcs k == Keyword.flying) = true then n + 1 else n) =
        (if (k == Keyword.flying) = true then n + 1 else n) := by
      intro n k
      rw [hsingle k]
    have hfn :
        (fun n k =>
          if (HasTextChange.applyTextChanges tcs k == Keyword.flying) = true then n + 1 else n) =
        (fun n k => if (k == Keyword.flying) = true then n + 1 else n) := by
      funext n k; exact hstep n k
    exact congrArg (fun f => List.foldl f 0 ks.toList) hfn

/-! ### 2. CR 702.9c — Redundancy & Deduplication of Multiple Flying Instances -/

/-- CR 702.9c: Multiple instances of flying on the same creature are redundant. -/
theorem flying_not_cumulative : Keyword.flying.isCumulative = false := rfl

/-- `KeywordAbility.hasFlying ks = true` if and only if `Keyword.flying ∈ ks`. -/
theorem hasFlying_iff_mem (ks : Array KeywordAbility) :
    KeywordAbility.hasFlying ks = true ↔ Keyword.flying ∈ ks := by
  rw [hasFlying_eq_any_list, List.any_eq_true, ← Array.mem_toList_iff]
  constructor
  · rintro ⟨k, hmem, hbeq⟩
    rw [(keyword_beq_flying_iff k).mp hbeq] at hmem
    exact hmem
  · intro hmem
    exact ⟨Keyword.flying, hmem, rfl⟩

/-- `0 < KeywordAbility.countSimple ks .flying` if and only if `KeywordAbility.hasFlying ks = true`. -/
theorem countSimple_flying_pos_iff (ks : Array KeywordAbility) :
    0 < KeywordAbility.countSimple ks .flying ↔ KeywordAbility.hasFlying ks = true := by
  constructor
  · intro hpos
    cases h : KeywordAbility.hasFlying ks with
    | true => rfl
    | false =>
      have hz := countSimple_flying_eq_zero_of_not_hasFlying h
      omega
  · exact countSimple_flying_pos_of_hasFlying

/-- CR 702.9c: Adding `Keyword.flying` to a keyword array that already has flying is a no-op. -/
theorem add_flying_of_hasFlying {ks : Array KeywordAbility}
    (h : KeywordAbility.hasFlying ks = true) :
    KeywordAbility.add ks Keyword.flying = ks := by
  unfold add
  have hcont : ks.contains Keyword.flying = true := h
  simp [flying_not_cumulative, hcont]

/-- Adding `Keyword.flying` guarantees `hasFlying = true`. -/
theorem add_flying_hasFlying (ks : Array KeywordAbility) :
    KeywordAbility.hasFlying (KeywordAbility.add ks Keyword.flying) = true := by
  by_cases h : KeywordAbility.hasFlying ks = true
  · rw [add_flying_of_hasFlying h]; exact h
  · have hfalse : ks.contains Keyword.flying = false := Bool.eq_false_iff.mpr h
    rw [hasFlying_iff_mem]
    unfold add
    simp only [flying_not_cumulative, hfalse, Bool.not_false, Bool.or_true, ↓reduceIte]
    exact Array.mem_push_self

/-- Adding any keyword `k` yields `hasFlying = true` iff `ks` already had flying or
`k = Keyword.flying`. -/
theorem add_hasFlying_iff (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.hasFlying (KeywordAbility.add ks k) = true ↔
      KeywordAbility.hasFlying ks = true ∨ k = Keyword.flying := by
  rw [hasFlying_iff_mem, hasFlying_iff_mem]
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
      · exact (hasFlying_iff_mem ks).mp hcont

/-- CR 702.9c: Merging two flying instances deduplicates to a single instance. -/
theorem merge_flying_dup :
    KeywordAbility.merge #[Keyword.flying] #[Keyword.flying] = #[Keyword.flying] := by
  have hfly : KeywordAbility.hasFlying #[Keyword.flying] = true :=
    (hasFlying_iff_mem _).mpr (by simp)
  unfold merge
  simp [add_flying_of_hasFlying hfly]

/-- CR 702.9c: Merging `#[Keyword.flying]` into an array that already has flying is a no-op. -/
theorem merge_flying_of_hasFlying {ks : Array KeywordAbility}
    (h : KeywordAbility.hasFlying ks = true) :
    KeywordAbility.merge ks #[Keyword.flying] = ks := by
  unfold merge
  simp [add_flying_of_hasFlying h]

private theorem foldl_add_hasFlying_iff (xs : List KeywordAbility) (a : Array KeywordAbility) :
    KeywordAbility.hasFlying (xs.foldl add a) = true ↔
      KeywordAbility.hasFlying a = true ∨ Keyword.flying ∈ xs := by
  induction xs generalizing a with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih (add a k), add_hasFlying_iff]
    constructor
    · rintro ((ha | rfl) | hrest)
      · exact Or.inl ha
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr hrest)
    · rintro (ha | (rfl | hrest))
      · exact Or.inl (Or.inl ha)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr hrest

/-- Merging two keyword arrays has flying iff either input array has flying. -/
theorem merge_hasFlying_iff (a b : Array KeywordAbility) :
    KeywordAbility.hasFlying (KeywordAbility.merge a b) = true ↔
      KeywordAbility.hasFlying a = true ∨ KeywordAbility.hasFlying b = true := by
  unfold merge
  rw [← Array.foldl_toList, foldl_add_hasFlying_iff, Array.mem_toList_iff, ← hasFlying_iff_mem]

/-- CR 702.9c: Adding `Keyword.flying` to an array with at most one flying instance produces
exactly one flying instance (never two). -/
theorem countSimple_add_flying_of_le_one {ks : Array KeywordAbility}
    (hle : KeywordAbility.countSimple ks .flying ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.add ks Keyword.flying) .flying = 1 := by
  by_cases h : KeywordAbility.hasFlying ks = true
  · rw [add_flying_of_hasFlying h]
    have hpos := countSimple_flying_pos_of_hasFlying h
    omega
  · have hfalse : KeywordAbility.hasFlying ks = false := Bool.eq_false_iff.mpr h
    have hz := countSimple_flying_eq_zero_of_not_hasFlying hfalse
    have hcont : ks.contains Keyword.flying = false := hfalse
    unfold add
    simp only [flying_not_cumulative, hcont, Bool.not_false, Bool.or_true, ↓reduceIte]
    rw [countSimple_flying_push, hz]
    have hbeq : (Keyword.flying == Keyword.flying) = true := rfl
    simp [hbeq]

/-- CR 702.9c: Adding any keyword `k` to an array with at most one flying instance preserves
`countSimple ... .flying ≤ 1`. -/
theorem countSimple_add_flying_le_one (ks : Array KeywordAbility) (k : KeywordAbility)
    (hle : KeywordAbility.countSimple ks .flying ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.add ks k) .flying ≤ 1 := by
  by_cases hk : (k == Keyword.flying) = true
  · have heq : k = Keyword.flying := (keyword_beq_flying_iff k).mp hk
    subst heq
    rw [countSimple_add_flying_of_le_one hle]
    exact Nat.le_refl 1
  · unfold add
    split
    · rw [countSimple_flying_push]
      have hkF : (k == Keyword.flying) = false := Bool.eq_false_iff.mpr hk
      simp only [hkF, Bool.false_eq_true, ↓reduceIte]
      omega
    · exact hle

/-- CR 702.9c: Merging any keyword array `b` (even containing repeated flying entries) into an
array `a` with at most one flying instance never exceeds one flying instance. -/
theorem countSimple_merge_flying_le_one (a b : Array KeywordAbility)
    (hle : KeywordAbility.countSimple a .flying ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.merge a b) .flying ≤ 1 := by
  unfold merge
  rw [← Array.foldl_toList]
  induction b.toList generalizing a with
  | nil => exact hle
  | cons k rest ih =>
    simp only [List.foldl_cons]
    exact ih (add a k) (countSimple_add_flying_le_one a k hle)

private theorem foldl_merge_hasFlying_iff (xss : List (Array KeywordAbility))
    (acc : Array KeywordAbility) :
    KeywordAbility.hasFlying (xss.foldl merge acc) = true ↔
      KeywordAbility.hasFlying acc = true ∨ ∃ ks ∈ xss, KeywordAbility.hasFlying ks = true := by
  induction xss generalizing acc with
  | nil => simp
  | cons ks rest ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih (merge acc ks), merge_hasFlying_iff]
    constructor
    · rintro ((hacc | hks) | ⟨ys, hys, hfly⟩)
      · exact Or.inl hacc
      · exact Or.inr ⟨ks, Or.inl rfl, hks⟩
      · exact Or.inr ⟨ys, Or.inr hys, hfly⟩
    · rintro (hacc | ⟨ys, (rfl | hys), hfly⟩)
      · exact Or.inl (Or.inl hacc)
      · exact Or.inl (Or.inr hfly)
      · exact Or.inr ⟨ys, hys, hfly⟩

/-- `KeywordAbility.mergeAll kss` has flying iff some input array in `kss` has flying. -/
theorem mergeAll_hasFlying_iff (kss : Array (Array KeywordAbility)) :
    KeywordAbility.hasFlying (KeywordAbility.mergeAll kss) = true ↔
      ∃ ks ∈ kss, KeywordAbility.hasFlying ks = true := by
  unfold mergeAll
  rw [← Array.foldl_toList, foldl_merge_hasFlying_iff]
  have hempty : KeywordAbility.hasFlying #[] = false := by
    simp [KeywordAbility.hasFlying, KeywordAbility.hasSimple]
  simp only [hempty, Bool.false_eq_true, false_or, Array.mem_toList_iff]

/-- CR 702.9c: `KeywordAbility.mergeAll kss` unconditionally contains at most one
`Keyword.flying` instance, regardless of how many flying entries appear across `kss`. -/
theorem countSimple_mergeAll_flying_le_one (kss : Array (Array KeywordAbility)) :
    KeywordAbility.countSimple (KeywordAbility.mergeAll kss) .flying ≤ 1 := by
  unfold mergeAll
  rw [← Array.foldl_toList]
  suffices ∀ (xss : List (Array KeywordAbility)) (acc : Array KeywordAbility),
      KeywordAbility.countSimple acc .flying ≤ 1 →
      KeywordAbility.countSimple (xss.foldl merge acc) .flying ≤ 1 by
    exact this kss.toList #[] (by decide)
  intro xss
  induction xss with
  | nil => intro acc hacc; exact hacc
  | cons ks rest ih =>
    intro acc hacc
    simp only [List.foldl_cons]
    exact ih (merge acc ks) (countSimple_merge_flying_le_one acc ks hacc)

end KeywordAbility

namespace EventObject

/-- CR 702.9a / 113.7a: `EventObject.hasFlying` agrees with `KeywordAbility.hasFlying` on the
snapshot's recorded `keywords` array. -/
theorem hasFlying_eq_hasFlying (o : EventObject) :
    o.hasFlying = KeywordAbility.hasFlying o.keywords := rfl

/-- CR 702.9a / 113.7a: `EventObject.hasFlying o = true` if and only if
`Keyword.flying ∈ o.keywords`. -/
theorem hasFlying_iff_mem (o : EventObject) :
    o.hasFlying = true ↔ Keyword.flying ∈ o.keywords :=
  KeywordAbility.hasFlying_iff_mem o.keywords

end EventObject

/-! ### 3. CR 122.1b — Flying Keyword Counters -/

namespace CounterKind

/-- CR 122.1b / 702.9a: A flying counter grants `Keyword.flying`. -/
theorem flying_grantedKeyword? :
    CounterKind.flying.grantedKeyword? = some Keyword.flying := rfl

/-- CR 122.1b: Only `CounterKind.flying` grants `Keyword.flying` among all counter kinds. -/
theorem grantedKeyword?_eq_flying_iff (k : CounterKind) :
    k.grantedKeyword? = some Keyword.flying ↔ k = .flying := by
  cases k <;> simp [grantedKeyword?, Keyword.flying]

/-- CR 122.1b: `(.flying, Keyword.flying)` is present in `CounterKind.keywordCounters`. -/
theorem flying_mem_keywordCounters :
    (CounterKind.flying, Keyword.flying) ∈ CounterKind.keywordCounters := by
  rw [← Array.mem_toList_iff]
  simp [CounterKind.keywordCounters, CounterKind.all, CounterKind.grantedKeyword?, Keyword.flying]

end CounterKind

namespace Game

private theorem counterBag_count_eq_zero_of_isEmpty_flying {bag : CounterBag}
    (hemp : bag.isEmpty = true) (k : CounterKind) :
    bag.count k = 0 := by
  have hsz : bag.size = 0 := by simpa [Array.isEmpty] using hemp
  have hnil : bag = #[] := Array.eq_empty_of_size_eq_zero hsz
  subst hnil
  rfl

private theorem foldl_keywordCounters_hasFlying (o : GameObject)
    (entries : List (CounterKind × KeywordAbility)) (acc : Array KeywordAbility)
    (huniq : ∀ p ∈ entries, p.2 = Keyword.flying ↔ p.1 = .flying) :
    KeywordAbility.hasFlying
      (entries.foldl (fun acc (k, kw) =>
        let cnt := o.status.counterCount k
        if cnt > 0 then
          let kwArr := if kw.isCumulative then Array.replicate cnt kw else #[kw]
          KeywordAbility.merge acc kwArr
        else acc) acc) = true ↔
      KeywordAbility.hasFlying acc = true ∨
        ((.flying, Keyword.flying) ∈ entries ∧ 0 < o.status.counterCount .flying) := by
  induction entries generalizing acc with
  | nil => simp
  | cons p rest ih =>
    rcases p with ⟨k, kw⟩
    have hrest : ∀ q ∈ rest, q.2 = Keyword.flying ↔ q.1 = .flying :=
      fun q hq => huniq q (List.mem_cons_of_mem _ hq)
    have hp : kw = Keyword.flying ↔ k = .flying := huniq (k, kw) List.mem_cons_self
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih _ hrest]
    by_cases hcnt : o.status.counterCount k > 0
    · simp only [hcnt, ↓reduceIte]
      rw [KeywordAbility.merge_hasFlying_iff]
      by_cases hk : k = .flying
      · subst hk
        have hkw : kw = Keyword.flying := hp.mpr rfl
        subst hkw
        have hsing : KeywordAbility.hasFlying #[Keyword.flying] = true :=
          (KeywordAbility.hasFlying_iff_mem _).mpr (by simp)
        simp only [KeywordAbility.flying_not_cumulative, Bool.false_eq_true, ↓reduceIte,
          hsing, hcnt, true_or, or_true, and_true]
      · have hkw : kw ≠ Keyword.flying := fun h => hk (hp.mp h)
        have hnePair : (CounterKind.flying, Keyword.flying) ≠ (k, kw) := by
          intro heq; injection heq with h1 _; exact hk h1.symm
        have hnoFly : KeywordAbility.hasFlying
            (if kw.isCumulative then Array.replicate (o.status.counterCount k) kw else #[kw]) =
            false := by
          apply Bool.eq_false_iff.mpr
          intro hfly
          rw [KeywordAbility.hasFlying_iff_mem] at hfly
          split at hfly
          · exact hkw (Array.eq_of_mem_replicate hfly).symm
          · rw [← Array.mem_toList_iff] at hfly
            simp only [List.mem_singleton] at hfly
            exact hkw hfly.symm
        simp only [hnoFly, Bool.false_eq_true, or_false, hnePair, false_or]
    · simp only [hcnt, ↓reduceIte]
      by_cases hk : k = .flying
      · subst hk
        have hnotpos : ¬(0 < o.status.counterCount .flying) := hcnt
        simp [hnotpos]
      · have hnePair : (CounterKind.flying, Keyword.flying) ≠ (k, kw) := by
          intro heq; injection heq with h1 _; exact hk h1.symm
        simp [hnePair]

/-- CR 122.1b / 702.9a: `keywordCounterAbilities o` grants `Keyword.flying` if and only if
`o` has at least one flying counter. -/
theorem keywordCounterAbilities_hasFlying_iff (o : GameObject) :
    KeywordAbility.hasFlying (keywordCounterAbilities o) = true ↔
      0 < o.status.counterCount .flying := by
  unfold keywordCounterAbilities
  by_cases hemp : o.status.counters.isEmpty = true
  · simp only [hemp, ↓reduceIte]
    have hz : o.status.counterCount .flying = 0 :=
      counterBag_count_eq_zero_of_isEmpty_flying hemp .flying
    simp [KeywordAbility.hasFlying, KeywordAbility.hasSimple, hz]
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
    rw [← Array.foldl_toList]
    have huniq : ∀ p ∈ CounterKind.keywordCounters.toList, p.2 = Keyword.flying ↔ p.1 = .flying := by
      intro p hp
      simp only [CounterKind.keywordCounters, List.toList_toArray, List.mem_filterMap] at hp
      rcases hp with ⟨k, _, hmap⟩
      cases k <;> simp [CounterKind.grantedKeyword?] at hmap
      all_goals (rcases hmap with rfl; simp [Keyword.flying])
    rw [foldl_keywordCounters_hasFlying o CounterKind.keywordCounters.toList #[] huniq]
    have hmem : (CounterKind.flying, Keyword.flying) ∈ CounterKind.keywordCounters.toList :=
      Array.mem_toList_iff.mpr CounterKind.flying_mem_keywordCounters
    simp [KeywordAbility.hasFlying, KeywordAbility.hasSimple, hmem]

/-- CR 122.1b / 702.9c: Regardless of how many flying counters are on `o`,
`keywordCounterAbilities o` contains `1` flying instance when `o` has at least one flying
counter and `0` otherwise. -/
theorem keywordCounterAbilities_flying_count (o : GameObject) :
    KeywordAbility.countSimple (keywordCounterAbilities o) .flying =
      if 0 < o.status.counterCount .flying then 1 else 0 := by
  have hle : KeywordAbility.countSimple (keywordCounterAbilities o) .flying ≤ 1 := by
    unfold keywordCounterAbilities
    by_cases hemp : o.status.counters.isEmpty = true
    · simp [hemp, KeywordAbility.countSimple]
    · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
      rw [← Array.foldl_toList]
      suffices ∀ (entries : List (CounterKind × KeywordAbility)) (acc : Array KeywordAbility),
          KeywordAbility.countSimple acc .flying ≤ 1 →
          KeywordAbility.countSimple
            (entries.foldl (fun acc (k, kw) =>
              let cnt := o.status.counterCount k
              if cnt > 0 then
                let kwArr := if kw.isCumulative then Array.replicate cnt kw else #[kw]
                KeywordAbility.merge acc kwArr
              else acc) acc) .flying ≤ 1 by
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
        · exact KeywordAbility.countSimple_merge_flying_le_one acc _ hacc
        · exact hacc
  by_cases hpos : 0 < o.status.counterCount .flying
  · simp only [hpos, ↓reduceIte]
    have hfly : KeywordAbility.hasFlying (keywordCounterAbilities o) = true :=
      (keywordCounterAbilities_hasFlying_iff o).mpr hpos
    have hgt : 0 < KeywordAbility.countSimple (keywordCounterAbilities o) .flying :=
      (KeywordAbility.countSimple_flying_pos_iff _).mpr hfly
    omega
  · simp only [hpos, ↓reduceIte]
    have hfly : KeywordAbility.hasFlying (keywordCounterAbilities o) = false :=
      Bool.eq_false_iff.mpr (fun h => hpos ((keywordCounterAbilities_hasFlying_iff o).mp h))
    exact countSimple_flying_eq_zero_of_not_hasFlying hfly

/-! ### 4. CR 113.6 Zone Scope, CR 113.7a LKI, CR 305.7, CR 708.2a Face-Down & CR 613.1f Layer 6 -/

/-- CR 113.6 / 702.9a: Flying functions exclusively on the battlefield. -/
theorem keywordFunctionsInZone_flying (zk : ZoneKind) :
    keywordFunctionsInZone zk Keyword.flying = (zk == .battlefield) := by
  cases zk <;> rfl

/-- CR 702.9a: Any multiplicity of `Keyword.flying` expands to zero triggered abilities in
`expandedKeywordTriggers`. -/
theorem expandedKeywordTriggers_flying_replicate (n : Nat) :
    expandedKeywordTriggers (Array.replicate n Keyword.flying) = #[] := by
  unfold expandedKeywordTriggers
  rw [← Array.foldl_toList, Array.toList_replicate]
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ, List.foldl_cons]
    exact ih

private def resolveProtStepFlying (src : GameObject) (cmdId? : Option ColorSet)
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

private theorem hasFlying_push (a : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.hasFlying (a.push k) =
      (KeywordAbility.hasFlying a || (k == Keyword.flying)) := by
  rw [hasFlying_eq_any_list, hasFlying_eq_any_list, Array.toList_push, List.any_append,
    List.any_cons, List.any_nil, Bool.or_false]

private theorem resolveProtStepFlying_hasFlying (src : GameObject)
    (cmdId? : Option ColorSet) (dropUnchosen : Bool) (acc : Array KeywordAbility)
    (k : KeywordAbility) :
    KeywordAbility.hasFlying (resolveProtStepFlying src cmdId? dropUnchosen acc k) =
      (KeywordAbility.hasFlying acc || (k == Keyword.flying)) := by
  have hcmdFold : ∀ (cols : List Color) (cmdCI : ColorSet) (a : Array KeywordAbility),
      KeywordAbility.hasFlying
        (cols.foldl (fun a c =>
          if cmdCI.contains c then a else a.push (.protection (.color (.literal c)))) a) =
        KeywordAbility.hasFlying a := by
    intro cols cmdCI
    induction cols with
    | nil => intro a; rfl
    | cons c rest ihc =>
      intro a
      simp only [List.foldl_cons]
      split
      · exact ihc a
      · rw [ihc, hasFlying_push]
        change (KeywordAbility.hasFlying a || false) = KeywordAbility.hasFlying a
        exact Bool.or_false _
  unfold resolveProtStepFlying
  cases k with
  | protection q =>
    have hne : (KeywordAbility.protection q == Keyword.flying) = false := rfl
    rw [hne, Bool.or_false]
    cases q with
    | chosenCardType =>
      cases src.status.chosenCardType with
      | some _ => dsimp only; rw [hasFlying_push]; exact Bool.or_false _
      | none =>
        dsimp only
        split
        · rfl
        · rw [hasFlying_push]; exact Bool.or_false _
    | color cr =>
      cases cr with
      | chosenOnSource =>
        cases src.status.chosenColor with
        | some _ => dsimp only; rw [hasFlying_push]; exact Bool.or_false _
        | none =>
          dsimp only
          split
          · rfl
          · rw [hasFlying_push]; exact Bool.or_false _
      | _ => dsimp only; rw [hasFlying_push]; exact Bool.or_false _
    | subtype sr =>
      cases sr with
      | chosenOnSource =>
        cases src.status.chosenCreatureType with
        | some _ => dsimp only; rw [hasFlying_push]; exact Bool.or_false _
        | none =>
          dsimp only
          split
          · rfl
          · rw [hasFlying_push]; exact Bool.or_false _
      | _ => dsimp only; rw [hasFlying_push]; exact Bool.or_false _
    | notInCommanderIdentity =>
      cases cmdId? with
      | some cmdCI => exact hcmdFold Color.all cmdCI acc
      | none =>
        dsimp only
        split
        · rfl
        · rw [hasFlying_push]; exact Bool.or_false _
    | _ => dsimp only; rw [hasFlying_push]; exact Bool.or_false _
  | hexproof q? =>
    have hne : (KeywordAbility.hexproof q? == Keyword.flying) = false := rfl
    rw [hne, Bool.or_false]
    cases q? with
    | some q =>
      cases q with
      | color cr =>
        cases cr with
        | chosenOnSource =>
          cases src.status.chosenColor with
          | some _ => dsimp only; rw [hasFlying_push]; exact Bool.or_false _
          | none =>
            dsimp only
            split
            · rfl
            · rw [hasFlying_push]; exact Bool.or_false _
        | _ => dsimp only; rw [hasFlying_push]; exact Bool.or_false _
      | subtype sr =>
        cases sr with
        | chosenOnSource =>
          cases src.status.chosenCreatureType with
          | some _ => dsimp only; rw [hasFlying_push]; exact Bool.or_false _
          | none =>
            dsimp only
            split
            · rfl
            · rw [hasFlying_push]; exact Bool.or_false _
        | _ => dsimp only; rw [hasFlying_push]; exact Bool.or_false _
      | _ => dsimp only; rw [hasFlying_push]; exact Bool.or_false _
    | none => dsimp only; rw [hasFlying_push]; exact Bool.or_false _
  | _ => exact hasFlying_push acc _

private theorem resolveProtectionKeywords_foldl_hasFlying (src : GameObject)
    (cmdId? : Option ColorSet) (dropUnchosen : Bool)
    (ks : List KeywordAbility) (acc : Array KeywordAbility) :
    KeywordAbility.hasFlying (ks.foldl (resolveProtStepFlying src cmdId? dropUnchosen) acc) =
      (KeywordAbility.hasFlying acc || ks.any (· == Keyword.flying)) := by
  induction ks generalizing acc with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons, List.any_cons]
    rw [ih, resolveProtStepFlying_hasFlying, Bool.or_assoc]

/-- Resolving source-bound protection/hexproof keywords never adds or removes `Keyword.flying`. -/
theorem resolveProtectionKeywords_hasFlying (src : GameObject) (ks : Array KeywordAbility)
    (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.hasFlying (resolveProtectionKeywords src ks dropUnchosen cmdId?) =
      KeywordAbility.hasFlying ks := by
  have hdef : resolveProtectionKeywords src ks dropUnchosen cmdId? =
      ks.toList.foldl (resolveProtStepFlying src cmdId? dropUnchosen) #[] := by
    unfold resolveProtectionKeywords
    rw [← Array.foldl_toList]
    rfl
  rw [hdef, resolveProtectionKeywords_foldl_hasFlying, hasFlying_eq_any_list ks]
  have hempty : KeywordAbility.hasFlying #[] = false := by
    simp [KeywordAbility.hasFlying, KeywordAbility.hasSimple]
  rw [hempty]
  exact Bool.false_or _

private theorem resolveProtStepFlying_countSimple_flying (src : GameObject)
    (cmdId? : Option ColorSet) (dropUnchosen : Bool) (acc : Array KeywordAbility)
    (k : KeywordAbility) :
    KeywordAbility.countSimple (resolveProtStepFlying src cmdId? dropUnchosen acc k) .flying =
      KeywordAbility.countSimple acc .flying +
        if (k == Keyword.flying) then 1 else 0 := by
  have hcmdFold : ∀ (cols : List Color) (cmdCI : ColorSet) (a : Array KeywordAbility),
      KeywordAbility.countSimple
        (cols.foldl (fun a c =>
          if cmdCI.contains c then a else a.push (.protection (.color (.literal c)))) a) .flying =
        KeywordAbility.countSimple a .flying := by
    intro cols cmdCI
    induction cols with
    | nil => intro a; rfl
    | cons c rest ihc =>
      intro a
      simp only [List.foldl_cons]
      split
      · exact ihc a
      · rw [ihc, countSimple_flying_push]
        change KeywordAbility.countSimple a .flying + (if false = true then 1 else 0) = _
        simp
  unfold resolveProtStepFlying
  cases k with
  | protection q =>
    have hne : (KeywordAbility.protection q == Keyword.flying) = false := rfl
    simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    cases q with
    | chosenCardType =>
      cases src.status.chosenCardType with
      | some _ => dsimp only; rw [countSimple_flying_push]; exact Nat.add_zero _
      | none =>
        dsimp only
        split
        · rfl
        · rw [countSimple_flying_push]; exact Nat.add_zero _
    | color cr =>
      cases cr with
      | chosenOnSource =>
        cases src.status.chosenColor with
        | some _ => dsimp only; rw [countSimple_flying_push]; exact Nat.add_zero _
        | none =>
          dsimp only
          split
          · rfl
          · rw [countSimple_flying_push]; exact Nat.add_zero _
      | _ => dsimp only; rw [countSimple_flying_push]; exact Nat.add_zero _
    | subtype sr =>
      cases sr with
      | chosenOnSource =>
        cases src.status.chosenCreatureType with
        | some _ => dsimp only; rw [countSimple_flying_push]; exact Nat.add_zero _
        | none =>
          dsimp only
          split
          · rfl
          · rw [countSimple_flying_push]; exact Nat.add_zero _
      | _ => dsimp only; rw [countSimple_flying_push]; exact Nat.add_zero _
    | notInCommanderIdentity =>
      cases cmdId? with
      | some cmdCI => exact hcmdFold Color.all cmdCI acc
      | none =>
        dsimp only
        split
        · rfl
        · rw [countSimple_flying_push]; exact Nat.add_zero _
    | _ => dsimp only; rw [countSimple_flying_push]; exact Nat.add_zero _
  | hexproof q? =>
    have hne : (KeywordAbility.hexproof q? == Keyword.flying) = false := rfl
    simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    cases q? with
    | some q =>
      cases q with
      | color cr =>
        cases cr with
        | chosenOnSource =>
          cases src.status.chosenColor with
          | some _ => dsimp only; rw [countSimple_flying_push]; exact Nat.add_zero _
          | none =>
            dsimp only
            split
            · rfl
            · rw [countSimple_flying_push]; exact Nat.add_zero _
        | _ => dsimp only; rw [countSimple_flying_push]; exact Nat.add_zero _
      | subtype sr =>
        cases sr with
        | chosenOnSource =>
          cases src.status.chosenCreatureType with
          | some _ => dsimp only; rw [countSimple_flying_push]; exact Nat.add_zero _
          | none =>
            dsimp only
            split
            · rfl
            · rw [countSimple_flying_push]; exact Nat.add_zero _
        | _ => dsimp only; rw [countSimple_flying_push]; exact Nat.add_zero _
      | _ => dsimp only; rw [countSimple_flying_push]; exact Nat.add_zero _
    | none => dsimp only; rw [countSimple_flying_push]; exact Nat.add_zero _
  | _ => exact countSimple_flying_push acc _

private theorem resolveProtectionKeywords_foldl_countSimple_flying (src : GameObject)
    (cmdId? : Option ColorSet) (dropUnchosen : Bool)
    (ks : List KeywordAbility) (acc : Array KeywordAbility) :
    KeywordAbility.countSimple
        (ks.foldl (resolveProtStepFlying src cmdId? dropUnchosen) acc) .flying =
      KeywordAbility.countSimple acc .flying +
        ks.foldl (fun n k => if k == Keyword.flying then n + 1 else n) 0 := by
  induction ks generalizing acc with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons]
    rw [ih, resolveProtStepFlying_countSimple_flying]
    by_cases hk : (k == Keyword.flying) = true
    · simp only [hk, ↓reduceIte]
      rw [list_countFlying_foldl rest 1]
      omega
    · simp only [hk, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]

/-- Resolving source-bound protection/hexproof keywords preserves the exact count of
`Keyword.flying`. -/
theorem resolveProtectionKeywords_countSimple_flying (src : GameObject)
    (ks : Array KeywordAbility) (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.countSimple (resolveProtectionKeywords src ks dropUnchosen cmdId?) .flying =
      KeywordAbility.countSimple ks .flying := by
  have hdef : resolveProtectionKeywords src ks dropUnchosen cmdId? =
      ks.toList.foldl (resolveProtStepFlying src cmdId? dropUnchosen) #[] := by
    unfold resolveProtectionKeywords
    rw [← Array.foldl_toList]
    rfl
  rw [hdef, resolveProtectionKeywords_foldl_countSimple_flying]
  unfold KeywordAbility.countSimple
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  exact Nat.zero_add _

/-- CR 113.7a / 702.9a: On an LKI snapshot, `baseKeywordsWithCounters` preserves the
snapshot's recorded flying status. -/
theorem baseKeywordsWithCounters_lki_hasFlying (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    KeywordAbility.hasFlying (g.baseKeywordsWithCounters o) =
      KeywordAbility.hasFlying o.printed.keywords := by
  unfold baseKeywordsWithCounters
  simp only [hlki, ↓reduceIte]
  exact resolveProtectionKeywords_hasFlying o o.printed.keywords false

/-- CR 708.2a / 122.1b / 702.9a: A face-down masked non-LKI object has no printed flying in
`baseKeywordsWithCounters`; it has flying there iff it has a flying counter. -/
theorem baseKeywordsWithCounters_faceDown_hasFlying_iff (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = true) :
    KeywordAbility.hasFlying (g.baseKeywordsWithCounters o) = true ↔
      0 < o.status.counterCount .flying := by
  unfold baseKeywordsWithCounters
  simp only [hlki, Bool.false_eq_true, ↓reduceIte, hfd]
  exact keywordCounterAbilities_hasFlying_iff o

/-- CR 613.1a / 613.1c / 122.1b / 702.9a: A face-up non-LKI object has flying in
`baseKeywordsWithCounters` iff its Layer-1 copy-evaluated base card has flying or it has a
flying counter (regardless of Layer-3 text changes). -/
theorem baseKeywordsWithCounters_faceUp_hasFlying_iff (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = false) :
    KeywordAbility.hasFlying (g.baseKeywordsWithCounters o) = true ↔
      KeywordAbility.hasFlying (g.baseCard o).keywords = true ∨
        0 < o.status.counterCount .flying := by
  unfold baseKeywordsWithCounters
  simp only [hlki, hfd, Bool.false_eq_true, ↓reduceIte]
  rw [KeywordAbility.merge_hasFlying_iff, resolveProtectionKeywords_hasFlying,
    keywordCounterAbilities_hasFlying_iff]
  by_cases hemp : (g.evalLayer3 o).isEmpty = true
  · simp [hemp]
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte, KeywordAbility.hasFlying_applyTextChanges]

/-- CR 113.7a / 702.9a: On an LKI snapshot, `Game.hasFlying` evaluates directly to
`KeywordAbility.hasFlying o.printed.keywords`. -/
theorem hasFlying_lkiSnapshot (g : Game) (o : GameObject) (hlki : o.isLkiSnapshot = true) :
    g.hasFlying o = KeywordAbility.hasFlying o.printed.keywords := by
  unfold hasFlying hasSimpleKeyword currentKeywords evalLayer6Aux evalLayer6Step
    evalLayer6LkiSnapshot
  simp only [hlki, ↓reduceIte, reduceCtorEq]
  exact resolveProtectionKeywords_hasFlying o o.printed.keywords false

/-- CR 613.1f / 702.9a: `"loses all abilities"` (`AbilityRemoval.all`) removes flying. -/
theorem applyLayer6Removal_all_hasFlying (trackKw isOnBf : Bool) (st : Layer6State) :
    KeywordAbility.hasFlying (applyLayer6Removal trackKw isOnBf .all st).kw = false := by
  simp [applyLayer6Removal, KeywordAbility.hasFlying, KeywordAbility.hasSimple]

/-- CR 613.1f / 702.9a: `"loses indestructible"` leaves flying untouched. -/
theorem applyLayer6Removal_loseIndestructible_hasFlying (trackKw isOnBf : Bool)
    (st : Layer6State) :
    KeywordAbility.hasFlying (applyLayer6Removal trackKw isOnBf .loseIndestructible st).kw =
      KeywordAbility.hasFlying st.kw := by
  dsimp only [applyLayer6Removal]
  split
  · apply Bool.eq_iff_iff.mpr
    rw [KeywordAbility.hasFlying_iff_mem, KeywordAbility.hasFlying_iff_mem, Array.mem_filter]
    exact ⟨fun h => h.1, fun h => ⟨h, rfl⟩⟩
  · rfl

/-- CR 613.1f / 702.9a: `"loses [keywords]"` removes flying when `Keyword.flying ∈ ks`. -/
theorem applyLayer6Removal_loseFlying_hasFlying (isOnBf : Bool) (ks : Array KeywordAbility)
    (st : Layer6State) (hmem : Keyword.flying ∈ ks) :
    KeywordAbility.hasFlying (applyLayer6Removal true isOnBf (.loseKeywords ks) st).kw = false := by
  dsimp only [applyLayer6Removal]
  simp only [↓reduceIte]
  apply Bool.eq_false_iff.mpr
  intro hfly
  rw [KeywordAbility.hasFlying_iff_mem, Array.mem_filter] at hfly
  rcases hfly with ⟨_, hkeep⟩
  simp only [Bool.not_eq_true', ← Array.any_toList, List.any_eq_false] at hkeep
  have hbad := hkeep Keyword.flying (Array.mem_toList_iff.mpr hmem)
  exact hbad rfl

/-- CR 613.1f / 702.9a: `"loses [keywords]"` leaves flying untouched when
`Keyword.flying ∉ ks`. -/
theorem applyLayer6Removal_loseKeywords_preserves_flying (trackKw isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State) (hnot : Keyword.flying ∉ ks) :
    KeywordAbility.hasFlying (applyLayer6Removal trackKw isOnBf (.loseKeywords ks) st).kw =
      KeywordAbility.hasFlying st.kw := by
  dsimp only [applyLayer6Removal]
  split
  · apply Bool.eq_iff_iff.mpr
    rw [KeywordAbility.hasFlying_iff_mem, KeywordAbility.hasFlying_iff_mem, Array.mem_filter]
    constructor
    · exact fun h => h.1
    · intro hmem
      refine ⟨hmem, ?_⟩
      simp only [Bool.not_eq_true', ← Array.any_toList, List.any_eq_false]
      intro r hr hmatch
      have hr' : r ∈ ks := Array.mem_toList_iff.mp hr
      cases r with
      | simple sk =>
        have hsk : sk = .flying := (simpleKeyword_beq_flying_iff sk).mp hmatch
        subst hsk
        exact hnot hr'
      | hexproof q? =>
        cases q? <;> exact Bool.noConfusion hmatch
      | ward _ => exact Bool.noConfusion hmatch
      | _ => exact Bool.noConfusion hmatch
  · rfl

/-- CR 613.1f / 702.9c: Layer-6 ability removals never increase the count of flying instances. -/
theorem applyLayer6Removal_countSimple_flying_le (trackKw isOnBf : Bool)
    (rem : AbilityRemoval) (st : Layer6State) :
    KeywordAbility.countSimple (applyLayer6Removal trackKw isOnBf rem st).kw .flying ≤
      KeywordAbility.countSimple st.kw .flying := by
  cases rem with
  | none => exact Nat.le_refl _
  | loseIndestructible =>
    dsimp only [applyLayer6Removal]
    split
    · exact array_filter_countSimple_flying_le st.kw _
    · exact Nat.le_refl _
  | loseKeywords ks =>
    dsimp only [applyLayer6Removal]
    split
    · exact array_filter_countSimple_flying_le st.kw _
    · exact Nat.le_refl _
  | all =>
    change KeywordAbility.countSimple #[] .flying ≤ _
    exact Nat.zero_le _

/-- CR 613.1f / 702.9a: Any Layer-6 entry whose `addKw` contains flying grants flying to the
resulting `Layer6State` (across `.keywords`, `.statics`, and `.full` modes with
`trackKw = true`). -/
theorem applyLayer6Entry_hasFlying_of_addFlying (mode : Layer6Mode) (isOnBf : Bool)
    (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State) (e : Layer6UnifiedEntry)
    (hadd : KeywordAbility.hasFlying e.addKw = true) :
    KeywordAbility.hasFlying (applyLayer6Entry mode true isOnBf tsOf cur e).kw = true := by
  unfold applyLayer6Entry
  cases mode with
  | keywords =>
    simp only [↓reduceIte]
    exact (KeywordAbility.merge_hasFlying_iff _ _).mpr (Or.inr hadd)
  | statics =>
    simp only [↓reduceIte]
    exact (KeywordAbility.merge_hasFlying_iff _ _).mpr (Or.inr hadd)
  | full =>
    simp only [↓reduceIte]
    exact (KeywordAbility.merge_hasFlying_iff _ _).mpr (Or.inr hadd)

/-- CR 613.1f / 702.9c: Applying any Layer-6 entry preserves the single-instance flying bound
`countSimple ... .flying ≤ 1`. -/
theorem applyLayer6Entry_countSimple_flying_le_one (mode : Layer6Mode) (trackKw isOnBf : Bool)
    (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State) (e : Layer6UnifiedEntry)
    (hle : KeywordAbility.countSimple cur.kw .flying ≤ 1) :
    KeywordAbility.countSimple (applyLayer6Entry mode trackKw isOnBf tsOf cur e).kw .flying ≤
      1 := by
  have hbase : KeywordAbility.countSimple (applyLayer6Removal trackKw isOnBf e.rem cur).kw .flying ≤
      1 :=
    Nat.le_trans (applyLayer6Removal_countSimple_flying_le trackKw isOnBf e.rem cur) hle
  unfold applyLayer6Entry
  cases mode with
  | keywords =>
    exact KeywordAbility.countSimple_merge_flying_le_one _ _ hbase
  | statics =>
    cases trackKw with
    | true =>
      exact KeywordAbility.countSimple_merge_flying_le_one _ _ hbase
    | false =>
      exact hbase
  | full =>
    exact KeywordAbility.countSimple_merge_flying_le_one _ _ hbase

/-- CR 613.1f / 702.9a: `evalLayer6Fast` and `evalLayer6` agree on
`KeywordAbility.hasFlying`. -/
theorem evalLayer6Fast_hasFlying_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.hasFlying (g.evalLayer6Fast o).kw =
      KeywordAbility.hasFlying (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.hasFlying (g.evalLayer6Fast_kw o)

/-- CR 708.2a / 305.7 / 613.1f: When an object is face-down masked or stripped by a Layer-4
basic-land-type change, `mkLayer6InitState` starts with no printed flying. -/
theorem mkLayer6InitState_masked_hasFlying (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (initBaseTs : Nat × Nat) :
    KeywordAbility.hasFlying
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = false := by
  simp [mkLayer6InitState, KeywordAbility.hasFlying, KeywordAbility.hasSimple]

/-- CR 613.1f / 702.9c: `mkLayer6InitState` produces at most as many flying instances as the
evaluated base card's printed `keywords`. -/
theorem mkLayer6InitState_countSimple_flying_le (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (isMaskedOrStripped : Bool) (initBaseTs : Nat × Nat) :
    KeywordAbility.countSimple
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        isMaskedOrStripped initBaseTs).kw .flying ≤
      KeywordAbility.countSimple bc.keywords .flying := by
  unfold mkLayer6InitState
  dsimp only
  split
  · exact Nat.zero_le _
  · split
    · exact Nat.zero_le _
    · dsimp only
      rw [resolveProtectionKeywords_countSimple_flying]
      split
      · exact Nat.le_refl _
      · rw [KeywordAbility.countSimple_applyTextChanges_flying]
        exact Nat.le_refl _

/-- CR 613.1f / 702.9c: `finalizeLayer6State` (including CR 101.2 `cantHaveKeywords`
filtering) never increases the count of flying instances. -/
theorem finalizeLayer6State_countSimple_flying_le (g : Game) (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility))
    (st : Layer6State) :
    KeywordAbility.countSimple
      (finalizeLayer6State g mode trackKw o bc oTcs intrinsicLandMana peerStaticsOf? st).kw .flying ≤
      KeywordAbility.countSimple st.kw .flying := by
  unfold finalizeLayer6State
  dsimp only
  split
  · split
    · split
      · exact Nat.le_refl _
      · exact applyLayer6Removal_countSimple_flying_le true true _ st
    · exact Nat.le_refl _
  · split
    · dsimp only
      split
      · split
        · exact Nat.le_refl _
        · exact applyLayer6Removal_countSimple_flying_le true true _ st
      · exact Nat.le_refl _
    · dsimp only
      split
      · split
        · exact Nat.le_refl _
        · exact applyLayer6Removal_countSimple_flying_le true true _ st
      · exact Nat.le_refl _

/-- CR 613.1f / 702.9c: The Layer-6 dependency/timestamp fixpoint loop `evalLayer6Loop`
preserves `countSimple ... .flying ≤ 1` across arbitrary numbers of grants, counters, and
removals. -/
theorem evalLayer6Loop_countSimple_flying_le_one (mode : Layer6Mode) (trackKw isOnBf : Bool)
    (tsOf : Layer6UnifiedEntry → Nat × Nat)
    (entryApplies : Layer6State → Layer6UnifiedEntry → Bool)
    (fuel : Nat) (rem : Array Layer6UnifiedEntry) (cur : Layer6State)
    (hle : KeywordAbility.countSimple cur.kw .flying ≤ 1) :
    KeywordAbility.countSimple
      (evalLayer6Loop entryApplies (applyLayer6Entry mode trackKw isOnBf tsOf) fuel rem cur).kw
      .flying ≤ 1 := by
  induction fuel generalizing rem cur with
  | zero => exact hle
  | succ f ih =>
    unfold evalLayer6Loop
    dsimp only
    split
    · exact ih _ _
        (applyLayer6Entry_countSimple_flying_le_one mode trackKw isOnBf tsOf cur _ hle)
    · exact hle

/-- CR 613.1f / 702.9c: `runLayer6Entries` preserves `countSimple ... .flying ≤ 1` whenever
`initState` has at most one flying instance and `finalize` does not increase flying count. -/
theorem runLayer6Entries_countSimple_flying_le_one (needStaticsTs : Bool) (mode : Layer6Mode)
    (trackKw isOnBf : Bool) (oObjTs : Unit → Nat × Nat)
    (mkResolveTs : (Nat × Nat) → L6TsSource → Nat × Nat)
    (entryApplies : Layer6State → Layer6UnifiedEntry → Bool)
    (finalize : Layer6State → Layer6State)
    (hfin : ∀ s, KeywordAbility.countSimple (finalize s).kw .flying ≤
      KeywordAbility.countSimple s.kw .flying)
    (pending : Array (L6TsSource × Layer6UnifiedEntry)) (initState : Layer6State)
    (hle : KeywordAbility.countSimple initState.kw .flying ≤ 1) :
    KeywordAbility.countSimple
      (runLayer6Entries needStaticsTs mode trackKw isOnBf oObjTs mkResolveTs entryApplies
        finalize pending initState).kw .flying ≤ 1 := by
  unfold runLayer6Entries
  dsimp only
  split
  · exact Nat.le_trans (hfin initState) hle
  · split
    · split
      · exact Nat.le_trans (hfin _)
          (applyLayer6Entry_countSimple_flying_le_one mode trackKw isOnBf _ initState _ hle)
      · exact Nat.le_trans (hfin initState) hle
    · exact Nat.le_trans (hfin _)
        (evalLayer6Loop_countSimple_flying_le_one mode trackKw isOnBf _ entryApplies _ _
          initState hle)

/-- CR 613.1f / 702.9c: Full Layer-6 evaluation (`evalLayer6Aux`) produces at most one flying
instance on any object whose base card (or LKI snapshot) has at most one printed flying
instance (`hle`), regardless of flying counters, Auras, Equipment, static abilities, or
continuous effects in `g`. -/
theorem evalLayer6Aux_countSimple_flying_le_one (g : Game) (needStaticsTs : Bool)
    (mode : Layer6Mode) (fuel : Nat) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords) .flying ≤ 1) :
    KeywordAbility.countSimple (evalLayer6Aux g needStaticsTs mode fuel o).kw .flying ≤ 1 := by
  have hstep : ∀ evalPeer?,
      KeywordAbility.countSimple (evalLayer6Step g needStaticsTs mode evalPeer? o).kw .flying ≤
        1 := by
    intro evalPeer?
    unfold evalLayer6Step
    by_cases hlki : o.isLkiSnapshot = true
    · simp only [hlki, ↓reduceIte] at hle ⊢
      unfold evalLayer6LkiSnapshot
      dsimp only
      split
      · exact Nat.zero_le _
      · rw [resolveProtectionKeywords_countSimple_flying]
        exact hle
    · simp only [hlki, Bool.false_eq_true, ↓reduceIte] at hle ⊢
      unfold evalLayer6FromPrepared
      dsimp only
      have hbc : (if needStaticsTs = true then g.baseCardWithTs o else (g.baseCard o, (0, 0))).1 =
          g.baseCard o := by
        cases needStaticsTs with
        | false => rfl
        | true => exact g.baseCardWithTs_fst o
      apply runLayer6Entries_countSimple_flying_le_one
      · intro s
        exact finalizeLayer6State_countSimple_flying_le g mode _ o _ _ _ _ s
      · exact Nat.le_trans
          (mkLayer6InitState_countSimple_flying_le mode _ o _ _ _ _ _ _)
          (by rw [hbc]; exact hle)
  cases fuel with
  | zero => exact hstep none
  | succ f => exact hstep (some (fun need m x => evalLayer6Aux g need m f x))

/-- CR 702.9c / 613.1f: `Game.evalLayer6Fast g o` contains at most one `Keyword.flying`
instance whenever `o`'s base card (or LKI snapshot) has at most one printed flying instance
(`hle`). -/
theorem evalLayer6Fast_flying_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords) .flying ≤ 1) :
    KeywordAbility.countSimple (g.evalLayer6Fast o).kw .flying ≤ 1 :=
  evalLayer6Aux_countSimple_flying_le_one g false .full 2 o hle

/-- CR 702.9c / 613.1f: `Game.evalLayer6 g o` contains at most one `Keyword.flying` instance
whenever `o`'s base card (or LKI snapshot) has at most one printed flying instance (`hle`). -/
theorem evalLayer6_flying_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords) .flying ≤ 1) :
    KeywordAbility.countSimple (g.evalLayer6 o).kw .flying ≤ 1 :=
  evalLayer6Aux_countSimple_flying_le_one g true .full 2 o hle

/-- CR 702.9c / 613.1f: `Game.currentKeywords g o` contains at most one `Keyword.flying`
instance whenever `o`'s base card (or LKI snapshot) has at most one printed flying instance
(`hle`). -/
theorem currentKeywords_flying_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords) .flying ≤ 1) :
    KeywordAbility.countSimple (g.currentKeywords o) .flying ≤ 1 :=
  evalLayer6Aux_countSimple_flying_le_one g false .keywords 2 o hle

/-- CR 702.9c / 613.1f: Exact flying-instance count in `Game.currentKeywords g o` (`1` if
`g.hasFlying o = true` and `0` if `g.hasFlying o = false`) whenever `o`'s base card (or LKI
snapshot) has at most one printed flying instance (`hle`). -/
theorem currentKeywords_flying_count (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords) .flying ≤ 1) :
    KeywordAbility.countSimple (g.currentKeywords o) .flying =
      if g.hasFlying o then 1 else 0 := by
  have hbound := currentKeywords_flying_count_le_one g o hle
  cases hfly : g.hasFlying o with
  | true =>
    simp only [↓reduceIte]
    have hpos : 0 < KeywordAbility.countSimple (g.currentKeywords o) .flying :=
      (KeywordAbility.countSimple_flying_pos_iff _).mpr hfly
    omega
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact countSimple_flying_eq_zero_of_not_hasFlying hfly

/-! ### 5. CR 702.9b, CR 702.17b, CR 506.3 & CR 509.1b — Combat Blocking Evasion (`Game.canBlock`) -/

/-- CR 702.9b / 509.1b: A creature with flying can't be blocked by a creature with neither flying
nor reach. -/
theorem canBlock_false_of_flying_without_flying_or_reach (g : Game)
    (blocker attacker : GameObject)
    (hatk : g.hasFlying attacker = true)
    (hblkFly : g.hasFlying blocker = false)
    (hblkReach : g.hasReach blocker = false) :
    g.canBlock blocker attacker = false := by
  unfold canBlock
  simp [hatk, hblkFly, hblkReach]

/-- CR 702.9b / 702.17b / 509.1b (necessity): Every legal blocker of an attacking creature with
flying under `Game.canBlock` must have flying or reach. -/
theorem canBlock_flying_requires_flying_or_reach (g : Game) (blocker attacker : GameObject)
    (h : g.canBlock blocker attacker = true)
    (hatk : g.hasFlying attacker = true) :
    g.hasFlying blocker = true ∨ g.hasReach blocker = true := by
  cases hfly : g.hasFlying blocker with
  | true => exact Or.inl rfl
  | false =>
    cases hreach : g.hasReach blocker with
    | true => exact Or.inr rfl
    | false =>
      exact absurd
        ((canBlock_false_of_flying_without_flying_or_reach g blocker attacker hatk hfly hreach) ▸ h)
        Bool.noConfusion

/-- CR 506.3 / 509.1b / 702.9b / 702.17b: Every legal blocker of an attacking creature with
flying under `Game.canBlock` is a creature (CR 506.3) with flying or reach
(CR 702.9b / 702.17b / 509.1b). (Other `Game.canBlock` checks — such as battlefield presence,
defending-team control, untapped/unblocked status, card-specific `creaturesWithoutFlyingCantBlock`
and `leftoverFlyingRestriction`, and other evasion/blocking restrictions — still apply.) -/
theorem canBlock_flying_requires_creature_and_flying_or_reach (g : Game)
    (blocker attacker : GameObject)
    (h : g.canBlock blocker attacker = true)
    (hatk : g.hasFlying attacker = true) :
    g.isCreature blocker = true ∧
      (g.hasFlying blocker = true ∨ g.hasReach blocker = true) := by
  have hcr : g.isCreature blocker = true := by
    cases hcb : g.isCreature blocker with
    | true => rfl
    | false =>
      have hfalse : g.canBlock blocker attacker = false := by
        unfold canBlock
        simp [hcb]
      exact absurd (hfalse ▸ h) Bool.noConfusion
  exact ⟨hcr, canBlock_flying_requires_flying_or_reach g blocker attacker h hatk⟩

/-- CR 702.9b / 702.17b (exact conjunct characterization): The flying evasion conjunct in
`Game.canBlock` holds if and only if whenever `attacker` has flying, `blocker` has flying or
reach. (This characterizes only the CR 702.9b flying evasion conjunct; other `Game.canBlock`
checks — including card-specific `creaturesWithoutFlyingCantBlock` and
`leftoverFlyingRestriction` as well as other blocking restrictions and evasions — still apply.) -/
theorem canBlock_flying_clause_iff (g : Game) (blocker attacker : GameObject) :
    (!g.hasFlying attacker || g.hasFlying blocker || g.hasReach blocker) = true ↔
      (g.hasFlying attacker = true →
        g.hasFlying blocker = true ∨ g.hasReach blocker = true) := by
  cases g.hasFlying attacker <;>
    cases g.hasFlying blocker <;>
    cases g.hasReach blocker <;>
    decide

/-- CR 702.9b (vacuous case / asymmetry): Unlike shadow, flying is one-directional — when
`attacker` does not have flying, the CR 702.9b flying evasion conjunct in `Game.canBlock` holds
vacuously regardless of whether `blocker` has flying (so a blocker's own flying imposes no
restriction in this conjunct). (Separate `Game.canBlock` checks — such as card-specific
`leftoverFlyingRestriction`, `creaturesWithoutFlyingCantBlock`, and other blocking restrictions —
still apply.) -/
theorem canBlock_flying_clause_of_no_attacker_flying (g : Game)
    (blocker attacker : GameObject)
    (hatk : g.hasFlying attacker = false) :
    (!g.hasFlying attacker || g.hasFlying blocker || g.hasReach blocker) = true := by
  simp [hatk]

/-- CR 702.9b (second sentence — "A creature with flying can block a creature with or without
flying"): Any blocker with flying satisfies the flying evasion conjunct in `Game.canBlock`
regardless of whether `attacker` has flying. (Other `Game.canBlock` checks — such as
card-specific `leftoverFlyingRestriction`, `creaturesWithoutFlyingCantBlock`, and other blocking
restrictions/evasions — still apply.) -/
theorem canBlock_flying_clause_of_flying_blocker (g : Game)
    (blocker attacker : GameObject)
    (hfly : g.hasFlying blocker = true) :
    (!g.hasFlying attacker || g.hasFlying blocker || g.hasReach blocker) = true := by
  simp [hfly]

/-- CR 702.9b / 702.17b: Any blocker with reach satisfies the flying evasion conjunct in
`Game.canBlock` even when `attacker` has flying and `blocker` does not. (Other `Game.canBlock`
checks — including `creaturesWithoutFlyingCantBlock` and other blocking restrictions/evasions —
still apply.) -/
theorem canBlock_flying_clause_of_reach_blocker (g : Game)
    (blocker attacker : GameObject)
    (hreach : g.hasReach blocker = true) :
    (!g.hasFlying attacker || g.hasFlying blocker || g.hasReach blocker) = true := by
  simp [hreach]

end Game
end Mtg.Engine
